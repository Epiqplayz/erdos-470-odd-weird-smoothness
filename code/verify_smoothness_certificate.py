#!/usr/bin/env python3
"""
Standalone, zero-SymPy, zero-float JSON certificate verifier for OMEGA-470 smoothness extensions.

Supports both standard single_jump trees (--no-tighten) and Theorem 6 multi_jump trees (--tighten),
raw .json and gzipped .json.gz certificates, strict JSON parsing, explicit iterative stack replay,
exact Fraction(1, 1) disjoint leaf-box measure-partition verification, and negative mutation safety.

Trusted Computing Base (TCB): Python standard library only
(argparse, gzip, hashlib, json, sys, time, fractions.Fraction, itertools.combinations, pathlib.Path).
Zero float literals, zero float() calls, zero '/' true-division operators, zero math/sympy imports.
"""

import argparse
import gzip
import hashlib
import json
import sys
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def is_prime_trial_div(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime_above(p: int) -> int:
    cand = p + 2
    while not is_prime_trial_div(cand):
        cand += 2
    return cand


def int_gcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b != 0:
        a, b = b, a % b
    return a


def parse_exact_int(val, context: str) -> int:
    if type(val) is int:
        return val
    if type(val) is str:
        if not val:
            raise ValueError(f"{context}: empty string cannot parse as int")
        neg = val[0] == "-"
        s = val[1:] if neg else val
        if not s or not (s.isascii() and s.isdigit()):
            raise ValueError(f"{context}: non-integer string {val!r}")
        if (len(s) > 1 and s[0] == "0") or (neg and s == "0"):
            raise ValueError(f"{context}: non-canonical integer string {val!r}")
        return int(val)
    raise ValueError(f"{context}: expected int or integer string, got {type(val).__name__}")


def reject_duplicate_keys_hook(pairs: list) -> dict:
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON object key: {k!r}")
        obj[k] = v
    return obj


def reject_nonstandard_json_constant(val: str):
    raise ValueError(f"Non-standard JSON constant not allowed: {val!r}")


def load_json_strict(raw_text: str):
    return json.loads(
        raw_text,
        object_pairs_hook=reject_duplicate_keys_hook,
        parse_constant=reject_nonstandard_json_constant,
    )


def prod_from_exps(exps: dict) -> int:
    v = 1
    for p, e in exps.items():
        v *= p ** e
    return v


def sigma_from_exps(exps: dict) -> int:
    s = 1
    for p, e in exps.items():
        s *= (p ** (e + 1) - 1) // (p - 1)
    return s


def i_exact_num_den(exps: dict) -> tuple:
    num = 1
    den = 1
    for p, e in exps.items():
        pe = p ** e
        spe = (pe * p - 1) // (p - 1)
        num *= spe
        den *= pe
    return num, den


def i_max_num_den(exps: dict, frozen: frozenset) -> tuple:
    num = 1
    den = 1
    for p, e in exps.items():
        if p in frozen:
            pe = p ** e
            spe = (pe * p - 1) // (p - 1)
            num *= spe
            den *= pe
        else:
            num *= p
            den *= p - 1
    return num, den


def format_ns_as_ms(elapsed_ns: int) -> str:
    ms_whole = elapsed_ns // 1_000_000
    us_rem = (elapsed_ns % 1_000_000) // 1_000
    return f"{ms_whole}.{us_rem:03d}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_exps_dict(raw_exps, expected_prime_set: set, context: str, exact_domain: set = None) -> dict:
    if not isinstance(raw_exps, dict) or not raw_exps:
        raise ValueError(f"{context}: invalid or empty exps")
    exps = {}
    for p_str, e_val in raw_exps.items():
        if type(p_str) is not str:
            raise ValueError(f"{context}: key must be str, got {type(p_str).__name__}")
        p = parse_exact_int(p_str, f"{context}.key")
        if str(p) != p_str:
            raise ValueError(f"{context}: non-canonical key {p_str!r}")
        if p not in expected_prime_set:
            raise ValueError(f"{context}: prime {p} not in expected_primes")
        if p in exps:
            raise ValueError(f"{context}: duplicate prime key {p}")
        if type(e_val) is not int or e_val < 1:
            raise ValueError(f"{context}: prime {p} has invalid exponent {e_val!r}")
        exps[p] = e_val
    if exact_domain is not None and set(exps.keys()) != exact_domain:
        raise ValueError(f"{context}: exps domain {sorted(exps.keys())} != {sorted(exact_domain)}")
    return exps


def box_measure(box: tuple) -> Fraction:
    m = Fraction(1, 1)
    for lo, hi in box:
        if hi is None:
            m *= Fraction(1, 1 << (lo - 1))
        else:
            if hi < lo:
                return Fraction(0, 1)
            m *= Fraction(1, 1 << (lo - 1)) - Fraction(1, 1 << hi)
    return m


def boxes_overlap(b1: tuple, b2: tuple) -> bool:
    for (lo1, hi1), (lo2, hi2) in zip(b1, b2):
        lo = lo1 if lo1 >= lo2 else lo2
        if hi1 is None and hi2 is None:
            continue
        if hi1 is None:
            if lo > hi2:
                return False
        elif hi2 is None:
            if lo > hi1:
                return False
        else:
            hi = hi1 if hi1 <= hi2 else hi2
            if lo > hi:
                return False
    return True


def verify_boxes_disjoint(boxes: list, num_coords: int, support: list) -> None:
    """Iterative divide-and-conquer pairwise disjointness verifier for axis-aligned boxes."""
    stack = [boxes]
    while stack:
        cur = stack.pop()
        n = len(cur)
        if n <= 1:
            continue
        if n <= 32:
            for i in range(n):
                bi = cur[i]
                for j in range(i + 1, n):
                    if boxes_overlap(bi, cur[j]):
                        raise ValueError(
                            f"Support {support}: overlapping leaf boxes detected: {bi} vs {cur[j]}"
                        )
            continue

        # Find a coordinate threshold that cleanly separates cur without growth
        best_split = None
        best_score = None
        for coord in range(num_coords):
            # Candidate thresholds from finite upper bounds and lower bounds - 1
            cuts = set()
            for b in cur:
                lo, hi = b[coord]
                if lo > 1:
                    cuts.add(lo - 1)
                if hi is not None:
                    cuts.add(hi)
            if not cuts:
                continue
            sorted_cuts = sorted(cuts)
            mid_cut = sorted_cuts[len(sorted_cuts) // 2]
            left = []
            right = []
            for b in cur:
                lo, hi = b[coord]
                if hi is None or hi > mid_cut:
                    right.append(b)
                if lo <= mid_cut:
                    left.append(b)
            if len(left) < n and len(right) < n:
                score = len(left) + len(right)
                if best_score is None or score < best_score:
                    best_score = score
                    best_split = (left, right)
                    if score == n:
                        break
        if best_split is None:
            # No coordinate separates; verify directly
            for i in range(n):
                bi = cur[i]
                for j in range(i + 1, n):
                    if boxes_overlap(bi, cur[j]):
                        raise ValueError(
                            f"Support {support}: overlapping leaf boxes detected: {bi} vs {cur[j]}"
                        )
        else:
            left, right = best_split
            stack.append(right)
            stack.append(left)


def verify_certificate_data(cert: dict, expected_max_prime: int = None, check_partition: bool = True) -> dict:
    t0_ns = time.perf_counter_ns()

    if not isinstance(cert, dict):
        raise ValueError(f"Certificate root must be dict, got {type(cert).__name__}")

    required_keys = [
        "theorem",
        "max_prime",
        "primes",
        "summary",
        "witnesses",
        "pruned_cones",
        "supports",
    ]
    for k in required_keys:
        if k not in cert:
            raise ValueError(f"Missing required top-level key: {k!r}")

    if not isinstance(cert["theorem"], str) or not cert["theorem"].strip():
        raise ValueError("cert['theorem'] must be a non-empty string")

    cert_mp = cert["max_prime"]
    if type(cert_mp) is not int or cert_mp < 3 or not is_prime_trial_div(cert_mp):
        raise ValueError(f"Invalid cert['max_prime']: expected odd prime >= 3, got {cert_mp!r}")

    if expected_max_prime is not None:
        if type(expected_max_prime) is not int or cert_mp != expected_max_prime:
            raise ValueError(
                f"max_prime mismatch: certificate has {cert_mp!r}, expected {expected_max_prime!r}"
            )
    max_prime = cert_mp

    if "next_prime" in cert:
        exp_next = next_prime_above(max_prime)
        if type(cert["next_prime"]) is not int or cert["next_prime"] != exp_next:
            raise ValueError(
                f"Invalid cert['next_prime']: expected {exp_next}, got {cert['next_prime']!r}"
            )

    # 1. Independently compute expected odd primes <= max_prime (pure trial division)
    expected_primes = [p for p in range(3, max_prime + 1, 2) if is_prime_trial_div(p)]
    if len(expected_primes) < 3:
        raise ValueError(f"Need at least 3 odd primes <= {max_prime}, got {expected_primes}")

    cert_primes = cert["primes"]
    if not isinstance(cert_primes, list):
        raise ValueError(f"cert['primes'] must be a list, got {type(cert_primes).__name__}")
    for idx, p in enumerate(cert_primes):
        if type(p) is not int:
            raise ValueError(f"cert['primes'][{idx}] is not int: {p!r}")
    if len(set(cert_primes)) != len(cert_primes):
        raise ValueError(f"cert['primes'] contains duplicates: {cert_primes}")
    if cert_primes != expected_primes:
        raise ValueError(
            f"cert['primes'] mismatch: expected {expected_primes}, got {cert_primes}"
        )

    expected_prime_set = set(expected_primes)

    # 2. Independently generate all supports of size >= 3 and verify exact match
    expected_supports = [
        list(c)
        for sz in range(3, len(expected_primes) + 1)
        for c in combinations(expected_primes, sz)
    ]

    if not isinstance(cert["supports"], list):
        raise ValueError(f"cert['supports'] must be a list, got {type(cert['supports']).__name__}")
    actual_supports = []
    for idx, r in enumerate(cert["supports"]):
        if not isinstance(r, dict) or not isinstance(r.get("support"), list):
            raise ValueError(f"Support record at index {idx} is malformed")
        if any(type(p) is not int for p in r["support"]):
            raise ValueError(f"Support record at index {idx} has non-int prime in {r['support']!r}")
        actual_supports.append(r["support"])
    if actual_supports != expected_supports:
        raise ValueError(
            f"Support list mismatch: actual count={len(actual_supports)}, expected={len(expected_supports)}"
        )

    # 3. Independently verify all witnesses
    if not isinstance(cert["witnesses"], list):
        raise ValueError("cert['witnesses'] must be a list")
    wit_map = {}
    min_A = None
    max_A = None
    max_n = None
    count_A_0 = 0
    count_A_2 = 0

    for idx, w in enumerate(cert["witnesses"]):
        if not isinstance(w, dict):
            raise ValueError(f"Witness at index {idx} must be a dict")
        wid = w.get("id")
        if type(wid) is not int or wid != idx:
            raise ValueError(f"Witness ID sequence mismatch at index {idx}: got {wid!r}")
        if wid in wit_map:
            raise ValueError(f"Duplicate witness ID: {wid}")

        exps = parse_exps_dict(w.get("exps"), expected_prime_set, f"witness[{wid}].exps")

        n = parse_exact_int(w.get("n"), f"witness[{wid}].n")
        s = parse_exact_int(w.get("sigma"), f"witness[{wid}].sigma")
        A = parse_exact_int(w.get("A"), f"witness[{wid}].A")

        n_chk = prod_from_exps(exps)
        if n_chk != n:
            raise ValueError(f"Witness {wid}: prod(p**e)={n_chk} != n={n}")
        s_chk = sigma_from_exps(exps)
        if s_chk != s:
            raise ValueError(f"Witness {wid}: sigma_from_exps={s_chk} != sigma={s}")
        if s - 2 * n != A or A < 0:
            raise ValueError(f"Witness {wid}: A={A} != sigma-2n={s - 2 * n} or A<0")

        if not isinstance(w.get("subset_witness"), list):
            raise ValueError(f"Witness {wid}: subset_witness must be a list")
        subset = [
            parse_exact_int(d_val, f"witness[{wid}].subset_witness")
            for d_val in w["subset_witness"]
        ]
        if len(subset) != len(set(subset)):
            raise ValueError(f"Witness {wid}: duplicate divisors in subset_witness")
        for d in subset:
            if not (1 <= d < n and n % d == 0):
                raise ValueError(f"Witness {wid}: {d} is not a proper divisor of {n}")
        if sum(subset) != A:
            raise ValueError(f"Witness {wid}: sum(subset_witness)={sum(subset)} != A={A}")

        if min_A is None or A < min_A:
            min_A = A
        if max_A is None or A > max_A:
            max_A = A
        if max_n is None or n > max_n:
            max_n = n
        if A == 0:
            count_A_0 += 1
        if A == 2:
            count_A_2 += 1

        wit_map[wid] = exps

    # 4. Independently verify all pruned_cones
    if not isinstance(cert["pruned_cones"], list):
        raise ValueError("cert['pruned_cones'] must be a list")
    cone_map = {}
    count_cone_I_max_eq_2 = 0
    count_cone_frozen_eq_support = 0

    for idx, c in enumerate(cert["pruned_cones"]):
        if not isinstance(c, dict):
            raise ValueError(f"Pruned cone at index {idx} must be a dict")
        cid = c.get("id")
        if type(cid) is not int or cid != idx:
            raise ValueError(f"Pruned cone ID sequence mismatch at index {idx}: got {cid!r}")
        if cid in cone_map:
            raise ValueError(f"Duplicate pruned cone ID: {cid}")

        exps = parse_exps_dict(c.get("exps"), expected_prime_set, f"pruned_cones[{cid}].exps")

        support = c.get("support")
        if not isinstance(support, list) or any(type(p) is not int for p in support):
            raise ValueError(f"Pruned cone {cid} invalid support {support!r}")
        if support != sorted(exps.keys()):
            raise ValueError(
                f"Pruned cone {cid} support {support} != sorted(exps.keys()) {sorted(exps.keys())}"
            )

        frozen_list = c.get("frozen")
        if not isinstance(frozen_list, list) or any(type(p) is not int for p in frozen_list):
            raise ValueError(f"Pruned cone {cid} invalid frozen {frozen_list!r}")
        if len(frozen_list) != len(set(frozen_list)):
            raise ValueError(f"Pruned cone {cid} duplicate entries in frozen: {frozen_list}")
        frozen = frozenset(frozen_list)
        if not frozen.issubset(exps.keys()):
            raise ValueError(f"Pruned cone {cid} frozen {frozen} not subset of exps keys")

        imax_num, imax_den = i_max_num_den(exps, frozen)
        g_imax = int_gcd(imax_num, imax_den)
        imax_num_red = imax_num // g_imax
        imax_den_red = imax_den // g_imax

        raw_num = parse_exact_int(c.get("I_max_num"), f"pruned_cones[{cid}].I_max_num")
        raw_den = parse_exact_int(c.get("I_max_den"), f"pruned_cones[{cid}].I_max_den")
        if raw_den <= 0 or int_gcd(raw_num, raw_den) != 1:
            raise ValueError(
                f"Pruned cone {cid} non-reduced/invalid I_max fraction {raw_num}/{raw_den}"
            )
        if imax_num_red != raw_num or imax_den_red != raw_den:
            raise ValueError(
                f"Pruned cone {cid} I_max mismatch: computed {imax_num_red}/{imax_den_red}, got {raw_num}/{raw_den}"
            )
        if raw_num > 2 * raw_den:
            raise ValueError(f"Pruned cone {cid} has I_max > 2: {raw_num}/{raw_den}")

        iex_num, iex_den = i_exact_num_den(exps)
        if iex_num >= 2 * iex_den:
            raise ValueError(
                f"Pruned cone {cid} has I_exact >= 2: {iex_num}/{iex_den}"
            )

        if raw_num == 2 * raw_den:
            count_cone_I_max_eq_2 += 1
        if frozen == frozenset(support):
            count_cone_frozen_eq_support += 1

        cone_map[cid] = (support, exps, frozen)

    # 5. Replay all supports with explicit iterative stack + disjoint measure=1 check
    used_witnesses = set()
    used_cones = set()
    covered_at_root_witnesses = set()

    always_deficient_count = 0
    always_deficient_I_max_eq_2 = 0
    covered_at_root_count = 0
    cone_tree_count = 0
    total_replayed_nodes = 0
    total_leaf_boxes = 0
    max_tree_depth = 0
    max_exponent = 1
    new_witness_exact_match_count = 0
    new_witness_strict_superset_count = 0

    node_type_hist = {
        "split": 0,
        "pruned_deficient": 0,
        "single_jump": 0,
        "multi_jump": 0,
        "new_witness": 0,
        "covered": 0,
    }

    size_stats = {
        sz: {"total": 0, "always_deficient": 0, "covered_at_root": 0, "cone_tree": 0, "nodes": 0}
        for sz in range(3, len(expected_primes) + 1)
    }
    support_node_counts = []

    for rec in cert["supports"]:
        S = rec["support"]
        sz = len(S)
        S_set = set(S)
        p_to_idx = {p: idx for idx, p in enumerate(S)}
        exps0 = {p: 1 for p in S}
        st = rec.get("status")
        rec_nodes = rec.get("nodes")
        if type(rec_nodes) is not int or rec_nodes < 0:
            raise ValueError(f"Support {S} invalid nodes count {rec_nodes!r}")

        size_stats[sz]["total"] += 1

        if st == "always_deficient":
            if rec_nodes != 0:
                raise ValueError(f"always_deficient support {S} has nodes={rec_nodes} != 0")
            always_deficient_count += 1
            size_stats[sz]["always_deficient"] += 1

            imax0_num, imax0_den = i_max_num_den(exps0, frozenset())
            g0 = int_gcd(imax0_num, imax0_den)
            imax0_num_red = imax0_num // g0
            imax0_den_red = imax0_den // g0

            raw_num = parse_exact_int(rec.get("I_max_num"), f"support {S} I_max_num")
            raw_den = parse_exact_int(rec.get("I_max_den"), f"support {S} I_max_den")
            if raw_den <= 0 or int_gcd(raw_num, raw_den) != 1:
                raise ValueError(f"always_deficient support {S} invalid fraction {raw_num}/{raw_den}")
            if imax0_num_red != raw_num or imax0_den_red != raw_den:
                raise ValueError(
                    f"always_deficient support {S} I_max mismatch: {imax0_num_red}/{imax0_den_red} vs {raw_num}/{raw_den}"
                )
            if raw_num > 2 * raw_den:
                raise ValueError(f"always_deficient support {S} has I_max > 2")
            if raw_num == 2 * raw_den:
                always_deficient_I_max_eq_2 += 1
            if len(S) < 3:
                raise ValueError(f"always_deficient support {S} has < 3 primes")

        elif st == "covered_at_root":
            if rec_nodes != 0:
                raise ValueError(f"covered_at_root support {S} has nodes={rec_nodes} != 0")
            covered_at_root_count += 1
            size_stats[sz]["covered_at_root"] += 1

            wid = rec.get("witness_id")
            if type(wid) is not int or wid not in wit_map:
                raise ValueError(f"covered_at_root support {S} unknown/invalid witness_id {wid!r}")
            w_exps = wit_map[wid]
            if not all(exps0.get(p, 0) >= e for p, e in w_exps.items()):
                raise ValueError(f"covered_at_root support {S}: witness {wid} does not divide root")
            used_witnesses.add(wid)
            covered_at_root_witnesses.add(wid)

        elif st == "cone_tree":
            cone_tree_count += 1
            size_stats[sz]["cone_tree"] += 1
            cone_nodes = 0
            leaf_boxes = []
            root_box = tuple((1, None) for _ in S)

            # Explicit iterative stack: (node, exps, frozen, depth, box)
            stack = [(rec.get("tree"), exps0, frozenset(), 0, root_box)]
            while stack:
                node, exps, frozen, depth, box = stack.pop()
                if not isinstance(node, dict):
                    raise ValueError(f"Support {S}: tree node must be dict, got {type(node).__name__}")
                cone_nodes += 1
                total_replayed_nodes += 1
                if depth > max_tree_depth:
                    max_tree_depth = depth

                if set(exps.keys()) != S_set:
                    raise ValueError(f"Support {S}: node exps domain {set(exps.keys())} != {S_set}")
                if not frozen.issubset(S_set):
                    raise ValueError(f"Support {S}: frozen {frozen} not subset of {S_set}")
                for p, e in exps.items():
                    if type(e) is not int or e < 1:
                        raise ValueError(f"Support {S}: invalid exponent {p}:{e}")
                    if e > max_exponent:
                        max_exponent = e

                t = node.get("type")
                if t not in node_type_hist:
                    raise ValueError(f"Support {S}: unknown node type {t!r}")
                node_type_hist[t] += 1

                if t in ("covered", "new_witness"):
                    wid = node.get("witness_id")
                    if type(wid) is not int or wid not in wit_map:
                        raise ValueError(f"Support {S}: unknown/invalid witness_id {wid!r} at {t}")
                    w_exps = wit_map[wid]
                    if not all(exps.get(p, 0) >= e for p, e in w_exps.items()):
                        raise ValueError(
                            f"Support {S}: witness {wid} {w_exps} does not divide {exps}"
                        )
                    if t == "new_witness":
                        if w_exps == exps:
                            new_witness_exact_match_count += 1
                        else:
                            new_witness_strict_superset_count += 1
                    used_witnesses.add(wid)
                    leaf_boxes.append(box)

                elif t == "pruned_deficient":
                    cid = node.get("cone_id")
                    if type(cid) is not int or cid not in cone_map:
                        raise ValueError(f"Support {S}: unknown/invalid cone_id {cid!r}")
                    c_support, c_exps, c_frozen = cone_map[cid]
                    if c_support != S or c_exps != exps or c_frozen != frozen:
                        raise ValueError(
                            f"Support {S}: pruned_deficient cone {cid} mismatch: "
                            f"({c_support}, {c_exps}, {c_frozen}) != ({S}, {exps}, {frozen})"
                        )
                    used_cones.add(cid)
                    leaf_boxes.append(box)

                elif t == "single_jump":
                    p = node.get("prime")
                    if type(p) is not int:
                        raise ValueError(f"Support {S}: single_jump non-int prime {p!r}")
                    unfrozen = [q for q in S if q not in frozen]
                    if unfrozen != [p]:
                        raise ValueError(
                            f"Support {S}: single_jump unfrozen={unfrozen}, expected [{p}]"
                        )
                    from_e = node.get("from_e")
                    if type(from_e) is not int or from_e != exps[p]:
                        raise ValueError(
                            f"Support {S}: single_jump from_e={from_e!r} != exps[{p}]={exps[p]}"
                        )
                    a = node.get("to_e")
                    if type(a) is not int or a < exps[p] + 1:
                        raise ValueError(
                            f"Support {S}: single_jump to_e={a} must be >= {exps[p] + 1}"
                        )
                    prev = dict(exps)
                    prev[p] = a - 1
                    prev_num, prev_den = i_exact_num_den(prev)
                    if prev_num >= 2 * prev_den:
                        raise ValueError(
                            f"Support {S}: single_jump prev I_exact >= 2 at p={p}, a-1={a-1}"
                        )
                    nxt = dict(exps)
                    nxt[p] = a
                    nxt_num, nxt_den = i_exact_num_den(nxt)
                    if nxt_num < 2 * nxt_den:
                        raise ValueError(
                            f"Support {S}: single_jump nxt I_exact < 2 at p={p}, a={a}"
                        )
                    child = node.get("child")
                    if not isinstance(child, dict) or child.get("type") not in ("covered", "new_witness"):
                        raise ValueError(
                            f"Support {S}: single_jump child type {child!r} "
                            f"must be dict with type 'covered' or 'new_witness'"
                        )
                    p_idx = p_to_idx[p]
                    def_box = list(box)
                    def_box[p_idx] = (from_e, a - 1)
                    leaf_boxes.append(tuple(def_box))

                    ray_box = list(box)
                    ray_box[p_idx] = (a, None)
                    stack.append((child, nxt, frozen | {p}, depth + 1, tuple(ray_box)))

                elif t == "multi_jump":
                    unfrozen = [q for q in S if q not in frozen]
                    if len(unfrozen) < 2:
                        raise ValueError(
                            f"Support {S}: multi_jump requires >= 2 unfrozen primes, got {unfrozen}"
                        )
                    from_exps = parse_exps_dict(
                        node.get("from_exps"), expected_prime_set, f"Support {S} multi_jump.from_exps", S_set
                    )
                    if from_exps != exps:
                        raise ValueError(
                            f"Support {S}: multi_jump from_exps {from_exps} != node exps {exps}"
                        )
                    to_exps = parse_exps_dict(
                        node.get("to_exps"), expected_prime_set, f"Support {S} multi_jump.to_exps", S_set
                    )
                    for q in frozen:
                        if to_exps[q] != exps[q]:
                            raise ValueError(
                                f"Support {S}: multi_jump modified frozen prime {q}: {exps[q]} -> {to_exps[q]}"
                            )
                    for q in unfrozen:
                        if to_exps[q] < exps[q]:
                            raise ValueError(
                                f"Support {S}: multi_jump lowered unfrozen prime {q}: {exps[q]} -> {to_exps[q]}"
                            )
                    raised_primes = [q for q in unfrozen if to_exps[q] > exps[q]]
                    if not raised_primes:
                        raise ValueError(f"Support {S}: multi_jump raised zero primes")

                    pruned_prefixes = node.get("pruned_prefixes")
                    if not isinstance(pruned_prefixes, list) or len(pruned_prefixes) != len(raised_primes):
                        raise ValueError(
                            f"Support {S}: multi_jump pruned_prefixes length mismatch vs raised_primes {raised_primes}"
                        )

                    cur_box = list(box)
                    for pref, q in zip(pruned_prefixes, raised_primes):
                        if not isinstance(pref, dict):
                            raise ValueError(f"Support {S}: multi_jump prefix entry must be dict")
                        if type(pref.get("prime")) is not int or pref["prime"] != q:
                            raise ValueError(
                                f"Support {S}: multi_jump prefix prime {pref.get('prime')!r} != expected {q}"
                            )
                        if type(pref.get("from_e")) is not int or pref["from_e"] != exps[q]:
                            raise ValueError(
                                f"Support {S}: multi_jump prefix from_e {pref.get('from_e')!r} != {exps[q]}"
                            )
                        if type(pref.get("to_e")) is not int or pref["to_e"] != to_exps[q]:
                            raise ValueError(
                                f"Support {S}: multi_jump prefix to_e {pref.get('to_e')!r} != {to_exps[q]}"
                            )
                        def_e = pref.get("deficient_e")
                        if type(def_e) is not int or def_e != to_exps[q] - 1:
                            raise ValueError(
                                f"Support {S}: multi_jump prefix deficient_e {def_e!r} != {to_exps[q] - 1}"
                            )

                        # Verify exact deficiency bound I_max(exps[q := def_e], frozen | {q}) <= 2
                        def_exps = dict(exps)
                        def_exps[q] = def_e
                        d_num, d_den = i_max_num_den(def_exps, frozen | {q})
                        g_d = int_gcd(d_num, d_den)
                        d_num_red = d_num // g_d
                        d_den_red = d_den // g_d

                        raw_p_num = parse_exact_int(
                            pref.get("I_max_num"), f"Support {S} multi_jump[{q}].I_max_num"
                        )
                        raw_p_den = parse_exact_int(
                            pref.get("I_max_den"), f"Support {S} multi_jump[{q}].I_max_den"
                        )
                        if raw_p_den <= 0 or int_gcd(raw_p_num, raw_p_den) != 1:
                            raise ValueError(
                                f"Support {S}: multi_jump[{q}] non-reduced I_max {raw_p_num}/{raw_p_den}"
                            )
                        if d_num_red != raw_p_num or d_den_red != raw_p_den:
                            raise ValueError(
                                f"Support {S}: multi_jump[{q}] I_max mismatch: {d_num_red}/{d_den_red} vs {raw_p_num}/{raw_p_den}"
                            )
                        if raw_p_num > 2 * raw_p_den:
                            raise ValueError(
                                f"Support {S}: multi_jump[{q}] deficient bound I_max > 2: {raw_p_num}/{raw_p_den}"
                            )

                        # Also check to_exps[q] is minimal (I_max at to_exps[q] with q frozen > 2)
                        min_exps = dict(exps)
                        min_exps[q] = to_exps[q]
                        m_num, m_den = i_max_num_den(min_exps, frozen | {q})
                        if m_num <= 2 * m_den:
                            raise ValueError(
                                f"Support {S}: multi_jump[{q}] to_e={to_exps[q]} is not minimal (still <= 2)"
                            )

                        # Partition box B_i: p_j >= to_e for j < i, p_i in [from_e, def_e]
                        q_idx = p_to_idx[q]
                        pref_box = list(cur_box)
                        pref_box[q_idx] = (exps[q], def_e)
                        leaf_boxes.append(tuple(pref_box))
                        cur_box[q_idx] = (to_exps[q], None)

                    child = node.get("child")
                    if not isinstance(child, dict):
                        raise ValueError(f"Support {S}: multi_jump child must be dict")
                    stack.append((child, to_exps, frozen, depth + 1, tuple(cur_box)))

                elif t == "split":
                    p = node.get("prime")
                    if type(p) is not int or p not in exps or p in frozen:
                        raise ValueError(
                            f"Support {S}: split prime {p!r} invalid for exps/frozen={frozen}"
                        )
                    nxt = dict(exps)
                    nxt[p] += 1
                    p_idx = p_to_idx[p]
                    e_p = exps[p]

                    freeze_box = list(box)
                    freeze_box[p_idx] = (e_p, e_p)
                    inc_box = list(box)
                    inc_box[p_idx] = (e_p + 1, None)

                    stack.append((node.get("inc_branch"), nxt, frozen, depth + 1, tuple(inc_box)))
                    stack.append((node.get("freeze_branch"), exps, frozen | {p}, depth + 1, tuple(freeze_box)))

            if cone_nodes != rec_nodes:
                raise ValueError(
                    f"Support {S}: replayed nodes {cone_nodes} != rec['nodes'] {rec_nodes}"
                )

            if check_partition:
                total_measure = Fraction(0, 1)
                for b in leaf_boxes:
                    m = box_measure(b)
                    if m <= 0:
                        raise ValueError(f"Support {S}: non-positive leaf box measure {m} for {b}")
                    total_measure += m
                if total_measure != Fraction(1, 1):
                    raise ValueError(
                        f"Support {S}: partition measure {total_measure} != Fraction(1, 1)"
                    )
                verify_boxes_disjoint(leaf_boxes, len(S), S)

            total_leaf_boxes += len(leaf_boxes)
            size_stats[sz]["nodes"] += cone_nodes
            support_node_counts.append((S, cone_nodes))

        else:
            raise ValueError(f"Unknown support status {st!r} for {S}")

    # 6. Zero unused witnesses/cones
    unused_witnesses = sorted(set(wit_map.keys()) - used_witnesses)
    unused_cones = sorted(set(cone_map.keys()) - used_cones)
    if unused_witnesses:
        raise ValueError(f"Found {len(unused_witnesses)} unused witnesses: {unused_witnesses[:10]}")
    if unused_cones:
        raise ValueError(f"Found {len(unused_cones)} unused pruned cones: {unused_cones[:10]}")

    # 7. Exact equality of all 7 summary fields
    expected_summary = {
        "total_supports": len(cert["supports"]),
        "always_deficient_supports": always_deficient_count,
        "covered_at_root_supports": covered_at_root_count,
        "cone_tree_supports": cone_tree_count,
        "total_witnesses": len(wit_map),
        "total_pruned_cones": len(cone_map),
        "total_search_nodes": total_replayed_nodes,
    }
    if (
        not isinstance(cert["summary"], dict)
        or any(type(cert["summary"].get(k)) is not int for k in expected_summary)
        or cert["summary"] != expected_summary
    ):
        raise ValueError(
            f"Summary mismatch:\n  cert['summary'] = {cert['summary']}\n  computed        = {expected_summary}"
        )

    top5 = sorted(support_node_counts, key=lambda x: (-x[1], x[0]))[:5]
    elapsed_ns = time.perf_counter_ns() - t0_ns

    return {
        "verified": True,
        "max_prime": max_prime,
        "next_prime": next_prime_above(max_prime),
        "primes": cert_primes,
        "partition_checked": check_partition,
        "total_measure_per_tree": "1/1" if check_partition else "skipped",
        "total_leaf_boxes": total_leaf_boxes,
        "summary_verified": expected_summary,
        "size_breakdown": {str(k): v for k, v in size_stats.items()},
        "node_type_histogram": node_type_hist,
        "top5_cone_tree_supports": [{"support": s, "nodes": n} for s, n in top5],
        "tree_statistics": {
            "max_depth_root_0": max_tree_depth,
            "max_exponent": max_exponent,
            "new_witness_exact_exps_match": new_witness_exact_match_count,
            "new_witness_strict_superset": new_witness_strict_superset_count,
        },
        "witness_statistics": {
            "count": len(wit_map),
            "min_A": str(min_A),
            "max_A": str(max_A),
            "count_A_eq_0": count_A_0,
            "count_A_eq_2": count_A_2,
            "max_n_digits": len(str(max_n)) if max_n is not None else 0,
            "max_A_digits": len(str(max_A)) if max_A is not None else 0,
            "max_n": str(max_n),
            "covered_at_root_distinct_witnesses": len(covered_at_root_witnesses),
            "unused_witnesses_count": len(unused_witnesses),
        },
        "pruned_cone_statistics": {
            "count": len(cone_map),
            "count_I_max_eq_2": count_cone_I_max_eq_2,
            "count_frozen_eq_support": count_cone_frozen_eq_support,
            "always_deficient_I_max_eq_2": always_deficient_I_max_eq_2,
            "unused_cones_count": len(unused_cones),
        },
        "verification_elapsed_ms": format_ns_as_ms(elapsed_ns),
    }


def load_certificate_bytes(cert_path: Path) -> tuple:
    raw_disk_bytes = cert_path.read_bytes()
    disk_sha256 = sha256_bytes(raw_disk_bytes)
    is_gz = cert_path.name.endswith(".gz") or raw_disk_bytes[:2] == b"\x1f\x8b"
    if is_gz:
        json_bytes = gzip.decompress(raw_disk_bytes)
    else:
        json_bytes = raw_disk_bytes
    json_sha256 = sha256_bytes(json_bytes)
    return raw_disk_bytes, disk_sha256, json_bytes, json_sha256, is_gz


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Standalone zero-SymPy, zero-float smoothness certificate verifier."
    )
    parser.add_argument(
        "cert_path",
        help="Path to certificate .json or .json.gz (read-only).",
    )
    parser.add_argument(
        "--max-prime",
        type=int,
        default=None,
        help="Expected odd prime smoothness bound P (cross-checked against cert['max_prime']).",
    )
    parser.add_argument(
        "--report",
        default=None,
        help="Optional output path for structured JSON verification report.",
    )
    args = parser.parse_args()

    cert_path = Path(args.cert_path)
    raw_disk_bytes, disk_sha256, json_bytes, json_sha256, is_gz = load_certificate_bytes(cert_path)
    cert = load_json_strict(json_bytes.decode("utf-8"))
    result = verify_certificate_data(cert, expected_max_prime=args.max_prime, check_partition=True)

    full_report = {
        "verifier": "verify_smoothness_certificate.py (zero-SymPy, zero-float)",
        "target_certificate": {
            "path": str(cert_path),
            "gzipped": is_gz,
            "disk_bytes": len(raw_disk_bytes),
            "disk_sha256": disk_sha256,
            "json_bytes": len(json_bytes),
            "json_sha256": json_sha256,
        },
        "verification_result": result,
    }

    if args.report:
        report_path = Path(args.report)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(full_report, indent=2) + "\n", encoding="utf-8")

    print("=== OMEGA-470 Smoothness Extension Verifier (Zero-SymPy, Zero-Float) ===")
    print(
        f"Target: {cert_path} ({len(raw_disk_bytes)} bytes, sha256={disk_sha256}, gzipped={is_gz})"
    )
    print(
        f"Verified: {result['verified']} | P={result['max_prime']} -> P+(n)>={result['next_prime']} | "
        f"leaf_boxes={result['total_leaf_boxes']} | total_measure_per_tree={result['total_measure_per_tree']}"
    )
    print(f"Summary: {json.dumps(result['summary_verified'])}")
    print(f"Node histogram: {json.dumps(result['node_type_histogram'])}")
    print(
        f"Tree stats: depth={result['tree_statistics']['max_depth_root_0']}, "
        f"max_exp={result['tree_statistics']['max_exponent']}, "
        f"max_n_digits={result['witness_statistics']['max_n_digits']}, "
        f"max_A_digits={result['witness_statistics']['max_A_digits']}"
    )
    print(f"Elapsed: {result['verification_elapsed_ms']} ms")
    if args.report:
        print(f"Report written: {args.report}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
