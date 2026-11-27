#!/usr/bin/env python3
"""
Exact-arithmetic (zero-SymPy, zero-float) smoothness exclusion certifier for OMEGA-470.

Proves no odd weird number is P-smooth by partitioning Z_{>= 1}^{|S|} for every odd
prime support S <= P with |S| >= 3 into:
  - always_deficient supports (I_max(1, empty) <= 2),
  - covered_at_root supports (divisible by an already certified pseudoperfect witness),
  - cone_tree supports using an iterative explicit stack, min(p^(e+1)) splitting,
    pure integer cross-multiplication, bitmask witness indexing, MITM multi-start greedy
    with exact suffix-pruned DFS fallback, and optional Theorem 6 one-pass multi-prime
    exponent tightening (multi_jump).

Trusted Computing Base / Arithmetic Discipline:
  - Python 3.12 standard library only (argparse, gzip, hashlib, json, platform, sys, time,
    itertools.combinations, pathlib.Path).
  - Strictly zero float literals, zero float() calls, zero '/' true-division operators,
    and zero math / sympy imports.
"""

import argparse
import gzip
import hashlib
import json
import platform
import sys
import time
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


def odd_primes_up_to(limit: int) -> list:
    return [p for p in range(3, limit + 1, 2) if is_prime_trial_div(p)]


def int_gcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b != 0:
        a, b = b, a % b
    return a


def format_ns_as_ms(elapsed_ns: int) -> str:
    ms_whole = elapsed_ns // 1_000_000
    us_rem = (elapsed_ns % 1_000_000) // 1_000
    return f"{ms_whole}.{us_rem:03d}"


def gen_half_products(items: list, limit: int) -> list:
    if limit < 1:
        return []
    prods = [1]
    for p, e in items:
        extra = []
        pe = 1
        for _ in range(e):
            pe *= p
            if pe > limit:
                break
            for d in prods:
                v = d * pe
                if v <= limit:
                    extra.append(v)
        prods.extend(extra)
    prods.sort()
    return prods


def max_prod_le(L: list, R: list, eff_cap: int, banned: set) -> int:
    if eff_cap < 1:
        return 0
    i = 0
    j = len(R) - 1
    best = 0
    nL = len(L)
    while i < nL and j >= 0:
        lv = L[i]
        if lv > eff_cap:
            break
        while j >= 0 and lv * R[j] > eff_cap:
            j -= 1
        if j < 0:
            break
        k = j
        while k >= 0:
            cand = lv * R[k]
            if cand <= best:
                break
            if cand not in banned:
                best = cand
                break
            k -= 1
        i += 1
    return best


def certify_pseudoperfect(exps: dict, pe_cache: dict, multi_starts: int = 32):
    """
    Exact subset-sum prover for A(n) = sigma(n) - 2n in D*_{<=A}(n).
    Uses MITM two-pointer multi-start greedy followed by exact iterative suffix-pruned DFS.
    Returns (ok, subset, n, s, A, used_fallback).
    """
    n = 1
    s = 1
    for p, e in exps.items():
        key = (p, e)
        cached = pe_cache.get(key)
        if cached is None:
            pe = p ** e
            spe = (pe * p - 1) // (p - 1)
            cached = (pe, spe)
            pe_cache[key] = cached
        n *= cached[0]
        s *= cached[1]

    A = s - 2 * n
    if A < 0:
        return False, None, n, s, A, False
    if A == 0:
        return True, [], n, s, A, False

    # Partition prime powers into two tau-balanced halves
    items_desc = sorted(((e + 1, p, e) for p, e in exps.items()), reverse=True)
    g_left = []
    g_right = []
    tau_l = 1
    tau_r = 1
    for mult, p, e in items_desc:
        if tau_l <= tau_r:
            g_left.append((p, e))
            tau_l *= mult
        else:
            g_right.append((p, e))
            tau_r *= mult

    L = gen_half_products(g_left, A)
    R = gen_half_products(g_right, A)

    top_cap = A if A < n else n - 1
    skipped_first = set()
    for _ in range(multi_starts):
        first_d = max_prod_le(L, R, top_cap, skipped_first)
        if first_d == 0:
            break
        skipped_first.add(first_d)
        rem = A - first_d
        chosen = [first_d]
        used = {first_d}
        while rem > 0:
            cap = rem if rem < n else n - 1
            d = max_prod_le(L, R, cap, used)
            if d == 0:
                break
            used.add(d)
            chosen.append(d)
            rem -= d
        if rem == 0:
            return True, chosen, n, s, A, False

    # Exact iterative suffix-pruned DFS fallback
    divs = []
    for lv in L:
        for rv in R:
            d = lv * rv
            if d <= A and d < n:
                divs.append(d)
    if sum(divs) < A:
        return False, None, n, s, A, True
    divs.sort(reverse=True)

    m = len(divs)
    suffix = [0] * (m + 1)
    for idx in range(m - 1, -1, -1):
        suffix[idx] = suffix[idx + 1] + divs[idx]

    stack = [(0, A, 0)]
    path = []
    while stack:
        idx, target, state = stack.pop()
        if target == 0:
            return True, list(path), n, s, A, True
        if state == 2:
            path.pop()
            continue
        if idx >= m or target < 0 or suffix[idx] < target:
            continue
        if state == 0:
            stack.append((idx, target, 1))
            d = divs[idx]
            if d <= target:
                path.append(d)
                stack.append((idx, target, 2))
                stack.append((idx + 1, target - d, 0))
        else:
            stack.append((idx + 1, target, 0))

    return False, None, n, s, A, True


def next_prime_above(p: int) -> int:
    cand = p + 2
    while not is_prime_trial_div(cand):
        cand += 2
    return cand


def generate_smoothness_certificate(max_prime: int, tighten: bool = True, verbose: bool = True) -> dict:
    if max_prime < 3 or not is_prime_trial_div(max_prime):
        raise ValueError(f"max_prime must be an odd prime >= 3, got {max_prime!r}")

    t0_ns = time.perf_counter_ns()
    primes = odd_primes_up_to(max_prime)
    if len(primes) < 3:
        raise ValueError(f"Need at least 3 odd primes <= {max_prime}")

    p_next = next_prime_above(max_prime)
    prime_to_bit = {p: 1 << idx for idx, p in enumerate(primes)}

    # Cache (p, e) -> (p**e, sigma(p**e))
    pe_cache = {}

    def get_pe_sigma(p: int, e: int):
        key = (p, e)
        val = pe_cache.get(key)
        if val is None:
            pe = p ** e
            spe = (pe * p - 1) // (p - 1)
            val = (pe, spe)
            pe_cache[key] = val
        return val

    def i_exact_num_den(exps: dict):
        num = 1
        den = 1
        for p, e in exps.items():
            pe, spe = get_pe_sigma(p, e)
            num *= spe
            den *= pe
        return num, den

    def i_max_num_den(exps: dict, frozen: frozenset):
        num = 1
        den = 1
        for p, e in exps.items():
            if p in frozen:
                pe, spe = get_pe_sigma(p, e)
                num *= spe
                den *= pe
            else:
                num *= p
                den *= p - 1
        return num, den

    witnesses = []
    # Each entry: (wid, wmask, req_tuple)
    witness_reqs = []
    pruned_cones = []
    support_records = []

    total_nodes = 0
    dfs_fallback_count = 0
    max_depth = 0
    max_exp = 1
    total_multi_jumps = 0
    total_single_jumps = 0
    total_splits = 0

    for sz in range(3, len(primes) + 1):
        for comb in combinations(primes, sz):
            support_list = list(comb)
            mask_s = 0
            for p in support_list:
                mask_s |= prime_to_bit[p]

            exps0 = {p: 1 for p in support_list}

            # Pre-filter existing witnesses whose prime support is a subset of S
            cand_witnesses = [
                (wid, req) for wid, wmask, req in witness_reqs if (wmask & mask_s) == wmask
            ]

            def find_covering(exps: dict):
                for wid, req in cand_witnesses:
                    ok = True
                    for p, e in req:
                        if exps[p] < e:
                            ok = False
                            break
                    if ok:
                        return wid
                return None

            def register_witness(exps: dict) -> int:
                nonlocal dfs_fallback_count
                ok, subset, n, s, A, used_fb = certify_pseudoperfect(exps, pe_cache)
                if used_fb:
                    dfs_fallback_count += 1
                if not ok:
                    raise AssertionError(f"ODD WEIRD COUNTEREXAMPLE FOUND at {exps}: n={n}, A={A}")
                wid = len(witnesses)
                req = tuple((p, exps[p]) for p in support_list)
                wmask = mask_s
                witness_reqs.append((wid, wmask, req))
                cand_witnesses.append((wid, req))
                witnesses.append({
                    "id": wid,
                    "exps": {str(p): e for p, e in req},
                    "n": str(n),
                    "sigma": str(s),
                    "A": str(A),
                    "subset_witness": [str(d) for d in subset],
                })
                return wid

            wid0 = find_covering(exps0)
            if wid0 is not None:
                support_records.append({
                    "support": support_list,
                    "status": "covered_at_root",
                    "nodes": 0,
                    "witness_id": wid0,
                })
                continue

            imax0_num, imax0_den = i_max_num_den(exps0, frozenset())
            if imax0_num <= 2 * imax0_den:
                g0 = int_gcd(imax0_num, imax0_den)
                support_records.append({
                    "support": support_list,
                    "status": "always_deficient",
                    "nodes": 0,
                    "I_max_num": str(imax0_num // g0),
                    "I_max_den": str(imax0_den // g0),
                })
                continue

            # Explicit iterative DFS stack: (node_dict, exps, frozen, depth)
            root_tree = {}
            nodes_in_support = 0
            stack = [(root_tree, exps0, frozenset(), 0)]

            while stack:
                node_dict, exps, frozen, depth = stack.pop()
                nodes_in_support += 1
                total_nodes += 1
                if depth > max_depth:
                    max_depth = depth
                for e in exps.values():
                    if e > max_exp:
                        max_exp = e

                wid = find_covering(exps)
                if wid is not None:
                    node_dict["type"] = "covered"
                    node_dict["witness_id"] = wid
                    continue

                iex_num, iex_den = i_exact_num_den(exps)
                if iex_num >= 2 * iex_den:
                    new_wid = register_witness(exps)
                    node_dict["type"] = "new_witness"
                    node_dict["witness_id"] = new_wid
                    continue

                imax_num, imax_den = i_max_num_den(exps, frozen)
                if imax_num <= 2 * imax_den:
                    g = int_gcd(imax_num, imax_den)
                    cid = len(pruned_cones)
                    pruned_cones.append({
                        "id": cid,
                        "support": support_list,
                        "exps": {str(p): exps[p] for p in support_list},
                        "frozen": sorted(frozen),
                        "I_max_num": str(imax_num // g),
                        "I_max_den": str(imax_den // g),
                    })
                    node_dict["type"] = "pruned_deficient"
                    node_dict["cone_id"] = cid
                    continue

                unfrozen = [p for p in support_list if p not in frozen]
                if not unfrozen:
                    raise RuntimeError("Unreachable: empty unfrozen with I_max > 2")

                if len(unfrozen) == 1:
                    p = unfrozen[0]
                    on = 1
                    od = 1
                    for q in support_list:
                        if q != p:
                            qe, qse = get_pe_sigma(q, exps[q])
                            on *= qse
                            od *= qe
                    a = exps[p]
                    pa, spa = get_pe_sigma(p, a)
                    while spa * on < 2 * pa * od:
                        a += 1
                        pa *= p
                        spa = spa * p + 1
                    nxt = dict(exps)
                    nxt[p] = a
                    child_dict = {}
                    node_dict["type"] = "single_jump"
                    node_dict["prime"] = p
                    node_dict["from_e"] = exps[p]
                    node_dict["to_e"] = a
                    node_dict["child"] = child_dict
                    total_single_jumps += 1
                    stack.append((child_dict, nxt, frozen | {p}, depth + 1))
                    continue

                if tighten:
                    # Theorem 6: One-Pass Multi-Prime Forced Exponent Tightening
                    raised = []
                    to_exps = dict(exps)
                    for p in unfrozen:
                        m_num = imax_num * (p - 1)
                        m_den = imax_den * p
                        a = exps[p]
                        pa, spa = get_pe_sigma(p, a)
                        while spa * m_num <= 2 * pa * m_den:
                            a += 1
                            pa *= p
                            spa = spa * p + 1
                        if a > exps[p]:
                            def_e = a - 1
                            d_pa, d_spa = get_pe_sigma(p, def_e)
                            p_num = d_spa * m_num
                            p_den = d_pa * m_den
                            g = int_gcd(p_num, p_den)
                            raised.append({
                                "prime": p,
                                "from_e": exps[p],
                                "to_e": a,
                                "deficient_e": def_e,
                                "I_max_num": str(p_num // g),
                                "I_max_den": str(p_den // g),
                            })
                            to_exps[p] = a
                    if raised:
                        child_dict = {}
                        node_dict["type"] = "multi_jump"
                        node_dict["from_exps"] = {str(p): exps[p] for p in support_list}
                        node_dict["to_exps"] = {str(p): to_exps[p] for p in support_list}
                        node_dict["pruned_prefixes"] = raised
                        node_dict["child"] = child_dict
                        total_multi_jumps += 1
                        stack.append((child_dict, to_exps, frozen, depth + 1))
                        continue

                # Split heuristic: min(q^(exps[q] + 1))
                p = min(unfrozen, key=lambda q: q ** (exps[q] + 1))
                left_dict = {}
                right_dict = {}
                nxt = dict(exps)
                nxt[p] += 1
                node_dict["type"] = "split"
                node_dict["prime"] = p
                node_dict["freeze_branch"] = left_dict
                node_dict["inc_branch"] = right_dict
                total_splits += 1
                # Push right then left so left (freeze_branch) pops first
                stack.append((right_dict, nxt, frozen, depth + 1))
                stack.append((left_dict, exps, frozen | {p}, depth + 1))

            support_records.append({
                "support": support_list,
                "status": "cone_tree",
                "nodes": nodes_in_support,
                "tree": root_tree,
            })

    elapsed_ns = time.perf_counter_ns() - t0_ns
    mode_name = "min_p_e1_plus_thm6_multi_jump" if tighten else "min_p_e1_single_jump_only"

    cert = {
        "theorem": (
            f"Unconditional {max_prime}-Smooth Exclusion for Odd Weird Numbers "
            f"(P+(n) >= {p_next}, primitive I(n) < {2 * (p_next + 1)}/{p_next})"
        ),
        "max_prime": max_prime,
        "next_prime": p_next,
        "primes": primes,
        "environment": {
            "python_version": platform.python_version(),
            "sympy_version": "none (pure Python int)",
            "algorithm_mode": mode_name,
            "tighten_enabled": tighten,
            "generation_elapsed_ms": format_ns_as_ms(elapsed_ns),
            "dfs_fallback_count": dfs_fallback_count,
            "max_depth_root_0": max_depth,
            "max_exponent": max_exp,
        },
        "summary": {
            "total_supports": len(support_records),
            "always_deficient_supports": sum(
                1 for r in support_records if r["status"] == "always_deficient"
            ),
            "covered_at_root_supports": sum(
                1 for r in support_records if r["status"] == "covered_at_root"
            ),
            "cone_tree_supports": sum(
                1 for r in support_records if r["status"] == "cone_tree"
            ),
            "total_witnesses": len(witnesses),
            "total_pruned_cones": len(pruned_cones),
            "total_search_nodes": total_nodes,
        },
        "witnesses": witnesses,
        "pruned_cones": pruned_cones,
        "supports": support_records,
    }

    if verbose:
        print(
            f"[P={max_prime} mode={mode_name}] "
            f"supports={cert['summary']['total_supports']} "
            f"(def={cert['summary']['always_deficient_supports']}, "
            f"root={cert['summary']['covered_at_root_supports']}, "
            f"tree={cert['summary']['cone_tree_supports']}) | "
            f"nodes={total_nodes} (splits={total_splits}, sj={total_single_jumps}, "
            f"mj={total_multi_jumps}, pruned={len(pruned_cones)}, wits={len(witnesses)}) | "
            f"depth={max_depth} max_exp={max_exp} dfs_fb={dfs_fallback_count} | "
            f"elapsed={cert['environment']['generation_elapsed_ms']} ms"
        )
    return cert


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-SymPy, zero-float smoothness exclusion certifier for OMEGA-470."
    )
    parser.add_argument(
        "--max-prime",
        type=int,
        required=True,
        help="Odd prime smoothness bound P (e.g. 29, 31, 37, 41, 43).",
    )
    parser.add_argument(
        "--out",
        required=True,
        help="Output certificate JSON path (writes .json.gz if ending in .gz or --gzip is passed).",
    )
    parser.add_argument(
        "--tighten",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Enable/disable Theorem 6 one-pass multi-prime forced exponent tightening (default: True).",
    )
    parser.add_argument(
        "--gzip",
        action="store_true",
        help="Compress output with gzip.",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress summary output.",
    )
    args = parser.parse_args()

    cert = generate_smoothness_certificate(
        max_prime=args.max_prime,
        tighten=args.tighten,
        verbose=not args.quiet,
    )

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload_bytes = json.dumps(cert, separators=(",", ":")).encode("utf-8")

    use_gzip = args.gzip or out_path.name.endswith(".gz")
    if use_gzip:
        gz_bytes = gzip.compress(payload_bytes, compresslevel=6)
        out_path.write_bytes(gz_bytes)
        out_sha = hashlib.sha256(gz_bytes).hexdigest()
        raw_sha = hashlib.sha256(payload_bytes).hexdigest()
        if not args.quiet:
            print(
                f"Wrote gzipped certificate: {out_path} "
                f"({len(gz_bytes)} gz bytes / {len(payload_bytes)} raw bytes, "
                f"gz_sha256={out_sha}, raw_sha256={raw_sha})"
            )
    else:
        out_path.write_bytes(payload_bytes)
        out_sha = hashlib.sha256(payload_bytes).hexdigest()
        if not args.quiet:
            print(f"Wrote certificate: {out_path} ({len(payload_bytes)} bytes, sha256={out_sha})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
