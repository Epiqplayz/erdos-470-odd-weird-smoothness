# Unconditional 43-Smooth Exclusion and Structural Obstructions for Odd Weird Numbers (Erdős Problem #470)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24589881.svg)](https://doi.org/10.5281/zenodo.24589881)

**Author:** Nawaf
**Problem Status:** Erdős Problem #470 (*Does an odd weird number exist?*) remains **OPEN**. This repository presents independently verifiable partial mathematical theorems, exact computational certificates, and Lean 4 algebraic foundations.

## Main Results

1. **Theorem 1 — Unconditional 43-Smooth Exclusion (`COMPUTATIONALLY CERTIFIED` + `PROVED`):**
   No odd weird number is $43$-smooth (zero reliance on Liddy–Riedl's $\omega(n) \ge 6$ or Fang's $10^{21}$ search, and zero exponent truncation). Consequently:
   - Every odd weird number satisfies $P^+(n) \ge 47$.
   - Every primitive odd weird number satisfies $2 < \sigma(n)/n < 96/47 \approx 2.042553$.
   - If $P^+(n)^2 \mid n$ for a primitive odd weird number, then $\sigma(n)/n < 2257/1128 \approx 2.000887$.
2. **Lemma 2 — Multi-Prime Lower-Bound Jump & A Priori Termination (`PROVED`):**
   Simultaneously lifts all unfrozen exponents in any cone with $|S \setminus F| \ge 2$ and $I_{\max} > 2$, eliminating 100% of pruned-cone leaves (`0` pruned cones) and guaranteeing finite termination via König's Lemma.
3. **Theorem 3 — Dual Egyptian Truncated-Saturation Dichotomy (`PROVED`):**
   Any primitive odd weird number with divisor starvation ($\sum_{d \le A(n)} d < A(n)$) satisfies $I(n) < 2 + 1/P^+(n) \le 95/47 \approx 2.021277$.
4. **Theorem 4 & Proposition 5 — Generalized $m$-Bridged Proper $L$-Completeness & Symmetric Hole-Set Evolution (`PROVED`):**
   Unifies multiplicative proper $L$-completeness propagation with additive divisor-sum ladders.
5. **Theorem 6 — Clean-Core $mP$ Classification (`PROVED`):**
   For odd properly $3$-complete deficient $m$ ($e = 2m - \sigma(m) \ge 1$) and odd prime $P \nmid m$ with $0 < A(mP) < P$, $mP$ is weird iff $A(mP) = 2$ or ($e = 1$ and $P = m + 2$).
6. **Theorem 7 — 2-adic and Mod-3 Obstructions for $\sigma(n) = 2n + 2$ (`PROVED`):**
   When $n \equiv 1 \pmod 4$ and $\sigma(n) = 2n + 2$, $v_2(\sigma(n)) = 2$, every prime $p \equiv 3 \pmod 4$ dividing $n$ (including $3$) has even exponent, and at most two primes $q \equiv 1 \pmod 4$ have odd exponents.

## Certified Smoothness Ladder

| $P$ | Implied $P^+(n) \ge$ | Supports | Total Nodes | Witnesses | Pruned Cones | Certificate File |
|---:|---:|---:|---:|---:|---:|---|
| 29 | 31 | 466 | 1,428 | 578 | 0 | `certificates/cert_p29_tighten.json` |
| 31 | 37 | 968 | 3,698 | 1,479 | 0 | `certificates/cert_p31_tighten.json` |
| 37 | 41 | 1,981 | 9,034 | 3,573 | 0 | `certificates/cert_p37_tighten.json` |
| 41 | 43 | 4,017 | 25,072 | 9,837 | 0 | `certificates/cert_p41_tighten.json` |
| **43** | **47** | **8,100** | **77,486** | **30,368** | **0** | `certificates/cert_p43_tighten.json` |

## One-Command Reproduction

Requires only **Python 3.10+** (zero third-party packages, zero floating-point arithmetic):

```bash
python3 code/verify_all.py
```

To verify cryptographic integrity of all files:

```bash
sha256sum -c SHA256SUMS.txt
```

## Repository Structure

- `paper/`: Publication-ready LaTeX manuscript (`odd_weird_43smooth_nawaf.tex`) and compiled PDF (`odd_weird_43smooth_nawaf.pdf`).
- `code/`: Zero-dependency exact certifier (`smoothness_certifier.py`), independent verifier (`verify_smoothness_certificate.py`), 1-command runner (`verify_all.py`), and historical OMEGA-T1 baseline (`legacy_t1/`).
- `certificates/`: Complete machine-checkable JSON proof certificates for $P \le 29, 31, 37, 41, 43$.
- `lean4/`: Lean 4.36.0 + Mathlib v4.36.0 formalization of core algebraic foundations (`103` declarations, 0 `sorry`; see `lean4/LEAN4_STATUS.md`).
- `docs/`: Full audited claim ledger (`CLAIM_LEDGER.md`) and explicit limitations (`LIMITATIONS_AND_OPEN_GAPS.md`).
- `DISCLOSURE.md`: Transparent AI-assistance and verification disclosure.

## AI-Assistance Disclosure & License

See `DISCLOSURE.md` for full methodological transparency regarding AI-assisted exploration, independent verification, and human authorship responsibility. Released under the MIT License (`LICENSE`).
