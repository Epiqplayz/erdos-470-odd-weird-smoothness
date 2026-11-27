# Audited Mathematical Claim Ledger

| Result | Summary | Verified Status | Evidence |
|---|---|---|---|
| **Erdős #470 (Part 1)** | Existence of an odd weird number | **OPEN** | No example found; no general nonexistence proof |
| **Theorem 1 (43-Smooth Exclusion)** | No odd weird $n$ is $43$-smooth ($P^+(n) \ge 47$, primitive $I(n) < 96/47$, square-prime $I(n) < 2257/1128$) | **COMPUTATIONALLY CERTIFIED + PROVED** | `certificates/cert_p43_tighten.json` (8,100 supports, 30,368 witnesses, 77,486 nodes; verified by `code/verify_all.py`) |
| **Lemma 2 (Multi-Prime Jump & Termination)** | Simultaneous unfrozen exponent lifting ($0$ pruned cones) + König's Lemma termination | **PROVED** | Full proof in `paper/odd_weird_43smooth_nawaf.tex` §2.1 |
| **Theorem 3 (Dual Egyptian Bound)** | Divisor-starved primitive odd weird $\implies I(n) < 2 + 1/P^+(n) \le 95/47$ | **PROVED** | Full proof in `paper/odd_weird_43smooth_nawaf.tex` §3.1 |
| **Theorem 4 & Prop 5 ($L$-Completeness & Holes)** | Generalized $m$-bridged proper $L$-completeness & exact hole-set evolution | **PROVED** | Full proof in `paper/odd_weird_43smooth_nawaf.tex` §3.2 |
| **Theorem 6 (Clean-Core $mP$)** | Odd properly $3$-complete deficient $m$, $0 < A(mP) < P$: weird $\iff A = 2$ or ($e = 1, P = m+2$) | **PROVED** | Full proof in `paper/odd_weird_43smooth_nawaf.tex` §3.3 |
| **Theorem 7 ($\sigma(n) = 2n+2$ Mod-8/Mod-3)** | $n \equiv 1 \pmod 4 \implies v_2(\sigma)=2$, $p \equiv 3 \pmod 4$ has even exponent, $|N_{\text{odd}}| \le 2$; mod-3 rules | **PROVED** | Full proof in `paper/odd_weird_43smooth_nawaf.tex` §3.3 |
| **Fang (2022) & Liddy–Riedl (2018)** | No odd weird $< 10^{21}$; $\omega(n) \ge 6$ | **ESTABLISHED (External)** | Cited literature; **not** assumed by Theorem 1 |
| **$\Omega(n) \ge 8$, sqfree $\omega(n) \ge 8$** | Multiplicity & squarefree lower bounds | **CONDITIONAL** | Conditional on Fang (2022) + AHMP (2019) |
| **$98595t$ Core–Hole Construction** | $32656\sigma(t) - 32865t = 105$, $P^-(t) > 630 \implies 105 \mid \sigma(t)$, $t = 32656\ell + 32343$, no sqfree $\omega(t) \le 5$ | **PROVED / PARTIALLY CERTIFIED** | Arbitrary prime-power $\omega(t)=5$ and $\omega(t) \ge 6$ remain open |
| **Refuted Exploratory Claims (Excluded)** | R06 Thm 2(4) ($a_3$ odd), R06 Thm 4 (reversed $z$-score), R07 parity/sieve errors, R08 $\sigma$ evenness, `ttieli` $3 \mid n$ claim, unedited `NEW-T8(1)` odd-square parity | **REFUTED** | Explicitly stripped from paper and documented for transparency |
