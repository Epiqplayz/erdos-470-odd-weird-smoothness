# Lean 4 Formalization Status

- **Toolchain:** Lean `4.36.0`, Lake `5.0.0`, Mathlib `v4.36.0`.
- **Verified Scope (`103` declarations, `0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):**
  - `Omega470/SmokeTest.lean` (8 declarations): core definitions, complement subset-sum, prime-power deficiency.
  - `Omega470/Core.lean` (32 declarations): filtered complement identity, upward closure of pseudoperfection, perfect numbers, minimal odd weird => OPAN.
  - `Omega470/Baseline.lean` (24 declarations): small-excess windows, Weisenberg dichotomy ($I(n) \ge 4$), mod-4 abundance parity.
  - `Omega470/OmegaT1.lean` (39 declarations): $I(p^e) < p/(p-1)$, $\omega(n) \ge 3$ for odd abundant integers, strict `InCone`/`I_max` pruning soundness, conditional $64/31$ corollary, and kernel-`decide` divisor-witness checker on benchmarks (`6, 12, 945, 1575`).
- **Explicitly NOT Formalized in Lean 4:**
  - The finite certificate replay of `cert_p29_tighten.json` through `cert_p43_tighten.json` (verified by `code/verify_smoothness_certificate.py` in pure Python).
  - Theorems 3, 4, 5, and 6 of the paper (`paper/odd_weird_43smooth_nawaf.tex`).
- **Build Fix Applied:** Removed the dangling `import Omega470.Basic` line from `Omega470.lean` so `lake build` compiles cleanly against the 4 shipped modules.
