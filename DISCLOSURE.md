# Authorship, AI-Assistance, and Verification Disclosure

## Human Authorship and Responsibility
This research project was initiated, directed, audited, and assembled by **Nawaf**, who takes full responsibility for the mathematical statements, proofs, software, and published artifacts in this repository.

## Role of AI Tools
Modern AI systems were used as research assistants during literature cross-checking, multi-agent exploration, hypothesis generation, code drafting, adversarial bug-hunting, and LaTeX/Lean drafting. In accordance with standard mathematical publishing ethics, AI systems are **not** listed as co-authors.

## Independent Verification Standard
No mathematical claim was accepted on AI consensus or model confidence:
- Exploratory drafts that contained errors (including invalid modular deductions, reversed inequalities, incomplete OPAN enumerations, and uncompiled Lean stubs) were explicitly refuted and excluded from the final manuscript.
- Every computational smoothness certificate (`P <= 29, 31, 37, 41, 43`) uses **pure arbitrary-precision integer arithmetic** with zero floating-point operations and zero external libraries, and is checked end-to-end by an independent verifier (`code/verify_smoothness_certificate.py`).
- Core algebraic lemmas in `lean4/` were compiled in Lean 4.36.0 with zero `sorry` and standard axioms only; the finite certificate replay itself is explicitly disclosed as Python-verified rather than Lean-kernel-verified.
