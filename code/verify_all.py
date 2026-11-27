#!/usr/bin/env python3
"""
One-command independent verification of all 5 unconditional smoothness exclusion
certificates (P <= 29, 31, 37, 41, 43) using pure Python standard library
(zero floating-point operations, zero external packages).
"""
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
VERIFIER = REPO / "code/verify_smoothness_certificate.py"
CERTS = [
    (29, REPO / "certificates/cert_p29_tighten.json"),
    (31, REPO / "certificates/cert_p31_tighten.json"),
    (37, REPO / "certificates/cert_p37_tighten.json"),
    (41, REPO / "certificates/cert_p41_tighten.json"),
    (43, REPO / "certificates/cert_p43_tighten.json"),
]

def main():
    t_start = time.perf_counter()
    print("=== Verifying Unconditional P-Smoothness Exclusion Certificates ===")
    for p, path in CERTS:
        if not path.exists():
            print(f"[FAIL] Missing certificate: {path}")
            sys.exit(1)
        t0 = time.perf_counter()
        proc = subprocess.run(
            [sys.executable, str(VERIFIER), str(path), "--max-prime", str(p)],
            capture_output=True,
            text=True,
        )
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            print(f"[FAIL] P <= {p} failed verification!\n{proc.stdout}\n{proc.stderr}")
            sys.exit(proc.returncode)
        print(f"[PASS] P <= {p:2d} ({path.name}) verified in {dt:.3f}s")
    print(f"ALL 5 CERTIFICATES PASSED IN {time.perf_counter() - t_start:.3f}s.")

if __name__ == "__main__":
    main()
