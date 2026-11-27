module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

/-!
# OMEGA-470 Lean 4 + Mathlib Smoke Test

Verifies that Mathlib oleans load cleanly and proves foundational divisor-sum
lemmas used in Project OMEGA-470 (odd weird numbers):
1. `sum_properDivisors_add_self`: `s(n) + n = σ 1 n` for `n ≠ 0`.
2. `complement_subset_sum_iff`: for abundant `n`, `n` is a subset sum of `n.properDivisors`
   iff `A(n) = σ 1 n - 2 * n` is a subset sum of `n.properDivisors`.
3. `prime_pow_not_abundant_of_three_le`: for any prime `p ≥ 3`, `σ 1 (p ^ k) < 2 * p ^ k`
   (in fact `2 * σ 1 (p ^ k) ≤ 3 * p ^ k - 1`, so no odd prime power is abundant).
-/

namespace Omega470

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A positive natural number is abundant if `2 * n < σ 1 n`. -/
def IsAbundant (n : ℕ) : Prop :=
  0 < n ∧ 2 * n < σ 1 n

/-- A positive natural number is pseudoperfect if it equals the sum of some subset of its proper divisors. -/
def IsPseudoperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ S ∈ n.properDivisors.powerset, ∑ d ∈ S, d = n

/-- A positive natural number is weird if it is abundant and not pseudoperfect. -/
def IsWeird (n : ℕ) : Prop :=
  IsAbundant n ∧ ¬ IsPseudoperfect n

/-- Relation between proper divisor sum `s(n)` and `σ 1 n`. -/
theorem sum_properDivisors_add_self {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.properDivisors, d) + n = σ 1 n := by
  rw [sigma_one_apply, ← Nat.cons_self_properDivisors hn, sum_cons, add_comm]

/-- Complement subset-sum equivalence (`n ∈ Σ(D*(n)) ↔ A(n) ∈ Σ(D*(n))`). -/
theorem complement_subset_sum_iff {n : ℕ} (hn : n ≠ 0) (hab : 2 * n ≤ σ 1 n) :
    (∃ S ∈ n.properDivisors.powerset, ∑ d ∈ S, d = n) ↔
      (∃ T ∈ n.properDivisors.powerset, ∑ d ∈ T, d = σ 1 n - 2 * n) := by
  have hsum : ∑ d ∈ n.properDivisors, d = σ 1 n - n := by
    have h := sum_properDivisors_add_self hn
    omega
  constructor
  · rintro ⟨S, hS_mem, hS_sum⟩
    have hS_sub : S ⊆ n.properDivisors := Finset.mem_powerset.mp hS_mem
    refine ⟨n.properDivisors \ S, Finset.mem_powerset.mpr sdiff_subset, ?_⟩
    have hpart := Finset.sum_sdiff hS_sub (f := id)
    dsimp only [id_eq] at hpart
    rw [hS_sum, hsum] at hpart
    omega
  · rintro ⟨T, hT_mem, hT_sum⟩
    have hT_sub : T ⊆ n.properDivisors := Finset.mem_powerset.mp hT_mem
    refine ⟨n.properDivisors \ T, Finset.mem_powerset.mpr sdiff_subset, ?_⟩
    have hpart := Finset.sum_sdiff hT_sub (f := id)
    dsimp only [id_eq] at hpart
    rw [hT_sum, hsum] at hpart
    omega

/-- Geometric series bound for prime powers: `(p - 1) * σ 1 (p ^ k) = p ^ (k + 1) - 1`. -/
theorem pred_mul_sigma_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
      zify [hp1, hpow, Nat.pow_le_pow_right hp.pos (by omega : k + 1 ≤ k + 2)]
      ring
    rw [hmul]
    have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [show k + 1 + 1 = k + 2 from rfl]
    omega

/-- No prime power `p ^ k` with `p ≥ 3` is abundant: `(p - 1) * σ 1 (p ^ k) < p * p ^ k`,
so `σ 1 (p ^ k) < 2 * p ^ k` when `p ≥ 3`. -/
theorem sigma_prime_pow_lt_two_mul {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    σ 1 (p ^ k) < 2 * p ^ k := by
  have h := pred_mul_sigma_prime_pow (k := k) hp
  have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
  have hlt : (p - 1) * σ 1 (p ^ k) < p ^ (k + 1) := by omega
  have h1 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
  rw [h1] at hlt
  have h2 : p ≤ 2 * (p - 1) := by omega
  nlinarith

/-- Consequently, no odd prime power is abundant. -/
theorem not_abundant_prime_pow_of_three_le {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ IsAbundant (p ^ k) := by
  rintro ⟨_, hab⟩
  have hlt := sigma_prime_pow_lt_two_mul (k := k) hp hp3
  omega

end Omega470
