module

public import Omega470.Core
public import Omega470.Baseline
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

/-!
# OMEGA-470 OMEGA-T1 Supporting Theory & Witness Verification

Formalizes the exact-arithmetic mathematical framework behind OMEGA-T1 (29-smooth
odd weird exclusion) and its Secondary Corollary:
1. Prime-power abundancy upper bound `I(p^e) < p / (p - 1)`, strict monotonicity
   `StrictMono (fun e => abundancy (p ^ e))`, and prime-factorization product
   formulas.
2. Prime-support lower bound: odd numbers with `≤ 2` distinct prime factors have
   `I(n) < 2`, and odd abundant 29-smooth numbers satisfy `3 ≤ |S| ≤ 9`.
3. Cone & `I_max` soundness (`InCone`, `I_max`, `inCone_split_iff`,
   `abundancy_prod_le_I_max`, `abundancy_prod_lt_I_max`,
   `not_isAbundant_of_inCone_of_I_max_le_two`, and the `F = S` boundary).
4. Secondary Corollary: per-`n` (`primitive_odd_weird_abundancy_bounds`) and
   conditional-on-OMEGA-T1 (`primitive_odd_weird_abundancy_bounds_of_large_prime`),
   plus exact rational counterexamples showing why `n / p^a` fails.
5. Decidable divisor-witness checker `checkDivisorWitness`, upward closure to
   multiples, and kernel `decide` verifications for `6`, `12`, `945`, `1575`.
-/

namespace Omega470

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### 1. Prime-Power Abundancy Upper Bound, Strict Monotonicity & Multiplicativity -/

theorem sigma_one_prime_pow_succ {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (e + 1)) = p * σ 1 (p ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  simp only [← _root_.pow_succ']

theorem abundancy_prime_pow_succ {p e : ℕ} (hp : p.Prime) :
    abundancy (p ^ (e + 1)) = abundancy (p ^ e) + 1 / (p : ℚ) ^ (e + 1) := by
  unfold abundancy
  rw [sigma_one_prime_pow_succ hp]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  rw [_root_.pow_succ']
  field_simp

theorem abundancy_prime_pow_strictMono {p : ℕ} (hp : p.Prime) :
    StrictMono (fun e => abundancy (p ^ e)) := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  rw [abundancy_prime_pow_succ hp]
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  exact lt_add_of_pos_right _ (by positivity)

theorem abundancy_prime_pow_mono {p : ℕ} (hp : p.Prime) :
    Monotone (fun e => abundancy (p ^ e)) :=
  (abundancy_prime_pow_strictMono hp).monotone

theorem abundancy_prime_pow_lt_div {p e : ℕ} (hp : p.Prime) :
    abundancy (p ^ e) < (p : ℚ) / (p - 1) := by
  unfold abundancy
  have h := pred_mul_sigma_prime_pow (k := e) hp
  have hp1 : 1 ≤ p := hp.one_le
  have hpow1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have hq : ((p : ℚ) - 1) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
    exact_mod_cast h
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  push_cast
  rw [div_lt_div_iff₀ hpow_pos hp_sub]
  have hlt : (p : ℚ) ^ (e + 1) - 1 < (p : ℚ) ^ (e + 1) := by linarith
  calc
    (σ 1 (p ^ e) : ℚ) * ((p : ℚ) - 1)
        = ((p : ℚ) - 1) * (σ 1 (p ^ e) : ℚ) := mul_comm _ _
    _ = (p : ℚ) ^ (e + 1) - 1 := hq
    _ < (p : ℚ) ^ (e + 1) := hlt
    _ = (p : ℚ) * (p : ℚ) ^ e := by rw [_root_.pow_succ']

theorem abundancy_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    abundancy n = ∏ p ∈ n.primeFactors, abundancy (p ^ n.factorization p) := by
  unfold abundancy
  conv_lhs =>
    rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    arg 2
    rw [← (Nat.prod_primeFactors_pow_factorization hn).symm]
  push_cast
  rw [← Finset.prod_div_distrib]

theorem abundancy_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    abundancy (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, abundancy (p ^ f p) := by
  unfold abundancy
  have hcop : (↑S : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ f p) (q ^ f q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq).pow (f p) (f q)
  rw [isMultiplicative_sigma.map_prod (fun p => p ^ f p) S hcop]
  push_cast
  rw [← Finset.prod_div_distrib]

/-! ### 2. Prime-Support Lower Bound for Odd Abundant Numbers -/

def primes29 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29}

theorem primes29_eq : (Finset.Icc 3 29).filter Nat.Prime = primes29 := by decide

theorem primes29_card : primes29.card = 9 := by decide

theorem odd_prime_ge_three {n p : ℕ} (hodd : Odd n) (hp : p.Prime) (hdvd : p ∣ n) :
    3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat hdvd
  omega

theorem abundancy_lt_two_of_odd_card_le_two {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcard : n.primeFactors.card ≤ 2) : abundancy n < 2 := by
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have h01 : n = 0 ∨ n = 1 := Nat.primeFactors_eq_empty.mp hemp
    have hn1 : n = 1 := by omega
    subst hn1
    unfold abundancy
    norm_num
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp3 : 3 ≤ p := odd_prime_ge_three hodd hp_prime hp_dvd
    rw [abundancy_eq_prod_primeFactors hn.ne', hp_eq, Finset.prod_singleton]
    have hlt := abundancy_prime_pow_lt_div (e := n.factorization p) hp_prime
    have hbound : (p : ℚ) / (p - 1) ≤ 3 / 2 := by
      have hpq : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ n.primeFactors := by rw [hpq_eq]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hp3 : 3 ≤ p := odd_prime_ge_three hodd hp_prime hp_dvd
    have hq3 : 3 ≤ q := odd_prime_ge_three hodd hq_prime hq_dvd
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
    have hq_odd : Odd q := Odd.of_dvd_nat hodd hq_dvd
    have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hsplit : (3 ≤ p ∧ 5 ≤ q) ∨ (5 ≤ p ∧ 3 ≤ q) := by omega
    rw [abundancy_eq_prod_primeFactors hn.ne', hpq_eq, Finset.prod_pair hpq]
    have hp_pos : 0 < abundancy (p ^ n.factorization p) :=
      abundancy_pos (pow_pos hp_prime.pos _)
    have hq_pos : 0 < abundancy (q ^ n.factorization q) :=
      abundancy_pos (pow_pos hq_prime.pos _)
    have hp_lt : abundancy (p ^ n.factorization p) < (p : ℚ) / (p - 1) :=
      abundancy_prime_pow_lt_div hp_prime
    have hq_lt : abundancy (q ^ n.factorization q) < (q : ℚ) / (q - 1) :=
      abundancy_prime_pow_lt_div hq_prime
    have hp3_q : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    have hq3_q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    have hmul_lt :
        abundancy (p ^ n.factorization p) * abundancy (q ^ n.factorization q) <
          ((p : ℚ) / (p - 1)) * ((q : ℚ) / (q - 1)) := by
      have h1_nn : 0 ≤ (p : ℚ) / (p - 1) := div_nonneg (by positivity) (by linarith)
      nlinarith
    have hrat_le : ((p : ℚ) / (p - 1)) * ((q : ℚ) / (q - 1)) ≤ 15 / 8 := by
      rcases hsplit with ⟨hp3', hq5⟩ | ⟨hp5, hq3'⟩
      · have hp_le : (p : ℚ) / (p - 1) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hq5_q : (5 : ℚ) ≤ q := by exact_mod_cast hq5
        have hq_le : (q : ℚ) / (q - 1) ≤ 5 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hq_nn : 0 ≤ (q : ℚ) / (q - 1) := div_nonneg (by positivity) (by linarith)
        nlinarith
      · have hp5_q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
        have hp_le : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hq_le : (q : ℚ) / (q - 1) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hq_nn : 0 ≤ (q : ℚ) / (q - 1) := div_nonneg (by positivity) (by linarith)
        nlinarith
    linarith

theorem not_isAbundant_of_odd_card_le_two {n : ℕ} (hodd : Odd n)
    (hcard : n.primeFactors.card ≤ 2) : ¬ IsAbundant n := by
  intro hab
  have hlt := abundancy_lt_two_of_odd_card_le_two hab.1 hodd hcard
  have hgt := (two_lt_abundancy_iff hab.1).mpr hab.2
  linarith

theorem primeFactors_subset_primes29 {n : ℕ} (hodd : Odd n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ≤ 29) : n.primeFactors ⊆ primes29 := by
  intro p hp
  rw [← primes29_eq, Finset.mem_filter, Finset.mem_Icc]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp3 : 3 ≤ p := odd_prime_ge_three hodd hp_prime hp_dvd
  exact ⟨⟨hp3, hsmooth p hp⟩, hp_prime⟩

theorem card_primeFactors_bounds_of_odd_abundant_29_smooth {n : ℕ}
    (hab : IsAbundant n) (hodd : Odd n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ≤ 29) :
    3 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 9 := by
  constructor
  · by_contra! hle2
    have hcard : n.primeFactors.card ≤ 2 := by omega
    exact not_isAbundant_of_odd_card_le_two hodd hcard hab
  · have hsub : n.primeFactors ⊆ primes29 := primeFactors_subset_primes29 hodd hsmooth
    calc
      n.primeFactors.card ≤ primes29.card := Finset.card_le_card hsub
      _ = 9 := primes29_card

/-! ### 3. Cone & `I_max` Soundness Lemma (Including `F = S` Boundary) -/

def InCone (S F : Finset ℕ) (e f : ℕ → ℕ) : Prop :=
  (∀ p ∈ F, f p = e p) ∧ (∀ p ∈ S \ F, e p ≤ f p)

def I_max (S F : Finset ℕ) (e : ℕ → ℕ) : ℚ :=
  (∏ p ∈ F, abundancy (p ^ e p)) * ∏ p ∈ S \ F, (p : ℚ) / (p - 1)

theorem inCone_split_iff {S F : Finset ℕ} {p : ℕ} (hp : p ∈ S \ F) (e f : ℕ → ℕ) :
    InCone S F e f ↔
      InCone S (insert p F) e f ∨ InCone S F (Function.update e p (e p + 1)) f := by
  have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
  have hpF : p ∉ F := (Finset.mem_sdiff.mp hp).2
  constructor
  · rintro ⟨hF_eq, hU_le⟩
    have hpe : e p ≤ f p := hU_le p hp
    rcases hpe.eq_or_lt with h_eq | h_lt
    · left
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with hqp | hqF
        · rw [hqp, h_eq]
        · exact hF_eq q hqF
      · intro q hq
        rw [Finset.mem_sdiff] at hq
        exact hU_le q (Finset.mem_sdiff.mpr ⟨hq.1, fun hqF => hq.2 (Finset.mem_insert_of_mem hqF)⟩)
    · right
      refine ⟨?_, ?_⟩
      · intro q hq
        have hqp : q ≠ p := fun h => hpF (h ▸ hq)
        rw [Function.update_of_ne hqp]
        exact hF_eq q hq
      · intro q hq
        by_cases hqp : q = p
        · rw [hqp, Function.update_self]
          omega
        · rw [Function.update_of_ne hqp]
          exact hU_le q hq
  · rintro (⟨hF_eq, hU_le⟩ | ⟨hF_eq, hU_le⟩)
    · refine ⟨?_, ?_⟩
      · intro q hq
        exact hF_eq q (Finset.mem_insert_of_mem hq)
      · intro q hq
        by_cases hqp : q = p
        · rw [hqp, hF_eq p (Finset.mem_insert_self p F)]
        · rw [Finset.mem_sdiff] at hq
          exact hU_le q (Finset.mem_sdiff.mpr ⟨hq.1, fun h => by
            rcases Finset.mem_insert.mp h with hqp' | hqF
            · exact hqp hqp'
            · exact hq.2 hqF⟩)
    · refine ⟨?_, ?_⟩
      · intro q hq
        have hqp : q ≠ p := fun h => hpF (h ▸ hq)
        rw [← Function.update_of_ne hqp (e p + 1) e]
        exact hF_eq q hq
      · intro q hq
        by_cases hqp : q = p
        · have h1 := hU_le p hp
          rw [hqp]
          rw [Function.update_self] at h1
          omega
        · have h1 := hU_le q hq
          rwa [Function.update_of_ne hqp] at h1

theorem abundancy_prod_le_I_max {S F : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hF : F ⊆ S) {e f : ℕ → ℕ} (hf : InCone S F e f) :
    abundancy (∏ p ∈ S, p ^ f p) ≤ I_max S F e := by
  rw [abundancy_prod_prime_pow hS f]
  rw [← Finset.prod_sdiff hF, mul_comm]
  unfold I_max
  have hF_eq : ∏ p ∈ F, abundancy (p ^ f p) = ∏ p ∈ F, abundancy (p ^ e p) :=
    Finset.prod_congr rfl fun p hp => by rw [hf.1 p hp]
  rw [hF_eq]
  have hF_nn : 0 ≤ ∏ p ∈ F, abundancy (p ^ e p) :=
    Finset.prod_nonneg fun p hp => (abundancy_pos (pow_pos (hS p (hF hp)).pos _)).le
  have hU_le : ∏ p ∈ S \ F, abundancy (p ^ f p) ≤ ∏ p ∈ S \ F, (p : ℚ) / (p - 1) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      exact (abundancy_pos (pow_pos (hS p (Finset.sdiff_subset hp)).pos _)).le
    · intro p hp
      exact (abundancy_prime_pow_lt_div (hS p (Finset.sdiff_subset hp))).le
  exact mul_le_mul_of_nonneg_left hU_le hF_nn

theorem abundancy_prod_lt_I_max {S F : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hF : F ⊆ S) (hne : (S \ F).Nonempty) {e f : ℕ → ℕ} (hf : InCone S F e f) :
    abundancy (∏ p ∈ S, p ^ f p) < I_max S F e := by
  rw [abundancy_prod_prime_pow hS f]
  rw [← Finset.prod_sdiff hF, mul_comm]
  unfold I_max
  have hF_eq : ∏ p ∈ F, abundancy (p ^ f p) = ∏ p ∈ F, abundancy (p ^ e p) :=
    Finset.prod_congr rfl fun p hp => by rw [hf.1 p hp]
  rw [hF_eq]
  have hF_pos : 0 < ∏ p ∈ F, abundancy (p ^ e p) :=
    Finset.prod_pos fun p hp => abundancy_pos (pow_pos (hS p (hF hp)).pos _)
  have hU_lt : ∏ p ∈ S \ F, abundancy (p ^ f p) < ∏ p ∈ S \ F, (p : ℚ) / (p - 1) := by
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ hne
    · intro p hp
      exact abundancy_pos (pow_pos (hS p (Finset.sdiff_subset hp)).pos _)
    · intro p hp
      exact abundancy_prime_pow_lt_div (hS p (Finset.sdiff_subset hp))
  exact mul_lt_mul_of_pos_left hU_lt hF_pos

theorem not_isAbundant_of_inCone_of_I_max_le_two {S F : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hF : F ⊆ S) (hne : (S \ F).Nonempty)
    {e f : ℕ → ℕ} (himax : I_max S F e ≤ 2) (hf : InCone S F e f) :
    abundancy (∏ p ∈ S, p ^ f p) < 2 ∧ ¬ IsAbundant (∏ p ∈ S, p ^ f p) := by
  have hlt : abundancy (∏ p ∈ S, p ^ f p) < 2 :=
    (abundancy_prod_lt_I_max hS hF hne hf).trans_le himax
  refine ⟨hlt, ?_⟩
  intro hab
  have hgt := (two_lt_abundancy_iff hab.1).mpr hab.2
  linarith

theorem I_max_self_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    I_max S S e = abundancy (∏ p ∈ S, p ^ e p) := by
  unfold I_max
  simp [abundancy_prod_prime_pow hS e]

theorem not_isAbundant_of_inCone_self {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {e f : ℕ → ℕ} (himax : I_max S S e ≤ 2) (hf : InCone S S e f) :
    ¬ IsAbundant (∏ p ∈ S, p ^ f p) := by
  have hle : abundancy (∏ p ∈ S, p ^ f p) ≤ 2 :=
    (abundancy_prod_le_I_max hS Subset.rfl hf).trans himax
  intro hab
  have hgt := (two_lt_abundancy_iff hab.1).mpr hab.2
  linarith

theorem abundancy_lt_two_of_inCone_self {S : Finset ℕ} (_hS : ∀ p ∈ S, p.Prime)
    {e f : ℕ → ℕ} (hbase : abundancy (∏ p ∈ S, p ^ e p) < 2) (hf : InCone S S e f) :
    abundancy (∏ p ∈ S, p ^ f p) < 2 ∧ ¬ IsAbundant (∏ p ∈ S, p ^ f p) := by
  have hprod : ∏ p ∈ S, p ^ f p = ∏ p ∈ S, p ^ e p :=
    Finset.prod_congr rfl fun p hp => by rw [hf.1 p hp]
  rw [hprod]
  refine ⟨hbase, ?_⟩
  intro hab
  have hgt := (two_lt_abundancy_iff hab.1).mpr hab.2
  linarith

/-! ### 4. Secondary Corollary (Gap 1 Remediation) & `n / p^a` Counterexample -/

theorem primitive_odd_weird_abundancy_bounds {n p : ℕ}
    (hn : IsPrimitiveOddWeird n) (hp : p.Prime) (hpdvd : p ∣ n) (hp31 : 31 ≤ p) :
    2 < abundancy n ∧ abundancy n < 64 / 31 := by
  have hn_pos : 0 < n := hn.1.2.1.1
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hgt2 : 2 < abundancy n := (two_lt_abundancy_iff hn_pos).mpr hn.1.2.1.2
  refine ⟨hgt2, ?_⟩
  let q := n / p
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hpdvd) hp.pos
  have hq_lt : q < n := Nat.div_lt_self hn_pos (by omega)
  have hq_dvd : q ∣ n := Nat.div_dvd_of_dvd hpdvd
  have hq_prop : q ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hq_dvd, hq_lt⟩
  have hq_not_ab : ¬ IsAbundant q := by
    intro hab
    have hq_npp : ¬ IsPseudoperfect q :=
      not_isPseudoperfect_of_dvd_of_isWeird hn.1.2 hq_dvd
    exact hn.2 q hq_prop ⟨hab, hq_npp⟩
  have hq_ne_perf : σ 1 q ≠ 2 * q := by
    intro hperf
    have hq_pp : IsPseudoperfect q := isPseudoperfect_of_sigma_eq_two_mul hq_pos hperf
    exact not_isPseudoperfect_of_dvd_of_isWeird hn.1.2 hq_dvd hq_pp
  have hq_sig_lt : σ 1 q < 2 * q := by
    have hna : ¬ 2 * q < σ 1 q := fun h => hq_not_ab ⟨hq_pos, h⟩
    omega
  have hq_ab_lt2 : abundancy q < 2 := by
    rw [abundancy_lt_iff hq_pos]
    exact_mod_cast hq_sig_lt
  have ha_pos : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpdvd
  obtain ⟨b, hb⟩ : ∃ b, n.factorization p = b + 1 := ⟨n.factorization p - 1, by omega⟩
  let m := n / p ^ n.factorization p
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn0
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
  have hsplit_n : p ^ (b + 1) * m = n := by
    simpa [hb, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hsplit_q : p ^ b * m = q := by
    have hmul : p * (p ^ b * m) = p * q := by
      calc
        p * (p ^ b * m) = p ^ (b + 1) * m := by rw [_root_.pow_succ']; ring
        _ = n := hsplit_n
        _ = p * q := (Nat.mul_div_cancel' hpdvd).symm
    exact Nat.mul_left_cancel hp.pos hmul
  have hn_mul : abundancy n = abundancy (p ^ (b + 1)) * abundancy m := by
    rw [← hsplit_n, abundancy_mul_of_coprime (hcop.pow_left (b + 1))]
  have hq_mul : abundancy q = abundancy (p ^ b) * abundancy m := by
    rw [← hsplit_q, abundancy_mul_of_coprime (hcop.pow_left b)]
  have hstep : abundancy (p ^ (b + 1)) ≤ abundancy (p ^ b) * (32 / 31) := by
    unfold abundancy
    rw [sigma_one_prime_pow_succ hp]
    have hsig_pos : (1 : ℚ) ≤ σ 1 (p ^ b) := by
      exact_mod_cast sigma_pos 1 (p ^ b) (pow_ne_zero b hp.ne_zero)
    have hp31_q : (31 : ℚ) ≤ p := by exact_mod_cast hp31
    have hp_pos_q : (0 : ℚ) < p := by linarith
    have hpb_pos_q : (0 : ℚ) < (p : ℚ) ^ b := by positivity
    have hpb1_pos_q : (0 : ℚ) < (p : ℚ) ^ (b + 1) := by positivity
    push_cast
    rw [_root_.pow_succ']
    field_simp
    nlinarith
  have hm_ab_pos : 0 < abundancy m := abundancy_pos hm_pos
  have h1 : abundancy n ≤ abundancy q * (32 / 31) := by
    rw [hn_mul, hq_mul]
    calc
      abundancy (p ^ (b + 1)) * abundancy m
          ≤ abundancy (p ^ b) * (32 / 31) * abundancy m :=
            mul_le_mul_of_nonneg_right hstep hm_ab_pos.le
      _ = abundancy (p ^ b) * abundancy m * (32 / 31) := by ring
  linarith

theorem exists_prime_ge_31_of_not_29_smooth {n : ℕ}
    (hnot : ¬ ∀ p ∈ n.primeFactors, p ≤ 29) :
    ∃ p, p.Prime ∧ p ∣ n ∧ 31 ≤ p := by
  simp only [not_forall, not_le] at hnot
  rcases hnot with ⟨p, hp_mem, hp_gt⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp30 : 30 ≤ p := by omega
  have hne30 : p ≠ 30 := by
    rintro rfl
    norm_num at hp_prime
  exact ⟨p, hp_prime, hp_dvd, by omega⟩

theorem primitive_odd_weird_abundancy_bounds_of_large_prime
    (hT1 : ∀ m, IsOddWeird m → ∃ p, p.Prime ∧ p ∣ m ∧ 31 ≤ p)
    {n : ℕ} (hn : IsPrimitiveOddWeird n) :
    2 < abundancy n ∧ abundancy n < 64 / 31 := by
  obtain ⟨p, hp, hpdvd, hp31⟩ := hT1 n hn.1
  exact primitive_odd_weird_abundancy_bounds hn hp hpdvd hp31

theorem primitive_odd_weird_abundancy_bounds_of_not_29_smooth {n : ℕ}
    (hn : IsPrimitiveOddWeird n) (hnot : ¬ ∀ p ∈ n.primeFactors, p ≤ 29) :
    2 < abundancy n ∧ abundancy n < 64 / 31 := by
  obtain ⟨p, hp, hpdvd, hp31⟩ := exists_prime_ge_31_of_not_29_smooth hnot
  exact primitive_odd_weird_abundancy_bounds hn hp hpdvd hp31

theorem counterexample_div_prime_pow_euler : (64 : ℚ) / 31 < 2 * (31 / 30) := by
  norm_num

theorem counterexample_div_prime_pow_sq : (64 : ℚ) / 31 < 2 * abundancy (31 ^ 2) := by
  unfold abundancy
  have hp31 : Nat.Prime 31 := by decide
  rw [sigma_one_apply_prime_pow hp31]
  norm_num [Finset.sum_range_succ]

/-! ### 5. Decidable Witness-Check Helper & Kernel-Verified Examples -/

def checkDivisorWitness (w : ℕ) (L : List ℕ) : Bool :=
  0 < w && L.Nodup && L.all (fun d => d < w && w % d == 0) && (L.sum == w)

theorem isPseudoperfect_of_finset_witness {w : ℕ} (hw : 0 < w) (T : Finset ℕ)
    (hT : ∀ d ∈ T, d ∣ w ∧ d < w) (hsum : ∑ d ∈ T, d = w) :
    IsPseudoperfect w := by
  refine ⟨hw, T, Finset.mem_powerset.mpr ?_, hsum⟩
  intro d hd
  exact Nat.mem_properDivisors.mpr (hT d hd)

theorem isPseudoperfect_of_list_witness {w : ℕ} (hw : 0 < w) (L : List ℕ)
    (hnodup : L.Nodup) (hL : ∀ d ∈ L, d < w ∧ w % d = 0) (hsum : L.sum = w) :
    IsPseudoperfect w := by
  refine isPseudoperfect_of_finset_witness hw L.toFinset ?_ ?_
  · intro d hd
    have hdL : d ∈ L := List.mem_toFinset.mp hd
    have hspec := hL d hdL
    exact ⟨Nat.dvd_of_mod_eq_zero hspec.2, hspec.1⟩
  · simpa [Finset.sum, List.toFinset_val, hnodup.dedup] using hsum

theorem isPseudoperfect_of_checkDivisorWitness {w : ℕ} {L : List ℕ}
    (h : checkDivisorWitness w L = true) : IsPseudoperfect w := by
  simp only [checkDivisorWitness, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hw, hnodup⟩, hL⟩, hsum⟩
  exact isPseudoperfect_of_list_witness hw L hnodup hL hsum

theorem isPseudoperfect_multiple_of_checkDivisorWitness {w n : ℕ} {L : List ℕ}
    (hn : 0 < n) (hdvd : w ∣ n) (h : checkDivisorWitness w L = true) :
    IsPseudoperfect n :=
  IsPseudoperfect.of_dvd hn hdvd (isPseudoperfect_of_checkDivisorWitness h)

theorem isPseudoperfect_6 : IsPseudoperfect 6 :=
  isPseudoperfect_of_checkDivisorWitness (by decide : checkDivisorWitness 6 [1, 2, 3] = true)

theorem isPseudoperfect_12 : IsPseudoperfect 12 :=
  isPseudoperfect_of_checkDivisorWitness (by decide : checkDivisorWitness 12 [2, 4, 6] = true)

theorem isPseudoperfect_945 : IsPseudoperfect 945 :=
  isPseudoperfect_of_checkDivisorWitness
    (by decide : checkDivisorWitness 945 [315, 189, 135, 105, 63, 45, 35, 27, 21, 9, 1] = true)

theorem isPseudoperfect_1575 : IsPseudoperfect 1575 :=
  isPseudoperfect_of_checkDivisorWitness
    (by decide : checkDivisorWitness 1575 [525, 315, 225, 175, 105, 75, 63, 45, 25, 21, 1] = true)

end Omega470
