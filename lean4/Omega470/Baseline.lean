module

public import Omega470.Core

@[expose] public section

/-!
# OMEGA-470 Baseline Theorems

Proves foundational baseline theorems for Project OMEGA-470:
1. Deficient prime powers (`not_abundant_odd_prime_pow`, `not_abundant_prime_pow`,
   `abundancy_two_pow_lt_two`).
2. Small-excess windows (C010): `A(n) = 1`, `2 ≤ A(n) < P^-(n)`, `A(n) = 2` for odd `n`,
   and `A(n) ∈ D*(n)` / `A(n) = p` / `A(n) = P^-(n)`.
3. Weisenberg's dichotomy (C007): `IsWeird n → 4 ≤ abundancy n → ∃ d ∣ n, IsOddWeird d`
   (specifically `ordCompl[2] n`).
4. Mod-4 abundance parity (C011): `odd_sigma_one_iff_isSquare` and
   `odd_and_sigma_one_mod_four_eq_two_iff`.
-/

namespace Omega470

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### 1. Prime Powers Are Deficient -/

theorem sigma_odd_prime_pow_lt_two_mul {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    σ 1 (p ^ k) < 2 * p ^ k :=
  sigma_prime_pow_lt_two_mul hp (hp.odd_iff.mp hodd)

theorem not_abundant_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ¬ IsAbundant (p ^ k) :=
  not_abundant_prime_pow_of_three_le hp (hp.odd_iff.mp hodd)

theorem sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  have h := pred_mul_sigma_prime_pow (k := k) Nat.prime_two
  simpa using h

theorem sigma_two_pow_lt_two_mul (k : ℕ) : σ 1 (2 ^ k) < 2 * 2 ^ k := by
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
  rw [sigma_two_pow]
  rw [_root_.pow_succ'] at hpow ⊢
  omega

theorem abundancy_two_pow_lt_two (k : ℕ) : abundancy (2 ^ k) < 2 := by
  rw [abundancy_lt_iff (pow_pos (by norm_num) k)]
  exact_mod_cast sigma_two_pow_lt_two_mul k

theorem sigma_prime_pow_lt_two_mul_all {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) < 2 * p ^ k := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact sigma_two_pow_lt_two_mul k
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact sigma_prime_pow_lt_two_mul hp hp3

theorem not_abundant_prime_pow {p k : ℕ} (hp : p.Prime) : ¬ IsAbundant (p ^ k) := by
  rintro ⟨_, hab⟩
  have hlt := sigma_prime_pow_lt_two_mul_all (k := k) hp
  omega

/-! ### 2. Small-Excess Windows (C010) -/

theorem isPseudoperfect_of_excess_eq_one {n : ℕ} (hex : excess n = 1) :
    IsPseudoperfect n := by
  unfold excess at hex
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hex
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hex
  have hn_gt1 : 1 < n := by omega
  have hab : IsAbundant n := ⟨by omega, by omega⟩
  rw [isPseudoperfect_iff_excess_mem_subset_sum hab]
  refine ⟨{1}, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine Finset.mem_filter.mpr ⟨Nat.one_mem_properDivisors_iff_one_lt.mpr hn_gt1, ?_⟩
    unfold excess
    omega
  · simp [excess, hex]

theorem isWeird_of_excess_lt_properDivisors {n : ℕ} (hab : IsAbundant n)
    (h2 : 2 ≤ excess n) (hlt : ∀ d ∈ n.properDivisors, 1 < d → excess n < d) :
    IsWeird n := by
  refine ⟨hab, ?_⟩
  rw [isPseudoperfect_iff_excess_mem_subset_sum hab]
  rintro ⟨T, hT_mem, hT_sum⟩
  have hT_sub : T ⊆ n.properDivisors.filter (· ≤ excess n) := Finset.mem_powerset.mp hT_mem
  have hT_sub_one : T ⊆ {1} := by
    intro d hd
    have hd_filt := Finset.mem_filter.mp (hT_sub hd)
    have hd_pos : 0 < d := Nat.pos_of_mem_properDivisors hd_filt.1
    have hd_le1 : d ≤ 1 := by
      by_contra! hd1
      have hgt := hlt d hd_filt.1 hd1
      omega
    rw [Finset.mem_singleton]
    omega
  have hsum_le : ∑ d ∈ T, d ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset hT_sub_one
  simp only [Finset.sum_singleton] at hsum_le
  omega

theorem isWeird_of_excess_lt_minFac {n : ℕ} (hab : IsAbundant n)
    (h2 : 2 ≤ excess n) (hlt : excess n < n.minFac) :
    IsWeird n := by
  refine isWeird_of_excess_lt_properDivisors hab h2 ?_
  intro d hd hd1
  have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
  have hmin : n.minFac ≤ d := Nat.minFac_le_of_dvd hd1 hd_dvd
  omega

theorem isWeird_of_excess_eq_two {n : ℕ} (hodd : Odd n) (hex : excess n = 2) :
    IsWeird n := by
  have hex' : σ 1 n - 2 * n = 2 := hex
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hex'
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hex'
  have hab : IsAbundant n := ⟨by omega, by omega⟩
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := by
      rw [← h2]
      exact Nat.minFac_dvd n
    exact hodd.not_two_dvd_nat h2n
  have hp3 : 3 ≤ n.minFac := by
    have := hp.two_le
    omega
  exact isWeird_of_excess_lt_minFac hab (by omega) (by omega)

theorem isPseudoperfect_of_excess_mem_properDivisors {n : ℕ} (hab : IsAbundant n)
    (hmem : excess n ∈ n.properDivisors) : IsPseudoperfect n := by
  rw [isPseudoperfect_iff_excess_mem_subset_sum hab]
  refine ⟨{excess n}, Finset.mem_powerset.mpr ?_, by simp⟩
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  exact Finset.mem_filter.mpr ⟨hmem, le_rfl⟩

theorem isPseudoperfect_of_excess_eq_prime_dvd {n p : ℕ} (hab : IsAbundant n)
    (hp : p.Prime) (hdvd : p ∣ n) (hex : excess n = p) : IsPseudoperfect n := by
  refine isPseudoperfect_of_excess_mem_properDivisors hab ?_
  rw [hex]
  refine Nat.mem_properDivisors.mpr ⟨hdvd, ?_⟩
  have hle : p ≤ n := Nat.le_of_dvd hab.1 hdvd
  rcases hle.eq_or_lt with rfl | hlt
  · have hsig : σ 1 p = p + 1 := by
      rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
      omega
    have h2 : 2 * p < σ 1 p := hab.2
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · exact hlt

theorem isPseudoperfect_of_excess_eq_minFac {n : ℕ} (hab : IsAbundant n)
    (hex : excess n = n.minFac) : IsPseudoperfect n := by
  have hn1 : n ≠ 1 := (isAbundant_one_lt hab).ne'
  exact isPseudoperfect_of_excess_eq_prime_dvd hab (Nat.minFac_prime hn1) (Nat.minFac_dvd n) hex

/-! ### 3. Weisenberg's Dichotomy (C007) -/

theorem isOddWeird_ordCompl_two_of_four_le_abundancy {n : ℕ} (hw : IsWeird n)
    (h4 : 4 ≤ abundancy n) : IsOddWeird (ordCompl[2] n) := by
  have hn0 : n ≠ 0 := hw.1.1.ne'
  have hndvd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hodd : Odd (ordCompl[2] n) := Nat.odd_iff.mpr (by omega)
  have hm_pos : 0 < ordCompl[2] n := Nat.ordCompl_pos 2 hn0
  have hcop : Nat.Coprime (2 ^ n.factorization 2) (ordCompl[2] n) :=
    hodd.coprime_two_left.pow_left _
  have hsplit : 2 ^ n.factorization 2 * ordCompl[2] n = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hmul : abundancy n = abundancy (2 ^ n.factorization 2) * abundancy (ordCompl[2] n) := by
    conv_lhs => rw [← hsplit]
    exact abundancy_mul_of_coprime hcop
  have h2pos : 0 < abundancy (2 ^ n.factorization 2) :=
    abundancy_pos (pow_pos (by norm_num) _)
  have h2lt : abundancy (2 ^ n.factorization 2) < 2 :=
    abundancy_two_pow_lt_two (n.factorization 2)
  have hm_gt2 : 2 < abundancy (ordCompl[2] n) := by
    nlinarith
  have hm_ab : IsAbundant (ordCompl[2] n) :=
    ⟨hm_pos, (two_lt_abundancy_iff hm_pos).mp hm_gt2⟩
  have hm_npp : ¬ IsPseudoperfect (ordCompl[2] n) :=
    not_isPseudoperfect_of_dvd_of_isWeird hw (Nat.ordCompl_dvd n 2)
  exact ⟨hodd, hm_ab, hm_npp⟩

theorem weisenberg_dichotomy {n : ℕ} (hw : IsWeird n) (h4 : 4 ≤ abundancy n) :
    ∃ d, d ∣ n ∧ IsOddWeird d :=
  ⟨ordCompl[2] n, Nat.ordCompl_dvd n 2, isOddWeird_ordCompl_two_of_four_le_abundancy hw h4⟩

theorem abundancy_lt_four_of_no_oddWeird (hno : ∀ m, ¬ IsOddWeird m)
    {n : ℕ} (hw : IsWeird n) : abundancy n < 4 := by
  by_contra! h4
  obtain ⟨d, _, hd⟩ := weisenberg_dichotomy hw h4
  exact hno d hd

/-! ### 4. Mod-4 Abundance Parity (C011) -/

theorem odd_prod_iff {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

theorem sigma_one_prime_pow_mod_two {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    σ 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hp]
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hodd
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow_odd : Odd (p ^ (e + 1)) := hodd.pow
    have hpow_mod : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp hpow_odd
    rw [hpow_mod]
    omega

theorem odd_sigma_one_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (σ 1 (p ^ e)) ↔ Even e := by
  rw [Nat.odd_iff, sigma_one_prime_pow_mod_two hp hodd, Nat.even_iff]
  omega

theorem odd_sigma_one_iff_isSquare {n : ℕ} (hodd : Odd n) :
    Odd (σ 1 n) ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hodd
  rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  rw [odd_prod_iff]
  have hiff : (∀ p ∈ n.primeFactors, Odd (σ 1 (p ^ n.factorization p))) ↔
      (∀ p ∈ n.primeFactors, Even (n.factorization p)) := by
    refine forall₂_congr fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
    exact odd_sigma_one_prime_pow_iff hp_prime hp_odd
  rw [hiff, Nat.isSquare_iff_even_factorization]
  constructor
  · intro h p hp
    by_cases hmem : p ∈ n.primeFactors
    · exact h p hmem
    · have hzero : n.factorization p = 0 := by
        rw [← Nat.support_factorization] at hmem
        exact Finsupp.notMem_support_iff.mp hmem
      rw [hzero]
      exact Even.zero
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)

theorem sigma_one_prime_pow_mod_four_of_mod_four_eq_one {p e : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 1) :
    σ 1 (p ^ e) % 4 = (e + 1) % 4 := by
  rw [sigma_one_apply_prime_pow hp]
  have hpow_mod : ∀ k : ℕ, p ^ k % 4 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [_root_.pow_succ, Nat.mul_mod, ih, hmod]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow_mod (e + 1)]
    omega

private lemma sigma_one_prime_pow_mod_four_of_mod_four_eq_three_aux {p : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) :
    ∀ k : ℕ, σ 1 (p ^ (2 * k)) % 4 = 1 ∧ σ 1 (p ^ (2 * k + 1)) % 4 = 0 := by
  intro k
  induction k with
  | zero =>
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.one_mod]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.add_mod,
      Nat.one_mod, hmod]
    decide
  | succ k ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    have hmul_zero : ∀ m : ℕ, (p ^ m + p ^ (m + 1)) % 4 = 0 := by
      intro m
      have hfac : p ^ m + p ^ (m + 1) = p ^ m * (1 + p) := by
        rw [_root_.pow_succ]
        ring
      rw [hfac, Nat.mul_mod]
      have h1p : (1 + p) % 4 = 0 := by omega
      rw [h1p]
      simp
    constructor
    · rw [sigma_one_apply_prime_pow hp]
      have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      rw [Nat.add_mod, ← sigma_one_apply_prime_pow hp, ih_even, hmul_zero (2 * k + 1)]
    · rw [sigma_one_apply_prime_pow hp]
      have hsplit : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      rw [Nat.add_mod, ← sigma_one_apply_prime_pow hp, ih_odd, hmul_zero (2 * k + 2)]

theorem sigma_one_prime_pow_mod_four_of_mod_four_eq_three {p e : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) :
    σ 1 (p ^ e) % 4 = if Even e then 1 else 0 := by
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k]
    split_ifs with hev
    · exact (sigma_one_prime_pow_mod_four_of_mod_four_eq_three_aux hp hmod k).1
    · exact absurd (even_two_mul k) hev
  · split_ifs with hev
    · exact absurd hev (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))
    · exact (sigma_one_prime_pow_mod_four_of_mod_four_eq_three_aux hp hmod k).2

theorem odd_and_sigma_one_mod_four_eq_two_iff {n : ℕ} :
    (Odd n ∧ σ 1 n % 4 = 2) ↔
      ∃ p k m, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧ ¬ p ∣ m ∧ n = p ^ (4 * k + 1) * m ^ 2 := by
  constructor
  · rintro ⟨hodd, hmod2⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hodd
    have hfact_sig : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
      rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0]
      exact Nat.prod_factorization_eq_prod_primeFactors _
    have hno4 : ∀ q ∈ n.primeFactors, ¬ 4 ∣ σ 1 (q ^ n.factorization q) := by
      intro q hq h4dvd
      have hdvd_sig : σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
        rw [hfact_sig]
        exact Finset.dvd_prod_of_mem _ hq
      have h4_sig : 4 ∣ σ 1 n := h4dvd.trans hdvd_sig
      omega
    have hex_even : ∃ p ∈ n.primeFactors, Even (σ 1 (p ^ n.factorization p)) := by
      by_contra! hall_odd
      have hsig_odd : Odd (σ 1 n) := by
        rw [hfact_sig]
        exact odd_prod_iff.mpr hall_odd
      rw [Nat.odd_iff] at hsig_odd
      omega
    rcases hex_even with ⟨p, hp_mem, hp_even⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
    have hother_odd : ∀ q ∈ n.primeFactors, q ≠ p → Odd (σ 1 (q ^ n.factorization q)) := by
      intro q hq hqp
      by_contra hnq
      have hq_even : Even (σ 1 (q ^ n.factorization q)) := Nat.not_odd_iff_even.mp hnq
      have h2p : 2 ∣ σ 1 (p ^ n.factorization p) := even_iff_two_dvd.mp hp_even
      have h2q : 2 ∣ σ 1 (q ^ n.factorization q) := even_iff_two_dvd.mp hq_even
      have hq_mem_erase : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
      have hdvd_prod : σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
        rw [hfact_sig, ← Finset.mul_prod_erase n.primeFactors _ hp_mem]
        exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hq_mem_erase)
      have h4_sig : 4 ∣ σ 1 n := (mul_dvd_mul h2p h2q).trans hdvd_prod
      omega
    have hp_mod1 : p % 4 = 1 := by
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with h1 | h3
      · exact h1
      · exfalso
        have hsig3 := sigma_one_prime_pow_mod_four_of_mod_four_eq_three hp_prime h3
          (e := n.factorization p)
        have h2p : 2 ∣ σ 1 (p ^ n.factorization p) := even_iff_two_dvd.mp hp_even
        split_ifs at hsig3 with hev
        · omega
        · exact hno4 p hp_mem (Nat.dvd_of_mod_eq_zero hsig3)
    have hp_sig_mod : σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 :=
      sigma_one_prime_pow_mod_four_of_mod_four_eq_one hp_prime hp_mod1
    have h4ndvd_p : σ 1 (p ^ n.factorization p) % 4 ≠ 0 := by
      intro h0
      exact hno4 p hp_mem (Nat.dvd_of_mod_eq_zero h0)
    have h2dvd_p : σ 1 (p ^ n.factorization p) % 2 = 0 :=
      Nat.even_iff.mp hp_even
    have hep_mod4 : n.factorization p % 4 = 1 := by omega
    let k := n.factorization p / 4
    have hep_eq : n.factorization p = 4 * k + 1 := by omega
    let r := ordCompl[p] n
    have hr_dvd : r ∣ n := Nat.ordCompl_dvd n p
    have hr_odd : Odd r := Odd.of_dvd_nat hodd hr_dvd
    have hr_ndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp_prime hn0
    have hsplit : p ^ (4 * k + 1) * r = n := by
      rw [← hep_eq]
      exact Nat.ordProj_mul_ordCompl_eq_self n p
    have hr_sq : IsSquare r := by
      rw [Nat.isSquare_iff_even_factorization]
      intro q hq
      dsimp only [r]
      rw [Nat.factorization_ordCompl]
      by_cases hqp : q = p
      · subst hqp
        simp
      · rw [Finsupp.erase_ne hqp]
        by_cases hq_mem : q ∈ n.primeFactors
        · have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
          have hq_odd : Odd q := Odd.of_dvd_nat hodd hq_dvd
          exact (odd_sigma_one_prime_pow_iff hq hq_odd).mp (hother_odd q hq_mem hqp)
        · have hzero : n.factorization q = 0 := by
            rw [← Nat.support_factorization] at hq_mem
            exact Finsupp.notMem_support_iff.mp hq_mem
          rw [hzero]
          exact Even.zero
    rcases (isSquare_iff_exists_sq r).mp hr_sq with ⟨m, hm_eq⟩
    have hm_odd : Odd m := (odd_pow_iff two_ne_zero).mp (hm_eq ▸ hr_odd)
    have hm_ndvd : ¬ p ∣ m := fun hm_d =>
      hr_ndvd (hm_eq ▸ hm_d.trans (dvd_pow_self m two_ne_zero))
    rw [hm_eq] at hsplit
    exact ⟨p, k, m, hp_prime, hp_mod1, hm_odd, hm_ndvd, hsplit.symm⟩
  · rintro ⟨p, k, m, hp_prime, hp_mod1, hm_odd, hm_ndvd, rfl⟩
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hn_odd : Odd (p ^ (4 * k + 1) * m ^ 2) :=
      Odd.mul hp_odd.pow hm_odd.pow
    have hcop : Nat.Coprime (p ^ (4 * k + 1)) (m ^ 2) :=
      (hp_prime.coprime_iff_not_dvd.mpr hm_ndvd).pow (4 * k + 1) 2
    have hmul : σ 1 (p ^ (4 * k + 1) * m ^ 2) = σ 1 (p ^ (4 * k + 1)) * σ 1 (m ^ 2) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    have hp_mod4 : σ 1 (p ^ (4 * k + 1)) % 4 = 2 := by
      rw [sigma_one_prime_pow_mod_four_of_mod_four_eq_one hp_prime hp_mod1]
      omega
    have hm_sig_odd : Odd (σ 1 (m ^ 2)) :=
      (odd_sigma_one_iff_isSquare hm_odd.pow).mpr (IsSquare.sq m)
    have hm_mod2 : σ 1 (m ^ 2) % 2 = 1 := Nat.odd_iff.mp hm_sig_odd
    refine ⟨hn_odd, ?_⟩
    rw [hmul, Nat.mul_mod, hp_mod4]
    omega

end Omega470
