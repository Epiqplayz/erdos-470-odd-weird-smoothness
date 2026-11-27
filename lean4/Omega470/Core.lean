module

public import Omega470.SmokeTest
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# OMEGA-470 Core Definitions and Foundational Lemmas

Reuses `Omega470.IsAbundant`, `Omega470.IsPseudoperfect`, and `Omega470.IsWeird`
from `Omega470.SmokeTest`, and builds:
1. Predicates `IsOddWeird`, `IsPrimitiveWeird`, `IsPrimitiveOddWeird`,
   `IsPrimitiveAbundant`, and `IsOddPrimitiveAbundant` (OPAN).
2. `excess` (`A(n) = σ 1 n - 2 * n`) and `abundancy` (`I(n) = σ 1 n / n` in `ℚ`).
3. Filtered complement subset-sum equivalence `complement_subset_sum_le_iff`.
4. Upward closure `IsPseudoperfect.of_dvd` (`0 < n`), perfect pseudoperfectness
   `isPseudoperfect_of_sigma_eq_two_mul`, and minimal odd weird primitivity
   (`exists_minimal_oddWeird_of_exists_oddWeird`, `minimal_oddWeird_isPrimitive`).
-/

namespace Omega470

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- An odd weird number: odd, abundant, and not pseudoperfect. -/
def IsOddWeird (n : ℕ) : Prop :=
  Odd n ∧ IsWeird n

/-- A primitive weird number: weird with no weird proper divisor. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

/-- A primitive odd weird number: odd weird with no weird proper divisor. -/
def IsPrimitiveOddWeird (n : ℕ) : Prop :=
  IsOddWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

/-- A primitive abundant number: abundant with every proper divisor strictly deficient. -/
def IsPrimitiveAbundant (n : ℕ) : Prop :=
  IsAbundant n ∧ ∀ d ∈ n.properDivisors, σ 1 d < 2 * d

/-- An odd primitive abundant number (OPAN). -/
def IsOddPrimitiveAbundant (n : ℕ) : Prop :=
  Odd n ∧ IsPrimitiveAbundant n

/-- Abundance excess `A(n) = σ(n) - 2n` (truncated at `0` in `ℕ`). -/
def excess (n : ℕ) : ℕ :=
  σ 1 n - 2 * n

/-- Abundancy index `I(n) = σ(n) / n` in `ℚ`. -/
def abundancy (n : ℕ) : ℚ :=
  (σ 1 n : ℚ) / n

theorem isAbundant_pos {n : ℕ} (h : IsAbundant n) : 0 < n :=
  h.1

theorem isAbundant_one_lt {n : ℕ} (h : IsAbundant n) : 1 < n := by
  rcases h with ⟨hn, hab⟩
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | h1
  · omega
  · simp at hab
  · exact h1

theorem excess_pos_iff {n : ℕ} (hn : 0 < n) : 0 < excess n ↔ IsAbundant n := by
  unfold excess IsAbundant
  omega

theorem two_lt_abundancy_iff {n : ℕ} (hn : 0 < n) :
    2 < abundancy n ↔ 2 * n < σ 1 n := by
  unfold abundancy
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast Iff.rfl

theorem two_le_abundancy_iff {n : ℕ} (hn : 0 < n) :
    2 ≤ abundancy n ↔ 2 * n ≤ σ 1 n := by
  unfold abundancy
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast Iff.rfl

theorem abundancy_lt_iff {n : ℕ} {q : ℚ} (hn : 0 < n) :
    abundancy n < q ↔ (σ 1 n : ℚ) < q * n := by
  unfold abundancy
  exact div_lt_iff₀ (Nat.cast_pos.mpr hn)

theorem abundancy_le_iff {n : ℕ} {q : ℚ} (hn : 0 < n) :
    abundancy n ≤ q ↔ (σ 1 n : ℚ) ≤ q * n := by
  unfold abundancy
  exact div_le_iff₀ (Nat.cast_pos.mpr hn)

theorem abundancy_pos {n : ℕ} (hn : 0 < n) : 0 < abundancy n := by
  unfold abundancy
  exact div_pos (Nat.cast_pos.mpr (sigma_pos 1 n hn.ne')) (Nat.cast_pos.mpr hn)

theorem abundancy_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    abundancy (m * n) = abundancy m * abundancy n := by
  unfold abundancy
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

/-- Filtered complement subset-sum equivalence:
`n ∈ Σ(D*(n)) ↔ A(n) ∈ Σ(D*_{≤ A(n)}(n))` for `n ≠ 0` and `2 * n ≤ σ 1 n`. -/
theorem complement_subset_sum_le_iff {n : ℕ} (hn : n ≠ 0) (hab : 2 * n ≤ σ 1 n) :
    (∃ S ∈ n.properDivisors.powerset, ∑ d ∈ S, d = n) ↔
      (∃ T ∈ (n.properDivisors.filter (· ≤ excess n)).powerset, ∑ d ∈ T, d = excess n) := by
  rw [complement_subset_sum_iff hn hab]
  constructor
  · rintro ⟨T, hT_mem, hT_sum⟩
    have hT_sub : T ⊆ n.properDivisors := Finset.mem_powerset.mp hT_mem
    refine ⟨T, Finset.mem_powerset.mpr ?_, hT_sum⟩
    intro d hd
    refine Finset.mem_filter.mpr ⟨hT_sub hd, ?_⟩
    have hle : d ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    unfold excess
    omega
  · rintro ⟨T, hT_mem, hT_sum⟩
    have hT_sub : T ⊆ n.properDivisors.filter (· ≤ excess n) := Finset.mem_powerset.mp hT_mem
    exact ⟨T, Finset.mem_powerset.mpr (hT_sub.trans (Finset.filter_subset _ _)), hT_sum⟩

theorem isPseudoperfect_iff_excess_mem_subset_sum {n : ℕ} (hab : IsAbundant n) :
    IsPseudoperfect n ↔
      ∃ T ∈ (n.properDivisors.filter (· ≤ excess n)).powerset, ∑ d ∈ T, d = excess n := by
  unfold IsPseudoperfect
  constructor
  · rintro ⟨_, hS⟩
    exact (complement_subset_sum_le_iff hab.1.ne' hab.2.le).mp hS
  · intro hT
    exact ⟨hab.1, (complement_subset_sum_le_iff hab.1.ne' hab.2.le).mpr hT⟩

theorem isWeird_iff_excess_notMem_subset_sum {n : ℕ} (hab : IsAbundant n) :
    IsWeird n ↔
      ¬ ∃ T ∈ (n.properDivisors.filter (· ≤ excess n)).powerset, ∑ d ∈ T, d = excess n := by
  unfold IsWeird
  rw [isPseudoperfect_iff_excess_mem_subset_sum hab]
  exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩

/-- Upward closure of pseudoperfectness: if `0 < n`, `d ∣ n`, and `d` is pseudoperfect,
then `n` is pseudoperfect. (`0 < n` is required since `IsPseudoperfect 0` is false.) -/
theorem IsPseudoperfect.of_dvd {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (hd : IsPseudoperfect d) : IsPseudoperfect n := by
  rcases hd with ⟨hd_pos, S, hS_mem, hS_sum⟩
  have hS_sub : S ⊆ d.properDivisors := Finset.mem_powerset.mp hS_mem
  let k := n / d
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos
  have hkd : k * d = n := Nat.div_mul_cancel hdn
  refine ⟨hn, S.image (k * ·), Finset.mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy_prop := Nat.mem_properDivisors.mp (hS_sub hy)
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [← hkd]
      exact mul_dvd_mul_left k hy_prop.1
    · rw [← hkd]
      exact Nat.mul_lt_mul_of_pos_left hy_prop.2 hk_pos
  · rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hk_pos.ne' hxy)]
    rw [← Finset.mul_sum, hS_sum, hkd]

theorem isPseudoperfect_mul_left {k d : ℕ} (hk : 0 < k) (hd : IsPseudoperfect d) :
    IsPseudoperfect (k * d) :=
  IsPseudoperfect.of_dvd (Nat.mul_pos hk hd.1) (dvd_mul_left d k) hd

theorem isPseudoperfect_mul_right {d k : ℕ} (hk : 0 < k) (hd : IsPseudoperfect d) :
    IsPseudoperfect (d * k) := by
  rw [mul_comm]
  exact isPseudoperfect_mul_left hk hd

/-- Any positive integer with `σ 1 d = 2 * d` (a perfect number) is pseudoperfect,
witnessed by all of `d.properDivisors`. -/
theorem isPseudoperfect_of_sigma_eq_two_mul {d : ℕ} (hd : 0 < d) (hperf : σ 1 d = 2 * d) :
    IsPseudoperfect d := by
  refine ⟨hd, d.properDivisors, Finset.mem_powerset.mpr Subset.rfl, ?_⟩
  have h := sum_properDivisors_add_self hd.ne'
  omega

theorem IsPseudoperfect.of_perfect {d : ℕ} (hd : Nat.Perfect d) : IsPseudoperfect d := by
  refine isPseudoperfect_of_sigma_eq_two_mul hd.2 ?_
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hd.2).mp hd

theorem not_isPseudoperfect_of_dvd_of_isWeird {n d : ℕ} (hw : IsWeird n) (hdn : d ∣ n) :
    ¬ IsPseudoperfect d :=
  fun hpd => hw.2 (IsPseudoperfect.of_dvd hw.1.1 hdn hpd)

theorem not_two_mul_le_sigma_of_isWeird_of_properDivisor {n d : ℕ}
    (hw : IsWeird n) (hd : d ∈ n.properDivisors) (hnw : ¬ IsWeird d) :
    σ 1 d < 2 * d := by
  have hd_pos : 0 < d := Nat.pos_of_mem_properDivisors hd
  have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
  by_contra! hle
  rcases hle.eq_or_lt with h_eq | h_lt
  · exact not_isPseudoperfect_of_dvd_of_isWeird hw hd_dvd
      (isPseudoperfect_of_sigma_eq_two_mul hd_pos h_eq.symm)
  · have hab : IsAbundant d := ⟨hd_pos, h_lt⟩
    have hpp : IsPseudoperfect d := by
      by_contra hnp
      exact hnw ⟨hab, hnp⟩
    exact not_isPseudoperfect_of_dvd_of_isWeird hw hd_dvd hpp

theorem IsPrimitiveWeird.isPrimitiveAbundant {n : ℕ} (h : IsPrimitiveWeird n) :
    IsPrimitiveAbundant n :=
  ⟨h.1.1, fun d hd => not_two_mul_le_sigma_of_isWeird_of_properDivisor h.1 hd (h.2 d hd)⟩

theorem isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant {n : ℕ} :
    IsPrimitiveWeird n ↔ IsWeird n ∧ IsPrimitiveAbundant n := by
  constructor
  · intro h
    exact ⟨h.1, h.isPrimitiveAbundant⟩
  · rintro ⟨hw, hpa⟩
    refine ⟨hw, fun d hd hwd => ?_⟩
    have hlt := hpa.2 d hd
    have hab := hwd.1.2
    omega

theorem IsPrimitiveOddWeird.isOddPrimitiveAbundant {n : ℕ} (h : IsPrimitiveOddWeird n) :
    IsOddPrimitiveAbundant n :=
  ⟨h.1.1, IsPrimitiveWeird.isPrimitiveAbundant ⟨h.1.2, h.2⟩⟩

theorem IsPrimitiveOddWeird.strictly_deficient_properDivisors {n : ℕ}
    (h : IsPrimitiveOddWeird n) : ∀ d ∈ n.properDivisors, σ 1 d < 2 * d :=
  h.isOddPrimitiveAbundant.2.2

/-- If any odd weird number exists, there exists a minimal odd weird number. -/
theorem exists_minimal_oddWeird_of_exists_oddWeird (h : ∃ n, IsOddWeird n) :
    ∃ n, IsOddWeird n ∧ ∀ m, IsOddWeird m → n ≤ m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

/-- Any minimal odd weird number is both primitive odd weird and an odd primitive abundant number (OPAN). -/
theorem minimal_oddWeird_isPrimitive {n : ℕ} (hn : IsOddWeird n)
    (hmin : ∀ m, IsOddWeird m → n ≤ m) :
    IsPrimitiveOddWeird n ∧ IsOddPrimitiveAbundant n := by
  have hprim : IsPrimitiveOddWeird n := by
    refine ⟨hn, fun d hd hwd => ?_⟩
    have hd_prop := Nat.mem_properDivisors.mp hd
    have hd_odd : Odd d := by
      rw [Nat.odd_iff] at *
      by_contra hne
      have h2d : 2 ∣ d := by omega
      have h2n : 2 ∣ n := h2d.trans hd_prop.1
      exact hn.1.not_two_dvd_nat h2n
    have hle := hmin d ⟨hd_odd, hwd⟩
    omega
  exact ⟨hprim, hprim.isOddPrimitiveAbundant⟩

end Omega470
