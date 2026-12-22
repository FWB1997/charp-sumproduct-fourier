module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Hasse–Schmidt Higher Derivatives, Char-2 Frobenius Cocycle, and Ultrametric Similitude

This module formalizes the characteristic-free Hasse–Schmidt calculus on formal power series
and the characteristic-2 Frobenius-twisted cocycle engine underlying Lemma 4.1 and Theorem 1.8:

1. Characteristic-free Hasse–Schmidt higher derivatives `hasseDeriv k` on `PowerSeries R`
   (with zero `1 / k!` denominators), including the full Leibniz rule `hasseDeriv_mul` via
   Vandermonde's identity and power-of-`X` formulas (including char-2 annihilation of `X^(2^r)`).
2. Exact characteristic-free Hasse–Schmidt chain rules for `hasseDeriv 1`, `hasseDeriv 2`,
   and `hasseDeriv 3` under formal power series composition `f.subst g`.
3. In characteristic 2 (`[CharP R 2]`): vanishing of the cross-term in `hasseDeriv 3 (f.subst g)`,
   the Frobenius-twisted cocycle identity `char2_frobenius_cocycle_comp` for
   `frobeniusNonlinearity`, and annihilation of `hasseDeriv 3` on `𝔽₂`-additive power series.
4. Over any ultrametric normed field of characteristic 2 (`[NormedField K] [IsUltrametricDist K]
   [CharP K 2]`), the exact Frobenius-square metric similitude
   `‖derivEval f h₁ - derivEval f h₂‖ = ‖f 3‖ * ‖h₁ - h₂‖ ^ 2`.
-/

@[expose] public section

namespace CharpSumProduct

open scoped PowerSeries

/-! ## Section 1: Hasse–Schmidt Higher Derivatives on `PowerSeries R` -/

section HasseDeriv

variable {R : Type*} [CommRing R]

/-- The `k`-th Hasse–Schmidt higher derivative `D^{(k)}` on formal power series `R⟦X⟧`,
defined directly on coefficients without any factorial denominators:
`coeff n (hasseDeriv k f) = Nat.choose (n + k) k * coeff (n + k) f`. -/
noncomputable def hasseDeriv (k : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (Nat.choose (n + k) k : R) * PowerSeries.coeff (n + k) f

@[simp]
theorem coeff_hasseDeriv (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (hasseDeriv k f) =
      (Nat.choose (n + k) k : R) * PowerSeries.coeff (n + k) f :=
  PowerSeries.coeff_mk n _

@[simp]
theorem hasseDeriv_zero (f : PowerSeries R) : hasseDeriv 0 f = f := by
  ext n
  simp

theorem hasseDeriv_one (f : PowerSeries R) :
    hasseDeriv 1 f = PowerSeries.derivative f := by
  ext n
  rw [coeff_hasseDeriv, PowerSeries.coeff_derivative, Nat.choose_one_right, mul_comm]
  norm_cast

@[simp]
theorem hasseDeriv_zero_right (k : ℕ) : hasseDeriv k (0 : PowerSeries R) = 0 := by
  ext n
  simp

theorem hasseDeriv_C (k : ℕ) (r : R) :
    hasseDeriv k (PowerSeries.C r) = if k = 0 then PowerSeries.C r else 0 := by
  split_ifs with hk
  · subst hk; exact hasseDeriv_zero _
  · ext n
    rw [coeff_hasseDeriv, PowerSeries.coeff_C, ite_eq_right (by omega), mul_zero, map_zero]

theorem hasseDeriv_C_of_pos {k : ℕ} (hk : 0 < k) (r : R) :
    hasseDeriv k (PowerSeries.C r) = 0 := by
  rw [hasseDeriv_C, ite_eq_right (Nat.ne_of_gt hk)]

theorem hasseDeriv_add (k : ℕ) (f g : PowerSeries R) :
    hasseDeriv k (f + g) = hasseDeriv k f + hasseDeriv k g := by
  ext n
  simp [mul_add]

theorem hasseDeriv_neg (k : ℕ) (f : PowerSeries R) :
    hasseDeriv k (-f) = -hasseDeriv k f := by
  ext n
  simp

theorem hasseDeriv_sub (k : ℕ) (f g : PowerSeries R) :
    hasseDeriv k (f - g) = hasseDeriv k f - hasseDeriv k g := by
  ext n
  simp [mul_sub]

theorem hasseDeriv_smul (k : ℕ) (r : R) (f : PowerSeries R) :
    hasseDeriv k (r • f) = r • hasseDeriv k f := by
  ext n
  simp only [coeff_hasseDeriv, map_smul, smul_eq_mul]
  ring

theorem hasseDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → PowerSeries R) :
    hasseDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, hasseDeriv k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, hasseDeriv_add, ih]

/-- Characteristic-free Leibniz rule for Hasse–Schmidt higher derivatives, proved via
Vandermonde's identity `Nat.add_choose_eq`. -/
theorem hasseDeriv_mul (k : ℕ) (f g : PowerSeries R) :
    hasseDeriv k (f * g) =
      ∑ i ∈ Finset.range (k + 1), hasseDeriv i f * hasseDeriv (k - i) g := by
  ext n
  rw [coeff_hasseDeriv, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  simp_rw [PowerSeries.coeff_mul, coeff_hasseDeriv]
  have hlhs :
      ∑ p ∈ Finset.antidiagonal (n + k),
        ((n + k).choose k : R) * (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) =
      ∑ i ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal (n + k),
        ((p.1.choose i : R) * (p.2.choose (k - i) : R)) *
          (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_eq : p.1 + p.2 = n + k := Finset.mem_antidiagonal.mp hp
    rw [← Finset.sum_mul, ← hp_eq, Nat.add_choose_eq p.1 p.2 k,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rfl
  rw [hlhs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfilt :
      ∑ p ∈ Finset.antidiagonal (n + k),
        ((p.1.choose i : R) * (p.2.choose (k - i) : R)) *
          (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) =
      ∑ p ∈ (Finset.antidiagonal (n + k)).filter (fun p => i ≤ p.1 ∧ k - i ≤ p.2),
        ((p.1.choose i : R) * (p.2.choose (k - i) : R)) *
          (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) := by
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    constructor
    · by_contra hlt
      have h0 : p.1.choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
      exact hne (by simp [h0])
    · by_contra hlt
      have h0 : p.2.choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
      exact hne (by simp [h0])
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun q => (q.1 + i, q.2 + (k - i)))
    (fun p => (p.1 - i, p.2 - (k - i))) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    have hq_eq : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
    exact ⟨by omega, by omega, by omega⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [Finset.mem_antidiagonal]
    omega
  · intro q _
    ext <;> dsimp <;> omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    ext <;> dsimp <;> omega
  · intro q _
    dsimp
    ring

theorem hasseDeriv_X_pow (k m : ℕ) :
    hasseDeriv k (PowerSeries.X ^ m : PowerSeries R) =
      PowerSeries.C (m.choose k : R) * PowerSeries.X ^ (m - k) := by
  ext n
  rw [coeff_hasseDeriv, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow]
  by_cases hkm : k ≤ m
  · split_ifs with h1 h2 h2
    · rw [h1, mul_one]
    · omega
    · omega
    · rw [mul_zero]
  · have hch : m.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)
    split_ifs with h1 h2 h2
    · omega
    · omega
    · simp [hch]
    · simp

@[simp]
theorem hasseDeriv_one_X : hasseDeriv 1 (PowerSeries.X : PowerSeries R) = 1 := by
  simpa using hasseDeriv_X_pow (R := R) 1 1

@[simp]
theorem hasseDeriv_two_X : hasseDeriv 2 (PowerSeries.X : PowerSeries R) = 0 := by
  have h : Nat.choose 1 2 = 0 := by decide
  simpa [h] using hasseDeriv_X_pow (R := R) 2 1

@[simp]
theorem hasseDeriv_three_X : hasseDeriv 3 (PowerSeries.X : PowerSeries R) = 0 := by
  have h : Nat.choose 1 3 = 0 := by decide
  simpa [h] using hasseDeriv_X_pow (R := R) 3 1

@[simp]
theorem hasseDeriv_two_X_sq : hasseDeriv 2 (PowerSeries.X ^ 2 : PowerSeries R) = 1 := by
  simpa using hasseDeriv_X_pow (R := R) 2 2

@[simp]
theorem hasseDeriv_three_X_cube : hasseDeriv 3 (PowerSeries.X ^ 3 : PowerSeries R) = 1 := by
  simpa using hasseDeriv_X_pow (R := R) 3 3

/-- In characteristic 2, `2 ∣ Nat.choose (2 ^ r) 3` for every `r : ℕ`. -/
lemma even_choose_three_two_pow (r : ℕ) : 2 ∣ (2 ^ r).choose 3 := by
  rcases r with _ | _ | r
  · decide
  · decide
  · have h6 : (2 ^ (r + 2)).choose 3 * 6 =
        2 ^ (r + 2) * (2 ^ (r + 2) - 1) * (2 ^ (r + 2) - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 ^ (r + 2)) 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
      linarith
    have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
    have hge : 2 ≤ 2 ^ (r + 2) := by
      rw [hpow]
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hsub : 2 ^ (r + 2) - 2 = 2 * (2 * 2 ^ r - 1) := by omega
    have h8 : 8 ∣ (2 ^ (r + 2)).choose 3 * 6 := by
      rw [h6, hsub, hpow]
      refine ⟨2 ^ r * (4 * 2 ^ r - 1) * (2 * 2 ^ r - 1), ?_⟩
      ring
    obtain ⟨t, ht⟩ := h8
    change 2 ∣ (2 ^ (r + 2)).choose 3
    exact ⟨2 * t - (2 ^ (r + 2)).choose 3, by omega⟩

theorem char2_hasseDeriv_one_X_pow_two_mul [CharP R 2] (m : ℕ) :
    hasseDeriv 1 (PowerSeries.X ^ (2 * m) : PowerSeries R) = 0 := by
  rw [hasseDeriv_X_pow, Nat.choose_one_right, Nat.cast_mul, CharP.cast_eq_zero R 2, zero_mul,
    map_zero, zero_mul]

theorem char2_hasseDeriv_three_X_pow_two_pow [CharP R 2] (r : ℕ) :
    hasseDeriv 3 (PowerSeries.X ^ (2 ^ r) : PowerSeries R) = 0 := by
  rw [hasseDeriv_X_pow]
  obtain ⟨c, hc⟩ := even_choose_three_two_pow r
  rw [hc, Nat.cast_mul, CharP.cast_eq_zero R 2, zero_mul, map_zero, zero_mul]

end HasseDeriv

/-! ## Section 2: Characteristic-Free Hasse–Schmidt Chain Rules (`D^{(1)}`, `D^{(2)}`, `D^{(3)}`) -/

section ChainRules

variable {R : Type*} [CommRing R]

private lemma subst_zero_left {g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    (0 : PowerSeries R).subst g = 0 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_zero]

private lemma hasseDeriv_chain_123_coe (p : Polynomial R) {g : PowerSeries R}
    (hg : PowerSeries.HasSubst g) :
    hasseDeriv 1 ((p : PowerSeries R).subst g) =
        (hasseDeriv 1 (p : PowerSeries R)).subst g * hasseDeriv 1 g ∧
    hasseDeriv 2 ((p : PowerSeries R).subst g) =
        (hasseDeriv 1 (p : PowerSeries R)).subst g * hasseDeriv 2 g +
          (hasseDeriv 2 (p : PowerSeries R)).subst g * (hasseDeriv 1 g) ^ 2 ∧
    hasseDeriv 3 ((p : PowerSeries R).subst g) =
        (hasseDeriv 1 (p : PowerSeries R)).subst g * hasseDeriv 3 g +
          2 * (hasseDeriv 2 (p : PowerSeries R)).subst g * hasseDeriv 1 g * hasseDeriv 2 g +
          (hasseDeriv 3 (p : PowerSeries R)).subst g * (hasseDeriv 1 g) ^ 3 := by
  induction p using Polynomial.induction_on with
  | C a =>
    have hCa : (PowerSeries.C a).subst g = PowerSeries.C a := PowerSeries.subst_C a
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Polynomial.coe_C, hCa, hasseDeriv_C_of_pos, subst_zero_left hg]
  | add p q hp hq =>
    rcases hp with ⟨hp1, hp2, hp3⟩
    rcases hq with ⟨hq1, hq2, hq3⟩
    simp only [Polynomial.coe_add, PowerSeries.subst_add hg, hasseDeriv_add, hp1, hp2, hp3,
      hq1, hq2, hq3]
    refine ⟨by ring, by ring, by ring⟩
  | monomial n a hn =>
    rcases hn with ⟨hp1, hp2, hp3⟩
    have hX : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial R) : PowerSeries R) =
        ((Polynomial.C a * Polynomial.X ^ n : Polynomial R) : PowerSeries R) * PowerSeries.X := by
      simp [pow_succ, mul_assoc]
    rw [hX]
    set P : PowerSeries R := ((Polynomial.C a * Polynomial.X ^ n : Polynomial R) : PowerSeries R)
    have hmul1 : hasseDeriv 1 (P * PowerSeries.X) =
        P + hasseDeriv 1 P * PowerSeries.X := by
      rw [hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero, hasseDeriv_one_X]
    have hmul2 : hasseDeriv 2 (P * PowerSeries.X) =
        hasseDeriv 1 P + hasseDeriv 2 P * PowerSeries.X := by
      rw [hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero, hasseDeriv_one_X, hasseDeriv_two_X]
    have hmul3 : hasseDeriv 3 (P * PowerSeries.X) =
        hasseDeriv 2 P + hasseDeriv 3 P * PowerSeries.X := by
      rw [hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero, hasseDeriv_one_X, hasseDeriv_two_X,
        hasseDeriv_three_X]
    have hsub1 : hasseDeriv 1 ((P * PowerSeries.X).subst g) =
        P.subst g * hasseDeriv 1 g + hasseDeriv 1 (P.subst g) * g := by
      rw [PowerSeries.subst_mul hg, PowerSeries.subst_X hg, hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero]
    have hsub2 : hasseDeriv 2 ((P * PowerSeries.X).subst g) =
        P.subst g * hasseDeriv 2 g + hasseDeriv 1 (P.subst g) * hasseDeriv 1 g +
          hasseDeriv 2 (P.subst g) * g := by
      rw [PowerSeries.subst_mul hg, PowerSeries.subst_X hg, hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero, add_assoc]
    have hsub3 : hasseDeriv 3 ((P * PowerSeries.X).subst g) =
        P.subst g * hasseDeriv 3 g + hasseDeriv 1 (P.subst g) * hasseDeriv 2 g +
          hasseDeriv 2 (P.subst g) * hasseDeriv 1 g + hasseDeriv 3 (P.subst g) * g := by
      rw [PowerSeries.subst_mul hg, PowerSeries.subst_X hg, hasseDeriv_mul]
      simp [Finset.sum_range_succ, hasseDeriv_zero, add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsub1, hmul1, PowerSeries.subst_add hg, PowerSeries.subst_mul hg,
        PowerSeries.subst_X hg, hp1]
      ring
    · rw [hsub2, hmul1, hmul2, PowerSeries.subst_add hg, PowerSeries.subst_add hg,
        PowerSeries.subst_mul hg, PowerSeries.subst_mul hg, PowerSeries.subst_X hg,
        hp1, hp2]
      ring
    · rw [hsub3, hmul1, hmul2, hmul3, PowerSeries.subst_add hg, PowerSeries.subst_add hg,
        PowerSeries.subst_add hg, PowerSeries.subst_mul hg, PowerSeries.subst_mul hg,
        PowerSeries.subst_mul hg, PowerSeries.subst_X hg, hp1, hp2, hp3]
      ring

private lemma coeff_mul_congr_left {n : ℕ} {A B C : PowerSeries R}
    (h : ∀ i ≤ n, PowerSeries.coeff i A = PowerSeries.coeff i B) :
    PowerSeries.coeff n (A * C) = PowerSeries.coeff n (B * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p.1 ≤ n := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [h p.1 hp1]

private lemma coeff_subst_trunc_eq {f g : PowerSeries R} (hg : PowerSeries.HasSubst g)
    {n m k : ℕ} (hm : ∀ d ≥ m, ∀ n' ≤ n + k, PowerSeries.coeff n' (g ^ d) = 0)
    {r : ℕ} (hr : r ≤ n + k) :
    PowerSeries.coeff r (f.subst g) =
      PowerSeries.coeff r (((PowerSeries.trunc (m + k) f : Polynomial R) : PowerSeries R).subst g) := by
  rw [PowerSeries.coeff_subst' hg, PowerSeries.coeff_subst' hg]
  refine finsum_congr fun d => ?_
  obtain hd | hd := lt_or_ge d m
  · rw [PowerSeries.coeff_coe_trunc_of_lt (by omega)]
  · simp [hm d hd r hr]

private lemma coeff_subst_hasseDeriv_trunc_eq {f g : PowerSeries R} (hg : PowerSeries.HasSubst g)
    {n m k j : ℕ} (hj : j ≤ k)
    (hm : ∀ d ≥ m, ∀ n' ≤ n + k, PowerSeries.coeff n' (g ^ d) = 0) :
    ∀ i ≤ n,
      PowerSeries.coeff i ((hasseDeriv j f).subst g) =
        PowerSeries.coeff i
          ((hasseDeriv j ((PowerSeries.trunc (m + k) f : Polynomial R) : PowerSeries R)).subst g) := by
  intro i hi
  rw [PowerSeries.coeff_subst' hg, PowerSeries.coeff_subst' hg]
  refine finsum_congr fun d => ?_
  obtain hd | hd := lt_or_ge d m
  · rw [coeff_hasseDeriv, coeff_hasseDeriv, PowerSeries.coeff_coe_trunc_of_lt (by omega)]
  · simp [hm d hd i (by omega)]

/-- First-order Hasse–Schmidt chain rule `D^{(1)}(f ∘ g) = (D^{(1)} f ∘ g) · D^{(1)} g`. -/
theorem hasseDeriv_one_subst {f g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    hasseDeriv 1 (f.subst g) = (hasseDeriv 1 f).subst g * hasseDeriv 1 g := by
  rw [hasseDeriv_one, hasseDeriv_one, hasseDeriv_one, PowerSeries.derivative_subst hg]

/-- Second-order characteristic-free Hasse–Schmidt chain rule:
`D^{(2)}(f ∘ g) = (D^{(1)} f ∘ g) · D^{(2)} g + (D^{(2)} f ∘ g) · (D^{(1)} g)^2`. -/
theorem hasseDeriv_two_subst {f g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    hasseDeriv 2 (f.subst g) =
      (hasseDeriv 1 f).subst g * hasseDeriv 2 g +
      (hasseDeriv 2 f).subst g * (hasseDeriv 1 g) ^ 2 := by
  ext n
  obtain ⟨m, hm⟩ := (hg.eventually_coeff_pow_eq_zero (n + 2)).exists_forall_of_atTop
  set p : Polynomial R := PowerSeries.trunc (m + 2) f
  have hL : PowerSeries.coeff n (hasseDeriv 2 (f.subst g)) =
      PowerSeries.coeff n (hasseDeriv 2 ((p : PowerSeries R).subst g)) := by
    rw [coeff_hasseDeriv, coeff_hasseDeriv, coeff_subst_trunc_eq hg hm le_rfl]
  rw [hL, (hasseDeriv_chain_123_coe p hg).2.1, map_add, map_add]
  congr 1
  · exact (coeff_mul_congr_left (coeff_subst_hasseDeriv_trunc_eq hg (by omega) hm)).symm
  · exact (coeff_mul_congr_left (coeff_subst_hasseDeriv_trunc_eq hg le_rfl hm)).symm

/-- Third-order characteristic-free Hasse–Schmidt chain rule:
`D^{(3)}(f ∘ g) = (D^{(1)} f ∘ g) · D^{(3)} g + 2 · (D^{(2)} f ∘ g) · D^{(1)} g · D^{(2)} g
  + (D^{(3)} f ∘ g) · (D^{(1)} g)^3`. -/
theorem hasseDeriv_three_subst {f g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    hasseDeriv 3 (f.subst g) =
      (hasseDeriv 1 f).subst g * hasseDeriv 3 g +
      2 * (hasseDeriv 2 f).subst g * hasseDeriv 1 g * hasseDeriv 2 g +
      (hasseDeriv 3 f).subst g * (hasseDeriv 1 g) ^ 3 := by
  ext n
  obtain ⟨m, hm⟩ := (hg.eventually_coeff_pow_eq_zero (n + 3)).exists_forall_of_atTop
  set p : Polynomial R := PowerSeries.trunc (m + 3) f
  have hL : PowerSeries.coeff n (hasseDeriv 3 (f.subst g)) =
      PowerSeries.coeff n (hasseDeriv 3 ((p : PowerSeries R).subst g)) := by
    rw [coeff_hasseDeriv, coeff_hasseDeriv, coeff_subst_trunc_eq hg hm le_rfl]
  rw [hL, (hasseDeriv_chain_123_coe p hg).2.2, map_add, map_add, map_add, map_add]
  congr 1
  · congr 1
    · exact (coeff_mul_congr_left (coeff_subst_hasseDeriv_trunc_eq hg (by omega) hm)).symm
    · have h2 :
          2 * (hasseDeriv 2 (p : PowerSeries R)).subst g * hasseDeriv 1 g * hasseDeriv 2 g =
            (hasseDeriv 2 (p : PowerSeries R)).subst g * (2 * hasseDeriv 1 g * hasseDeriv 2 g) := by
        ring
      have h2' :
          2 * (hasseDeriv 2 f).subst g * hasseDeriv 1 g * hasseDeriv 2 g =
            (hasseDeriv 2 f).subst g * (2 * hasseDeriv 1 g * hasseDeriv 2 g) := by
        ring
      rw [h2, h2']
      exact (coeff_mul_congr_left (coeff_subst_hasseDeriv_trunc_eq hg (by omega) hm)).symm
  · exact (coeff_mul_congr_left (coeff_subst_hasseDeriv_trunc_eq hg le_rfl hm)).symm

theorem isUnit_hasseDeriv_one_subst {f g : PowerSeries R} (hg : PowerSeries.HasSubst g)
    (hf : IsUnit (hasseDeriv 1 f)) (hgu : IsUnit (hasseDeriv 1 g)) :
    IsUnit (hasseDeriv 1 (f.subst g)) := by
  rw [hasseDeriv_one_subst hg]
  have h1 : IsUnit ((hasseDeriv 1 f).subst g) := by
    rw [← PowerSeries.coe_substAlgHom hg]
    exact hf.map (PowerSeries.substAlgHom hg)
  exact h1.mul hgu

end ChainRules

/-! ## Section 3: Char-2 Frobenius-Twisted Cocycle Identity & Additive-Series Annihilation -/

section Char2Cocycle

variable {R : Type*} [CommRing R] [CharP R 2]

/-- In characteristic 2, the cross-term `2 * (D^{(2)} f ∘ g) * D^{(1)} g * D^{(2)} g` vanishes
identically in the third-order Hasse–Schmidt chain rule. -/
theorem char2_hasseDeriv_three_subst {f g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    hasseDeriv 3 (f.subst g) =
      (hasseDeriv 1 f).subst g * hasseDeriv 3 g +
      (hasseDeriv 3 f).subst g * (hasseDeriv 1 g) ^ 3 := by
  have h2 : (2 : PowerSeries R) = 0 := by
    rw [← Nat.cast_two, ← map_natCast PowerSeries.C, CharP.cast_eq_zero R 2, map_zero]
  rw [hasseDeriv_three_subst hg, h2, zero_mul, zero_mul, zero_mul, add_zero]

/-- The char-2 Frobenius nonlinearity invariant `N(f) := D^{(3)} f / D^{(1)} f` for a power series
`f` with unit formal derivative `D^{(1)} f`. -/
noncomputable def frobeniusNonlinearity (f : PowerSeries R)
    (hf : IsUnit (hasseDeriv 1 f)) : PowerSeries R :=
  hasseDeriv 3 f * ↑(hf.unit⁻¹)

/-- Char-2 Frobenius-twisted cocycle identity under composition:
`N(f ∘ g) = N(g) + (N(f) ∘ g) · (D^{(1)} g)^2`. -/
theorem char2_frobenius_cocycle_comp {f g : PowerSeries R} (hg : PowerSeries.HasSubst g)
    (hf : IsUnit (hasseDeriv 1 f)) (hgu : IsUnit (hasseDeriv 1 g))
    (hfg : IsUnit (hasseDeriv 1 (f.subst g)) := isUnit_hasseDeriv_one_subst hg hf hgu) :
    frobeniusNonlinearity (f.subst g) hfg =
      frobeniusNonlinearity g hgu +
        (frobeniusNonlinearity f hf).subst g * (hasseDeriv 1 g) ^ 2 := by
  apply hfg.mul_left_cancel
  have hfg_inv : hasseDeriv 1 (f.subst g) * ↑(hfg.unit⁻¹) = 1 := by
    calc
      hasseDeriv 1 (f.subst g) * ↑(hfg.unit⁻¹)
        = (hfg.unit : PowerSeries R) * ↑(hfg.unit⁻¹) := by rw [hfg.unit_spec]
      _ = 1 := hfg.unit.mul_inv
  have hf_inv : hasseDeriv 1 f * ↑(hf.unit⁻¹) = 1 := by
    calc
      hasseDeriv 1 f * ↑(hf.unit⁻¹)
        = (hf.unit : PowerSeries R) * ↑(hf.unit⁻¹) := by rw [hf.unit_spec]
      _ = 1 := hf.unit.mul_inv
  have hgu_inv : hasseDeriv 1 g * ↑(hgu.unit⁻¹) = 1 := by
    calc
      hasseDeriv 1 g * ↑(hgu.unit⁻¹)
        = (hgu.unit : PowerSeries R) * ↑(hgu.unit⁻¹) := by rw [hgu.unit_spec]
      _ = 1 := hgu.unit.mul_inv
  have hsub_inv : (hasseDeriv 1 f).subst g * (↑(hf.unit⁻¹) : PowerSeries R).subst g = 1 := by
    rw [← PowerSeries.subst_mul hg, hf_inv, ← PowerSeries.coe_substAlgHom hg, map_one]
  unfold frobeniusNonlinearity
  calc
    hasseDeriv 1 (f.subst g) * (hasseDeriv 3 (f.subst g) * ↑(hfg.unit⁻¹))
      = hasseDeriv 3 (f.subst g) * (hasseDeriv 1 (f.subst g) * ↑(hfg.unit⁻¹)) := by ring
    _ = hasseDeriv 3 (f.subst g) := by rw [hfg_inv, mul_one]
    _ = (hasseDeriv 1 f).subst g * hasseDeriv 3 g +
          (hasseDeriv 3 f).subst g * (hasseDeriv 1 g) ^ 3 :=
        char2_hasseDeriv_three_subst hg
    _ = (hasseDeriv 1 f).subst g * hasseDeriv 3 g * (hasseDeriv 1 g * ↑(hgu.unit⁻¹)) +
          (hasseDeriv 3 f).subst g *
            ((hasseDeriv 1 f).subst g * (↑(hf.unit⁻¹) : PowerSeries R).subst g) *
            (hasseDeriv 1 g) ^ 3 := by
        rw [hgu_inv, hsub_inv, mul_one, mul_one]
    _ = ((hasseDeriv 1 f).subst g * hasseDeriv 1 g) *
          (hasseDeriv 3 g * ↑(hgu.unit⁻¹) +
            ((hasseDeriv 3 f).subst g * (↑(hf.unit⁻¹) : PowerSeries R).subst g) *
              (hasseDeriv 1 g) ^ 2) := by
        ring
    _ = hasseDeriv 1 (f.subst g) *
          (hasseDeriv 3 g * ↑(hgu.unit⁻¹) +
            (hasseDeriv 3 f * ↑(hf.unit⁻¹)).subst g * (hasseDeriv 1 g) ^ 2) := by
        rw [← hasseDeriv_one_subst hg, ← PowerSeries.subst_mul hg]

/-- In characteristic 2, `D^{(1)}(D^{(1)} f) = 0` identically for every formal power series `f`. -/
theorem char2_hasseDeriv_one_hasseDeriv_one (f : PowerSeries R) :
    hasseDeriv 1 (hasseDeriv 1 f) = 0 := by
  ext n
  rw [coeff_hasseDeriv, coeff_hasseDeriv, map_zero, Nat.choose_one_right, Nat.choose_one_right]
  have heven : 2 ∣ (n + 1) * (n + 2) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  rcases heven with ⟨c, hc⟩
  have hcast : ((n + 1 : ℕ) : R) * ((n + 1 + 1 : ℕ) : R) = 0 := by
    rw [← Nat.cast_mul]
    have hmul : (n + 1) * (n + 1 + 1) = 2 * c := by omega
    rw [hmul, Nat.cast_mul, CharP.cast_eq_zero R 2, zero_mul]
  calc
    ((n + 1 : ℕ) : R) * (((n + 1 + 1 : ℕ) : R) * PowerSeries.coeff (n + 1 + 1) f)
      = (((n + 1 : ℕ) : R) * ((n + 1 + 1 : ℕ) : R)) * PowerSeries.coeff (n + 1 + 1) f := by ring
    _ = 0 := by rw [hcast, zero_mul]

/-- In characteristic 2, `D^{(2)}(D^{(1)} f) = D^{(3)} f` identically for every power series `f`. -/
theorem char2_hasseDeriv_two_hasseDeriv_one (f : PowerSeries R) :
    hasseDeriv 2 (hasseDeriv 1 f) = hasseDeriv 3 f := by
  ext n
  rw [coeff_hasseDeriv, coeff_hasseDeriv, coeff_hasseDeriv, Nat.choose_one_right]
  have hcomb : (n + 2).choose 2 * (n + 3) = 3 * (n + 3).choose 3 := by
    have h1 : (n + 3) * (n + 2).choose 2 = (n + 3).choose 3 * 3 := by
      simpa using (Nat.add_one_mul_choose_eq (n + 2) 2)
    linarith
  have h3 : (3 : R) = 1 := by
    have h2 : (2 : R) = 0 := by
      simpa using (CharP.cast_eq_zero R 2)
    calc
      (3 : R) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  have hcast : (((n + 2).choose 2 : ℕ) : R) * ((n + 2 + 1 : ℕ) : R) =
      (((n + 3).choose 3 : ℕ) : R) := by
    have hEq : (n + 2).choose 2 * (n + 2 + 1) = 3 * (n + 3).choose 3 := hcomb
    rw [← Nat.cast_mul, hEq, Nat.cast_mul, Nat.cast_ofNat, h3, one_mul]
  have hidx : n + 2 + 1 = n + 3 := by omega
  calc
    (((n + 2).choose 2 : ℕ) : R) * (((n + 2 + 1 : ℕ) : R) * PowerSeries.coeff (n + 2 + 1) f)
      = ((((n + 2).choose 2 : ℕ) : R) * ((n + 2 + 1 : ℕ) : R)) * PowerSeries.coeff (n + 3) f := by
          rw [hidx]; ring
    _ = (((n + 3).choose 3 : ℕ) : R) * PowerSeries.coeff (n + 3) f := by rw [hcast]

/-- Lemma 4.1(d), Part 1: In characteristic 2, the derivative ratio `Q = D^{(1)} g₁ / D^{(1)} g₂`
has vanishing first derivative `D^{(1)} Q = 0`. -/
theorem char2_hasseDeriv_one_ratio_eq_zero {g₁ g₂ : PowerSeries R}
    (hg₂ : IsUnit (hasseDeriv 1 g₂)) :
    hasseDeriv 1 (hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R)) = 0 := by
  set Q : PowerSeries R := hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R)
  have hQh : Q * hasseDeriv 1 g₂ = hasseDeriv 1 g₁ := by
    calc
      hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R) * hasseDeriv 1 g₂
        = hasseDeriv 1 g₁ * ((↑(hg₂.unit⁻¹) : PowerSeries R) * (hg₂.unit : PowerSeries R)) := by
            rw [hg₂.unit_spec]; ring
      _ = hasseDeriv 1 g₁ := by rw [hg₂.unit.inv_mul, mul_one]
  have h1 := congrArg (hasseDeriv 1) hQh
  rw [hasseDeriv_mul, Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_zero,
    hasseDeriv_zero, char2_hasseDeriv_one_hasseDeriv_one, char2_hasseDeriv_one_hasseDeriv_one,
    mul_zero, zero_add] at h1
  exact hg₂.mul_right_cancel (h1.trans (zero_mul _).symm)

/-- Lemma 4.1(d), Part 2 (Exact Logarithmic Hasse–Schmidt Ratio Identity in Characteristic 2):
For `Q = D^{(1)} g₁ / D^{(1)} g₂`, `D^{(2)} Q / Q = Ñ(g₁) - Ñ(g₂)`. -/
theorem char2_log_ratio_hasse_deriv {g₁ g₂ : PowerSeries R}
    (hg₁ : IsUnit (hasseDeriv 1 g₁)) (hg₂ : IsUnit (hasseDeriv 1 g₂)) :
    hasseDeriv 2 (hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R)) *
        (hasseDeriv 1 g₂ * (↑(hg₁.unit⁻¹) : PowerSeries R)) =
      frobeniusNonlinearity g₁ hg₁ - frobeniusNonlinearity g₂ hg₂ := by
  set Q : PowerSeries R := hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R)
  have hQh : Q * hasseDeriv 1 g₂ = hasseDeriv 1 g₁ := by
    calc
      hasseDeriv 1 g₁ * (↑(hg₂.unit⁻¹) : PowerSeries R) * hasseDeriv 1 g₂
        = hasseDeriv 1 g₁ * ((↑(hg₂.unit⁻¹) : PowerSeries R) * (hg₂.unit : PowerSeries R)) := by
            rw [hg₂.unit_spec]; ring
      _ = hasseDeriv 1 g₁ := by rw [hg₂.unit.inv_mul, mul_one]
  have h2 := congrArg (hasseDeriv 2) hQh
  rw [hasseDeriv_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hasseDeriv_zero, hasseDeriv_zero, char2_hasseDeriv_one_hasseDeriv_one,
    char2_hasseDeriv_two_hasseDeriv_one, char2_hasseDeriv_two_hasseDeriv_one,
    mul_zero, add_zero] at h2
  have hQ2 : hasseDeriv 2 Q * hasseDeriv 1 g₂ =
      hasseDeriv 3 g₁ - Q * hasseDeriv 3 g₂ := eq_sub_of_add_eq' h2
  have h1_inv : hasseDeriv 1 g₁ * (↑(hg₁.unit⁻¹) : PowerSeries R) = 1 := by
    calc
      hasseDeriv 1 g₁ * (↑(hg₁.unit⁻¹) : PowerSeries R)
        = (hg₁.unit : PowerSeries R) * (↑(hg₁.unit⁻¹) : PowerSeries R) := by rw [hg₁.unit_spec]
      _ = 1 := hg₁.unit.mul_inv
  unfold frobeniusNonlinearity
  calc
    hasseDeriv 2 Q * (hasseDeriv 1 g₂ * (↑(hg₁.unit⁻¹) : PowerSeries R))
      = (hasseDeriv 2 Q * hasseDeriv 1 g₂) * (↑(hg₁.unit⁻¹) : PowerSeries R) := by ring
    _ = (hasseDeriv 3 g₁ - Q * hasseDeriv 3 g₂) * (↑(hg₁.unit⁻¹) : PowerSeries R) := by rw [hQ2]
    _ = hasseDeriv 3 g₁ * (↑(hg₁.unit⁻¹) : PowerSeries R) -
          (hasseDeriv 1 g₁ * (↑(hg₁.unit⁻¹) : PowerSeries R)) *
            (hasseDeriv 3 g₂ * (↑(hg₂.unit⁻¹) : PowerSeries R)) := by
            simp only [Q]; ring
    _ = hasseDeriv 3 g₁ * (↑(hg₁.unit⁻¹) : PowerSeries R) -
          hasseDeriv 3 g₂ * (↑(hg₂.unit⁻¹) : PowerSeries R) := by
            rw [h1_inv, one_mul]

/-- Any `𝔽₂`-additive power series (supported on powers of `2`) has vanishing `D^{(3)}`. -/
theorem char2_additive_series_hasseDeriv_three_eq_zero {f : PowerSeries R}
    (hadd : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ k, n = 2 ^ k) :
    hasseDeriv 3 f = 0 := by
  ext n
  rw [coeff_hasseDeriv, map_zero]
  by_cases h0 : PowerSeries.coeff (n + 3) f = 0
  · rw [h0, mul_zero]
  · obtain ⟨r, hr⟩ := hadd (n + 3) h0
    obtain ⟨c, hc⟩ := even_choose_three_two_pow r
    rw [hr, hc, Nat.cast_mul, CharP.cast_eq_zero R 2, zero_mul, zero_mul]

/-- Any `𝔽₂`-additive power series (supported on powers of `2`) has constant formal derivative
`D^{(1)} f = C (coeff 1 f)`. -/
theorem char2_additive_series_hasseDeriv_one_eq_C {f : PowerSeries R}
    (hadd : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ k, n = 2 ^ k) :
    hasseDeriv 1 f = PowerSeries.C (PowerSeries.coeff 1 f) := by
  ext n
  rw [coeff_hasseDeriv, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n)]
    by_cases h0 : PowerSeries.coeff (n + 1 + 1) f = 0
    · rw [h0, mul_zero]
    · obtain ⟨r, hr⟩ := hadd (n + 1 + 1) h0
      cases r with
      | zero => omega
      | succ r =>
        rw [Nat.choose_one_right, hr, pow_succ', Nat.cast_mul, CharP.cast_eq_zero R 2,
          zero_mul, zero_mul]

theorem char2_additive_series_hasseDeriv_three_and_one {f : PowerSeries R}
    (hadd : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ k, n = 2 ^ k) :
    hasseDeriv 3 f = 0 ∧ hasseDeriv 1 f = PowerSeries.C (PowerSeries.coeff 1 f) :=
  ⟨char2_additive_series_hasseDeriv_three_eq_zero hadd,
    char2_additive_series_hasseDeriv_one_eq_C hadd⟩

theorem char2_additive_series_frobeniusNonlinearity_eq_zero {f : PowerSeries R}
    (hadd : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ k, n = 2 ^ k)
    (hf : IsUnit (hasseDeriv 1 f)) :
    frobeniusNonlinearity f hf = 0 := by
  unfold frobeniusNonlinearity
  rw [char2_additive_series_hasseDeriv_three_eq_zero hadd, zero_mul]

end Char2Cocycle

/-! ## Section 4: Ultrametric Char-2 Exact Frobenius-Square Metric Similitude -/

section UltrametricChar2Similitude

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K 2]

/-- Evaluation of the formal derivative of a power series `f : ℕ → K` in characteristic 2,
where all even-degree terms vanish mod 2: `derivEval f h = ∑' k, f (2k + 1) * h^(2k)`. -/
noncomputable def derivEval (f : ℕ → K) (h : K) : K :=
  ∑' k : ℕ, f (2 * k + 1) * h ^ (2 * k)

omit [IsUltrametricDist K] in
private lemma char2_sq_sub_sq (a b : K) : a ^ 2 - b ^ 2 = (a - b) ^ 2 := by
  have h2 : (2 : K) = 0 := by
    rw [← Nat.cast_two, CharP.cast_eq_zero K 2]
  have hneg : ∀ x : K, -x = x := fun x => by
    have hx : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr hx
  calc
    a ^ 2 - b ^ 2 = a ^ 2 + (-b ^ 2) := sub_eq_add_neg _ _
    _ = a ^ 2 + b ^ 2 := by rw [hneg]
    _ = a ^ 2 - 2 * a * b + b ^ 2 := by rw [h2, zero_mul, zero_mul, sub_zero]
    _ = (a - b) ^ 2 := by ring

omit [IsUltrametricDist K] in
private lemma char2_pow_two_mul_sub (a b : K) (k : ℕ) :
    a ^ (2 * k) - b ^ (2 * k) =
      (a - b) ^ 2 * ∑ j ∈ Finset.range k, (a ^ 2) ^ j * (b ^ 2) ^ (k - 1 - j) := by
  rw [pow_mul, pow_mul, ← char2_sq_sub_sq, mul_comm]
  exact (geom_sum₂_mul (a ^ 2) (b ^ 2) k).symm

private lemma norm_char2_pow_two_mul_sub_le (a b : K) {s : ℝ} (hs : 0 ≤ s)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ‖a ^ (2 * k) - b ^ (2 * k)‖ ≤ s ^ (2 * k - 2) * ‖a - b‖ ^ 2 := by
  rw [char2_pow_two_mul_sub, norm_mul, norm_pow, mul_comm (‖a - b‖ ^ 2)]
  gcongr
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hs _) fun j hj => ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  rw [norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
  calc
    (‖a‖ ^ 2) ^ j * (‖b‖ ^ 2) ^ (k - 1 - j)
      ≤ (s ^ 2) ^ j * (s ^ 2) ^ (k - 1 - j) := by gcongr
    _ = s ^ (2 * j + 2 * (k - 1 - j)) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ = s ^ (2 * k - 2) := by congr 1; omega

/-- **Ultrametric Char-2 Exact Frobenius-Square Metric Similitude**:
On any closed ball `Metric.closedBall 0 r` (`r > 0`) where the `k = 1` term (`f 3`) strictly
dominates all higher odd terms (`‖f (2k + 1)‖ * r^(2k - 2) < ‖f 3‖` for all `k ≥ 2`), the
characteristic-2 derivative map `derivEval f` is an exact Frobenius-square metric similitude:
`‖derivEval f h₁ - derivEval f h₂‖ = ‖f 3‖ * ‖h₁ - h₂‖ ^ 2`. -/
theorem ultrametric_char2_frobenius_similitude
    (f : ℕ → K) {r : ℝ} (hr : 0 < r) (hf3 : f 3 ≠ 0)
    (hsumm : ∀ h ∈ Metric.closedBall (0 : K) r,
      Summable (fun k : ℕ => f (2 * k + 1) * h ^ (2 * k)))
    (hdom : ∀ k : ℕ, 2 ≤ k → ‖f (2 * k + 1)‖ * r ^ (2 * k - 2) < ‖f 3‖) :
    ∀ h₁ h₂ : K, h₁ ∈ Metric.closedBall (0 : K) r → h₂ ∈ Metric.closedBall (0 : K) r →
      ‖derivEval f h₁ - derivEval f h₂‖ = ‖f 3‖ * ‖h₁ - h₂‖ ^ 2 := by
  intro h₁ h₂ hh₁ hh₂
  by_cases heq : h₁ = h₂
  · subst heq; simp
  have hdiff_pos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hf3_pos : 0 < ‖f 3‖ := norm_pos_iff.mpr hf3
  have hh₁_le : ‖h₁‖ ≤ r := mem_closedBall_zero_iff.mp hh₁
  have hh₂_le : ‖h₂‖ ≤ r := mem_closedBall_zero_iff.mp hh₂
  set s : ℝ := max ‖h₁‖ ‖h₂‖
  have hs_nonneg : 0 ≤ s := le_trans (norm_nonneg h₁) (le_max_left _ _)
  have hs_le : s ≤ r := max_le hh₁_le hh₂_le
  -- Establish a uniform strict upper bound `M < ‖f 3‖` on `‖f (2k + 1)‖ * s^(2k - 2)` for `k ≥ 2`.
  have hM : ∃ M : ℝ, M < ‖f 3‖ ∧ ∀ k : ℕ, 2 ≤ k → ‖f (2 * k + 1)‖ * s ^ (2 * k - 2) ≤ M := by
    rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
    · refine ⟨(s / r) ^ 2 * ‖f 3‖, ?_, ?_⟩
      · have hsr_lt : s / r < 1 := (div_lt_one hr).mpr hs_lt
        have hsr_nonneg : 0 ≤ s / r := div_nonneg hs_nonneg hr.le
        have hsq_lt : (s / r) ^ 2 < 1 := by nlinarith
        nlinarith
      · intro k hk
        have hsr_le1 : s / r ≤ 1 := (div_le_one hr).mpr hs_lt.le
        have hsr_nonneg : 0 ≤ s / r := div_nonneg hs_nonneg hr.le
        have hpow_le : (s / r) ^ (2 * k - 2) ≤ (s / r) ^ 2 :=
          pow_le_pow_of_le_one hsr_nonneg hsr_le1 (by omega)
        have hsplit : s ^ (2 * k - 2) = r ^ (2 * k - 2) * (s / r) ^ (2 * k - 2) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
        rw [hsplit, ← mul_assoc]
        calc
          ‖f (2 * k + 1)‖ * r ^ (2 * k - 2) * (s / r) ^ (2 * k - 2)
            ≤ ‖f 3‖ * (s / r) ^ (2 * k - 2) :=
              mul_le_mul_of_nonneg_right (hdom k hk).le (pow_nonneg hsr_nonneg _)
          _ ≤ ‖f 3‖ * (s / r) ^ 2 := mul_le_mul_of_nonneg_left hpow_le hf3_pos.le
          _ = (s / r) ^ 2 * ‖f 3‖ := mul_comm _ _
    · -- Case `max ‖h₁‖ ‖h₂‖ = r`: pick `h ∈ {h₁, h₂}` with `‖h‖ = r` and use `hsumm h`.
      have hex_h : ∃ h : K, h ∈ Metric.closedBall (0 : K) r ∧ ‖h‖ = r := by
        rcases max_cases ‖h₁‖ ‖h₂‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · exact ⟨h₁, hh₁, hmax.symm.trans hs_eq⟩
        · exact ⟨h₂, hh₂, hmax.symm.trans hs_eq⟩
      obtain ⟨h, hh_mem, hh_norm⟩ := hex_h
      have htend : Filter.Tendsto (fun k : ℕ => ‖f (2 * k + 1) * h ^ (2 * k)‖)
          Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun k : ℕ => f (2 * k + 1) * h ^ (2 * k))
            Filter.atTop (nhds 0) := by
          rw [← Nat.cofinite_eq_atTop]
          exact (hsumm h hh_mem).tendsto_cofinite_zero
        simpa using h0.norm
      have hev := Metric.tendsto_atTop.mp htend ((‖f 3‖ / 2) * r ^ 2) (by positivity)
      obtain ⟨N, hN⟩ := hev
      let S : Finset ℝ :=
        insert (‖f 3‖ / 2) ((Finset.Ico 2 N).image fun k => ‖f (2 * k + 1)‖ * r ^ (2 * k - 2))
      have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨S.max' hS_ne, ?_, ?_⟩
      · rw [Finset.max'_lt_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_img
        · linarith
        · obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hx_img
          exact hdom k (Finset.mem_Ico.mp hk_mem).1
      · intro k hk
        rw [hs_eq]
        by_cases hkN : k < N
        · refine Finset.le_max' S _ (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk, hkN⟩, rfl⟩
        · have hk_ge : N ≤ k := Nat.le_of_not_lt hkN
          have hsmall := hN k hk_ge
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
            hh_norm] at hsmall
          have hpow_eq : r ^ (2 * k) = r ^ (2 * k - 2) * r ^ 2 := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow_eq, ← mul_assoc] at hsmall
          have hle_half : ‖f (2 * k + 1)‖ * r ^ (2 * k - 2) ≤ ‖f 3‖ / 2 :=
            le_of_lt (lt_of_mul_lt_mul_right hsmall (pow_nonneg hr.le 2))
          exact le_trans hle_half (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  obtain ⟨M, hM_lt, hM_bound⟩ := hM
  -- Decompose `derivEval f h₁ - derivEval f h₂` into `k = 0`, `k = 1`, and tail `k ≥ 2`.
  let u : ℕ → K := fun k => f (2 * k + 1) * h₁ ^ (2 * k) - f (2 * k + 1) * h₂ ^ (2 * k)
  have hu_summ : Summable u := (hsumm h₁ hh₁).sub (hsumm h₂ hh₂)
  have hsub_eq : derivEval f h₁ - derivEval f h₂ = ∑' k : ℕ, u k :=
    ((hsumm h₁ hh₁).tsum_sub (hsumm h₂ hh₂)).symm
  have hshift1 : Summable (fun k : ℕ => u (k + 1)) :=
    (summable_nat_add_iff 1).mpr hu_summ
  have hsplit : ∑' k : ℕ, u k = u 1 + ∑' k : ℕ, u (k + 2) := by
    rw [hu_summ.tsum_eq_zero_add, hshift1.tsum_eq_zero_add]
    have hu0 : u 0 = 0 := by simp [u]
    simp [hu0, add_assoc]
  have hu1 : u 1 = f 3 * (h₁ - h₂) ^ 2 := by
    simp only [u, mul_one, ← mul_sub]
    rw [char2_sq_sub_sq]
  have htail_le : ‖∑' k : ℕ, u (k + 2)‖ ≤ M * ‖h₁ - h₂‖ ^ 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
    have hk2 : 2 ≤ k + 2 := by omega
    have hu_eq : u (k + 2) = f (2 * (k + 2) + 1) * (h₁ ^ (2 * (k + 2)) - h₂ ^ (2 * (k + 2))) := by
      simp only [u, mul_sub]
    rw [hu_eq, norm_mul]
    calc
      ‖f (2 * (k + 2) + 1)‖ * ‖h₁ ^ (2 * (k + 2)) - h₂ ^ (2 * (k + 2))‖
        ≤ ‖f (2 * (k + 2) + 1)‖ * (s ^ (2 * (k + 2) - 2) * ‖h₁ - h₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (norm_char2_pow_two_mul_sub_le h₁ h₂ hs_nonneg (le_max_left _ _) (le_max_right _ _)
              (by omega))
            (norm_nonneg _)
      _ = (‖f (2 * (k + 2) + 1)‖ * s ^ (2 * (k + 2) - 2)) * ‖h₁ - h₂‖ ^ 2 := by ring
      _ ≤ M * ‖h₁ - h₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM_bound (k + 2) hk2) (sq_nonneg _)
  have htail_lt : ‖∑' k : ℕ, u (k + 2)‖ < ‖u 1‖ := by
    rw [hu1, norm_mul, norm_pow]
    exact lt_of_le_of_lt htail_le (mul_lt_mul_of_pos_right hM_lt (pow_pos hdiff_pos 2))
  rw [hsub_eq, hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt htail_lt),
    max_eq_left htail_lt.le, hu1, norm_mul, norm_pow]

/-- Corollary of `ultrametric_char2_frobenius_similitude` under a uniform contraction factor
`θ < 1`. -/
theorem ultrametric_char2_frobenius_similitude_of_uniform_bound
    (f : ℕ → K) {r θ : ℝ} (hr : 0 < r) (hf3 : f 3 ≠ 0) (hθ : θ < 1)
    (hsumm : ∀ h ∈ Metric.closedBall (0 : K) r,
      Summable (fun k : ℕ => f (2 * k + 1) * h ^ (2 * k)))
    (hdom : ∀ k : ℕ, 2 ≤ k → ‖f (2 * k + 1)‖ * r ^ (2 * k - 2) ≤ θ * ‖f 3‖) :
    ∀ h₁ h₂ : K, h₁ ∈ Metric.closedBall (0 : K) r → h₂ ∈ Metric.closedBall (0 : K) r →
      ‖derivEval f h₁ - derivEval f h₂‖ = ‖f 3‖ * ‖h₁ - h₂‖ ^ 2 := by
  refine ultrametric_char2_frobenius_similitude f hr hf3 hsumm fun k hk => ?_
  have hf3_pos : 0 < ‖f 3‖ := norm_pos_iff.mpr hf3
  exact lt_of_le_of_lt (hdom k hk) (by nlinarith)

end UltrametricChar2Similitude

end CharpSumProduct
