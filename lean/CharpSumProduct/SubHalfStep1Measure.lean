module

public import CharpSumProduct.SubHalfEngine
public import CharpSumProduct.SupercriticalParseval
public import PFR.TorsionEndgame
public import AddCombi.BSG
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Unconditional GGMT PFR, Two-Set BSG, Double Cauchy–Schwarz, and Measure-to-Set Step 1 Front-Half

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Unconditional GGMT Torsion PFR (`ggmt_pfr_proved : GGMT_PFR_Prop`)**:
   - Invokes `torsion_PFR` (from `PFR.TorsionEndgame`) on `TruncPoly F m` using
     `truncPoly_nsmul_char_eq_zero`, producing `GGMT_PFR_Prop` with explicit absolute constant
     `C = 258`.
2. **Two-Set BSG Bridge (`two_set_bsg_card`, `bsg2_to_witness_and_doubling`)**:
   - Wraps `BSG₂` (from `AddCombi.BSG`) and Ruzsa's triangle inequality
     (`Finset.ruzsa_triangle_inequality_add_sub_sub`) into cardinality form on `TruncPoly F m`
     for unit-dilated pairs `(A₁, b • A₂)`.
3. **Double Weighted Cauchy–Schwarz Extraction (`double_cs_extract_Bstar`)**:
   - Applies weighted Cauchy–Schwarz twice (on `A₁` and `A₂`) to pin `A₁₀ = A'_{b₀}`,
     `A₂₁ = A''_{b₁}`, and a subset `Bstar ⊆ B₁` of `σ`-mass at least
     `(1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * ∑ b ∈ B₁, σ b` (independent of `p` and `f`).
4. **Measure-Theoretic Dyadic Level-Set Decomposition & Step 1 End-to-End Front-Half
   (`measure_flattening_failure_to_step1_sets`)**:
   - Converts failure of `L²`-flattening for `(ν, σ)` directly into the exact set-level data
     `(A₁₀, A₂₁, Bstar, bstar)` with doubling, intersection witnesses, codimension bound, and
     prefix Frostman bound required by `theorem1_5_subhalf_steps123_assembly ggmt_pfr_proved`.
-/

@[expose] public section

open scoped BigOperators Pointwise Combinatorics.Additive'
open Finset

namespace CharpSumProduct

open FiniteRingHarmonic (l2NormSq addConv unitMulPush l2NormSq_nonneg)

/-! ### Section 1: Unconditional Proof of `GGMT_PFR_Prop` via `PFR.TorsionEndgame.torsion_PFR` -/

section GGMTPFRProved

private lemma nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc
      k + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h1 _
      _ = 2 ^ (k + 1) := by ring

/-- **Unconditional GGMT Torsion PFR** (`arXiv:2404.02244`, Theorem 1.1) on `TruncPoly F m`,
discharging `GGMT_PFR_Prop` with explicit constant `C = 258` directly from
`PFR.TorsionEndgame.torsion_PFR`. -/
theorem ggmt_pfr_proved : GGMT_PFR_Prop := by
  refine ⟨(258 : ℝ), by norm_num, ?_⟩
  intro p hp F _ _ _ _ m A K hA_ne hK hAA
  have hp_ge2 : p ≥ 2 := hp.out.two_le
  have hAfin : (A : Set (TruncPoly F m)).Finite := A.finite_toSet
  have hA0 : (A : Set (TruncPoly F m)).Nonempty := Finset.coe_nonempty.mpr hA_ne
  have hA_doub_set :
      (Nat.card ((A : Set (TruncPoly F m)) + (A : Set (TruncPoly F m))) : ℝ) ≤
        K * ((A : Set (TruncPoly F m)).ncard : ℝ) := by
    rw [← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hAA
  obtain ⟨H, c, hc_fin, _hH_fin, hc_card, hH_card, hA_sub⟩ :=
    torsion_PFR (G := TruncPoly F m) hp_ge2 (truncPoly_nsmul_char_eq_zero (F := F) (p := p))
      hAfin hA0 hA_doub_set
  refine ⟨H, hc_fin.toFinset, ?_, ?_, ?_⟩
  · change Nat.card (H : Set (TruncPoly F m)) ≤ A.card
    rw [Nat.card_coe_set_eq]
    simpa [Set.ncard_coe_finset] using hH_card
  · have hT_card_eq : (hc_fin.toFinset.card : ℝ) = (Nat.card c : ℝ) := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset hc_fin.toFinset, Set.Finite.coe_toFinset]
    rw [hT_card_eq]
    have hp3_ge1 : 1 ≤ p ^ 3 := one_le_pow₀ (by omega : 1 ≤ p)
    have hexp_le : 256 * p ^ 3 + 1 ≤ 258 * p ^ 3 := by omega
    have hp_le_pow : (p : ℝ) ≤ (2 : ℝ) ^ (258 * p ^ 3) := by
      have h1 : p ≤ 2 ^ p := nat_le_two_pow_self p
      have h2 : p ≤ 258 * p ^ 3 := by
        have hp_le_p3 : p ≤ p ^ 3 := by
          calc
            p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      have h3 : 2 ^ p ≤ 2 ^ (258 * p ^ 3) := Nat.pow_le_pow_right (by norm_num) h2
      exact_mod_cast h1.trans h3
    have hK_pow_le : K ^ (256 * p ^ 3 + 1) ≤ K ^ (258 * p ^ 3) :=
      pow_le_pow_right₀ hK hexp_le
    have hrpow_eq :
        (2 * K) ^ ((258 : ℝ) * (p : ℝ) ^ 3) = (2 * K) ^ (258 * p ^ 3) := by
      have hcast : (258 : ℝ) * (p : ℝ) ^ 3 = ((258 * p ^ 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hrpow_eq, mul_pow]
    calc
      (Nat.card c : ℝ) ≤ (p : ℝ) * K ^ (256 * p ^ 3 + 1) := le_of_lt hc_card
      _ ≤ (2 : ℝ) ^ (258 * p ^ 3) * K ^ (258 * p ^ 3) :=
        mul_le_mul hp_le_pow hK_pow_le (by positivity) (by positivity)
  · intro a ha
    have ha' : a ∈ c + (H : Set (TruncPoly F m)) := hA_sub ha
    rcases Set.mem_add.mp ha' with ⟨t, ht, h, hh, hta⟩
    exact ⟨t, hc_fin.mem_toFinset.mpr ht, h, hh, hta.symm⟩

end GGMTPFRProved

/-! ### Section 2: Two-Set BSG Bridge (`two_set_bsg_card` & `bsg2_to_witness_and_doubling`) -/

section TwoSetBSGBridge

/-- Indicator function `1_S : α → ℝ` of a finset `S`. -/
def indFinset {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ :=
  if x ∈ S then 1 else 0

lemma indFinset_nonneg {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    0 ≤ indFinset S x := by
  unfold indFinset; split_ifs <;> norm_num

lemma unitMulPush_indFinset {R : Type*} [CommRing R] [DecidableEq R]
    (b : Rˣ) (S : Finset R) (y : R) :
    unitMulPush b (indFinset S) y = indFinset (S.image (b.val * ·)) y := by
  unfold unitMulPush indFinset
  have hiff : (b⁻¹ : Rˣ).val * y ∈ S ↔ y ∈ S.image (b.val * ·) := by
    constructor
    · intro h
      refine Finset.mem_image.mpr ⟨(b⁻¹ : Rˣ).val * y, h, ?_⟩
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro h
      rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
      simpa [← mul_assoc] using ha
  simp [hiff]

lemma addConv_indFinset_unitMulPush {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A₁ A₂ : Finset R) (b : Rˣ) (z : R) :
    addConv (indFinset A₁) (unitMulPush b (indFinset A₂)) z =
      ((A₁.filter (fun x => z - x ∈ A₂.image (b.val * ·))).card : ℝ) := by
  unfold addConv
  simp_rw [unitMulPush_indFinset, indFinset]
  rw [Finset.card_filter, Nat.cast_sum]
  calc
    (∑ y : R, (if y ∈ A₁ then (1 : ℝ) else 0) *
        (if z - y ∈ A₂.image (b.val * ·) then (1 : ℝ) else 0))
      = ∑ y ∈ A₁, if z - y ∈ A₂.image (b.val * ·) then (1 : ℝ) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ A₁)]
          · refine Finset.sum_congr rfl fun y hy => ?_
            simp [hy]
          · intro y _ hy
            simp [hy]
    _ = ∑ y ∈ A₁, ((if z - y ∈ A₂.image (b.val * ·) then 1 else 0 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp

lemma l2NormSq_addConv_ind_unitMulPush_eq {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A₁ A₂ : Finset R) (b : Rˣ) :
    l2NormSq (addConv (indFinset A₁) (unitMulPush b (indFinset A₂))) =
      ∑ z : R, ((A₁.filter (fun x => z - x ∈ A₂.image (b.val * ·))).card : ℝ) ^ 2 := by
  unfold l2NormSq
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [addConv_indFinset_unitMulPush]

private lemma card_image_unit_mul {R : Type*} [CommRing R] [DecidableEq R]
    (b : Rˣ) (S : Finset R) :
    (S.image (b.val * ·)).card = S.card := by
  refine Finset.card_image_of_injective S fun x y hxy => ?_
  have := congrArg ((b⁻¹ : Rˣ).val * ·) hxy
  simpa [← mul_assoc] using this

private lemma card_add_image_unit_mul {R : Type*} [CommRing R] [DecidableEq R]
    (b : Rˣ) (S : Finset R) :
    (S.image (b.val * ·) + S.image (b.val * ·)).card = (S + S).card := by
  have heq : S.image (b.val * ·) + S.image (b.val * ·) = (S + S).image (b.val * ·) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨b.val * x, ⟨x, hx, rfl⟩, b.val * y, ⟨y, hy, rfl⟩, by ring⟩
  rw [heq, card_image_unit_mul]

private lemma card_filter_sub_eq_card_prod_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) :
    (A.filter (fun x => z - x ∈ B)).card = ((A ×ˢ B).filter (fun xy => xy.1 + xy.2 = z)).card := by
  refine Finset.card_bij (fun x _ => (x, z - x)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hzxB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hzxB⟩, add_sub_cancel x z⟩
  · intro x₁ _ x₂ _ h
    exact (Prod.mk.inj h).1
  · intro xy hxy
    rcases Finset.mem_filter.mp hxy with ⟨hxyAB, hadd⟩
    rcases Finset.mem_product.mp hxyAB with ⟨hxA, hyB⟩
    have hy : xy.2 = z - xy.1 := eq_sub_of_add_eq' hadd
    refine ⟨xy.1, Finset.mem_filter.mpr ⟨hxA, hy ▸ hyB⟩, ?_⟩
    exact Prod.ext rfl hy.symm

/-- **Cardinality-form Two-Set BSG Bridge** on `TruncPoly F m` (using `AddCombi.BSG₂` and
Ruzsa's triangle inequality): high additive energy between `A₁` and `b • A₂` produces dense
subsets `A' ⊆ A₁`, `A'' ⊆ A₂` with small difference `A' - b • A''` AND small doubling for both
`A' + A'` and `A'' + A''`. -/
theorem two_set_bsg_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (A₁ A₂ : Finset (TruncPoly F m)) (b : (TruncPoly F m)ˣ)
    (M_e R_sz : ℝ)
    (hA₁_ne : A₁.Nonempty) (hA₂_ne : A₂.Nonempty)
    (hM_e : 1 ≤ M_e) (hR_sz : 1 ≤ R_sz)
    (hA₂_le : (A₂.card : ℝ) ≤ R_sz * (A₁.card : ℝ))
    (hEnergy :
      (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / M_e ≤
        ∑ z : TruncPoly F m,
          ((A₁.filter (fun x => z - x ∈ A₂.image (b.val * ·))).card : ℝ) ^ 2) :
    ∃ (A' A'' : Finset (TruncPoly F m)),
      A' ⊆ A₁ ∧ A'' ⊆ A₂ ∧ A'.Nonempty ∧ A''.Nonempty ∧
      (A₁.card : ℝ) ≤ 16 * M_e * (A'.card : ℝ) ∧
      (A₂.card : ℝ) ≤ 16 * M_e * R_sz * (A''.card : ℝ) ∧
      ((A' - A''.image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A'.card : ℝ) ∧
      ((A' - A''.image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A''.card : ℝ) ∧
      ((A' + A').card : ℝ) ≤
        (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A'.card : ℝ) ∧
      ((A'' + A'').card : ℝ) ≤
        (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A''.card : ℝ) := by
  set B : Finset (TruncPoly F m) := A₂.image (b.val * ·)
  have hB_card : B.card = A₂.card := card_image_unit_mul b A₂
  have hB_ne : B.Nonempty := hA₂_ne.image _
  have hG_pos : (0 : ℝ) < (Fintype.card (TruncPoly F m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hM_e_pos : (0 : ℝ) < M_e := by linarith
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁_ne.card_pos
  have hE_dens : M_e⁻¹ * ((A₁.dens : ℝ) ^ 2 * (B.dens : ℝ)) ≤ (E[A₁, B] : ℝ) := by
    rw [Finset.addEnergy'_eq_sum_sq]
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast]
    simp only [Nat.cast_sum, Nat.cast_pow]
    have hsum_eq :
        (∑ z : TruncPoly F m,
            ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) ^ 2) =
          ∑ z : TruncPoly F m,
            (((A₁ ×ˢ B).filter (fun xy => xy.1 + xy.2 = z)).card : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [card_filter_sub_eq_card_prod_add]
    rw [← hsum_eq]
    have hleft :
        M_e⁻¹ * (((A₁.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) ^ 2 *
          ((B.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ))) =
        ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / M_e) /
          (Fintype.card (TruncPoly F m) : ℝ) ^ 3 := by
      rw [hB_card]
      field_simp
    rw [hleft]
    exact div_le_div_of_nonneg_right hEnergy (by positivity)
  obtain ⟨A', hA'_sub, B', hB'_sub, hA'_dens, hB'_dens, hdiff_dens⟩ :=
    BSG₂ (A := A₁) (B := B) (K := M_e) (by linarith) hB_ne hE_dens
  have hA₁_le_A' : (A₁.card : ℝ) ≤ 16 * M_e * (A'.card : ℝ) := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast] at hA'_dens
    have h1 : (A₁.card : ℝ) / (16 * M_e) ≤ (A'.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hA'_dens hG_pos.le
      have hL :
          (2 ^ 4 : ℝ)⁻¹ * M_e⁻¹ * ((A₁.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) *
            (Fintype.card (TruncPoly F m) : ℝ) = (A₁.card : ℝ) / (16 * M_e) := by
        field_simp; norm_num
      have hR :
          ((A'.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) *
            (Fintype.card (TruncPoly F m) : ℝ) = (A'.card : ℝ) := by
        field_simp
      linarith
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
  have hA₁_le_B' : (A₁.card : ℝ) ≤ 16 * M_e * (B'.card : ℝ) := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast] at hB'_dens
    have h1 : (A₁.card : ℝ) / (16 * M_e) ≤ (B'.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hB'_dens hG_pos.le
      have hL :
          (2 ^ 4 : ℝ)⁻¹ * M_e⁻¹ * ((A₁.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) *
            (Fintype.card (TruncPoly F m) : ℝ) = (A₁.card : ℝ) / (16 * M_e) := by
        field_simp; norm_num
      have hR :
          ((B'.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) *
            (Fintype.card (TruncPoly F m) : ℝ) = (B'.card : ℝ) := by
        field_simp
      linarith
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
  have hdiff_A₁ :
      ((A' - B').card : ℝ) ≤ 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (A₁.card : ℝ) := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast] at hdiff_dens
    have hmul := mul_le_mul_of_nonneg_right hdiff_dens hG_pos.le
    have hL :
        (((A' - B').card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) *
          (Fintype.card (TruncPoly F m) : ℝ) = ((A' - B').card : ℝ) := by
      field_simp
    have hR :
        (2 ^ 10 * M_e ^ 5 * ((B.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) ^ 4 /
          ((A₁.card : ℝ) / (Fintype.card (TruncPoly F m) : ℝ)) ^ 3) *
          (Fintype.card (TruncPoly F m) : ℝ) =
        2 ^ 10 * M_e ^ 5 * (A₂.card : ℝ) ^ 4 / (A₁.card : ℝ) ^ 3 := by
      rw [hB_card]
      field_simp
    have hstep1 : ((A' - B').card : ℝ) ≤ 2 ^ 10 * M_e ^ 5 * (A₂.card : ℝ) ^ 4 / (A₁.card : ℝ) ^ 3 := by
      linarith
    have hA₂_pow : (A₂.card : ℝ) ^ 4 ≤ (R_sz * (A₁.card : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hA₂_le 4
    calc
      ((A' - B').card : ℝ)
        ≤ 2 ^ 10 * M_e ^ 5 * (A₂.card : ℝ) ^ 4 / (A₁.card : ℝ) ^ 3 := hstep1
      _ ≤ 2 ^ 10 * M_e ^ 5 * (R_sz * (A₁.card : ℝ)) ^ 4 / (A₁.card : ℝ) ^ 3 := by
          gcongr
      _ = 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (A₁.card : ℝ) := by
          field_simp
  set A'' : Finset (TruncPoly F m) := B'.image ((b⁻¹ : (TruncPoly F m)ˣ).val * ·)
  have hA''_sub : A'' ⊆ A₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyB', rfl⟩
    rcases Finset.mem_image.mp (hB'_sub hyB') with ⟨a, haA₂, rfl⟩
    simpa [← mul_assoc] using haA₂
  have hA''_image : A''.image (b.val * ·) = B' := by
    ext y
    simp only [A'', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [← mul_assoc] using hz
    · intro hy
      refine ⟨(b⁻¹ : (TruncPoly F m)ˣ).val * y, ⟨y, hy, rfl⟩, ?_⟩
      rw [← mul_assoc, Units.mul_inv, one_mul]
  have hA''_card : A''.card = B'.card := card_image_unit_mul b⁻¹ B'
  have hA'_ne : A'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hA₁_le_A'
    linarith
  have hB'_ne : B'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hA₁_le_B'
    linarith
  have hA''_ne : A''.Nonempty := hB'_ne.image _
  have hA₂_le_A'' : (A₂.card : ℝ) ≤ 16 * M_e * R_sz * (A''.card : ℝ) := by
    rw [hA''_card]
    calc
      (A₂.card : ℝ) ≤ R_sz * (A₁.card : ℝ) := hA₂_le
      _ ≤ R_sz * (16 * M_e * (B'.card : ℝ)) := by gcongr
      _ = 16 * M_e * R_sz * (B'.card : ℝ) := by ring
  set L₀ : ℝ := 2 ^ 14 * M_e ^ 6 * R_sz ^ 4
  have hdiff_A' : ((A' - B').card : ℝ) ≤ L₀ * (A'.card : ℝ) := by
    calc
      ((A' - B').card : ℝ)
        ≤ 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (A₁.card : ℝ) := hdiff_A₁
      _ ≤ 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (16 * M_e * (A'.card : ℝ)) := by gcongr
      _ = L₀ * (A'.card : ℝ) := by dsimp only [L₀]; ring
  have hdiff_B' : ((A' - B').card : ℝ) ≤ L₀ * (B'.card : ℝ) := by
    calc
      ((A' - B').card : ℝ)
        ≤ 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (A₁.card : ℝ) := hdiff_A₁
      _ ≤ 2 ^ 10 * M_e ^ 5 * R_sz ^ 4 * (16 * M_e * (B'.card : ℝ)) := by gcongr
      _ = L₀ * (B'.card : ℝ) := by dsimp only [L₀]; ring
  have hdiff_symm : (B' - A').card = (A' - B').card := by
    rw [← Finset.card_neg (A' - B'), neg_sub]
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
  have hA'_doub : ((A' + A').card : ℝ) ≤ L₀ ^ 2 * (A'.card : ℝ) := by
    have htri : ((A' + A').card : ℝ) * (B'.card : ℝ) ≤
        ((A' - B').card : ℝ) * ((B' - A').card : ℝ) := by
      exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub A' B' A'
    rw [hdiff_symm] at htri
    have hprod : ((A' - B').card : ℝ) * ((A' - B').card : ℝ) ≤
        (L₀ * (A'.card : ℝ)) * (L₀ * (B'.card : ℝ)) :=
      mul_le_mul hdiff_A' hdiff_B' (Nat.cast_nonneg _) (by positivity)
    have hmul : ((A' + A').card : ℝ) * (B'.card : ℝ) ≤ (L₀ ^ 2 * (A'.card : ℝ)) * (B'.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hB'_pos
  have hA''_doub : ((A'' + A'').card : ℝ) ≤ L₀ ^ 2 * (A''.card : ℝ) := by
    have htri : ((B' + B').card : ℝ) * (A'.card : ℝ) ≤
        ((B' - A').card : ℝ) * ((A' - B').card : ℝ) := by
      exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub B' A' B'
    rw [hdiff_symm] at htri
    have hprod : ((A' - B').card : ℝ) * ((A' - B').card : ℝ) ≤
        (L₀ * (B'.card : ℝ)) * (L₀ * (A'.card : ℝ)) :=
      mul_le_mul hdiff_B' hdiff_A' (Nat.cast_nonneg _) (by positivity)
    have hmul : ((B' + B').card : ℝ) * (A'.card : ℝ) ≤ (L₀ ^ 2 * (B'.card : ℝ)) * (A'.card : ℝ) := by
      linarith
    have hB'_doub : ((B' + B').card : ℝ) ≤ L₀ ^ 2 * (B'.card : ℝ) :=
      le_of_mul_le_mul_right hmul hA'_pos
    have hcard_eq : (A'' + A'').card = (B' + B').card := by
      rw [← card_add_image_unit_mul b A'', hA''_image]
    rw [hcard_eq, hA''_card]
    exact hB'_doub
  refine ⟨A', A'', hA'_sub, hA''_sub, hA'_ne, hA''_ne, hA₁_le_A', hA₂_le_A'', ?_, ?_, hA'_doub, hA''_doub⟩
  · rwa [hA''_image]
  · rw [hA''_image, hA''_card]
    exact hdiff_B'

/-- `l2NormSq`-energy alias of `two_set_bsg_card` for `addConv (indFinset A₁) (unitMulPush b (indFinset A₂))`. -/
theorem bsg2_to_witness_and_doubling
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (A₁ A₂ : Finset (TruncPoly F m)) (b : (TruncPoly F m)ˣ)
    (M_e R_sz : ℝ)
    (hA₁_ne : A₁.Nonempty) (hA₂_ne : A₂.Nonempty)
    (hM_e : 1 ≤ M_e) (hR_sz : 1 ≤ R_sz)
    (hA₂_le : (A₂.card : ℝ) ≤ R_sz * (A₁.card : ℝ))
    (hEnergy :
      (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / M_e ≤
        l2NormSq (addConv (indFinset A₁) (unitMulPush b (indFinset A₂)))) :
    ∃ (A' A'' : Finset (TruncPoly F m)),
      A' ⊆ A₁ ∧ A'' ⊆ A₂ ∧ A'.Nonempty ∧ A''.Nonempty ∧
      (A₁.card : ℝ) ≤ 16 * M_e * (A'.card : ℝ) ∧
      (A₂.card : ℝ) ≤ 16 * M_e * R_sz * (A''.card : ℝ) ∧
      ((A' - A''.image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A'.card : ℝ) ∧
      ((A' - A''.image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A''.card : ℝ) ∧
      ((A' + A').card : ℝ) ≤
        (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A'.card : ℝ) ∧
      ((A'' + A'').card : ℝ) ≤
        (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A''.card : ℝ) := by
  rw [l2NormSq_addConv_ind_unitMulPush_eq] at hEnergy
  exact two_set_bsg_card A₁ A₂ b M_e R_sz hA₁_ne hA₂_ne hM_e hR_sz hA₂_le hEnergy

end TwoSetBSGBridge

/-! ### Section 3: Double Weighted Cauchy–Schwarz Extraction (`double_cs_extract_Bstar`) -/

section DoubleCauchySchwarz

/-- Single-set weighted Cauchy–Schwarz extraction: given a family `S : β → Finset α` of dense
subsets of `A` (`|A| ≤ M * |S b|`) indexed by `b ∈ B` with nonnegative weights `w` (`∑ w > 0`),
there exist `b₀ ∈ B` and `B' ⊆ B` with `∑ b ∈ B', w b ≥ (1 / (2 * M ^ 2)) * ∑ b ∈ B, w b`
such that `|A| ≤ (2 * M ^ 2) * |S b ∩ S b₀|` for every `b ∈ B'`. -/
lemma weighted_cs_extract_inter
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : β → ℝ) (B : Finset β) (hw : ∀ b ∈ B, 0 ≤ w b) (hW_pos : 0 < ∑ b ∈ B, w b)
    (A : Finset α) (hA_ne : A.Nonempty)
    (S : β → Finset α) (M : ℝ) (hM : 0 < M)
    (hS_sub : ∀ b ∈ B, S b ⊆ A)
    (hS_card : ∀ b ∈ B, (A.card : ℝ) ≤ M * ((S b).card : ℝ)) :
    ∃ (b₀ : β) (B' : Finset β),
      b₀ ∈ B ∧ B' ⊆ B ∧
      (1 / (2 * M ^ 2)) * (∑ b ∈ B, w b) ≤ ∑ b ∈ B', w b ∧
      ∀ b ∈ B', (A.card : ℝ) ≤ (2 * M ^ 2) * ((S b ∩ S b₀).card : ℝ) := by
  set W : ℝ := ∑ b ∈ B, w b
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  let d : α → ℝ := fun x => ∑ b ∈ B, if x ∈ S b then w b else 0
  have hsum_d :
      ∑ x ∈ A, d x = ∑ b ∈ B, w b * ((S b).card : ℝ) := by
    dsimp only [d]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hS_sub b hb), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_d_lb : ((A.card : ℝ) / M) * W ≤ ∑ x ∈ A, d x := by
    rw [hsum_d, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hSb : (A.card : ℝ) / M ≤ ((S b).card : ℝ) := (div_le_iff₀ hM).mpr (by linarith [hS_card b hb])
    calc
      (A.card : ℝ) / M * w b = w b * ((A.card : ℝ) / M) := mul_comm _ _
      _ ≤ w b * ((S b).card : ℝ) := mul_le_mul_of_nonneg_left hSb (hw b hb)
  have hsum_d_sq :
      ∑ x ∈ A, (d x) ^ 2 =
        ∑ b₀ ∈ B, w b₀ * ∑ b ∈ B, w b * ((S b ∩ S b₀).card : ℝ) := by
    have hexp : ∀ x ∈ A, (d x) ^ 2 =
        ∑ b₀ ∈ B, ∑ b ∈ B, (if x ∈ S b₀ then w b₀ else 0) * (if x ∈ S b then w b else 0) := by
      intro x _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hite : ∀ x : α,
        (if x ∈ S b₀ then w b₀ else 0) * (if x ∈ S b then w b else 0) =
          if x ∈ S b ∩ S b₀ then w b₀ * w b else 0 := by
      intro x
      by_cases h1 : x ∈ S b₀ <;> by_cases h2 : x ∈ S b <;> simp [h1, h2]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    have hinter_sub : S b ∩ S b₀ ⊆ A := Finset.inter_subset_left.trans (hS_sub b hb)
    rw [Finset.inter_eq_right.mpr hinter_sub, Finset.sum_const, nsmul_eq_mul]
    ring
  have hCS : (∑ x ∈ A, d x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, (d x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) d
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hdouble_lb :
      ((A.card : ℝ) / M ^ 2) * W ^ 2 ≤
        ∑ b₀ ∈ B, w b₀ * ∑ b ∈ B, w b * ((S b ∩ S b₀).card : ℝ) := by
    rw [← hsum_d_sq]
    have hsq : (((A.card : ℝ) / M) * W) ^ 2 ≤ (∑ x ∈ A, d x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_d_lb 2
    have hle : (((A.card : ℝ) / M) * W) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, (d x) ^ 2 :=
      hsq.trans hCS
    have hrewrite : (((A.card : ℝ) / M) * W) ^ 2 = (A.card : ℝ) * (((A.card : ℝ) / M ^ 2) * W ^ 2) := by
      field_simp
    rw [hrewrite] at hle
    exact le_of_mul_le_mul_left hle hA_pos
  have hex_b₀ : ∃ b₀ ∈ B,
      ((A.card : ℝ) / M ^ 2) * W ≤ ∑ b ∈ B, w b * ((S b ∩ S b₀).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hex_pos : ∃ b ∈ B, 0 < w b := by
      by_contra hall
      push Not at hall
      have hzero : ∑ b ∈ B, w b = 0 :=
        Finset.sum_eq_zero fun b hb => le_antisymm (hall b hb) (hw b hb)
      linarith
    rcases hex_pos with ⟨b_pos, hb_pos, hwb_pos⟩
    have hlt :
        ∑ b₀ ∈ B, w b₀ * ∑ b ∈ B, w b * ((S b ∩ S b₀).card : ℝ) <
          ∑ b₀ ∈ B, w b₀ * (((A.card : ℝ) / M ^ 2) * W) := by
      refine Finset.sum_lt_sum ?_ ⟨b_pos, hb_pos, ?_⟩
      · intro b₀ hb₀
        exact mul_le_mul_of_nonneg_left (le_of_lt (hnone b₀ hb₀)) (hw b₀ hb₀)
      · exact mul_lt_mul_of_pos_left (hnone b_pos hb_pos) hwb_pos
    rw [← Finset.sum_mul] at hlt
    have heq : W * (((A.card : ℝ) / M ^ 2) * W) = ((A.card : ℝ) / M ^ 2) * W ^ 2 := by ring
    linarith
  rcases hex_b₀ with ⟨b₀, hb₀, hb₀_sum⟩
  let B' : Finset β := B.filter (fun b => (A.card : ℝ) ≤ (2 * M ^ 2) * ((S b ∩ S b₀).card : ℝ))
  refine ⟨b₀, B', hb₀, Finset.filter_subset _ _, ?_, fun b hb => (Finset.mem_filter.mp hb).2⟩
  have hsplit :
      ∑ b ∈ B, w b * ((S b ∩ S b₀).card : ℝ) =
        (∑ b ∈ B', w b * ((S b ∩ S b₀).card : ℝ)) +
          (∑ b ∈ B \ B', w b * ((S b ∩ S b₀).card : ℝ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hB'_ub :
      ∑ b ∈ B', w b * ((S b ∩ S b₀).card : ℝ) ≤ (A.card : ℝ) * ∑ b ∈ B', w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbB : b ∈ B := (Finset.filter_subset _ _) hb
    have hcard : ((S b ∩ S b₀).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hS_sub b hbB))
    calc
      w b * ((S b ∩ S b₀).card : ℝ) ≤ w b * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (hw b hbB)
      _ = (A.card : ℝ) * w b := mul_comm _ _
  have hrest_ub :
      ∑ b ∈ B \ B', w b * ((S b ∩ S b₀).card : ℝ) ≤ ((A.card : ℝ) / (2 * M ^ 2)) * W := by
    calc
      ∑ b ∈ B \ B', w b * ((S b ∩ S b₀).card : ℝ)
        ≤ ∑ b ∈ B \ B', w b * ((A.card : ℝ) / (2 * M ^ 2)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
            have hnot : ¬ ((A.card : ℝ) ≤ (2 * M ^ 2) * ((S b ∩ S b₀).card : ℝ)) := by
              intro hmem
              exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbB, hmem⟩)
            have hlt : ((S b ∩ S b₀).card : ℝ) < (A.card : ℝ) / (2 * M ^ 2) := by
              rw [lt_div_iff₀ (by positivity)]
              linarith
            exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (hw b hbB)
      _ = (∑ b ∈ B \ B', w b) * ((A.card : ℝ) / (2 * M ^ 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ W * ((A.card : ℝ) / (2 * M ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun b hb _ => hw b hb)
      _ = ((A.card : ℝ) / (2 * M ^ 2)) * W := mul_comm _ _
  have hcomb :
      ((A.card : ℝ) / (2 * M ^ 2)) * W ≤ (A.card : ℝ) * ∑ b ∈ B', w b := by
    have hhalf : ((A.card : ℝ) / M ^ 2) * W - ((A.card : ℝ) / (2 * M ^ 2)) * W =
        ((A.card : ℝ) / (2 * M ^ 2)) * W := by ring
    linarith
  have hrewrite :
      ((A.card : ℝ) / (2 * M ^ 2)) * W = (A.card : ℝ) * ((1 / (2 * M ^ 2)) * W) := by ring
  rw [hrewrite] at hcomb
  exact le_of_mul_le_mul_left hcomb hA_pos

/-- **Double Weighted Cauchy–Schwarz Extraction**: applies `weighted_cs_extract_inter` twice
(first on `A₁`, then on `A₂`) to pin `b₀, b₁ ∈ B₁`, `Bstar ⊆ B₁`, and `bstar ∈ Bstar` with
`σ(Bstar) ≥ (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * σ(B₁)` (completely independent of `p` and `f`). -/
theorem double_cs_extract_Bstar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ_nonneg : ∀ b, 0 ≤ σ b)
    (B₁ : Finset (TruncPoly F m)ˣ) (hB₁_pos : 0 < ∑ b ∈ B₁, σ b)
    (A₁ A₂ : Finset (TruncPoly F m)) (hA₁_ne : A₁.Nonempty) (hA₂_ne : A₂.Nonempty)
    (A' A'' : (TruncPoly F m)ˣ → Finset (TruncPoly F m))
    (M₁ M₂ L₀ : ℝ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hL₀ : 0 ≤ L₀)
    (hA'_sub : ∀ b ∈ B₁, A' b ⊆ A₁)
    (hA''_sub : ∀ b ∈ B₁, A'' b ⊆ A₂)
    (hA'_card : ∀ b ∈ B₁, (A₁.card : ℝ) ≤ M₁ * ((A' b).card : ℝ))
    (hA''_card : ∀ b ∈ B₁, (A₂.card : ℝ) ≤ M₂ * ((A'' b).card : ℝ))
    (hdiff₁ : ∀ b ∈ B₁, ((A' b - (A'' b).image (b.val * ·)).card : ℝ) ≤ L₀ * ((A' b).card : ℝ))
    (hdiff₂ : ∀ b ∈ B₁, ((A' b - (A'' b).image (b.val * ·)).card : ℝ) ≤ L₀ * ((A'' b).card : ℝ)) :
    ∃ (b₀ b₁ : (TruncPoly F m)ˣ) (Bstar : Finset (TruncPoly F m)ˣ) (bstar : (TruncPoly F m)ˣ),
      b₀ ∈ B₁ ∧ b₁ ∈ B₁ ∧ Bstar ⊆ B₁ ∧ bstar ∈ Bstar ∧
      (A' b₀).Nonempty ∧ (A'' b₁).Nonempty ∧
      (A₁.card : ℝ) ≤ M₁ * ((A' b₀).card : ℝ) ∧
      (A₂.card : ℝ) ≤ M₂ * ((A'' b₁).card : ℝ) ∧
      (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * (∑ b ∈ B₁, σ b) ≤ ∑ b ∈ Bstar, σ b ∧
      ∀ b ∈ Bstar,
        (A' b ∩ A' b₀).Nonempty ∧ (A'' b ∩ A'' b₁).Nonempty ∧
        ((A' b₀).card : ℝ) ≤ (2 * M₁ ^ 2) * ((A' b ∩ A' b₀).card : ℝ) ∧
        ((A'' b₁).card : ℝ) ≤ (2 * M₂ ^ 2) * ((A'' b ∩ A'' b₁).card : ℝ) ∧
        ((A' b - (A'' b).image (b.val * ·)).card : ℝ) ≤
          (2 * M₁ ^ 2 * L₀) * ((A' b ∩ A' b₀).card : ℝ) ∧
        ((A' b - (A'' b).image (b.val * ·)).card : ℝ) ≤
          (2 * M₂ ^ 2 * L₀) * ((A'' b ∩ A'' b₁).card : ℝ) := by
  have hM₁_pos : (0 : ℝ) < M₁ := by linarith
  have hM₂_pos : (0 : ℝ) < M₂ := by linarith
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁_ne.card_pos
  have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
  obtain ⟨b₀, B₂, hb₀, hB₂_sub, hB₂_mass, hB₂_inter⟩ :=
    weighted_cs_extract_inter σ B₁ (fun b _ => hσ_nonneg b) hB₁_pos A₁ hA₁_ne A' M₁ hM₁_pos
      hA'_sub hA'_card
  have hB₂_pos : 0 < ∑ b ∈ B₂, σ b :=
    lt_of_lt_of_le (mul_pos (by positivity) hB₁_pos) hB₂_mass
  obtain ⟨b₁, Bstar, hb₁_B₂, hBstar_sub₂, hBstar_mass₂, hBstar_inter₂⟩ :=
    weighted_cs_extract_inter σ B₂ (fun b _ => hσ_nonneg b) hB₂_pos A₂ hA₂_ne A'' M₂ hM₂_pos
      (fun b hb => hA''_sub b (hB₂_sub hb))
      (fun b hb => hA''_card b (hB₂_sub hb))
  have hb₁ : b₁ ∈ B₁ := hB₂_sub hb₁_B₂
  have hBstar_sub : Bstar ⊆ B₁ := hBstar_sub₂.trans hB₂_sub
  have hBstar_mass : (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * (∑ b ∈ B₁, σ b) ≤ ∑ b ∈ Bstar, σ b := by
    calc
      (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * (∑ b ∈ B₁, σ b)
        = (1 / (2 * M₂ ^ 2)) * ((1 / (2 * M₁ ^ 2)) * (∑ b ∈ B₁, σ b)) := by ring
      _ ≤ (1 / (2 * M₂ ^ 2)) * (∑ b ∈ B₂, σ b) :=
          mul_le_mul_of_nonneg_left hB₂_mass (by positivity)
      _ ≤ ∑ b ∈ Bstar, σ b := hBstar_mass₂
  have hBstar_pos : 0 < ∑ b ∈ Bstar, σ b :=
    lt_of_lt_of_le (mul_pos (by positivity) hB₁_pos) hBstar_mass
  have hBstar_ne : Bstar.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hBstar_pos
    linarith
  rcases hBstar_ne with ⟨bstar, hbstar⟩
  have hA'b₀_ne : (A' b₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := hA'_card b₀ hb₀
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hc
    linarith
  have hA''b₁_ne : (A'' b₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := hA''_card b₁ hb₁
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hc
    linarith
  refine ⟨b₀, b₁, Bstar, bstar, hb₀, hb₁, hBstar_sub, hbstar, hA'b₀_ne, hA''b₁_ne,
    hA'_card b₀ hb₀, hA''_card b₁ hb₁, hBstar_mass, ?_⟩
  intro b hb
  have hb₂ : b ∈ B₂ := hBstar_sub₂ hb
  have hb₁' : b ∈ B₁ := hB₂_sub hb₂
  have hi₁ : (A₁.card : ℝ) ≤ (2 * M₁ ^ 2) * ((A' b ∩ A' b₀).card : ℝ) := hB₂_inter b hb₂
  have hi₂ : (A₂.card : ℝ) ≤ (2 * M₂ ^ 2) * ((A'' b ∩ A'' b₁).card : ℝ) := hBstar_inter₂ b hb
  have hne₁ : (A' b ∩ A' b₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hi₁
    linarith
  have hne₂ : (A'' b ∩ A'' b₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hi₂
    linarith
  have hA'b₀_le : ((A' b₀).card : ℝ) ≤ (A₁.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (hA'_sub b₀ hb₀))
  have hA''b₁_le : ((A'' b₁).card : ℝ) ≤ (A₂.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (hA''_sub b₁ hb₁))
  have hA'b_le : ((A' b).card : ℝ) ≤ (A₁.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (hA'_sub b hb₁'))
  have hA''b_le : ((A'' b).card : ℝ) ≤ (A₂.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (hA''_sub b hb₁'))
  refine ⟨hne₁, hne₂, hA'b₀_le.trans hi₁, hA''b₁_le.trans hi₂, ?_, ?_⟩
  · calc
      ((A' b - (A'' b).image (b.val * ·)).card : ℝ)
        ≤ L₀ * ((A' b).card : ℝ) := hdiff₁ b hb₁'
      _ ≤ L₀ * (A₁.card : ℝ) := mul_le_mul_of_nonneg_left hA'b_le hL₀
      _ ≤ L₀ * ((2 * M₁ ^ 2) * ((A' b ∩ A' b₀).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hi₁ hL₀
      _ = (2 * M₁ ^ 2 * L₀) * ((A' b ∩ A' b₀).card : ℝ) := by ring
  · calc
      ((A' b - (A'' b).image (b.val * ·)).card : ℝ)
        ≤ L₀ * ((A'' b).card : ℝ) := hdiff₂ b hb₁'
      _ ≤ L₀ * (A₂.card : ℝ) := mul_le_mul_of_nonneg_left hA''b_le hL₀
      _ ≤ L₀ * ((2 * M₂ ^ 2) * ((A'' b ∩ A'' b₁).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hi₂ hL₀
      _ = (2 * M₂ ^ 2 * L₀) * ((A'' b ∩ A'' b₁).card : ℝ) := by ring

end DoubleCauchySchwarz

/-! ### Section 4: Dyadic Level-Set Decomposition & Step 1 End-to-End Front-Half -/

section MeasureFlatteningStep1

private lemma addConv_nonneg {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {f g : R → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : R) :
    0 ≤ addConv f g z :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (z - y))

private lemma sum_unitMulPush {R : Type*} [Fintype R] [CommRing R]
    (b : Rˣ) (f : R → ℝ) :
    ∑ x : R, unitMulPush b f x = ∑ x : R, f x :=
  Fintype.sum_equiv (b⁻¹).mulLeft _ _ fun _ => rfl

private lemma sum_addConv {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (f g : R → ℝ) :
    ∑ z : R, addConv f g z = (∑ y : R, f y) * (∑ w : R, g w) := by
  unfold addConv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl

private lemma addConv_le_of_sup_right {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {f g : R → ℝ} {δ : ℝ} (hf : ∀ x, 0 ≤ f x) (hf_sum : ∑ x, f x ≤ 1)
    (hg_le : ∀ x, g x ≤ δ) (hδ : 0 ≤ δ) (z : R) :
    addConv f g z ≤ δ := by
  unfold addConv
  calc
    ∑ y : R, f y * g (z - y)
      ≤ ∑ y : R, f y * δ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg_le _) (hf y)
    _ = (∑ y : R, f y) * δ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hf_sum hδ
    _ = δ := one_mul δ

private lemma addConv_le_of_sup_left {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {f g : R → ℝ} {δ : ℝ} (hg : ∀ x, 0 ≤ g x) (hg_sum : ∑ x, g x ≤ 1)
    (hf_le : ∀ x, f x ≤ δ) (hδ : 0 ≤ δ) (z : R) :
    addConv f g z ≤ δ := by
  unfold addConv
  have hcomm : ∑ y : R, f y * g (z - y) = ∑ w : R, f (z - w) * g w := by
    refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun y => ?_
    simp
  rw [hcomm]
  calc
    ∑ w : R, f (z - w) * g w
      ≤ ∑ w : R, δ * g w := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hf_le _) (hg w)
    _ = δ * ∑ w : R, g w := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hg_sum hδ
    _ = δ := mul_one δ

private lemma exists_dyadic_level {J : ℕ} {v : ℝ}
    (hv_lo : ((2 : ℝ) ^ J)⁻¹ < v) (hv_hi : v ≤ 1) :
    ∃ j : Fin J, ((2 : ℝ) ^ (j.1 + 1))⁻¹ < v ∧ v ≤ ((2 : ℝ) ^ j.1)⁻¹ := by
  induction J with
  | zero =>
    simp at hv_lo
    linarith
  | succ n ih =>
    by_cases hle : v ≤ ((2 : ℝ) ^ n)⁻¹
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hv_lo, hle⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (not_le.mp hle)
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj1, hj2⟩

private lemma trivial_energy_ub_left {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A₁ A₂ : Finset R) (b : Rˣ) :
    l2NormSq (addConv (indFinset A₁) (unitMulPush b (indFinset A₂))) ≤
      (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) := by
  rw [l2NormSq_addConv_ind_unitMulPush_eq]
  set B : Finset R := A₂.image (b.val * ·)
  have hB_card : B.card = A₂.card := card_image_unit_mul b A₂
  have hsum :
      ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) = (A₁.card : ℝ) * (B.card : ℝ) := by
    have hpt : ∀ z : R,
        ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) =
          addConv (indFinset A₁) (unitMulPush b (indFinset A₂)) z :=
      fun z => (addConv_indFinset_unitMulPush A₁ A₂ b z).symm
    simp_rw [hpt, sum_addConv, sum_unitMulPush]
    have hind : ∀ S : Finset R, ∑ x : R, indFinset S x = (S.card : ℝ) := fun S => by
      unfold indFinset
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hind A₁, hind A₂, hB_card]
  calc
    ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) ^ 2
      ≤ ∑ z : R, (A₁.card : ℝ) * ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (A₁.card : ℝ) * ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) := by rw [hsum, hB_card]; ring

private lemma trivial_energy_ub_right {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A₁ A₂ : Finset R) (b : Rˣ) :
    l2NormSq (addConv (indFinset A₁) (unitMulPush b (indFinset A₂))) ≤
      (A₁.card : ℝ) * (A₂.card : ℝ) ^ 2 := by
  rw [l2NormSq_addConv_ind_unitMulPush_eq]
  set B : Finset R := A₂.image (b.val * ·)
  have hB_card : B.card = A₂.card := card_image_unit_mul b A₂
  have hsum :
      ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) = (A₁.card : ℝ) * (B.card : ℝ) := by
    have hpt : ∀ z : R,
        ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) =
          addConv (indFinset A₁) (unitMulPush b (indFinset A₂)) z :=
      fun z => (addConv_indFinset_unitMulPush A₁ A₂ b z).symm
    simp_rw [hpt, sum_addConv, sum_unitMulPush]
    have hind : ∀ S : Finset R, ∑ x : R, indFinset S x = (S.card : ℝ) := fun S => by
      unfold indFinset
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hind A₁, hind A₂, hB_card]
  have hle_B : ∀ z : R, (A₁.filter (fun x => z - x ∈ B)).card ≤ B.card := by
    intro z
    refine Finset.card_le_card_of_injOn (fun x => z - x) ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact sub_right_injective h
  calc
    ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) ^ 2
      ≤ ∑ z : R, (B.card : ℝ) * ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast hle_B z
    _ = (B.card : ℝ) * ∑ z : R, ((A₁.filter (fun x => z - x ∈ B)).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (A₁.card : ℝ) * (A₂.card : ℝ) ^ 2 := by rw [hsum, hB_card]; ring

/-- Helper 4A: Truncating `ν` at threshold `δ = (2 ^ J_max)⁻¹` discards at most `8 * δ`
from every `l2NormSq (addConv ν (unitMulPush b ν))`, retaining at least `1/2` of the
flattening-failure lower bound. -/
private lemma dyadic_truncation_l2_bound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m)
    (ν : TruncPoly F m → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x ≤ 1)
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ_nonneg : ∀ b, 0 ≤ σ b) (hσ_sum : ∑ b, σ b ≤ 1)
    (η ε_flat : ℝ) (hη_pos : 0 < η) (hε_le : ε_flat ≤ 1)
    (h_l2 : (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν)
    (h_fail : (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν))) :
    let q : ℝ := (Fintype.card F : ℝ)
    let J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) + 2
    let δ : ℝ := ((2 : ℝ) ^ J_max)⁻¹
    let ν_main : TruncPoly F m → ℝ := fun x => if δ < ν x then ν x else 0
    (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν_main (unitMulPush b ν_main)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq_nat
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) + 2
  set δ : ℝ := ((2 : ℝ) ^ J_max)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let ν_main : TruncPoly F m → ℝ := fun x => if δ < ν x then ν x else 0
  let ν_tail : TruncPoly F m → ℝ := fun x => if δ < ν x then 0 else ν x
  have hν_split : ∀ x, ν x = ν_main x + ν_tail x := fun x => by
    dsimp only [ν_main, ν_tail]; split_ifs <;> ring
  have hν_main_nn : ∀ x, 0 ≤ ν_main x := fun x => by
    dsimp only [ν_main]; split_ifs <;> [exact hν_nonneg x; exact le_rfl]
  have hν_tail_nn : ∀ x, 0 ≤ ν_tail x := fun x => by
    dsimp only [ν_tail]; split_ifs <;> [exact le_rfl; exact hν_nonneg x]
  have hν_main_le : ∀ x, ν_main x ≤ ν x := fun x => by
    dsimp only [ν_main]; split_ifs <;> [exact le_rfl; exact hν_nonneg x]
  have hν_tail_le : ∀ x, ν_tail x ≤ ν x := fun x => by
    dsimp only [ν_tail]; split_ifs <;> [exact hν_nonneg x; exact le_rfl]
  have hν_tail_ub : ∀ x, ν_tail x ≤ δ := fun x => by
    dsimp only [ν_tail]; split_ifs with h
    · exact hδ_pos.le
    · exact not_lt.mp h
  have hν_main_sum : ∑ x, ν_main x ≤ 1 :=
    (Finset.sum_le_sum fun x _ => hν_main_le x).trans hν_sum
  have hν_tail_sum : ∑ x, ν_tail x ≤ 1 :=
    (Finset.sum_le_sum fun x _ => hν_tail_le x).trans hν_sum
  have hδ_bound : 8 * δ ≤ (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
    have hJ_real : 3 * (m : ℝ) * Real.log q / Real.log 2 + 2 ≤ (J_max : ℝ) := by
      have hceil : 3 * (m : ℝ) * Real.log q / Real.log 2 ≤
          (Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) : ℝ) := Nat.le_ceil _
      dsimp only [J_max]
      push_cast
      linarith
    have h2J_lb : 4 * q ^ (3 * (m : ℝ)) ≤ (2 : ℝ) ^ J_max := by
      rw [← Real.rpow_natCast (2 : ℝ) J_max]
      have h1 : (2 : ℝ) ^ (3 * (m : ℝ) * Real.log q / Real.log 2 + 2) ≤ (2 : ℝ) ^ (J_max : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ_real
      have h2 : (2 : ℝ) ^ (3 * (m : ℝ) * Real.log q / Real.log 2 + 2) = 4 * q ^ (3 * (m : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_two]
        have h3 : (2 : ℝ) ^ (3 * (m : ℝ) * Real.log q / Real.log 2) = q ^ (3 * (m : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hq_pos]
          congr 1
          field_simp
        rw [h3]
        ring
      linarith
    have h8δ : 8 * δ ≤ 2 * q ^ (-(3 * (m : ℝ))) := by
      rw [Real.rpow_neg hq_pos.le]
      have hinv : δ ≤ (4 * q ^ (3 * (m : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) h2J_lb
      calc
        8 * δ ≤ 8 * (4 * q ^ (3 * (m : ℝ)))⁻¹ := by gcongr
        _ = 2 * (q ^ (3 * (m : ℝ)))⁻¹ := by ring
    have h4_le : (4 : ℝ) ≤ q ^ ((2 - ε_flat) * (m : ℝ)) := by
      have hexp : (2 : ℝ) ≤ (2 - ε_flat) * (m : ℝ) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ q ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq_ge2 (by norm_num)
        _ ≤ q ^ ((2 - ε_flat) * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
    have hl2_m : q ^ (-(m : ℝ)) ≤ l2NormSq ν := by
      refine (Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_).trans h_l2
      nlinarith
    calc
      8 * δ ≤ 2 * q ^ (-(3 * (m : ℝ))) := h8δ
      _ = (1 / 2) * (4 * q ^ (-(3 * (m : ℝ)))) := by ring
      _ ≤ (1 / 2) * (q ^ ((2 - ε_flat) * (m : ℝ)) * q ^ (-(3 * (m : ℝ)))) := by gcongr
      _ = (1 / 2) * q ^ (-ε_flat * (m : ℝ) + -(m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2
          ring
      _ = (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * q ^ (-(m : ℝ)) := by
          rw [Real.rpow_add hq_pos]
          ring
      _ ≤ (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by gcongr
  have hl2_trunc : ∀ b : (TruncPoly F m)ˣ,
      l2NormSq (addConv ν (unitMulPush b ν)) ≤
        l2NormSq (addConv ν_main (unitMulPush b ν_main)) + 8 * δ := by
    intro b
    let Afun : TruncPoly F m → ℝ := addConv ν_main (unitMulPush b ν_main)
    let T₁ : TruncPoly F m → ℝ := addConv ν (unitMulPush b ν_tail)
    let T₂ : TruncPoly F m → ℝ := addConv ν_tail (unitMulPush b ν_main)
    have hdecomp : ∀ z, addConv ν (unitMulPush b ν) z = Afun z + (T₁ z + T₂ z) := by
      intro z
      dsimp only [Afun, T₁, T₂, addConv, unitMulPush]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hν_split y, hν_split ((b⁻¹ : (TruncPoly F m)ˣ).val * (z - y))]
      ring
    have hA_nn : ∀ z, 0 ≤ Afun z := addConv_nonneg hν_main_nn (fun _ => hν_main_nn _)
    have hT₁_nn : ∀ z, 0 ≤ T₁ z := addConv_nonneg hν_nonneg (fun _ => hν_tail_nn _)
    have hT₂_nn : ∀ z, 0 ≤ T₂ z := addConv_nonneg hν_tail_nn (fun _ => hν_main_nn _)
    have hT₁_le : ∀ z, T₁ z ≤ δ :=
      addConv_le_of_sup_right hν_nonneg hν_sum (fun _ => hν_tail_ub _) hδ_pos.le
    have hT₂_le : ∀ z, T₂ z ≤ δ :=
      addConv_le_of_sup_left (fun _ => hν_main_nn _) (by rw [sum_unitMulPush]; exact hν_main_sum)
        hν_tail_ub hδ_pos.le
    have hA_sum : ∑ z, Afun z ≤ 1 := by
      dsimp only [Afun]; rw [sum_addConv, sum_unitMulPush]
      nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hν_main_nn x]
    have hT₁_sum : ∑ z, T₁ z ≤ 1 := by
      dsimp only [T₁]; rw [sum_addConv, sum_unitMulPush]
      nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hν_nonneg x,
        Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hν_tail_nn x]
    have hT₂_sum : ∑ z, T₂ z ≤ 1 := by
      dsimp only [T₂]; rw [sum_addConv, sum_unitMulPush]
      nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hν_tail_nn x,
        Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hν_main_nn x]
    unfold l2NormSq
    calc
      ∑ z, (addConv ν (unitMulPush b ν) z) ^ 2
        = ∑ z, (Afun z + (T₁ z + T₂ z)) ^ 2 := Finset.sum_congr rfl fun z _ => by rw [hdecomp z]
      _ = (∑ z, (Afun z) ^ 2) + (∑ z, 2 * Afun z * (T₁ z + T₂ z)) +
            (∑ z, (T₁ z + T₂ z) ^ 2) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (∑ z, (Afun z) ^ 2) + (∑ z, 4 * δ * Afun z) + (∑ z, 2 * δ * (T₁ z + T₂ z)) := by
          refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun z _ => ?_))
            (Finset.sum_le_sum fun z _ => ?_)
          · have hR : T₁ z + T₂ z ≤ 2 * δ := by linarith [hT₁_le z, hT₂_le z]
            have hAz : 0 ≤ Afun z := hA_nn z
            nlinarith
          · have hR : T₁ z + T₂ z ≤ 2 * δ := by linarith [hT₁_le z, hT₂_le z]
            have hR0 : 0 ≤ T₁ z + T₂ z := add_nonneg (hT₁_nn z) (hT₂_nn z)
            nlinarith
      _ = (∑ z, (Afun z) ^ 2) + 4 * δ * (∑ z, Afun z) +
            2 * δ * ((∑ z, T₁ z) + (∑ z, T₂ z)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (∑ z, (Afun z) ^ 2) + 4 * δ * 1 + 2 * δ * (1 + 1) := by gcongr
      _ = (∑ z, (Afun z) ^ 2) + 8 * δ := by ring
  have hsum_le :
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
        (∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν_main (unitMulPush b ν_main))) +
          (∑ b : (TruncPoly F m)ˣ, σ b) * (8 * δ) := by
    calc
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν))
        ≤ ∑ b : (TruncPoly F m)ˣ,
            σ b * (l2NormSq (addConv ν_main (unitMulPush b ν_main)) + 8 * δ) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hl2_trunc b) (hσ_nonneg b)
      _ = (∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν_main (unitMulPush b ν_main))) +
            (∑ b : (TruncPoly F m)ˣ, σ b) * (8 * δ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have htail_σ : (∑ b : (TruncPoly F m)ˣ, σ b) * (8 * δ) ≤ 8 * δ := by nlinarith
  linarith

/-- Helper 4B-1: Decomposes `ν_main` into dyadic level sets `L j` (`j : Fin J_max`), applies
Cauchy–Schwarz over `Fin J_max × Fin J_max`, and pigeonholes a winning pair `(j₁, j₂)`. -/
private lemma dyadic_pigeonhole_pair
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ)
    (ν : TruncPoly F m → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x ≤ 1)
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ_nonneg : ∀ b, 0 ≤ σ b)
    (ε_flat : ℝ)
    (J_max : ℕ) (hJ_ge2 : 2 ≤ J_max)
    (hmain_fail :
      let δ : ℝ := ((2 : ℝ) ^ J_max)⁻¹
      let ν_main : TruncPoly F m → ℝ := fun x => if δ < ν x then ν x else 0
      (1 / 2) * (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
        ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν_main (unitMulPush b ν_main))) :
    let q : ℝ := (Fintype.card F : ℝ)
    let D : ℝ := 2 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ))
    let L : Fin J_max → Finset (TruncPoly F m) := fun j =>
      Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
    ∃ (j₁ j₂ : Fin J_max),
      (1 / D) * l2NormSq ν ≤
        (((2 : ℝ) ^ j₁.1)⁻¹) ^ 2 * (((2 : ℝ) ^ j₂.1)⁻¹) ^ 2 *
          (∑ b : (TruncPoly F m)ˣ,
            σ b * l2NormSq (addConv (indFinset (L j₁)) (unitMulPush b (indFinset (L j₂))))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq_nat
    linarith
  have hJ_pos : (0 : ℝ) < (J_max : ℝ) := by exact_mod_cast (by omega : 0 < J_max)
  set D : ℝ := 2 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ))
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set δ : ℝ := ((2 : ℝ) ^ J_max)⁻¹
  let ν_main : TruncPoly F m → ℝ := fun x => if δ < ν x then ν x else 0
  have hν_main_nn : ∀ x, 0 ≤ ν_main x := fun x => by
    dsimp only [ν_main]; split_ifs <;> [exact hν_nonneg x; exact le_rfl]
  let w : Fin J_max → ℝ := fun j => ((2 : ℝ) ^ j.1)⁻¹
  let L : Fin J_max → Finset (TruncPoly F m) := fun j =>
    Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
  have hν_le_one : ∀ x, ν x ≤ 1 := fun x =>
    (Finset.single_le_sum (fun y _ => hν_nonneg y) (Finset.mem_univ x)).trans hν_sum
  have hν_main_dyadic : ∀ x, ν_main x ≤ ∑ j : Fin J_max, w j * indFinset (L j) x := by
    intro x
    dsimp only [ν_main]
    split_ifs with hx
    · obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := exists_dyadic_level hx (hν_le_one x)
      have hx_mem : x ∈ L j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj₀_lo, hj₀_hi⟩
      calc
        ν x ≤ w j₀ * indFinset (L j₀) x := by simp [w, indFinset, hx_mem, hj₀_hi]
        _ ≤ ∑ j : Fin J_max, w j * indFinset (L j) x :=
          Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (indFinset_nonneg _ _))
            (Finset.mem_univ j₀)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indFinset_nonneg _ _)
  have hcard_prod :
      ((Finset.univ : Finset (Fin J_max × Fin J_max)).card : ℝ) = (J_max : ℝ) ^ 2 := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hconv_dyadic : ∀ b : (TruncPoly F m)ˣ,
      l2NormSq (addConv ν_main (unitMulPush b ν_main)) ≤
        (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
          (w p.1) ^ 2 * (w p.2) ^ 2 *
            l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2)))) := by
    intro b
    have hpt : ∀ z : TruncPoly F m,
        addConv ν_main (unitMulPush b ν_main) z ≤
          ∑ p : Fin J_max × Fin J_max,
            w p.1 * w p.2 * addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z := by
      intro z
      rw [Fintype.sum_prod_type]
      dsimp only [addConv, unitMulPush]
      calc
        ∑ y : TruncPoly F m, ν_main y * ν_main ((b⁻¹ : (TruncPoly F m)ˣ).val * (z - y))
          ≤ ∑ y : TruncPoly F m,
              (∑ j₁ : Fin J_max, w j₁ * indFinset (L j₁) y) *
                (∑ j₂ : Fin J_max,
                  w j₂ * indFinset (L j₂) ((b⁻¹ : (TruncPoly F m)ˣ).val * (z - y))) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul (hν_main_dyadic y) (hν_main_dyadic _) (hν_main_nn _)
                (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indFinset_nonneg _ _))
        _ = ∑ j₁ : Fin J_max, ∑ j₂ : Fin J_max,
              w j₁ * w j₂ *
                ∑ y : TruncPoly F m,
                  indFinset (L j₁) y *
                    indFinset (L j₂) ((b⁻¹ : (TruncPoly F m)ˣ).val * (z - y)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            refine Finset.sum_congr rfl fun y _ => by ring
    have hsq_pt : ∀ z : TruncPoly F m,
        (addConv ν_main (unitMulPush b ν_main) z) ^ 2 ≤
          (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
            (w p.1) ^ 2 * (w p.2) ^ 2 *
              (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z) ^ 2 := by
      intro z
      have h1 : (addConv ν_main (unitMulPush b ν_main) z) ^ 2 ≤
          (∑ p : Fin J_max × Fin J_max,
            w p.1 * w p.2 * addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z) ^ 2 :=
        pow_le_pow_left₀ (addConv_nonneg hν_main_nn (fun _ => hν_main_nn _) z) (hpt z) 2
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J_max × Fin J_max))
        (fun _ => (1 : ℝ))
        (fun p => w p.1 * w p.2 *
          addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_prod] at hCS
      refine h1.trans (hCS.trans_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    unfold l2NormSq
    calc
      ∑ z, (addConv ν_main (unitMulPush b ν_main) z) ^ 2
        ≤ ∑ z, (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
            (w p.1) ^ 2 * (w p.2) ^ 2 *
              (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z) ^ 2 :=
          Finset.sum_le_sum fun z _ => hsq_pt z
      _ = (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
            (w p.1) ^ 2 * (w p.2) ^ 2 *
              ∑ z, (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))) z) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hsum_dyadic :
      (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
        (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
          (w p.1) ^ 2 * (w p.2) ^ 2 *
            (∑ b : (TruncPoly F m)ˣ,
              σ b * l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))))) := by
    calc
      (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν
        ≤ ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν_main (unitMulPush b ν_main)) :=
          hmain_fail
      _ ≤ ∑ b : (TruncPoly F m)ˣ,
            σ b * ((J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
              (w p.1) ^ 2 * (w p.2) ^ 2 *
                l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))))) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hconv_dyadic b) (hσ_nonneg b)
      _ = (J_max : ℝ) ^ 2 * ∑ p : Fin J_max × Fin J_max,
            (w p.1) ^ 2 * (w p.2) ^ 2 *
              (∑ b : (TruncPoly F m)ˣ,
                σ b * l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))))) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring
  have hex_pair :
      ∃ p : Fin J_max × Fin J_max,
        (1 / D) * l2NormSq ν ≤
          (w p.1) ^ 2 * (w p.2) ^ 2 *
            (∑ b : (TruncPoly F m)ˣ,
              σ b * l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))))) := by
    by_contra hnone
    push Not at hnone
    have hlt :
        ∑ p : Fin J_max × Fin J_max,
            (w p.1) ^ 2 * (w p.2) ^ 2 *
              (∑ b : (TruncPoly F m)ˣ,
                σ b * l2NormSq (addConv (indFinset (L p.1)) (unitMulPush b (indFinset (L p.2))))) <
          ∑ _p : Fin J_max × Fin J_max, (1 / D) * l2NormSq ν := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun p _ => hnone p
      exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard_prod] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (J_max : ℝ) ^ 2)
    have hRHS :
        (J_max : ℝ) ^ 2 * ((J_max : ℝ) ^ 2 * ((1 / D) * l2NormSq ν)) =
          (1 / 2) * q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
      dsimp only [D]
      rw [neg_mul, Real.rpow_neg hq_pos.le]
      field_simp
    linarith
  rcases hex_pair with ⟨⟨j₁, j₂⟩, hpair⟩
  exact ⟨j₁, j₂, hpair⟩

/-- Helper 4B-2: Converts the winning dyadic pair `(j₁, j₂)` into size bounds on `A₁ = L j₁`,
`A₂ = L j₂` and extracts the high-energy unit set `B₁` with `σ(B₁) ≥ 1 / (32 * D)`. -/
private lemma dyadic_pair_to_comparable_B₁
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ)
    (ν : TruncPoly F m → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x ≤ 1)
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ_nonneg : ∀ b, 0 ≤ σ b) (hσ_sum : ∑ b, σ b ≤ 1)
    (hl2_pos : 0 < l2NormSq ν)
    (D : ℝ) (hD_pos : 0 < D)
    (J_max : ℕ) (j₁ j₂ : Fin J_max)
    (hpair :
      let L : Fin J_max → Finset (TruncPoly F m) := fun j =>
        Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
      (1 / D) * l2NormSq ν ≤
        (((2 : ℝ) ^ j₁.1)⁻¹) ^ 2 * (((2 : ℝ) ^ j₂.1)⁻¹) ^ 2 *
          (∑ b : (TruncPoly F m)ˣ,
            σ b * l2NormSq (addConv (indFinset (L j₁)) (unitMulPush b (indFinset (L j₂)))))) :
    let L : Fin J_max → Finset (TruncPoly F m) := fun j =>
      Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
    ∃ (B₁ : Finset (TruncPoly F m)ˣ),
      (L j₁).Nonempty ∧ (L j₂).Nonempty ∧
      1 / (8 * D) ≤ ((2 : ℝ) ^ j₁.1)⁻¹ * ((L j₁).card : ℝ) ∧
      ((L j₁).card : ℝ) ≤ 16 * D / l2NormSq ν ∧
      ((L j₂).card : ℝ) ≤ (256 * D ^ 2) * ((L j₁).card : ℝ) ∧
      1 / (32 * D) ≤ ∑ b ∈ B₁, σ b ∧
      ∀ b ∈ B₁,
        ((L j₁).card : ℝ) ^ 2 * ((L j₂).card : ℝ) / (32 * D) ≤
          l2NormSq (addConv (indFinset (L j₁)) (unitMulPush b (indFinset (L j₂)))) := by
  let w : Fin J_max → ℝ := fun j => ((2 : ℝ) ^ j.1)⁻¹
  let L : Fin J_max → Finset (TruncPoly F m) := fun j =>
    Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
  set A₁ : Finset (TruncPoly F m) := L j₁
  set A₂ : Finset (TruncPoly F m) := L j₂
  set w₁ : ℝ := w j₁
  set w₂ : ℝ := w j₂
  have hw₁_pos : 0 < w₁ := by dsimp only [w₁, w]; positivity
  have hw₂_pos : 0 < w₂ := by dsimp only [w₂, w]; positivity
  have hL_l1 : ∀ j : Fin J_max, w j * ((L j).card : ℝ) ≤ 2 := by
    intro j
    have hsum_L : ((L j).card : ℝ) * ((2 : ℝ) ^ (j.1 + 1))⁻¹ ≤ ∑ x ∈ L j, ν x := by
      calc
        ((L j).card : ℝ) * ((2 : ℝ) ^ (j.1 + 1))⁻¹
          = ∑ _x ∈ L j, ((2 : ℝ) ^ (j.1 + 1))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ L j, ν x := Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2.1
    have hle1 : ∑ x ∈ L j, ν x ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hν_nonneg x).trans hν_sum
    have hw_eq : w j = 2 * ((2 : ℝ) ^ (j.1 + 1))⁻¹ := by
      dsimp only [w]; rw [pow_succ]; field_simp
    rw [hw_eq]
    linarith
  have hL_l2 : ∀ j : Fin J_max, (w j) ^ 2 * ((L j).card : ℝ) ≤ 4 * l2NormSq ν := by
    intro j
    have hsum_L : ((L j).card : ℝ) * (((2 : ℝ) ^ (j.1 + 1))⁻¹) ^ 2 ≤ l2NormSq ν := by
      unfold l2NormSq
      calc
        ((L j).card : ℝ) * (((2 : ℝ) ^ (j.1 + 1))⁻¹) ^ 2
          = ∑ _x ∈ L j, (((2 : ℝ) ^ (j.1 + 1))⁻¹) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ L j, (ν x) ^ 2 := Finset.sum_le_sum fun x hx =>
            pow_le_pow_left₀ (by positivity) (le_of_lt (Finset.mem_filter.mp hx).2.1) 2
        _ ≤ ∑ x : TruncPoly F m, (ν x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg _
    have hw_eq : (w j) ^ 2 = 4 * (((2 : ℝ) ^ (j.1 + 1))⁻¹) ^ 2 := by
      dsimp only [w]; rw [pow_succ]; field_simp; ring
    rw [hw_eq]
    linarith
  have hA₁_l1_ub : w₁ * (A₁.card : ℝ) ≤ 2 := hL_l1 j₁
  have hA₂_l1_ub : w₂ * (A₂.card : ℝ) ≤ 2 := hL_l1 j₂
  have hA₁_l2_ub : w₁ ^ 2 * (A₁.card : ℝ) ≤ 4 * l2NormSq ν := hL_l2 j₁
  have hA₂_l2_ub : w₂ ^ 2 * (A₂.card : ℝ) ≤ 4 * l2NormSq ν := hL_l2 j₂
  let Eb : (TruncPoly F m)ˣ → ℝ := fun b =>
    l2NormSq (addConv (indFinset A₁) (unitMulPush b (indFinset A₂)))
  have hsum_Eb_left : ∑ b, σ b * Eb b ≤ (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) := by
    calc
      ∑ b, σ b * Eb b
        ≤ ∑ b, σ b * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (trivial_energy_ub_left A₁ A₂ b) (hσ_nonneg b)
      _ = (∑ b, σ b) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hσ_sum (by positivity)
      _ = (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) := one_mul _
  have hsum_Eb_right : ∑ b, σ b * Eb b ≤ (A₁.card : ℝ) * (A₂.card : ℝ) ^ 2 := by
    calc
      ∑ b, σ b * Eb b
        ≤ ∑ b, σ b * ((A₁.card : ℝ) * (A₂.card : ℝ) ^ 2) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (trivial_energy_ub_right A₁ A₂ b) (hσ_nonneg b)
      _ = (∑ b, σ b) * ((A₁.card : ℝ) * (A₂.card : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((A₁.card : ℝ) * (A₂.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hσ_sum (by positivity)
      _ = (A₁.card : ℝ) * (A₂.card : ℝ) ^ 2 := one_mul _
  have hpair_left : (1 / D) * l2NormSq ν ≤ w₁ ^ 2 * w₂ ^ 2 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) :=
    hpair.trans (mul_le_mul_of_nonneg_left hsum_Eb_left (by positivity))
  have hpair_right : (1 / D) * l2NormSq ν ≤ w₁ ^ 2 * w₂ ^ 2 * ((A₁.card : ℝ) * (A₂.card : ℝ) ^ 2) :=
    hpair.trans (mul_le_mul_of_nonneg_left hsum_Eb_right (by positivity))
  have hw₁A₁_sq_lb : 1 / (4 * D) ≤ (w₁ * (A₁.card : ℝ)) ^ 2 := by
    have h1 : (1 / D) * l2NormSq ν ≤ (w₁ * (A₁.card : ℝ)) ^ 2 * (4 * l2NormSq ν) := by
      calc
        (1 / D) * l2NormSq ν
          ≤ (w₁ * (A₁.card : ℝ)) ^ 2 * (w₂ ^ 2 * (A₂.card : ℝ)) := by linarith [hpair_left]
        _ ≤ (w₁ * (A₁.card : ℝ)) ^ 2 * (4 * l2NormSq ν) :=
            mul_le_mul_of_nonneg_left hA₂_l2_ub (sq_nonneg _)
    have h2 : (1 / (4 * D)) * (4 * l2NormSq ν) ≤ (w₁ * (A₁.card : ℝ)) ^ 2 * (4 * l2NormSq ν) := by
      have : (1 / (4 * D)) * (4 * l2NormSq ν) = (1 / D) * l2NormSq ν := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hw₁A₁_lb : 1 / (8 * D) ≤ w₁ * (A₁.card : ℝ) := by
    have h1 : (w₁ * (A₁.card : ℝ)) ^ 2 ≤ 2 * (w₁ * (A₁.card : ℝ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hA₁_l1_ub (by positivity)
    have h2 : 2 * (1 / (8 * D)) = 1 / (4 * D) := by ring
    linarith
  have hw₁sqA₁_lb : (1 / (4 * D)) * l2NormSq ν ≤ w₁ ^ 2 * (A₁.card : ℝ) := by
    have hsq : (w₂ * (A₂.card : ℝ)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA₂_l1_ub 2
      norm_num at this; exact this
    have h1 : (1 / D) * l2NormSq ν ≤ (w₁ ^ 2 * (A₁.card : ℝ)) * 4 := by
      calc
        (1 / D) * l2NormSq ν
          ≤ (w₁ ^ 2 * (A₁.card : ℝ)) * (w₂ * (A₂.card : ℝ)) ^ 2 := by linarith [hpair_right]
        _ ≤ (w₁ ^ 2 * (A₁.card : ℝ)) * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : ((1 / (4 * D)) * l2NormSq ν) * 4 = (1 / D) * l2NormSq ν := by ring
    linarith
  have hw₂sqA₂_lb : (1 / (4 * D)) * l2NormSq ν ≤ w₂ ^ 2 * (A₂.card : ℝ) := by
    have hsq : (w₁ * (A₁.card : ℝ)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA₁_l1_ub 2
      norm_num at this; exact this
    have h1 : (1 / D) * l2NormSq ν ≤ (w₂ ^ 2 * (A₂.card : ℝ)) * 4 := by
      calc
        (1 / D) * l2NormSq ν
          ≤ (w₂ ^ 2 * (A₂.card : ℝ)) * (w₁ * (A₁.card : ℝ)) ^ 2 := by linarith [hpair_left]
        _ ≤ (w₂ ^ 2 * (A₂.card : ℝ)) * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : ((1 / (4 * D)) * l2NormSq ν) * 4 = (1 / D) * l2NormSq ν := by ring
    linarith
  have hA₁_ne : A₁.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hw₁A₁_lb
    have : (0 : ℝ) < 1 / (8 * D) := by positivity
    linarith
  have hA₂_ne : A₂.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hw₂sqA₂_lb
    have : (0 : ℝ) < (1 / (4 * D)) * l2NormSq ν := by positivity
    linarith
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁_ne.card_pos
  have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
  have hA₁_ub : (A₁.card : ℝ) ≤ 16 * D / l2NormSq ν := by
    have h1 : (A₁.card : ℝ) * (w₁ ^ 2 * (A₁.card : ℝ)) = (w₁ * (A₁.card : ℝ)) ^ 2 := by ring
    have hsq : (w₁ * (A₁.card : ℝ)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA₁_l1_ub 2
      norm_num at this; exact this
    have h2 : (A₁.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν) ≤ 4 := by
      calc
        (A₁.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν)
          ≤ (A₁.card : ℝ) * (w₁ ^ 2 * (A₁.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hw₁sqA₁_lb (Nat.cast_nonneg _)
        _ = (w₁ * (A₁.card : ℝ)) ^ 2 := h1
        _ ≤ 4 := hsq
    rw [le_div_iff₀ hl2_pos]
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * D)
    have hL : (A₁.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν) * (4 * D) =
        (A₁.card : ℝ) * l2NormSq ν := by field_simp
    linarith
  have hA₁_lb : 1 / (16 * D * l2NormSq ν) ≤ (A₁.card : ℝ) := by
    have h1 : (A₁.card : ℝ) * (w₁ ^ 2 * (A₁.card : ℝ)) = (w₁ * (A₁.card : ℝ)) ^ 2 := by ring
    have h2 : 1 / (4 * D) ≤ (A₁.card : ℝ) * (4 * l2NormSq ν) := by
      calc
        1 / (4 * D) ≤ (w₁ * (A₁.card : ℝ)) ^ 2 := hw₁A₁_sq_lb
        _ = (A₁.card : ℝ) * (w₁ ^ 2 * (A₁.card : ℝ)) := h1.symm
        _ ≤ (A₁.card : ℝ) * (4 * l2NormSq ν) :=
            mul_le_mul_of_nonneg_left hA₁_l2_ub (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * D)
    have hL : (1 / (4 * D)) * (4 * D) = 1 := by field_simp
    linarith
  have hA₂_ub : (A₂.card : ℝ) ≤ 16 * D / l2NormSq ν := by
    have h1 : (A₂.card : ℝ) * (w₂ ^ 2 * (A₂.card : ℝ)) = (w₂ * (A₂.card : ℝ)) ^ 2 := by ring
    have hsq : (w₂ * (A₂.card : ℝ)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA₂_l1_ub 2
      norm_num at this; exact this
    have h2 : (A₂.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν) ≤ 4 := by
      calc
        (A₂.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν)
          ≤ (A₂.card : ℝ) * (w₂ ^ 2 * (A₂.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hw₂sqA₂_lb (Nat.cast_nonneg _)
        _ = (w₂ * (A₂.card : ℝ)) ^ 2 := h1
        _ ≤ 4 := hsq
    rw [le_div_iff₀ hl2_pos]
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * D)
    have hL : (A₂.card : ℝ) * ((1 / (4 * D)) * l2NormSq ν) * (4 * D) =
        (A₂.card : ℝ) * l2NormSq ν := by field_simp
    linarith
  have hA₂_le_A₁ : (A₂.card : ℝ) ≤ (256 * D ^ 2) * (A₁.card : ℝ) := by
    calc
      (A₂.card : ℝ) ≤ 16 * D / l2NormSq ν := hA₂_ub
      _ = (256 * D ^ 2) * (1 / (16 * D * l2NormSq ν)) := by field_simp; ring
      _ ≤ (256 * D ^ 2) * (A₁.card : ℝ) := mul_le_mul_of_nonneg_left hA₁_lb (by positivity)
  have havg_Eb : (1 / (16 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) ≤ ∑ b, σ b * Eb b := by
    have hsq : (w₁ * (A₁.card : ℝ)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA₁_l1_ub 2
      norm_num at this; exact this
    have hprod_ub :
        w₁ ^ 2 * w₂ ^ 2 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) ≤ 16 * l2NormSq ν := by
      calc
        w₁ ^ 2 * w₂ ^ 2 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ))
          = (w₁ * (A₁.card : ℝ)) ^ 2 * (w₂ ^ 2 * (A₂.card : ℝ)) := by ring
        _ ≤ 4 * (4 * l2NormSq ν) := mul_le_mul hsq hA₂_l2_ub (by positivity) (by norm_num)
        _ = 16 * l2NormSq ν := by ring
    have h1 :
        w₁ ^ 2 * w₂ ^ 2 * ((1 / (16 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ))) ≤
          w₁ ^ 2 * w₂ ^ 2 * ∑ b, σ b * Eb b := by
      calc
        w₁ ^ 2 * w₂ ^ 2 * ((1 / (16 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)))
          = (1 / (16 * D)) * (w₁ ^ 2 * w₂ ^ 2 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ))) := by ring
        _ ≤ (1 / (16 * D)) * (16 * l2NormSq ν) :=
            mul_le_mul_of_nonneg_left hprod_ub (by positivity)
        _ = (1 / D) * l2NormSq ν := by field_simp
        _ ≤ w₁ ^ 2 * w₂ ^ 2 * ∑ b, σ b * Eb b := hpair
    exact le_of_mul_le_mul_left h1 (by positivity)
  let B₁ : Finset (TruncPoly F m)ˣ :=
    Finset.univ.filter (fun b => (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D) ≤ Eb b)
  have hB₁_mass : 1 / (32 * D) ≤ ∑ b ∈ B₁, σ b := by
    have hsplit : ∑ b, σ b * Eb b =
        (∑ b ∈ B₁, σ b * Eb b) + (∑ b ∈ Finset.univ \ B₁, σ b * Eb b) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hB₁_ub : ∑ b ∈ B₁, σ b * Eb b ≤ ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) * ∑ b ∈ B₁, σ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        σ b * Eb b ≤ σ b * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (trivial_energy_ub_left A₁ A₂ b) (hσ_nonneg b)
        _ = ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) * σ b := mul_comm _ _
    have hrest_ub : ∑ b ∈ Finset.univ \ B₁, σ b * Eb b ≤
        (1 / (32 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) := by
      have hterm_nn : 0 ≤ (A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D) := by positivity
      calc
        ∑ b ∈ Finset.univ \ B₁, σ b * Eb b
          ≤ ∑ b ∈ Finset.univ \ B₁, σ b * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hnot : ¬ ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D) ≤ Eb b) := by
              intro hmem
              exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmem⟩)
            exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hnot)) (hσ_nonneg b)
        _ = (∑ b ∈ Finset.univ \ B₁, σ b) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ) / (32 * D)) := by
            refine mul_le_mul_of_nonneg_right ?_ hterm_nn
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun b _ _ => hσ_nonneg b).trans hσ_sum
        _ = (1 / (32 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) := by ring
    have hcomb :
        (1 / (32 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) ≤
          ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) * ∑ b ∈ B₁, σ b := by
      have hhalf :
          (1 / (16 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) -
            (1 / (32 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) =
          (1 / (32 * D)) * ((A₁.card : ℝ) ^ 2 * (A₂.card : ℝ)) := by ring
      linarith
    rw [mul_comm] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  exact ⟨B₁, hA₁_ne, hA₂_ne, hw₁A₁_lb, hA₁_ub, hA₂_le_A₁, hB₁_mass,
    fun b hb => (Finset.mem_filter.mp hb).2⟩

/-- Pure algebraic constant identities for Step 1 (parameterized by an abstract `D : ℝ` so no
large-exponent expansion is ever triggered). -/
private lemma step1_poly_const_identities (D : ℝ) :
    let M_e : ℝ := 32 * D
    let R_sz : ℝ := 256 * D ^ 2
    let M₁ : ℝ := 16 * M_e
    let M₂ : ℝ := 16 * M_e * R_sz
    let L₀ : ℝ := 2 ^ 14 * M_e ^ 6 * R_sz ^ 4
    L₀ ^ 2 = (2 : ℝ) ^ 152 * D ^ 28 ∧
    2 * M₂ ^ 2 = (2 : ℝ) ^ 35 * D ^ 6 ∧
    2 * M₂ ^ 2 * L₀ = (2 : ℝ) ^ 111 * D ^ 20 ∧
    4 * M₁ ^ 2 * M₂ ^ 2 * (32 * D) = (2 : ℝ) ^ 59 * D ^ 9 ∧
    16 * D * M₁ = (2 : ℝ) ^ 13 * D ^ 2 := by
  intro M_e R_sz M₁ M₂ L₀
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
  have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
  have hM_e : M_e = (2 : ℝ) ^ 5 * D := by dsimp only [M_e]; rw [h32]
  have hR_sz : R_sz = (2 : ℝ) ^ 8 * D ^ 2 := by dsimp only [R_sz]; rw [h256]
  have hM₁ : M₁ = (2 : ℝ) ^ 9 * D := by
    dsimp only [M₁]; rw [h16, hM_e, ← mul_assoc, ← pow_add]
  have hM₂ : M₂ = (2 : ℝ) ^ 17 * D ^ 3 := by
    dsimp only [M₂]; rw [h16, hM_e, hR_sz]
    calc
      (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 5 * D) * ((2 : ℝ) ^ 8 * D ^ 2)
        = ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 5 * (2 : ℝ) ^ 8) * (D * D ^ 2) := by ring
      _ = (2 : ℝ) ^ 17 * D ^ 3 := by rw [← pow_add, ← pow_add]; ring
  have hL₀ : L₀ = (2 : ℝ) ^ 76 * D ^ 14 := by
    dsimp only [L₀]; rw [hM_e, hR_sz, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    calc
      (2 : ℝ) ^ 14 * ((2 : ℝ) ^ (5 * 6) * D ^ 6) * ((2 : ℝ) ^ (8 * 4) * D ^ (2 * 4))
        = ((2 : ℝ) ^ 14 * (2 : ℝ) ^ 30 * (2 : ℝ) ^ 32) * (D ^ 6 * D ^ 8) := by ring
      _ = (2 : ℝ) ^ 76 * D ^ 14 := by rw [← pow_add, ← pow_add, ← pow_add]
  have hM_int : 2 * M₂ ^ 2 = (2 : ℝ) ^ 35 * D ^ 6 := by
    rw [hM₂, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
  refine ⟨?_, hM_int, ?_, ?_, ?_⟩
  · rw [hL₀, mul_pow, ← pow_mul, ← pow_mul]
  · rw [hM_int, hL₀]
    calc
      (2 : ℝ) ^ 35 * D ^ 6 * ((2 : ℝ) ^ 76 * D ^ 14)
        = ((2 : ℝ) ^ 35 * (2 : ℝ) ^ 76) * (D ^ 6 * D ^ 14) := by ring
      _ = (2 : ℝ) ^ 111 * D ^ 20 := by rw [← pow_add, ← pow_add]
  · rw [h4, h32, hM₁, hM₂, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    calc
      (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (9 * 2) * D ^ 2) * ((2 : ℝ) ^ (17 * 2) * D ^ (3 * 2)) *
          ((2 : ℝ) ^ 5 * D)
        = ((2 : ℝ) ^ 2 * (2 : ℝ) ^ 18 * (2 : ℝ) ^ 34 * (2 : ℝ) ^ 5) * (D ^ 2 * D ^ 6 * D) := by
            ring
      _ = (2 : ℝ) ^ 59 * D ^ 9 := by rw [← pow_add, ← pow_add, ← pow_add]; ring
  · rw [h16, hM₁]
    calc
      (2 : ℝ) ^ 4 * D * ((2 : ℝ) ^ 9 * D) = ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 9) * (D * D) := by ring
      _ = (2 : ℝ) ^ 13 * D ^ 2 := by rw [← pow_add, sq]

/-- Helper 4C: Transfers the prefix Frostman bound from `ν` to any dense subset `A₁₀ ⊆ L j₁`
of a dyadic level set with `1 / (8 * D) ≤ w₁ * |L j₁|` and `|L j₁| ≤ M₁ * |A₁₀|`. -/
private lemma level_subset_prefix_frostman
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm_pos : (0 : ℝ) < (m : ℝ))
    (ν : TruncPoly F m → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x)
    (j₁ : ℕ) (A₁ A₁₀ : Finset (TruncPoly F m))
    (hA₁_sub_lvl : ∀ x ∈ A₁, ((2 : ℝ) ^ (j₁ + 1))⁻¹ < ν x)
    (hA₁₀_sub_A₁ : A₁₀ ⊆ A₁)
    (D M₁ C_sl : ℝ) (hD_pos : 0 < D) (hC_sl_pos : 0 < C_sl)
    (hconst : 16 * D * M₁ = C_sl)
    (hw₁A₁_lb : 1 / (8 * D) ≤ ((2 : ℝ) ^ j₁)⁻¹ * (A₁.card : ℝ))
    (hA₁_le_A₁₀ : (A₁.card : ℝ) ≤ M₁ * (A₁₀.card : ℝ))
    (κ_ν ε_F : ℝ)
    {r : ℕ} (hr : r ≤ m) (y : TruncPoly F r)
    (hfrost_y : pushProj hr ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (r : ℝ) + ε_F * (m : ℝ))) :
    ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) *
        (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
      (A₁₀.card : ℝ) *
        (Fintype.card F : ℝ) ^
          ((ε_F + Real.log C_sl / ((m : ℝ) * Real.log (Fintype.card F : ℝ))) * (m : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq_nat
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  set w₁ : ℝ := ((2 : ℝ) ^ j₁)⁻¹
  have hfilt_sub : A₁₀.filter (fun x => truncMap hr x = y) ⊆
      A₁.filter (fun x => truncMap hr x = y) :=
    Finset.filter_subset_filter _ hA₁₀_sub_A₁
  have hpush_lb :
      (w₁ / 2) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) ≤ pushProj hr ν y := by
    have hw₁_half : ((2 : ℝ) ^ (j₁ + 1))⁻¹ = w₁ / 2 := by
      dsimp only [w₁]; rw [pow_succ]; field_simp
    rw [← hw₁_half]
    unfold pushProj
    calc
      ((2 : ℝ) ^ (j₁ + 1))⁻¹ * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ)
        = ∑ _x ∈ A₁.filter (fun x => truncMap hr x = y), ((2 : ℝ) ^ (j₁ + 1))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ A₁.filter (fun x => truncMap hr x = y), ν x :=
            Finset.sum_le_sum fun x hx => le_of_lt (hA₁_sub_lvl x (Finset.mem_filter.mp hx).1)
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => truncMap hr x = y), ν x :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ (Finset.subset_univ _))
              fun x _ _ => hν_nonneg x
  have hfilt_le_push :
      ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) ≤
        C_sl * (A₁₀.card : ℝ) * pushProj hr ν y := by
    have hcard_mono : ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) ≤
        ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hfilt_sub)
    have hhalf_lb : 1 / (16 * D) ≤ w₁ * (A₁.card : ℝ) / 2 := by
      have hdiv : (1 / (8 * D)) / 2 = 1 / (16 * D) := by ring
      linarith
    have h1 : (1 / (16 * D)) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) ≤
        (A₁.card : ℝ) * pushProj hr ν y := by
      calc
        (1 / (16 * D)) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ)
          ≤ (w₁ * (A₁.card : ℝ) / 2) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf_lb (Nat.cast_nonneg _)
        _ = (A₁.card : ℝ) * ((w₁ / 2) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ)) := by
            ring
        _ ≤ (A₁.card : ℝ) * pushProj hr ν y :=
            mul_le_mul_of_nonneg_left hpush_lb (Nat.cast_nonneg _)
    have h2 : ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) ≤
        16 * D * (A₁.card : ℝ) * pushProj hr ν y := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * D)
      have hL : 16 * D * ((1 / (16 * D)) * ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ)) =
          ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) := by field_simp
      linarith
    calc
      ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ)
        ≤ ((A₁.filter (fun x => truncMap hr x = y)).card : ℝ) := hcard_mono
      _ ≤ 16 * D * (A₁.card : ℝ) * pushProj hr ν y := h2
      _ ≤ 16 * D * (M₁ * (A₁₀.card : ℝ)) * pushProj hr ν y := by
          have hpush_nn : 0 ≤ pushProj hr ν y := pushProj_nonneg hr hν_nonneg y
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA₁_le_A₁₀ (by positivity)) hpush_nn
      _ = C_sl * (A₁₀.card : ℝ) * pushProj hr ν y := by rw [← hconst]; ring
  have hrpow_slack :
      q ^ ((ε_F + Real.log C_sl / ((m : ℝ) * Real.log q)) * (m : ℝ)) =
        C_sl * q ^ (ε_F * (m : ℝ)) := by
    have hexp :
        (ε_F + Real.log C_sl / ((m : ℝ) * Real.log q)) * (m : ℝ) =
          ε_F * (m : ℝ) + Real.log C_sl / Real.log q := by
      field_simp
    rw [hexp, Real.rpow_add hq_pos]
    have hlog : q ^ (Real.log C_sl / Real.log q) = C_sl := by
      rw [Real.rpow_def_of_pos hq_pos]
      have hcancel : Real.log q * (Real.log C_sl / Real.log q) = Real.log C_sl := by field_simp
      rw [hcancel, Real.exp_log hC_sl_pos]
    rw [hlog, mul_comm]
  calc
    ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) * q ^ (κ_ν * (r : ℝ))
      ≤ (C_sl * (A₁₀.card : ℝ) * pushProj hr ν y) * q ^ (κ_ν * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hfilt_le_push (Real.rpow_nonneg hq_pos.le _)
    _ ≤ (C_sl * (A₁₀.card : ℝ) * q ^ (-κ_ν * (r : ℝ) + ε_F * (m : ℝ))) * q ^ (κ_ν * (r : ℝ)) := by
        gcongr
    _ = (A₁₀.card : ℝ) * (C_sl * (q ^ (-κ_ν * (r : ℝ) + ε_F * (m : ℝ)) * q ^ (κ_ν * (r : ℝ)))) := by
        ring
    _ = (A₁₀.card : ℝ) * (C_sl * q ^ (ε_F * (m : ℝ))) := by
        rw [← Real.rpow_add hq_pos]
        congr 3
        ring
    _ = (A₁₀.card : ℝ) * q ^ ((ε_F + Real.log C_sl / ((m : ℝ) * Real.log q)) * (m : ℝ)) := by
        rw [hrpow_slack]

/-- **End-to-End Measure-Theoretic Step 1 Front-Half (`measure_flattening_failure_to_step1_sets`)**:
given nonnegative sub-probability measures `ν` on `TruncPoly F m` and `σ` on `(TruncPoly F m)ˣ`
violating `L²`-flattening at gain `ε_flat`, executes:
1. dyadic truncation at depth `J_max = ⌈3 m log q / log 2⌉ + 2` (discarding the `≤ 2^{-J_max}` tail);
2. dyadic level-set decomposition + Cauchy–Schwarz + pigeonhole to a comparable pair `(A₁, A₂)`
   with high additive energy on a large-`σ`-mass set `B₁`;
3. `bsg2_to_witness_and_doubling` (from `AddCombi.BSG₂` + Ruzsa triangle inequality);
4. `double_cs_extract_Bstar` to produce `(A₁₀, A₂₁, Bstar, bstar)` matching the exact input
   interface of `theorem1_5_subhalf_steps123_assembly ggmt_pfr_proved`. -/
theorem measure_flattening_failure_to_step1_sets
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m)
    (ν : TruncPoly F m → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x ≤ 1)
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ_nonneg : ∀ b, 0 ≤ σ b) (hσ_sum : ∑ b, σ b ≤ 1)
    (η ε_flat κ_ν ε_F : ℝ)
    (hη_pos : 0 < η) (hε_nonneg : 0 ≤ ε_flat) (hε_le : ε_flat ≤ 1)
    (h_l2 : (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν)
    (h_frost : ∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      ∀ y : TruncPoly F r,
        pushProj hr ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (r : ℝ) + ε_F * (m : ℝ)))
    (h_fail : (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)))
    (h_codim_thresh :
      let J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log (Fintype.card F : ℝ) / Real.log 2) + 2
      32 * (J_max : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ (ε_flat * (m : ℝ)) ≤
        (Fintype.card F : ℝ) ^ ((η / 2) * (m : ℝ))) :
    let J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log (Fintype.card F : ℝ) / Real.log 2) + 2
    let D : ℝ := 2 * (J_max : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ (ε_flat * (m : ℝ))
    let K : ℝ := (2 : ℝ) ^ 152 * D ^ 28
    let M_int : ℝ := (2 : ℝ) ^ 35 * D ^ 6
    let L_diff : ℝ := (2 : ℝ) ^ 111 * D ^ 20
    let ε_F' : ℝ :=
      ε_F + Real.log ((2 : ℝ) ^ 13 * D ^ 2) / ((m : ℝ) * Real.log (Fintype.card F : ℝ))
    ∃ (A₁₀ A₂₁ : Finset (TruncPoly F m)) (Bstar : Finset (TruncPoly F m)ˣ)
      (bstar : (TruncPoly F m)ˣ),
      A₁₀.Nonempty ∧ A₂₁.Nonempty ∧
      1 ≤ K ∧ 1 ≤ M_int ∧ 1 ≤ L_diff ∧
      ((A₁₀ + A₁₀).card : ℝ) ≤ K * (A₁₀.card : ℝ) ∧
      ((A₂₁ + A₂₁).card : ℝ) ≤ K * (A₂₁.card : ℝ) ∧
      bstar ∈ Bstar ∧
      1 / ((2 : ℝ) ^ 59 * D ^ 9) ≤ ∑ b ∈ Bstar, σ b ∧
      (∀ b ∈ Bstar, ∃ (A' A'' : Finset (TruncPoly F m)),
        (A' ∩ A₁₀).Nonempty ∧ (A'' ∩ A₂₁).Nonempty ∧
        (A₁₀.card : ℝ) ≤ M_int * ((A' ∩ A₁₀).card : ℝ) ∧
        (A₂₁.card : ℝ) ≤ M_int * ((A'' ∩ A₂₁).card : ℝ) ∧
        ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A' ∩ A₁₀).card : ℝ) ∧
        ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A'' ∩ A₂₁).card : ℝ)) ∧
      (A₁₀.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η / 2) * (m : ℝ)) ∧
      (∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
        ∀ y : TruncPoly F r,
          ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) *
              (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
            (A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F' * (m : ℝ))) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq_nat
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) + 2
  have hJ_ge2 : 2 ≤ J_max := Nat.le_add_left 2 _
  have hq_eps_ge1 : (1 : ℝ) ≤ q ^ (ε_flat * (m : ℝ)) :=
    Real.one_le_rpow hq_gt1.le (mul_nonneg hε_nonneg hm_pos.le)
  set D : ℝ := 2 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ))
  have hD_ge2 : (2 : ℝ) ≤ D := by
    have hJ4 : (1 : ℝ) ≤ (J_max : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J_max))
    dsimp only [D]; nlinarith
  have hD_pos : (0 : ℝ) < D := by linarith
  have hl2_pos : 0 < l2NormSq ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) h_l2
  -- Step 1: Truncation
  have hmain_fail :=
    dyadic_truncation_l2_bound F m hm ν hν_nonneg hν_sum σ hσ_nonneg hσ_sum
      η ε_flat hη_pos hε_le h_l2 h_fail
  -- Step 2: Dyadic pigeonhole
  obtain ⟨j₁, j₂, hpair⟩ :=
    dyadic_pigeonhole_pair F m ν hν_nonneg hν_sum σ hσ_nonneg ε_flat J_max hJ_ge2 hmain_fail
  obtain ⟨B₁, hA₁_ne, hA₂_ne, hw₁A₁_lb, hA₁_ub, hA₂_le_A₁, hB₁_mass, hB₁_energy⟩ :=
    dyadic_pair_to_comparable_B₁ F m ν hν_nonneg hν_sum σ hσ_nonneg hσ_sum
      hl2_pos D hD_pos J_max j₁ j₂ hpair
  set L : Fin J_max → Finset (TruncPoly F m) := fun j =>
    Finset.univ.filter (fun x => ((2 : ℝ) ^ (j.1 + 1))⁻¹ < ν x ∧ ν x ≤ ((2 : ℝ) ^ j.1)⁻¹)
  set A₁ : Finset (TruncPoly F m) := L j₁
  set A₂ : Finset (TruncPoly F m) := L j₂
  set w₁ : ℝ := ((2 : ℝ) ^ j₁.1)⁻¹
  -- Step 3: Two-Set BSG for every b ∈ B₁
  set M_e : ℝ := 32 * D
  set R_sz : ℝ := 256 * D ^ 2
  have hM_e : 1 ≤ M_e := by dsimp only [M_e]; linarith
  have hR_sz : 1 ≤ R_sz := by dsimp only [R_sz]; nlinarith
  have hB₁_pos : 0 < ∑ b ∈ B₁, σ b := lt_of_lt_of_le (by positivity) hB₁_mass
  have hBSG_all : ∀ b ∈ B₁,
      ∃ (A' A'' : Finset (TruncPoly F m)),
        A' ⊆ A₁ ∧ A'' ⊆ A₂ ∧ A'.Nonempty ∧ A''.Nonempty ∧
        (A₁.card : ℝ) ≤ 16 * M_e * (A'.card : ℝ) ∧
        (A₂.card : ℝ) ≤ 16 * M_e * R_sz * (A''.card : ℝ) ∧
        ((A' - A''.image (b.val * ·)).card : ℝ) ≤ 2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A'.card : ℝ) ∧
        ((A' - A''.image (b.val * ·)).card : ℝ) ≤ 2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * (A''.card : ℝ) ∧
        ((A' + A').card : ℝ) ≤ (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A'.card : ℝ) ∧
        ((A'' + A'').card : ℝ) ≤ (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * (A''.card : ℝ) := by
    intro b hb
    exact bsg2_to_witness_and_doubling A₁ A₂ b M_e R_sz hA₁_ne hA₂_ne hM_e hR_sz hA₂_le_A₁
      (hB₁_energy b hb)
  let A'_fn : (TruncPoly F m)ˣ → Finset (TruncPoly F m) := fun b =>
    if hb : b ∈ B₁ then (hBSG_all b hb).choose else ∅
  let A''_fn : (TruncPoly F m)ˣ → Finset (TruncPoly F m) := fun b =>
    if hb : b ∈ B₁ then (hBSG_all b hb).choose_spec.choose else ∅
  have hBSG_spec : ∀ b ∈ B₁,
      A'_fn b ⊆ A₁ ∧ A''_fn b ⊆ A₂ ∧ (A'_fn b).Nonempty ∧ (A''_fn b).Nonempty ∧
      (A₁.card : ℝ) ≤ 16 * M_e * ((A'_fn b).card : ℝ) ∧
      (A₂.card : ℝ) ≤ 16 * M_e * R_sz * ((A''_fn b).card : ℝ) ∧
      ((A'_fn b - (A''_fn b).image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * ((A'_fn b).card : ℝ) ∧
      ((A'_fn b - (A''_fn b).image (b.val * ·)).card : ℝ) ≤
        2 ^ 14 * M_e ^ 6 * R_sz ^ 4 * ((A''_fn b).card : ℝ) ∧
      ((A'_fn b + A'_fn b).card : ℝ) ≤ (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * ((A'_fn b).card : ℝ) ∧
      ((A''_fn b + A''_fn b).card : ℝ) ≤ (2 ^ 14 * M_e ^ 6 * R_sz ^ 4) ^ 2 * ((A''_fn b).card : ℝ) := by
    intro b hb
    simpa only [A'_fn, A''_fn, hb, ↓reduceDIte] using (hBSG_all b hb).choose_spec.choose_spec
  -- Step 4: Double Cauchy–Schwarz extraction
  set M₁ : ℝ := 16 * M_e
  set M₂ : ℝ := 16 * M_e * R_sz
  set L₀ : ℝ := 2 ^ 14 * M_e ^ 6 * R_sz ^ 4
  have hM₁_ge1 : 1 ≤ M₁ := by dsimp only [M₁]; linarith
  have hM₂_ge1 : 1 ≤ M₂ := by dsimp only [M₂]; nlinarith
  have hM₁_le_M₂ : M₁ ≤ M₂ := by dsimp only [M₁, M₂]; nlinarith
  have hL₀_nn : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  obtain ⟨b₀, b₁, Bstar, bstar, hb₀, hb₁, _hBstar_sub, hbstar, hA₁₀_ne, hA₂₁_ne,
      hA₁_le_A₁₀, _hA₂_le_A₂₁, hBstar_mass_rel, hBstar_wit⟩ :=
    double_cs_extract_Bstar σ hσ_nonneg B₁ hB₁_pos A₁ A₂ hA₁_ne hA₂_ne
      A'_fn A''_fn M₁ M₂ L₀ hM₁_ge1 hM₂_ge1 hL₀_nn
      (fun b hb => (hBSG_spec b hb).1)
      (fun b hb => (hBSG_spec b hb).2.1)
      (fun b hb => (hBSG_spec b hb).2.2.2.2.1)
      (fun b hb => (hBSG_spec b hb).2.2.2.2.2.1)
      (fun b hb => (hBSG_spec b hb).2.2.2.2.2.2.1)
      (fun b hb => (hBSG_spec b hb).2.2.2.2.2.2.2.1)
  set A₁₀ : Finset (TruncPoly F m) := A'_fn b₀
  set A₂₁ : Finset (TruncPoly F m) := A''_fn b₁
  obtain ⟨hK_eq, hM_int_eq, hL_diff_eq, hmass_eq, hconst⟩ := step1_poly_const_identities D
  change L₀ ^ 2 = (2 : ℝ) ^ 152 * D ^ 28 at hK_eq
  change 2 * M₂ ^ 2 = (2 : ℝ) ^ 35 * D ^ 6 at hM_int_eq
  change 2 * M₂ ^ 2 * L₀ = (2 : ℝ) ^ 111 * D ^ 20 at hL_diff_eq
  change 4 * M₁ ^ 2 * M₂ ^ 2 * (32 * D) = (2 : ℝ) ^ 59 * D ^ 9 at hmass_eq
  change 16 * D * M₁ = (2 : ℝ) ^ 13 * D ^ 2 at hconst
  refine ⟨A₁₀, A₂₁, Bstar, bstar, hA₁₀_ne, hA₂₁_ne, ?_, ?_, ?_, ?_, ?_, hbstar, ?_, ?_, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  · rw [← hK_eq]
    exact (hBSG_spec b₀ hb₀).2.2.2.2.2.2.2.2.1
  · rw [← hK_eq]
    exact (hBSG_spec b₁ hb₁).2.2.2.2.2.2.2.2.2
  · calc
      1 / ((2 : ℝ) ^ 59 * D ^ 9)
        = (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * (1 / (32 * D)) := by rw [← hmass_eq, one_div_mul_one_div]
      _ ≤ (1 / (4 * M₁ ^ 2 * M₂ ^ 2)) * (∑ b ∈ B₁, σ b) :=
          mul_le_mul_of_nonneg_left hB₁_mass (by positivity)
      _ ≤ ∑ b ∈ Bstar, σ b := hBstar_mass_rel
  · intro b hb
    rcases hBstar_wit b hb with ⟨hne₁, hne₂, hc₁, hc₂, hd₁, hd₂⟩
    have hsq_le : 2 * M₁ ^ 2 ≤ 2 * M₂ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₁_le_M₂ 2) (by norm_num)
    refine ⟨A'_fn b, A''_fn b, hne₁, hne₂, ?_, ?_, ?_, ?_⟩
    · rw [← hM_int_eq]
      exact hc₁.trans (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _))
    · rw [← hM_int_eq]
      exact hc₂
    · rw [← hL_diff_eq]
      exact hd₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq_le hL₀_nn) (Nat.cast_nonneg _))
    · rw [← hL_diff_eq]
      exact hd₂
  · -- Codimension bound on A₁₀
    have hA₁₀_le_A₁ : (A₁₀.card : ℝ) ≤ (A₁.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hBSG_spec b₀ hb₀).1)
    have hcodim : 16 * D ≤ q ^ ((η / 2) * (m : ℝ)) := by
      have h16 : 16 * D = 32 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ)) := by dsimp only [D]; ring
      rw [h16]
      exact h_codim_thresh
    calc
      (A₁₀.card : ℝ) ≤ (A₁.card : ℝ) := hA₁₀_le_A₁
      _ ≤ 16 * D / l2NormSq ν := hA₁_ub
      _ ≤ 16 * D / q ^ (-(1 - η) * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hq_pos _) h_l2
      _ = 16 * D * q ^ ((1 - η) * (m : ℝ)) := by
          rw [neg_mul, Real.rpow_neg hq_pos.le, div_inv_eq_mul]
      _ ≤ q ^ ((η / 2) * (m : ℝ)) * q ^ ((1 - η) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcodim (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ ((1 - η / 2) * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          ring
  · -- Prefix Frostman bound on A₁₀
    intro r hr hr_lb y
    exact level_subset_prefix_frostman F hm_pos ν hν_nonneg j₁.1 A₁ A₁₀
      (fun x hx => (Finset.mem_filter.mp hx).2.1) (hBSG_spec b₀ hb₀).1
      D M₁ ((2 : ℝ) ^ 13 * D ^ 2) hD_pos (by positivity) hconst hw₁A₁_lb hA₁_le_A₁₀
      κ_ν ε_F hr y (h_frost r hr hr_lb y)

end MeasureFlatteningStep1

end CharpSumProduct
