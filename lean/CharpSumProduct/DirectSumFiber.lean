module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Direct-Sum Fiber Bounds and Finite-Field Bilinear Dimension Growth

This module formalizes five core structural lemmas used in the characteristic-$p$
sum-product Fourier proof:

1. `direct_sum_fiber_card_bound` (and `direct_sum_fiber_card_bound_nat`):
   Constant-1 direct-sum fiber cardinality inequality for subsets of two subgroups
   of a finite additive commutative group.
2. `mul_image_density_preserved` (and `mul_image_density_preserved_nat`):
   Exact density preservation under left multiplication by an arbitrary (possibly
   zero-divisor) element of a finite commutative ring.
3. `direct_sum_mul_fiber_card_bound` (plus `_nat`, `_submodule`, and `_finrank_bound`
   variants): Combined constant-1 multiplicative fiber bound for `S + b • S`.
4. `submodularity_mul_diff_finrank`:
   Submodularity of the dimension growth `dim(V + bV) - dim(V)` under differences
   `b₁ - b₂`.
5. `finite_field_bilinear_span_exceeds` and `finite_field_bilinear_basis_witness`:
   Nondegenerate bilinear form dimension-growth witness on finite field extensions `L / K`.
-/

@[expose] public section

open scoped Pointwise

namespace CharpSumProduct

section FiniteAddGroupHelpers

/-- First Isomorphism / Lagrange cardinality identity for an `AddMonoidHom`
between finite additive commutative groups: `|A| = |range φ| * |ker φ|`. -/
lemma natCard_eq_natCard_range_mul_natCard_ker
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (φ : A →+ B) :
    Nat.card A = Nat.card φ.range * Nat.card φ.ker := by
  have : Finite φ.ker := Subtype.finite
  have : Finite (A ⧸ φ.ker) := Quotient.finite _
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have hiso : Nat.card (A ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  rw [hlag, hiso]

/-- Product-intersection cardinality formula for two subgroups of a finite additive
commutative group: `|H₁ ⊔ H₂| * |H₁ ⊓ H₂| = |H₁| * |H₂|`. -/
lemma natCard_sup_mul_natCard_inf
    {G : Type*} [AddCommGroup G] [Finite G]
    (H₁ H₂ : AddSubgroup G) :
    Nat.card (H₁ ⊔ H₂ : AddSubgroup G) * Nat.card (H₁ ⊓ H₂ : AddSubgroup G) =
      Nat.card H₁ * Nat.card H₂ := by
  let φ : H₁ × H₂ →+ G :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel }
  have hrange : φ.range = H₁ ⊔ H₂ := by
    ext z
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_sup, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    constructor
    · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let eKer : φ.ker ≃ (H₁ ⊓ H₂ : AddSubgroup G) :=
    { toFun := fun p =>
        ⟨p.1.1.1, p.1.1.2, by
          have h0 : p.1.1.1 + p.1.2.1 = 0 := p.2
          have heq : p.1.1.1 = -p.1.2.1 := eq_neg_of_add_eq_zero_left h0
          rw [heq]
          exact H₂.neg_mem p.1.2.2⟩
      invFun := fun w =>
        ⟨(⟨w.1, w.2.1⟩, ⟨-w.1, H₂.neg_mem w.2.2⟩), by
          change w.1 + -w.1 = 0
          exact add_neg_cancel w.1⟩
      left_inv := fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have h0 : x + y = 0 := hxy
          exact (neg_eq_of_add_eq_zero_right h0)
      right_inv := fun ⟨w, hw⟩ => rfl }
  have hker : Nat.card φ.ker = Nat.card (H₁ ⊓ H₂ : AddSubgroup G) := Nat.card_congr eKer
  have hcard := natCard_eq_natCard_range_mul_natCard_ker φ
  rw [Nat.card_prod, hrange, hker] at hcard
  exact hcard.symm

end FiniteAddGroupHelpers

section DirectSumFiber

/-- Exact constant-1 direct-sum fiber inequality in `ℕ`:
for `S₁ ⊆ H₁` and `S₂ ⊆ H₂` in a finite additive commutative group `G`,
`|S₁| * |S₂| ≤ |S₁ + S₂| * |H₁ ⊓ H₂|`. -/
lemma card_mul_card_le_card_add_mul_natCard_inf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H₁ H₂ : AddSubgroup G) (S₁ S₂ : Finset G)
    (hS₁ : ∀ x ∈ S₁, x ∈ H₁) (hS₂ : ∀ y ∈ S₂, y ∈ H₂) :
    S₁.card * S₂.card ≤ (S₁ + S₂).card * Nat.card (H₁ ⊓ H₂ : AddSubgroup G) := by
  classical
  have hprod : (S₁ ×ˢ S₂).card = S₁.card * S₂.card := Finset.card_product S₁ S₂
  rw [← hprod]
  have himg : (S₁ ×ˢ S₂).image (fun p : G × G => p.1 + p.2) = S₁ + S₂ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  have hdecomp :
      (S₁ ×ˢ S₂).card =
        ∑ z ∈ S₁ + S₂, ((S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = z)).card := by
    rw [← himg]
    exact Finset.card_eq_sum_card_image (fun p : G × G => p.1 + p.2) (S₁ ×ˢ S₂)
  rw [hdecomp]
  calc
    ∑ z ∈ S₁ + S₂, ((S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = z)).card
        ≤ ∑ _z ∈ S₁ + S₂, Nat.card (H₁ ⊓ H₂ : AddSubgroup G) := by
          apply Finset.sum_le_sum
          intro z _hz
          set Fz := (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = z)
          by_cases hne : Fz.Nonempty
          · obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hne
            have hp₀' := Finset.mem_filter.mp hp₀
            have hx₀ : x₀ ∈ H₁ := hS₁ x₀ (Finset.mem_product.mp hp₀'.1).1
            have hy₀ : y₀ ∈ H₂ := hS₂ y₀ (Finset.mem_product.mp hp₀'.1).2
            have hz₀ : x₀ + y₀ = z := hp₀'.2
            let f : Fz → (H₁ ⊓ H₂ : AddSubgroup G) := fun p =>
              ⟨p.1.1 - x₀,
                H₁.sub_mem (hS₁ p.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1) hx₀,
                by
                  have hpy : p.1.2 ∈ H₂ :=
                    hS₂ p.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2
                  have hpz : p.1.1 + p.1.2 = z := (Finset.mem_filter.mp p.2).2
                  have heq : p.1.1 - x₀ = y₀ - p.1.2 := by
                    have hsum : p.1.1 + p.1.2 = x₀ + y₀ := hpz.trans hz₀.symm
                    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm y₀, ← hsum, add_comm])
                  rw [heq]
                  exact H₂.sub_mem hy₀ hpy⟩
            have hinj : Function.Injective f := by
              intro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hfeq
              have hx_sub : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val hfeq
              have hx : x₁ = x₂ := sub_left_inj.mp hx_sub
              have hz₁ : x₁ + y₁ = z := (Finset.mem_filter.mp h₁).2
              have hz₂ : x₂ + y₂ = z := (Finset.mem_filter.mp h₂).2
              have hy : y₁ = y₂ := by
                rw [hx] at hz₁
                exact add_left_cancel (hz₁.trans hz₂.symm)
              apply Subtype.ext
              exact Prod.ext hx hy
            have hle := Nat.card_le_card_of_injective f hinj
            simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
    _ = (S₁ + S₂).card * Nat.card (H₁ ⊓ H₂ : AddSubgroup G) := by
          simp [Finset.sum_const, smul_eq_mul]

/-- Exact constant-1 direct-sum fiber cardinality bound in `ℕ`:
`|S₁| * |S₂| * |H₁ ⊔ H₂| ≤ |H₁| * |H₂| * |S₁ + S₂|`. -/
theorem direct_sum_fiber_card_bound_nat
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H₁ H₂ : AddSubgroup G) (S₁ S₂ : Finset G)
    (hS₁ : ∀ x ∈ S₁, x ∈ H₁) (hS₂ : ∀ y ∈ S₂, y ∈ H₂) :
    S₁.card * S₂.card * Nat.card (H₁ ⊔ H₂ : AddSubgroup G) ≤
      Nat.card H₁ * Nat.card H₂ * (S₁ + S₂).card := by
  have hfib := card_mul_card_le_card_add_mul_natCard_inf H₁ H₂ S₁ S₂ hS₁ hS₂
  have hmul := Nat.mul_le_mul_right (Nat.card (H₁ ⊔ H₂ : AddSubgroup G)) hfib
  have hprod := natCard_sup_mul_natCard_inf H₁ H₂
  calc
    S₁.card * S₂.card * Nat.card (H₁ ⊔ H₂ : AddSubgroup G)
        ≤ (S₁ + S₂).card * Nat.card (H₁ ⊓ H₂ : AddSubgroup G) *
            Nat.card (H₁ ⊔ H₂ : AddSubgroup G) := hmul
    _ = (S₁ + S₂).card * (Nat.card (H₁ ⊔ H₂ : AddSubgroup G) *
            Nat.card (H₁ ⊓ H₂ : AddSubgroup G)) := by ring
    _ = (S₁ + S₂).card * (Nat.card H₁ * Nat.card H₂) := by rw [hprod]
    _ = Nat.card H₁ * Nat.card H₂ * (S₁ + S₂).card := by ring

/-- Exact constant-1 direct-sum fiber cardinality bound in `ℝ`:
`|S₁| * |S₂| * |H₁ ⊔ H₂| ≤ |H₁| * |H₂| * |S₁ + S₂|`. -/
theorem direct_sum_fiber_card_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H₁ H₂ : AddSubgroup G) (S₁ S₂ : Finset G)
    (hS₁ : ∀ x ∈ S₁, x ∈ H₁) (hS₂ : ∀ y ∈ S₂, y ∈ H₂) :
    (S₁.card : ℝ) * (S₂.card : ℝ) * (Nat.card (H₁ ⊔ H₂ : AddSubgroup G) : ℝ) ≤
      (Nat.card H₁ : ℝ) * (Nat.card H₂ : ℝ) * ((S₁ + S₂).card : ℝ) := by
  exact_mod_cast direct_sum_fiber_card_bound_nat H₁ H₂ S₁ S₂ hS₁ hS₂

end DirectSumFiber

section MulDensityPreservation

/-- Zero-divisor density preservation in `ℕ`:
for any subgroup `V` of a finite commutative ring `R`, any `b : R`, and `S ⊆ V`,
`|S| * |bV| ≤ |V| * |bS|`. -/
theorem mul_image_density_preserved_nat
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (V : AddSubgroup R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    S.card * Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) ≤
      Nat.card V * (S.image (b * ·)).card := by
  classical
  let φ : V →+ R := (AddMonoidHom.mulLeft b).comp V.subtype
  have hrange : φ.range = V.map (AddMonoidHom.mulLeft b) := by
    ext y
    simp [φ, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have hVcard : Nat.card V = Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) *
      Nat.card φ.ker := by
    rw [← hrange]
    exact natCard_eq_natCard_range_mul_natCard_ker φ
  have hfib : S.card ≤ (S.image (b * ·)).card * Nat.card φ.ker := by
    rw [Finset.card_eq_sum_card_image (b * ·) S]
    calc
      ∑ y ∈ S.image (b * ·), (S.filter (fun x => b * x = y)).card
          ≤ ∑ _y ∈ S.image (b * ·), Nat.card φ.ker := by
            apply Finset.sum_le_sum
            intro y _hy
            set Fy := S.filter (fun x => b * x = y)
            by_cases hne : Fy.Nonempty
            · obtain ⟨x₀, hx₀⟩ := hne
              have hx₀' := Finset.mem_filter.mp hx₀
              have hx₀V : x₀ ∈ V := hS x₀ hx₀'.1
              have hbx₀ : b * x₀ = y := hx₀'.2
              let f : Fy → φ.ker := fun x =>
                ⟨⟨x.1 - x₀, V.sub_mem (hS x.1 (Finset.mem_filter.mp x.2).1) hx₀V⟩, by
                  change b * (x.1 - x₀) = 0
                  rw [mul_sub, (Finset.mem_filter.mp x.2).2, hbx₀, sub_self]⟩
              have hinj : Function.Injective f := by
                intro x₁ x₂ hfeq
                have hsub : x₁.1 - x₀ = x₂.1 - x₀ :=
                  congrArg (fun k => k.1.1) hfeq
                exact Subtype.ext (sub_left_inj.mp hsub)
              have hle := Nat.card_le_card_of_injective f hinj
              simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hle
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
      _ = (S.image (b * ·)).card * Nat.card φ.ker := by
            simp [Finset.sum_const, smul_eq_mul]
  have hmul := Nat.mul_le_mul_right (Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R)) hfib
  calc
    S.card * Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R)
        ≤ (S.image (b * ·)).card * Nat.card φ.ker *
            Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) := hmul
    _ = (Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) * Nat.card φ.ker) *
            (S.image (b * ·)).card := by ring
    _ = Nat.card V * (S.image (b * ·)).card := by rw [← hVcard]

/-- Zero-divisor density preservation in `ℝ`:
`|S| * |bV| ≤ |V| * |bS|`. -/
theorem mul_image_density_preserved
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (V : AddSubgroup R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    (S.card : ℝ) * (Nat.card (V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) : ℝ) ≤
      (Nat.card V : ℝ) * ((S.image (b * ·)).card : ℝ) := by
  exact_mod_cast mul_image_density_preserved_nat V b S hS

end MulDensityPreservation

section DirectSumMulFiber

/-- Combined constant-1 multiplicative fiber bound in `ℕ`:
`|S|² * |V ⊔ bV| ≤ |V|² * |S + bS|`. -/
theorem direct_sum_mul_fiber_card_bound_nat
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (V : AddSubgroup R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    S.card ^ 2 * Nat.card (V ⊔ V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) ≤
      Nat.card V ^ 2 * (S + S.image (b * ·)).card := by
  set bV : AddSubgroup R := V.map (AddMonoidHom.mulLeft b)
  set bS : Finset R := S.image (b * ·)
  have hbS : ∀ y ∈ bS, y ∈ bV := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hS x hx, rfl⟩
  have h1 := direct_sum_fiber_card_bound_nat V bV S bS hS hbS
  have h2 := mul_image_density_preserved_nat V b S hS
  have hbV_pos : 0 < Nat.card bV := Nat.card_pos
  have hcombined :
      S.card ^ 2 * Nat.card (V ⊔ bV : AddSubgroup R) * Nat.card bV ≤
        Nat.card V ^ 2 * (S + bS).card * Nat.card bV := by
    calc
      S.card ^ 2 * Nat.card (V ⊔ bV : AddSubgroup R) * Nat.card bV
          = (S.card * Nat.card bV) * (S.card * Nat.card (V ⊔ bV : AddSubgroup R)) := by ring
      _ ≤ (Nat.card V * bS.card) * (S.card * Nat.card (V ⊔ bV : AddSubgroup R)) :=
            Nat.mul_le_mul_right _ h2
      _ = Nat.card V * (S.card * bS.card * Nat.card (V ⊔ bV : AddSubgroup R)) := by ring
      _ ≤ Nat.card V * (Nat.card V * Nat.card bV * (S + bS).card) :=
            Nat.mul_le_mul_left _ h1
      _ = Nat.card V ^ 2 * (S + bS).card * Nat.card bV := by ring
  exact Nat.le_of_mul_le_mul_right hcombined hbV_pos

/-- Combined constant-1 multiplicative fiber bound in `ℝ`:
`|S|² * |V ⊔ bV| ≤ |V|² * |S + bS|`. -/
theorem direct_sum_mul_fiber_card_bound
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (V : AddSubgroup R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    (S.card : ℝ) ^ 2 * (Nat.card (V ⊔ V.map (AddMonoidHom.mulLeft b) : AddSubgroup R) : ℝ) ≤
      (Nat.card V : ℝ) ^ 2 * ((S + S.image (b * ·)).card : ℝ) := by
  exact_mod_cast direct_sum_mul_fiber_card_bound_nat V b S hS

/-- Helper: underlying additive subgroup of `V.map (LinearMap.mulLeft F b)` equals
`V.toAddSubgroup.map (AddMonoidHom.mulLeft b)`. -/
lemma toAddSubgroup_map_mulLeft
    {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (V : Submodule F R) (b : R) :
    (V.map (LinearMap.mulLeft F b)).toAddSubgroup =
      V.toAddSubgroup.map (AddMonoidHom.mulLeft b) := by
  ext y
  simp [Submodule.mem_map, AddSubgroup.mem_map]

/-- Combined constant-1 multiplicative fiber bound for an `F`-submodule `V ≤ R` in `ℝ`. -/
theorem direct_sum_mul_fiber_card_bound_submodule
    {F R : Type*} [Field F] [CommRing R] [Fintype R] [DecidableEq R] [Algebra F R]
    (V : Submodule F R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    (S.card : ℝ) ^ 2 *
        (Nat.card (V ⊔ V.map (LinearMap.mulLeft F b) : Submodule F R) : ℝ) ≤
      (Nat.card V : ℝ) ^ 2 * ((S + S.image (b * ·)).card : ℝ) := by
  have hsub := direct_sum_mul_fiber_card_bound V.toAddSubgroup b S hS
  have hsup :
      (V ⊔ V.map (LinearMap.mulLeft F b) : Submodule F R).toAddSubgroup =
        V.toAddSubgroup ⊔ V.toAddSubgroup.map (AddMonoidHom.mulLeft b) := by
    rw [Submodule.sup_toAddSubgroup, toAddSubgroup_map_mulLeft]
  have hcard1 :
      Nat.card (V ⊔ V.map (LinearMap.mulLeft F b) : Submodule F R) =
        Nat.card (V.toAddSubgroup ⊔ V.toAddSubgroup.map (AddMonoidHom.mulLeft b) : AddSubgroup R) := by
    rw [← hsup]
    rfl
  have hcard2 : Nat.card V = Nat.card V.toAddSubgroup := rfl
  rw [hcard1, hcard2]
  exact hsub

/-- Cardinality of a submodule `W` of a finite `F`-algebra `R` over a finite field `F`
equals `|F| ^ finrank F W`. -/
lemma natCard_submodule_eq_pow_finrank
    {F R : Type*} [Field F] [Fintype F] [CommRing R] [Fintype R] [Algebra F R]
    (W : Submodule F R) :
    Nat.card W = Fintype.card F ^ Module.finrank F W := by
  have : Finite W := Subtype.finite
  have : Module.Finite F W := Module.Finite.of_finite
  let b := Module.finBasis F W
  have hcard : Nat.card W = Nat.card (Fin (Module.finrank F W) → F) :=
    Nat.card_congr b.equivFun.toEquiv
  rw [hcard, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Combined constant-1 multiplicative fiber bound expressed via `Module.finrank F`
for an `F`-submodule `V ≤ R` over a finite field `F`. -/
theorem direct_sum_mul_fiber_finrank_bound
    {F R : Type*} [Field F] [Fintype F] [CommRing R] [Fintype R] [DecidableEq R] [Algebra F R]
    (V : Submodule F R) (b : R) (S : Finset R) (hS : ∀ x ∈ S, x ∈ V) :
    (S.card : ℝ) ^ 2 *
        ((Fintype.card F : ℝ) ^
          Module.finrank F (V ⊔ V.map (LinearMap.mulLeft F b) : Submodule F R)) ≤
      ((Fintype.card F : ℝ) ^ Module.finrank F V) ^ 2 * ((S + S.image (b * ·)).card : ℝ) := by
  have hbound := direct_sum_mul_fiber_card_bound_submodule V b S hS
  have hV := natCard_submodule_eq_pow_finrank V
  have hSup := natCard_submodule_eq_pow_finrank (V ⊔ V.map (LinearMap.mulLeft F b) : Submodule F R)
  rw [hV, hSup] at hbound
  exact_mod_cast hbound

end DirectSumMulFiber

section Submodularity

/-- Left multiplication of an `F`-submodule `V ≤ R` by `b : R`. -/
abbrev mulSub {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (b : R) (V : Submodule F R) : Submodule F R :=
  V.map (LinearMap.mulLeft F b)

/-- Submodularity of the dimension increment `dim(V + bV) - dim(V)` under differences `b₁ - b₂`. -/
theorem submodularity_mul_diff_finrank
    {F R : Type*} [Field F] [CommRing R] [Algebra F R] [Module.Finite F R]
    (V : Submodule F R) (b₁ b₂ : R) :
    Module.finrank F (V ⊔ mulSub (b₁ - b₂) V : Submodule F R) - Module.finrank F V ≤
      (Module.finrank F (V ⊔ mulSub b₁ V : Submodule F R) - Module.finrank F V) +
      (Module.finrank F (V ⊔ mulSub b₂ V : Submodule F R) - Module.finrank F V) := by
  set A : Submodule F R := V ⊔ mulSub b₁ V
  set B : Submodule F R := V ⊔ mulSub b₂ V
  have hle_sup : V ⊔ mulSub (b₁ - b₂) V ≤ A ⊔ B := by
    apply sup_le
    · exact le_sup_left.trans le_sup_left
    · rintro y ⟨v, hv, rfl⟩
      have h1 : b₁ * v ∈ A ⊔ B :=
        Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
      have h2 : b₂ * v ∈ A ⊔ B :=
        Submodule.mem_sup_right (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
      change (b₁ - b₂) * v ∈ A ⊔ B
      rw [sub_mul]
      exact (A ⊔ B).sub_mem h1 h2
  have hle_inf : V ≤ A ⊓ B := le_inf le_sup_left le_sup_left
  have h1 : Module.finrank F (V ⊔ mulSub (b₁ - b₂) V : Submodule F R) ≤
      Module.finrank F (A ⊔ B : Submodule F R) := Submodule.finrank_mono hle_sup
  have h2 : Module.finrank F V ≤ Module.finrank F (A ⊓ B : Submodule F R) :=
    Submodule.finrank_mono hle_inf
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hVA : Module.finrank F V ≤ Module.finrank F A := Submodule.finrank_mono le_sup_left
  have hVB : Module.finrank F V ≤ Module.finrank F B := Submodule.finrank_mono le_sup_left
  omega

end Submodularity

section BilinearSpanExceeds

/-- Nondegenerate bilinear form dimension-growth witness on a finite field extension `L / K`:
if `Z ≠ ⊤` and `dim_K(L) < dim_K(U) + dim_K(W)`, then there exists a nonzero `u ∈ U`
such that `dim_K(Z ⊔ uW) ≥ dim_K(Z) + 1`. -/
theorem finite_field_bilinear_span_exceeds
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (U W Z : Submodule K L)
    (hZ : Z ≠ ⊤)
    (hdim : Module.finrank K L < Module.finrank K U + Module.finrank K W) :
    ∃ u ∈ U, u ≠ 0 ∧
      Module.finrank K Z + 1 ≤
        Module.finrank K (Z ⊔ W.map (LinearMap.mulLeft K u) : Submodule K L) := by
  classical
  -- Step 1: Produce a nonzero K-linear functional ℓ : L →ₗ[K] K vanishing on Z.
  have hnt : Nontrivial (L ⧸ Z) := Submodule.Quotient.nontrivial_iff.mpr hZ
  obtain ⟨q, hq⟩ := exists_ne (0 : L ⧸ Z)
  let bQ := Module.Basis.ofVectorSpace K (L ⧸ Z)
  have hrepr : bQ.repr q ≠ 0 := by
    intro h0
    exact hq (bQ.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ : ∃ i, bQ.repr q i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  let ℓ : L →ₗ[K] K := (bQ.coord i).comp Z.mkQ
  have hℓZ : ∀ z ∈ Z, ℓ z = 0 := by
    intro z hz
    have hmk : Z.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz
    simp [ℓ, hmk]
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective Z q
  have hℓy₀ : ℓ y₀ ≠ 0 := hi
  -- Step 2: Define the nondegenerate pairing B : L →ₗ[K] Dual K L, B(x)(y) = ℓ(x * y).
  let B : L →ₗ[K] Module.Dual K L :=
    { toFun := fun x => ℓ.comp (LinearMap.mulLeft K x)
      map_add' := fun x₁ x₂ => by
        ext y
        simp [add_mul, map_add]
      map_smul' := fun c x => by
        ext y
        simp [map_smul] }
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have h0 : (B x) (x⁻¹ * y₀) = 0 := by rw [hx]; rfl
    have h1 : (B x) (x⁻¹ * y₀) = ℓ y₀ := by
      simp [B, mul_inv_cancel_left₀ hx0]
    exact hℓy₀ (h1.symm.trans h0)
  have hBsurj : Function.Surjective B := by
    have hfr := LinearMap.finrank_range_add_finrank_ker B
    have hker0 : Module.finrank K (LinearMap.ker B) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hBinj, finrank_bot]
    have hdual : Module.finrank K (Module.Dual K L) = Module.finrank K L :=
      Subspace.dual_finrank_eq
    have hrange_eq : LinearMap.range B = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    exact LinearMap.range_eq_top.mp hrange_eq
  -- Step 3: Restrict B to W: Ψ = (W.subtype).dualMap ∘ₗ B : L →ₗ[K] Dual K W is surjective.
  have hres_surj : Function.Surjective W.subtype.dualMap := by
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    intro φ
    -- Extend φ : W →ₗ[K] K by zero on the complement W'
    let p : L →ₗ[K] W := W.projectionOnto W' hW'
    refine ⟨φ.comp p, ?_⟩
    ext ⟨w, hw⟩
    change φ (p w) = φ ⟨w, hw⟩
    have hp : p w = ⟨w, hw⟩ := Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩
    rw [hp]
  let Ψ : L →ₗ[K] Module.Dual K W := W.subtype.dualMap.comp B
  have hΨsurj : Function.Surjective Ψ := hres_surj.comp hBsurj
  -- Step 4: Compute finrank K (ker Ψ) = finrank K L - finrank K W < finrank K U.
  have hΨrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hΨrange : Module.finrank K (LinearMap.range Ψ) = Module.finrank K W := by
    rw [LinearMap.range_eq_top.mpr hΨsurj, finrank_top, Subspace.dual_finrank_eq]
  have hker_lt : Module.finrank K (LinearMap.ker Ψ) < Module.finrank K U := by omega
  have hnot_le : ¬ U ≤ LinearMap.ker Ψ := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  -- Step 5: Pick u ∈ U \ ker Ψ and witness w ∈ W with ℓ(u * w) ≠ 0, hence u * w ∉ Z.
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨u, huU, huKer⟩ := hnot_le
  have hΨu : Ψ u ≠ 0 := by simpa [LinearMap.mem_ker] using huKer
  have hexW : ∃ w : W, (Ψ u) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hΨu (LinearMap.ext h)
  obtain ⟨⟨w, hwW⟩, huw⟩ := hexW
  have hℓuw : ℓ (u * w) ≠ 0 := by
    simpa [Ψ, B, LinearMap.dualMap_apply] using huw
  have hu0 : u ≠ 0 := by
    intro h0
    apply hℓuw
    simp [h0]
  have huw_notZ : u * w ∉ Z := fun hmem => hℓuw (hℓZ (u * w) hmem)
  have huw_mem : u * w ∈ Z ⊔ W.map (LinearMap.mulLeft K u) :=
    Submodule.mem_sup_right ⟨w, hwW, rfl⟩
  have hlt : Z < Z ⊔ W.map (LinearMap.mulLeft K u) := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    exact huw_notZ (heq ▸ huw_mem)
  have hfin_lt :
      Module.finrank K Z <
        Module.finrank K (Z ⊔ W.map (LinearMap.mulLeft K u) : Submodule K L) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  exact ⟨u, huU, hu0, hfin_lt⟩

/-- Basis/spanning-set corollary of `finite_field_bilinear_span_exceeds`:
if `B_U : Finset L` spans `U`, then some nonzero `λ ∈ B_U` strictly increases
the dimension of `Z ⊔ λW`. -/
theorem finite_field_bilinear_basis_witness
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (U W Z : Submodule K L) (B_U : Finset L)
    (hspan : Submodule.span K (B_U : Set L) = U)
    (hZ : Z ≠ ⊤)
    (hdim : Module.finrank K L < Module.finrank K U + Module.finrank K W) :
    ∃ a ∈ B_U, a ≠ 0 ∧
      Module.finrank K Z + 1 ≤
        Module.finrank K (Z ⊔ W.map (LinearMap.mulLeft K a) : Submodule K L) := by
  by_contra hno
  push Not at hno
  -- Every a ∈ B_U satisfies a * w ∈ Z for all w ∈ W.
  have hB_in : ∀ a ∈ B_U, ∀ w ∈ W, a * w ∈ Z := by
    intro a ha w hw
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hle_fin :
          Module.finrank K (Z ⊔ W.map (LinearMap.mulLeft K a) : Submodule K L) ≤
            Module.finrank K Z := by
        have hlt := hno a ha ha0
        omega
      have heq : Z ⊔ W.map (LinearMap.mulLeft K a) = Z :=
        (Submodule.eq_of_le_of_finrank_le le_sup_left hle_fin).symm
      have hmem : a * w ∈ Z ⊔ W.map (LinearMap.mulLeft K a) :=
        Submodule.mem_sup_right ⟨w, hw, rfl⟩
      simpa [heq] using hmem
  -- The annihilator {x ∈ L | ∀ w ∈ W, x * w ∈ Z} is a K-submodule containing B_U, hence U.
  let Ann : Submodule K L :=
    { carrier := {x : L | ∀ w ∈ W, x * w ∈ Z}
      add_mem' := fun {x₁ x₂} hx₁ hx₂ w hw => by
        rw [add_mul]
        exact Z.add_mem (hx₁ w hw) (hx₂ w hw)
      zero_mem' := fun w _hw => by simp
      smul_mem' := fun c x hx w hw => by
        rw [smul_mul_assoc]
        exact Z.smul_mem c (hx w hw) }
  have hU_le : U ≤ Ann := by
    rw [← hspan]
    exact Submodule.span_le.mpr (fun a ha => hB_in a ha)
  obtain ⟨u, huU, _hu0, hgrow⟩ := finite_field_bilinear_span_exceeds U W Z hZ hdim
  have hsup_eq : Z ⊔ W.map (LinearMap.mulLeft K u) = Z := by
    apply le_antisymm _ le_sup_left
    apply sup_le le_rfl
    rintro _ ⟨w, hw, rfl⟩
    exact hU_le huU w hw
  rw [hsup_eq] at hgrow
  omega

end BilinearSpanExceeds

end CharpSumProduct
