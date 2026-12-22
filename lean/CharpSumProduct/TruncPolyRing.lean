module

public import CharpSumProduct.DirectSumFiber
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Concrete Truncated Power Series Ring `F[[t]]/(t^m)` and Filtration Engine

This module formalizes the concrete truncated polynomial / power series ring
`TruncPoly F m` representing `F[[t]]/(t^m)`, together with its `t`-adic filtration
and slice-dimension machinery:

1. **Concrete Ring `TruncPoly F m`**:
   Structure wrapping `coeff : Fin m → F`, equipped with `CommRing`, `Fintype`,
   `DecidableEq`, `card_truncPoly`, `Algebra K (TruncPoly F m)`, `Module.Finite K`,
   and `finrank_truncPoly`.
2. **Filtration Subspaces, Projections & Exact Graded Slice-Dimension Identities**:
   `filtIdeal`, `filtSub`, `coeffLin`, `sliceSub`, `projTrunc`, together with:
   - `finrank_filtSub_step`
   - `finrank_eq_sum_slice_finrank`
   - `finrank_proj_eq_sum_slice_finrank`
3. **Multiplication Slice-Growth Lower Bound**:
   `sliceSub_mul_le`, `slice_mul_growth_lower_bound`, and `slice_mul_growth_lower_bound_fin`.
4. **Tree-Branching Leading-Difference Bound**:
   `leadDiffSet`, `leadDiffSpan`, and `tree_branching_card_bound`.
5. **Pointwise Sharpness Module Family at `κ_ν + κ_σ = 1`**:
   `sharpSubring`, `sharpModule`, `sharpModule_mul_invariant`,
   `sharpModule_unit_mul_eq`, `sharpSubring_finrank`, `sharpModule_finrank`,
   and `sharpSubring_add_sharpModule_finrank`.
-/

@[expose] public section

namespace CharpSumProduct

section TruncPolyDef

/-- Concrete representation of the truncated power series ring `F[[t]]/(t^m)`
as a structure wrapping its `m` coefficients `Fin m → F`. Wrapping in a structure
avoids any typeclass clash with pointwise `Pi.instCommRing`. -/
@[ext]
structure TruncPoly (F : Type*) (m : ℕ) where
  coeff : Fin m → F

namespace TruncPoly

/-- Equivalence between `TruncPoly F m` and `Fin m → F`. -/
def equivFun {F : Type*} {m : ℕ} : TruncPoly F m ≃ (Fin m → F) where
  toFun := TruncPoly.coeff
  invFun := TruncPoly.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance instDecidableEq {F : Type*} {m : ℕ} [DecidableEq F] :
    DecidableEq (TruncPoly F m) :=
  Equiv.decidableEq equivFun

instance instFintype {F : Type*} {m : ℕ} [Fintype F] :
    Fintype (TruncPoly F m) :=
  Fintype.ofEquiv (Fin m → F) equivFun.symm

lemma card_truncPoly (F : Type*) (m : ℕ) [Fintype F] :
    Fintype.card (TruncPoly F m) = Fintype.card F ^ m := by
  rw [Fintype.card_congr equivFun, Fintype.card_fun, Fintype.card_fin]

instance instSubsingletonZero {F : Type*} : Subsingleton (TruncPoly F 0) where
  allEq a b := by
    ext k
    exact Fin.elim0 k

section RingStructure

variable {F : Type*} {m : ℕ}

instance instZero [Zero F] : Zero (TruncPoly F m) :=
  ⟨⟨fun _ => 0⟩⟩

instance instOne [Zero F] [One F] : One (TruncPoly F m) :=
  ⟨⟨fun k => if k.1 = 0 then 1 else 0⟩⟩

instance instAdd [Add F] : Add (TruncPoly F m) :=
  ⟨fun a b => ⟨fun k => a.coeff k + b.coeff k⟩⟩

instance instNeg [Neg F] : Neg (TruncPoly F m) :=
  ⟨fun a => ⟨fun k => -a.coeff k⟩⟩

instance instSub [Sub F] : Sub (TruncPoly F m) :=
  ⟨fun a b => ⟨fun k => a.coeff k - b.coeff k⟩⟩

instance instMul [AddCommMonoid F] [Mul F] : Mul (TruncPoly F m) :=
  ⟨fun a b =>
    ⟨fun k =>
      ∑ i : Fin m, ∑ j : Fin m, if i.1 + j.1 = k.1 then a.coeff i * b.coeff j else 0⟩⟩

@[simp] lemma zero_coeff [Zero F] (k : Fin m) :
    (0 : TruncPoly F m).coeff k = 0 := rfl

@[simp] lemma one_coeff [Zero F] [One F] (k : Fin m) :
    (1 : TruncPoly F m).coeff k = if k.1 = 0 then 1 else 0 := rfl

@[simp] lemma add_coeff [Add F] (a b : TruncPoly F m) (k : Fin m) :
    (a + b).coeff k = a.coeff k + b.coeff k := rfl

@[simp] lemma neg_coeff [Neg F] (a : TruncPoly F m) (k : Fin m) :
    (-a).coeff k = -a.coeff k := rfl

@[simp] lemma sub_coeff [Sub F] (a b : TruncPoly F m) (k : Fin m) :
    (a - b).coeff k = a.coeff k - b.coeff k := rfl

lemma mul_coeff [AddCommMonoid F] [Mul F] (a b : TruncPoly F m) (k : Fin m) :
    (a * b).coeff k =
      ∑ i : Fin m, ∑ j : Fin m, if i.1 + j.1 = k.1 then a.coeff i * b.coeff j else 0 := rfl

private lemma mul_assoc_aux [CommRing F] (a b c : TruncPoly F m) (k : Fin m) :
    ((a * b) * c).coeff k =
      ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        if i.1 + j.1 + l.1 = k.1 then a.coeff i * b.coeff j * c.coeff l else 0 := by
  simp only [mul_coeff]
  have h1 :
      (∑ u : Fin m, ∑ l : Fin m,
        if u.1 + l.1 = k.1 then
          (∑ i : Fin m, ∑ j : Fin m,
            if i.1 + j.1 = u.1 then a.coeff i * b.coeff j else 0) * c.coeff l
        else 0) =
      ∑ u : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
        if u.1 + l.1 = k.1 ∧ i.1 + j.1 = u.1 then
          a.coeff i * b.coeff j * c.coeff l
        else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hul : u.1 + l.1 = k.1
    · simp only [hul, true_and, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp [hul]
  rw [h1]
  rw [Finset.sum_comm]
  trans ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m,
        if u.1 + l.1 = k.1 ∧ i.1 + j.1 = u.1 then
          a.coeff i * b.coeff j * c.coeff l
        else 0
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  trans ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
        if i.1 + j.1 + l.1 = k.1 then a.coeff i * b.coeff j * c.coeff l else 0
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    by_cases hsum : i.1 + j.1 + l.1 = k.1
    · have hij : i.1 + j.1 < m := lt_of_le_of_lt (by omega) k.2
      let u₀ : Fin m := ⟨i.1 + j.1, hij⟩
      simp only [hsum, ↓reduceIte]
      rw [Finset.sum_eq_single u₀]
      · simp [u₀, hsum]
      · intro u _ hne
        have hcond : ¬ (u.1 + l.1 = k.1 ∧ i.1 + j.1 = u.1) := fun ⟨_, hiju⟩ =>
          hne (Fin.ext hiju.symm)
        simp [hcond]
      · intro hnot
        exact absurd (Finset.mem_univ u₀) hnot
    · simp only [hsum, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hcond : ¬ (u.1 + l.1 = k.1 ∧ i.1 + j.1 = u.1) := fun ⟨hul, hiju⟩ => by omega
      simp [hcond]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]

private lemma mul_assoc_aux_right [CommRing F] (a b c : TruncPoly F m) (k : Fin m) :
    (a * (b * c)).coeff k =
      ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        if i.1 + j.1 + l.1 = k.1 then a.coeff i * b.coeff j * c.coeff l else 0 := by
  simp only [mul_coeff]
  have h1 :
      (∑ i : Fin m, ∑ v : Fin m,
        if i.1 + v.1 = k.1 then
          a.coeff i *
            (∑ j : Fin m, ∑ l : Fin m,
              if j.1 + l.1 = v.1 then b.coeff j * c.coeff l else 0)
        else 0) =
      ∑ i : Fin m, ∑ v : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        if i.1 + v.1 = k.1 ∧ j.1 + l.1 = v.1 then
          a.coeff i * b.coeff j * c.coeff l
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hiv : i.1 + v.1 = k.1
    · simp only [hiv, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [mul_assoc]
    · simp [hiv]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ j : Fin m, ∑ l : Fin m, ∑ v : Fin m,
        if i.1 + v.1 = k.1 ∧ j.1 + l.1 = v.1 then
          a.coeff i * b.coeff j * c.coeff l
        else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hsum : i.1 + j.1 + l.1 = k.1
  · have hjl : j.1 + l.1 < m := lt_of_le_of_lt (by omega) k.2
    let v₀ : Fin m := ⟨j.1 + l.1, hjl⟩
    simp only [hsum, ↓reduceIte]
    rw [Finset.sum_eq_single v₀]
    · have hv₀ : i.1 + v₀.1 = k.1 ∧ j.1 + l.1 = v₀.1 := ⟨by dsimp [v₀]; omega, rfl⟩
      simp [hv₀]
    · intro v _ hne
      have hcond : ¬ (i.1 + v.1 = k.1 ∧ j.1 + l.1 = v.1) := fun ⟨_, hjlv⟩ =>
        hne (Fin.ext hjlv.symm)
      simp [hcond]
    · intro hnot
      exact absurd (Finset.mem_univ v₀) hnot
  · simp only [hsum, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hcond : ¬ (i.1 + v.1 = k.1 ∧ j.1 + l.1 = v.1) := fun ⟨hiv, hjlv⟩ => by omega
    simp [hcond]

instance instCommRing [CommRing F] : CommRing (TruncPoly F m) where
  add := (· + ·)
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul n a := ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by ext k; exact zero_nsmul _
  nsmul_succ n a := by ext k; exact succ_nsmul _ _
  add_comm a b := by ext k; exact add_comm _ _
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  zsmul z a := ⟨fun k => z • a.coeff k⟩
  zsmul_zero' a := by ext k; exact zero_zsmul _
  zsmul_succ' n a := by ext k; exact SubNegMonoid.zsmul_succ' n (a.coeff k)
  zsmul_neg' n a := by ext k; exact SubNegMonoid.zsmul_neg' n (a.coeff k)
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  mul := (· * ·)
  mul_assoc a b c := by
    ext k
    rw [mul_assoc_aux, mul_assoc_aux_right]
  one := 1
  one_mul a := by
    ext k
    simp only [mul_coeff, one_coeff]
    let z : Fin m := ⟨0, Nat.zero_lt_of_lt k.2⟩
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single k]
      · simp [z]
      · intro j _ hjk
        have hcond : z.1 + j.1 ≠ k.1 := fun h => hjk (Fin.ext (by simpa [z] using h))
        simp [hcond]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro i _ hiz
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi0 : i.1 ≠ 0 := fun h => hiz (Fin.ext h)
      simp [hi0]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  mul_one a := by
    ext k
    simp only [mul_coeff, one_coeff]
    let z : Fin m := ⟨0, Nat.zero_lt_of_lt k.2⟩
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single z]
      · simp [z]
      · intro j _ hjz
        have hj0 : j.1 ≠ 0 := fun h => hjz (Fin.ext h)
        simp [hj0]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · have hcond : i.1 + j.1 ≠ k.1 := fun h => hik (Fin.ext (by omega))
        simp [hcond]
      · simp [hj0]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  left_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_add]
  right_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [add_mul]
  zero_mul a := by
    ext k
    simp [mul_coeff]
  mul_zero a := by
    ext k
    simp [mul_coeff]
  mul_comm a b := by
    ext k
    simp only [mul_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm i.1 j.1, mul_comm (a.coeff i) (b.coeff j)]
  natCast n := ⟨fun k => if k.1 = 0 then (n : F) else 0⟩
  natCast_zero := by ext k; simp
  natCast_succ n := by
    ext k
    change (if k.1 = 0 then ((n + 1 : ℕ) : F) else 0) =
      (if k.1 = 0 then (n : F) else 0) + (if k.1 = 0 then 1 else 0)
    split_ifs <;> simp
  intCast z := ⟨fun k => if k.1 = 0 then (z : F) else 0⟩
  intCast_ofNat n := by
    ext k
    change (if k.1 = 0 then ((Int.ofNat n : ℤ) : F) else 0) =
      (if k.1 = 0 then (n : F) else 0)
    simp
  intCast_negSucc n := by
    ext k
    change (if k.1 = 0 then (Int.negSucc n : F) else 0) =
      -(if k.1 = 0 then ((n + 1 : ℕ) : F) else 0)
    split_ifs <;> simp [Int.cast_negSucc]

/-- Constant embedding ring homomorphism `F →+* TruncPoly F m`. -/
def C [CommRing F] : F →+* TruncPoly F m where
  toFun c := ⟨fun k => if k.1 = 0 then c else 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext k
    simp only [mul_coeff]
    by_cases hk0 : k.1 = 0
    · let z : Fin m := ⟨0, Nat.zero_lt_of_lt k.2⟩
      simp only [hk0, ↓reduceIte]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp [z]
        · intro j _ hjz
          have hj0 : j.1 ≠ 0 := fun h => hjz (Fin.ext h)
          simp [hj0]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      · intro i _ hiz
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.1 ≠ 0 := fun h => hiz (Fin.ext h)
        simp [hi0]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    · simp only [hk0, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi0 : i.1 = 0
      · by_cases hj0 : j.1 = 0
        · have hcond : i.1 + j.1 ≠ k.1 := by omega
          simp [hcond]
        · simp [hj0]
      · simp [hi0]
  map_zero' := by ext k; simp
  map_add' a b := by
    ext k
    change (if k.1 = 0 then a + b else 0) =
      (if k.1 = 0 then a else 0) + (if k.1 = 0 then b else 0)
    split_ifs <;> simp

@[simp] lemma C_coeff [CommRing F] (c : F) (k : Fin m) :
    (C (m := m) c).coeff k = if k.1 = 0 then c else 0 := rfl

lemma C_mul_coeff [CommRing F] (c : F) (a : TruncPoly F m) (k : Fin m) :
    (C c * a).coeff k = c * a.coeff k := by
  simp only [mul_coeff, C_coeff]
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt k.2⟩
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single k]
    · simp [z]
    · intro j _ hjk
      have hcond : z.1 + j.1 ≠ k.1 := fun h => hjk (Fin.ext (by simpa [z] using h))
      simp [hcond]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro i _ hiz
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi0 : i.1 ≠ 0 := fun h => hiz (Fin.ext h)
    simp [hi0]
  · intro hz; exact absurd (Finset.mem_univ z) hz

instance instAlgebra {K : Type*} [CommSemiring K] [CommRing F] [Algebra K F] :
    Algebra K (TruncPoly F m) where
  algebraMap := C.comp (algebraMap K F)
  smul c a := ⟨fun k => c • a.coeff k⟩
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by
    ext k
    change c • a.coeff k = (C (algebraMap K F c) * a).coeff k
    rw [C_mul_coeff, Algebra.smul_def]

@[simp] lemma smul_coeff {K : Type*} [CommSemiring K] [CommRing F] [Algebra K F]
    (c : K) (a : TruncPoly F m) (k : Fin m) :
    (c • a).coeff k = c • a.coeff k := rfl

@[simp] lemma algebraMap_coeff {K : Type*} [CommSemiring K] [CommRing F] [Algebra K F]
    (c : K) (k : Fin m) :
    (algebraMap K (TruncPoly F m) c).coeff k = if k.1 = 0 then algebraMap K F c else 0 := rfl

/-- `K`-linear equivalence `TruncPoly F m ≃ₗ[K] (Fin m → F)`. -/
def linearEquivFun (K : Type*) [CommSemiring K] [CommRing F] [Algebra K F] :
    TruncPoly F m ≃ₗ[K] (Fin m → F) where
  toFun := TruncPoly.coeff
  invFun := TruncPoly.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFinite {K : Type*} [Field K] [CommRing F] [Algebra K F]
    [Module.Finite K F] : Module.Finite K (TruncPoly F m) :=
  Module.Finite.equiv (linearEquivFun K).symm

lemma finrank_truncPoly (K F : Type*) (m : ℕ)
    [Field K] [CommRing F] [Algebra K F] [Module.Finite K F] :
    Module.finrank K (TruncPoly F m) = m * Module.finrank K F := by
  rw [(linearEquivFun K).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Left multiplication by `b` on `TruncPoly F m` is injective whenever
`F` has no zero divisors and `b.coeff 0 ≠ 0`. -/
lemma mulLeft_injective_of_coeff_zero_ne_zero [CommRing F] [NoZeroDivisors F]
    (hm : 0 < m) {b : TruncPoly F m} (hb0 : b.coeff ⟨0, hm⟩ ≠ 0) :
    Function.Injective (fun x : TruncPoly F m => b * x) := by
  intro x₁ x₂ h
  dsimp only at h
  have hsub : b * (x₁ - x₂) = 0 := by rw [mul_sub, h, sub_self]
  suffices hz : x₁ - x₂ = 0 from sub_eq_zero.mp hz
  set y := x₁ - x₂
  have hy_all : ∀ n : ℕ, ∀ hn : n < m, y.coeff ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hcoef : (b * y).coeff ⟨n, hn⟩ = 0 := by rw [hsub]; rfl
      have hterm : (b * y).coeff ⟨n, hn⟩ = b.coeff ⟨0, hm⟩ * y.coeff ⟨n, hn⟩ := by
        rw [mul_coeff]
        rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
        · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
          · simp
          · intro j _ hjn
            have hjne : j.1 ≠ n := fun hsum => hjn (Fin.ext hsum)
            simp [hjne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro i _ hi0
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hsum
          · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h0 => hi0 (Fin.ext h0))
            have hj_lt : j.1 < n := by dsimp at hsum; omega
            have hj0 : y.coeff j = 0 := ih j.1 hj_lt j.2
            rw [hj0, mul_zero]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hmul0 : b.coeff ⟨0, hm⟩ * y.coeff ⟨n, hn⟩ = 0 := hterm.symm.trans hcoef
      exact (mul_eq_zero.mp hmul0).resolve_left hb0
  ext k
  exact hy_all k.1 k.2

end RingStructure

end TruncPoly

end TruncPolyDef

section Filtration

variable {K F : Type*} {m : ℕ}

/-- The `r`-th `t`-adic filtration ideal `t^r R_m = {x | ∀ j < r, x_j = 0}`
as a `K`-submodule of `TruncPoly F m`. -/
def filtIdeal [CommSemiring K] [CommRing F] [Algebra K F] (r : ℕ) :
    Submodule K (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, j.1 < r → x.coeff j = 0}
  add_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

@[simp] lemma mem_filtIdeal [CommSemiring K] [CommRing F] [Algebra K F]
    {r : ℕ} {x : TruncPoly F m} :
    x ∈ (filtIdeal r : Submodule K (TruncPoly F m)) ↔ ∀ j : Fin m, j.1 < r → x.coeff j = 0 :=
  Iff.rfl

/-- The `r`-th filtered subspace `V_r = V ∩ t^r R_m`. -/
def filtSub [CommSemiring K] [CommRing F] [Algebra K F]
    (V : Submodule K (TruncPoly F m)) (r : ℕ) : Submodule K (TruncPoly F m) :=
  V ⊓ filtIdeal r

lemma mem_filtSub [CommSemiring K] [CommRing F] [Algebra K F]
    {V : Submodule K (TruncPoly F m)} {r : ℕ} {x : TruncPoly F m} :
    x ∈ filtSub V r ↔ x ∈ V ∧ ∀ j : Fin m, j.1 < r → x.coeff j = 0 :=
  Iff.rfl

lemma filtSub_zero [CommSemiring K] [CommRing F] [Algebra K F]
    (V : Submodule K (TruncPoly F m)) :
    filtSub V 0 = V := by
  ext x
  simp [filtSub, mem_filtIdeal]

lemma filtSub_eq_bot_of_le [CommSemiring K] [CommRing F] [Algebra K F]
    (V : Submodule K (TruncPoly F m)) {r : ℕ} (hr : m ≤ r) :
    filtSub V r = ⊥ := by
  ext x
  simp only [mem_filtSub, Submodule.mem_bot]
  constructor
  · rintro ⟨_, hx⟩
    ext j
    exact hx j (lt_of_lt_of_le j.2 hr)
  · rintro rfl
    exact ⟨V.zero_mem, fun _ _ => rfl⟩

/-- `K`-linear coefficient extraction map `x ↦ x.coeff r`. -/
def coeffLin [CommSemiring K] [CommRing F] [Algebra K F] (r : Fin m) :
    TruncPoly F m →ₗ[K] F where
  toFun x := x.coeff r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coeffLin_apply [CommSemiring K] [CommRing F] [Algebra K F]
    (r : Fin m) (x : TruncPoly F m) :
    coeffLin (K := K) r x = x.coeff r := rfl

/-- The `r`-th graded slice space `W_r = lt_r(V ∩ t^r R_m) ⊆ F`. -/
def sliceSub [CommSemiring K] [CommRing F] [Algebra K F]
    (V : Submodule K (TruncPoly F m)) (r : Fin m) : Submodule K F :=
  (filtSub V r.1).map (coeffLin r)

lemma mem_sliceSub [CommSemiring K] [CommRing F] [Algebra K F]
    {V : Submodule K (TruncPoly F m)} {r : Fin m} {y : F} :
    y ∈ sliceSub V r ↔ ∃ x ∈ V, (∀ j : Fin m, j.1 < r.1 → x.coeff j = 0) ∧ x.coeff r = y := by
  simp only [sliceSub, Submodule.mem_map, mem_filtSub, coeffLin_apply, and_assoc]

lemma sliceSub_mono [CommSemiring K] [CommRing F] [Algebra K F]
    {V U : Submodule K (TruncPoly F m)} (hVU : V ≤ U) (r : Fin m) :
    sliceSub V r ≤ sliceSub U r :=
  Submodule.map_mono (inf_le_inf_right _ hVU)

/-- Raw coordinate truncation map `TruncPoly F m → TruncPoly F r` for `r ≤ m`. -/
def truncMap {r : ℕ} (hr : r ≤ m) (x : TruncPoly F m) : TruncPoly F r :=
  ⟨fun j => x.coeff ⟨j.1, lt_of_lt_of_le j.2 hr⟩⟩

@[simp] lemma truncMap_coeff {r : ℕ} (hr : r ≤ m) (x : TruncPoly F m) (j : Fin r) :
    (truncMap hr x).coeff j = x.coeff ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := rfl

/-- `K`-linear truncation projection `TruncPoly F m →ₗ[K] TruncPoly F r` for `r ≤ m`. -/
def projTrunc [CommSemiring K] [CommRing F] [Algebra K F] {r : ℕ} (hr : r ≤ m) :
    TruncPoly F m →ₗ[K] TruncPoly F r where
  toFun := truncMap hr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma projTrunc_apply [CommSemiring K] [CommRing F] [Algebra K F]
    {r : ℕ} (hr : r ≤ m) (x : TruncPoly F m) :
    projTrunc (K := K) hr x = truncMap hr x := rfl

lemma projTrunc_mul [CommSemiring K] [CommRing F] [Algebra K F]
    {r : ℕ} (hr : r ≤ m) (a b : TruncPoly F m) :
    projTrunc (K := K) hr (a * b) = projTrunc (K := K) hr a * projTrunc (K := K) hr b := by
  ext k
  simp only [projTrunc_apply, truncMap_coeff, TruncPoly.mul_coeff]
  let emb : Fin r ↪ Fin m :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hr⟩,
      fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  have hstep :
      (∑ i : Fin m, ∑ j : Fin m,
        if i.1 + j.1 = k.1 then a.coeff i * b.coeff j else 0) =
      ∑ i : Fin r, ∑ j : Fin r,
        if i.1 + j.1 = k.1 then a.coeff (emb i) * b.coeff (emb j) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        rfl
      · intro j _ hjnot
        have hcond : (emb i).1 + j.1 ≠ k.1 := by
          intro hsum
          apply hjnot
          rw [Finset.mem_map]
          have hjr : j.1 < r := by dsimp [emb] at hsum; omega
          exact ⟨⟨j.1, hjr⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hcond]
    · intro i _ hinot
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcond : i.1 + j.1 ≠ k.1 := by
        intro hsum
        apply hinot
        rw [Finset.mem_map]
        have hir : i.1 < r := by omega
        exact ⟨⟨i.1, hir⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hcond]
  exact hstep

/-- Exact single-step filtration dimension identity:
`dim_K(V_r) = dim_K(V_{r+1}) + dim_K(W_r)`. -/
theorem finrank_filtSub_step
    [Field K] [CommRing F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) (r : Fin m) :
    Module.finrank K (filtSub V r.1) =
      Module.finrank K (filtSub V (r.1 + 1)) + Module.finrank K (sliceSub V r) := by
  let f : filtSub V r.1 →ₗ[K] F := (coeffLin r).domRestrict (filtSub V r.1)
  have hrange : LinearMap.range f = sliceSub V r := by
    ext y
    simp [f, sliceSub, Submodule.mem_map]
  let eKer : LinearMap.ker f ≃ₗ[K] filtSub V (r.1 + 1) :=
    { toFun := fun ⟨⟨x, hx⟩, hfx⟩ =>
        ⟨x, hx.1, fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hx.2 j hlt
          · have hjr : j = r := Fin.ext heq
            rw [hjr]
            exact hfx⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨⟨x, hx.1, fun j hj => hx.2 j (Nat.lt_succ_of_lt hj)⟩,
          hx.2 r (Nat.lt_succ_self r.1)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K (filtSub V (r.1 + 1)) :=
    eKer.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  omega

/-- Partial telescoping identity: for every `r ≤ m`,
`dim_K(V) = (∑_{j < r} dim_K(W_j)) + dim_K(V_r)`. -/
theorem finrank_eq_sum_slice_finrank_add_filtSub
    [Field K] [CommRing F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) (r : ℕ) (hr : r ≤ m) :
    Module.finrank K V =
      (∑ j : Fin r, Module.finrank K (sliceSub V ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) +
        Module.finrank K (filtSub V r) := by
  induction r with
  | zero =>
    rw [filtSub_zero]
    simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have hrm : r < m := hr
    have hprev := ih hr'
    have hstep := finrank_filtSub_step V ⟨r, hrm⟩
    dsimp only at hstep
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Exact full filtration telescoping identity:
`dim_K(V) = ∑_{r : Fin m} dim_K(W_r)`. -/
theorem finrank_eq_sum_slice_finrank
    [Field K] [CommRing F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) :
    Module.finrank K V = ∑ r : Fin m, Module.finrank K (sliceSub V r) := by
  have h := finrank_eq_sum_slice_finrank_add_filtSub V m le_rfl
  rw [filtSub_eq_bot_of_le V le_rfl, finrank_bot, add_zero] at h
  exact h

/-- Exact projected filtration dimension identity:
for `r ≤ m`, `dim_K(π_r(V)) = ∑_{j < r} dim_K(W_j)`. -/
theorem finrank_proj_eq_sum_slice_finrank
    [Field K] [CommRing F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) (r : ℕ) (hr : r ≤ m) :
    Module.finrank K (V.map (projTrunc hr)) =
      ∑ j : Fin r, Module.finrank K (sliceSub V ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  let f : V →ₗ[K] TruncPoly F r := (projTrunc hr).domRestrict V
  have hrange : LinearMap.range f = V.map (projTrunc hr) := by
    ext y
    simp [f, Submodule.mem_map]
  let eKer : LinearMap.ker f ≃ₗ[K] filtSub V r :=
    { toFun := fun ⟨⟨x, hxV⟩, hfx⟩ =>
        ⟨x, hxV, fun j hj => by
          have hcoeff := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hj⟩) hfx
          simpa [f] using hcoeff⟩
      invFun := fun ⟨x, hxV, hx0⟩ =>
        ⟨⟨x, hxV⟩, by
          ext j
          exact hx0 ⟨j.1, lt_of_lt_of_le j.2 hr⟩ j.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K (filtSub V r) :=
    eKer.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  have htel := finrank_eq_sum_slice_finrank_add_filtSub V r hr
  omega

end Filtration

section MulSliceGrowth

variable {K F : Type*} {m : ℕ}

lemma coeff_mul_eq_zero_of_lower_zero [CommRing F]
    {b x : TruncPoly F m} {s k : ℕ}
    (hb : ∀ i : Fin m, i.1 < s → b.coeff i = 0)
    (hx : ∀ j : Fin m, j.1 < k → x.coeff j = 0)
    (t : Fin m) (ht : t.1 < s + k) :
    (b * x).coeff t = 0 := by
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hsum
  · by_cases his : i.1 < s
    · rw [hb i his, zero_mul]
    · have hjk : j.1 < k := by omega
      rw [hx j hjk, mul_zero]
  · rfl

lemma coeff_mul_lead_of_lower_zero [CommRing F]
    {b x : TruncPoly F m} {s k : Fin m}
    (hb : ∀ i : Fin m, i.1 < s.1 → b.coeff i = 0)
    (hx : ∀ j : Fin m, j.1 < k.1 → x.coeff j = 0)
    (hk : s.1 + k.1 < m) :
    (b * x).coeff ⟨s.1 + k.1, hk⟩ = b.coeff s * x.coeff k := by
  rw [TruncPoly.mul_coeff]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hjne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      simp [hjne]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro i _ his
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · dsimp only at hsum
      by_cases hilt : i.1 < s.1
      · rw [hb i hilt, zero_mul]
      · have higt : s.1 < i.1 := lt_of_le_of_ne (not_lt.mp hilt) (fun h => his (Fin.ext h.symm))
        have hjlt : j.1 < k.1 := by omega
        rw [hx j hjlt, mul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Slice inclusion under multiplication by an element `b` of valuation `≥ s`
with leading coefficient `b.coeff s`:
`W_{s+k}(V) ⊔ (b.coeff s) · W_k(V) ≤ W_{s+k}(V ⊔ bV)`. -/
theorem sliceSub_mul_le
    [Field K] [CommRing F] [Algebra K F]
    (V : Submodule K (TruncPoly F m)) (b : TruncPoly F m) (s : Fin m)
    (hb_zero : ∀ j : Fin m, j.1 < s.1 → b.coeff j = 0)
    (k : Fin m) (hk : s.1 + k.1 < m) :
    sliceSub V ⟨s.1 + k.1, hk⟩ ⊔ (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) ≤
      sliceSub (V ⊔ mulSub b V) ⟨s.1 + k.1, hk⟩ := by
  apply sup_le
  · exact sliceSub_mono le_sup_left ⟨s.1 + k.1, hk⟩
  · rintro y ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_sliceSub] at hw
    rw [mem_sliceSub]
    rcases hw with ⟨x, hxV, hx0, rfl⟩
    refine ⟨b * x, Submodule.mem_sup_right ⟨x, hxV, rfl⟩, ?_, ?_⟩
    · intro t ht
      exact coeff_mul_eq_zero_of_lower_zero hb_zero hx0 t ht
    · exact coeff_mul_lead_of_lower_zero hb_zero hx0 hk

/-- Helper: in `ℕ`, subtracting sums termwise when each term dominates. -/
private lemma sum_sub_eq_sub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  apply Nat.eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i hi)

/-- Multiplication slice-growth lower bound:
for `b` of valuation `≥ s` with leading coefficient `b.coeff s` and `U = V ⊔ bV`,
the sum of slice-dimension increments `dim(W_{s+k}(V) ⊔ b_s W_k(V)) - dim(W_{s+k}(V))`
over all `k` with `s + k < m` is bounded above by `dim(U) - dim(V)`. -/
theorem slice_mul_growth_lower_bound
    [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) (b : TruncPoly F m) (s : Fin m)
    (hb_zero : ∀ j : Fin m, j.1 < s.1 → b.coeff j = 0) :
    (∑ k : Fin m,
      if hk : s.1 + k.1 < m then
        Module.finrank K
          (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
            (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
          Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
      else 0) ≤
      Module.finrank K (V ⊔ mulSub b V : Submodule K (TruncPoly F m)) -
        Module.finrank K V := by
  set U : Submodule K (TruncPoly F m) := V ⊔ mulSub b V
  rw [finrank_eq_sum_slice_finrank U, finrank_eq_sum_slice_finrank V]
  rw [← sum_sub_eq_sub_sum Finset.univ
    (fun t : Fin m => Module.finrank K (sliceSub U t))
    (fun t : Fin m => Module.finrank K (sliceSub V t))
    (fun t _ => Submodule.finrank_mono (sliceSub_mono le_sup_left t))]
  let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => s.1 + k.1 < m)
  let T : Finset (Fin m) := Finset.univ.filter (fun t : Fin m => s.1 ≤ t.1)
  have hrewrite :
      (∑ k : Fin m,
        if hk : s.1 + k.1 < m then
          Module.finrank K
            (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
              (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
            Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
        else 0) =
      ∑ k ∈ S,
        if hk : s.1 + k.1 < m then
          Module.finrank K
            (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
              (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
            Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> rfl
  rw [hrewrite]
  have hbij :
      ∑ k ∈ S,
        (if hk : s.1 + k.1 < m then
          Module.finrank K (sliceSub U ⟨s.1 + k.1, hk⟩) -
            Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
        else 0) =
      ∑ t ∈ T, (Module.finrank K (sliceSub U t) - Module.finrank K (sliceSub V t)) := by
    refine Finset.sum_bij (fun k hk => ⟨s.1 + k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right s.1 k.1⟩
    · intro k₁ _ k₂ _ h
      ext
      have hval : s.1 + k₁.1 = s.1 + k₂.1 := congrArg Fin.val h
      omega
    · intro t ht
      have hst : s.1 ≤ t.1 := (Finset.mem_filter.mp ht).2
      refine ⟨⟨t.1 - s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext
      dsimp
      omega
    · intro k hk
      have hk' : s.1 + k.1 < m := (Finset.mem_filter.mp hk).2
      simp only [hk', ↓reduceDIte]
  calc
    (∑ k ∈ S,
        if hk : s.1 + k.1 < m then
          Module.finrank K
            (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
              (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
            Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
        else 0)
        ≤ ∑ k ∈ S,
            if hk : s.1 + k.1 < m then
              Module.finrank K (sliceSub U ⟨s.1 + k.1, hk⟩) -
                Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
            else 0 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : s.1 + k.1 < m := (Finset.mem_filter.mp hk).2
          simp only [hk', ↓reduceDIte]
          exact Nat.sub_le_sub_right
            (Submodule.finrank_mono (sliceSub_mul_le V b s hb_zero k hk')) _
    _ = ∑ t ∈ T, (Module.finrank K (sliceSub U t) - Module.finrank K (sliceSub V t)) := hbij
    _ ≤ ∑ t : Fin m, (Module.finrank K (sliceSub U t) - Module.finrank K (sliceSub V t)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ T)

/-- Indexed `Fin (m - s.1)` formulation of `slice_mul_growth_lower_bound`. -/
theorem slice_mul_growth_lower_bound_fin
    [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K (TruncPoly F m)) (b : TruncPoly F m) (s : Fin m)
    (hb_zero : ∀ j : Fin m, j.1 < s.1 → b.coeff j = 0) :
    (∑ k : Fin (m - s.1),
      (Module.finrank K
        (sliceSub V ⟨s.1 + k.1, by omega⟩ ⊔
          (sliceSub V ⟨k.1, by omega⟩).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
        Module.finrank K (sliceSub V ⟨s.1 + k.1, by omega⟩))) ≤
      Module.finrank K (V ⊔ mulSub b V : Submodule K (TruncPoly F m)) -
        Module.finrank K V := by
  have hmain := slice_mul_growth_lower_bound V b s hb_zero
  have hEq :
      (∑ k : Fin (m - s.1),
        (Module.finrank K
          (sliceSub V ⟨s.1 + k.1, by omega⟩ ⊔
            (sliceSub V ⟨k.1, by omega⟩).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
          Module.finrank K (sliceSub V ⟨s.1 + k.1, by omega⟩))) =
      ∑ k : Fin m,
        if hk : s.1 + k.1 < m then
          Module.finrank K
            (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
              (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
            Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
        else 0 := by
    have hfilt :
        (∑ k : Fin m,
          if hk : s.1 + k.1 < m then
            Module.finrank K
              (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
                (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
              Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
          else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => s.1 + k.1 < m),
          if hk : s.1 + k.1 < m then
            Module.finrank K
              (sliceSub V ⟨s.1 + k.1, hk⟩ ⊔
                (sliceSub V k).map (LinearMap.mulLeft K (b.coeff s)) : Submodule K F) -
              Module.finrank K (sliceSub V ⟨s.1 + k.1, hk⟩)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      have hk' : s.1 + k.1 < m := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      have hk' : s.1 + k.1 < m := by omega
      simp only [hk', ↓reduceDIte]
  rw [hEq]
  exact hmain

end MulSliceGrowth

section TreeBranching

variable {K F : Type*} {m : ℕ}

/-- Set of leading differences at coordinate `s` among pairs `(b₁, b₂) ∈ B × B`
agreeing strictly below `s`. -/
def leadDiffSet [Sub F] [DecidableEq F]
    (B : Finset (TruncPoly F m)) (s : Fin m) : Finset F :=
  ((B ×ˢ B).filter (fun p => ∀ j : Fin m, j.1 < s.1 → p.1.coeff j = p.2.coeff j)).image
    (fun p => p.1.coeff s - p.2.coeff s)

/-- `K`-linear span of the leading differences at coordinate `s`. -/
def leadDiffSpan [Field K] [CommRing F] [Algebra K F] [DecidableEq F]
    (B : Finset (TruncPoly F m)) (s : Fin m) : Submodule K F :=
  Submodule.span K (leadDiffSet B s : Set F)

/-- Tree-branching leading-difference cardinality bound for `truncMap`:
for any `B : Finset (TruncPoly F m)` and any `r ≤ m`,
`|π_r(B)| ≤ |K| ^ (∑_{j < r} dim_K(leadDiffSpan B j))`. -/
theorem tree_branching_card_bound_truncMap
    [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    (B : Finset (TruncPoly F m)) (r : ℕ) (hr : r ≤ m) :
    (B.image (truncMap hr)).card ≤
      (Fintype.card K) ^
        (∑ j : Fin r, Module.finrank K (leadDiffSpan (K := K) B ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    calc
      (B.image (truncMap hr)).card ≤ Fintype.card (TruncPoly F 0) :=
        Finset.card_le_univ _
      _ = 1 := by rw [TruncPoly.card_truncPoly, pow_zero]
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have hrm : r < m := hr
    set Br : Finset (TruncPoly F r) := B.image (truncMap hr')
    set Br1 : Finset (TruncPoly F (r + 1)) := B.image (truncMap hr)
    let step : TruncPoly F (r + 1) → TruncPoly F r := truncMap (Nat.le_succ r)
    have hcomp : Br1.image step = Br := by
      ext y
      simp only [Br1, Br, Finset.mem_image, step]
      constructor
      · rintro ⟨z, ⟨b, hbB, rfl⟩, rfl⟩
        exact ⟨b, hbB, rfl⟩
      · rintro ⟨b, hbB, rfl⟩
        exact ⟨truncMap hr b, ⟨b, hbB, rfl⟩, rfl⟩
    have hdecomp : Br1.card = ∑ y ∈ Br, (Br1.filter (fun z => step z = y)).card := by
      rw [← hcomp]
      exact Finset.card_eq_sum_card_image step Br1
    have hfib :
        ∀ y ∈ Br,
          (Br1.filter (fun z => step z = y)).card ≤
            (Fintype.card K) ^ Module.finrank K (leadDiffSpan (K := K) B ⟨r, hrm⟩) := by
      intro y _hy
      set Fy := Br1.filter (fun z => step z = y)
      by_cases hne : Fy.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀' := Finset.mem_filter.mp hz₀
        obtain ⟨b₀, hb₀B, hb₀eq⟩ := Finset.mem_image.mp hz₀'.1
        let φ : Fy → leadDiffSpan (K := K) B ⟨r, hrm⟩ := fun z =>
          ⟨z.1.coeff ⟨r, Nat.lt_succ_self r⟩ - z₀.coeff ⟨r, Nat.lt_succ_self r⟩, by
            have hz' := Finset.mem_filter.mp z.2
            obtain ⟨b, hbB, hbeq⟩ := Finset.mem_image.mp hz'.1
            apply Submodule.subset_span
            rw [Finset.mem_coe]
            unfold leadDiffSet
            rw [Finset.mem_image]
            refine ⟨(b, b₀), ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_product.mpr ⟨hbB, hb₀B⟩, fun j hj => ?_⟩
              have hjr : j.1 < r := hj
              have h1 : b.coeff j = y.coeff ⟨j.1, hjr⟩ := by
                have hc := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hjr⟩) hz'.2
                have hb1 := congrArg (fun p : TruncPoly F (r + 1) =>
                  p.coeff ⟨j.1, Nat.lt_succ_of_lt hjr⟩) hbeq
                simpa [step, truncMap] using hb1.trans hc
              have h2 : b₀.coeff j = y.coeff ⟨j.1, hjr⟩ := by
                have hc := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hjr⟩) hz₀'.2
                have hb2 := congrArg (fun p : TruncPoly F (r + 1) =>
                  p.coeff ⟨j.1, Nat.lt_succ_of_lt hjr⟩) hb₀eq
                simpa [step, truncMap] using hb2.trans hc
              exact h1.trans h2.symm
            · have hb1 := congrArg (fun p : TruncPoly F (r + 1) =>
                p.coeff ⟨r, Nat.lt_succ_self r⟩) hbeq
              have hb2 := congrArg (fun p : TruncPoly F (r + 1) =>
                p.coeff ⟨r, Nat.lt_succ_self r⟩) hb₀eq
              simpa [truncMap] using congrArg₂ (· - ·) hb1 hb2⟩
        have hinj : Function.Injective φ := by
          intro z₁ z₂ hφ
          have hlast : z₁.1.coeff ⟨r, Nat.lt_succ_self r⟩ = z₂.1.coeff ⟨r, Nat.lt_succ_self r⟩ :=
            sub_left_inj.mp (congrArg Subtype.val hφ)
          apply Subtype.ext
          ext j
          by_cases hj : j.1 < r
          · have h1 := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hj⟩)
              (Finset.mem_filter.mp z₁.2).2
            have h2 := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hj⟩)
              (Finset.mem_filter.mp z₂.2).2
            simpa [step, truncMap] using h1.trans h2.symm
          · have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := by
              have hjlt := j.2
              ext
              dsimp only
              omega
            rw [hjr]
            exact hlast
        have hle := Nat.card_le_card_of_injective φ hinj
        rw [natCard_submodule_eq_pow_finrank] at hle
        simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc
      Br1.card = ∑ y ∈ Br, (Br1.filter (fun z => step z = y)).card := hdecomp
      _ ≤ ∑ _y ∈ Br, (Fintype.card K) ^ Module.finrank K (leadDiffSpan (K := K) B ⟨r, hrm⟩) :=
            Finset.sum_le_sum hfib
      _ = Br.card * (Fintype.card K) ^ Module.finrank K (leadDiffSpan (K := K) B ⟨r, hrm⟩) := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card K) ^
            (∑ j : Fin r, Module.finrank K (leadDiffSpan (K := K) B ⟨j.1, lt_of_lt_of_le j.2 hr'⟩)) *
            (Fintype.card K) ^ Module.finrank K (leadDiffSpan (K := K) B ⟨r, hrm⟩) :=
            Nat.mul_le_mul_right _ (ih hr')
      _ = (Fintype.card K) ^
            ((∑ j : Fin r, Module.finrank K (leadDiffSpan (K := K) B ⟨j.1, lt_of_lt_of_le j.2 hr'⟩)) +
              Module.finrank K (leadDiffSpan (K := K) B ⟨r, hrm⟩)) := by
            rw [← pow_add]
      _ = (Fintype.card K) ^
            (∑ j : Fin (r + 1),
              Module.finrank K (leadDiffSpan (K := K) B ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) := by
            rw [Fin.sum_univ_castSucc]
            rfl

/-- Tree-branching leading-difference cardinality bound expressed with `projTrunc`. -/
theorem tree_branching_card_bound
    [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    (B : Finset (TruncPoly F m)) (r : ℕ) (hr : r ≤ m) :
    (B.image (projTrunc (K := K) hr)).card ≤
      (Fintype.card K) ^
        (∑ j : Fin r, Module.finrank K (leadDiffSpan (K := K) B ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) :=
  tree_branching_card_bound_truncMap B r hr

end TreeBranching

section SharpnessFamily

variable {F : Type*} {m : ℕ}

/-- Coordinate-mask `F`-submodule of `TruncPoly F m`: elements supported on `{j | P j}`. -/
def coordSub [CommRing F] (P : Fin m → Prop) : Submodule F (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, ¬ P j → x.coeff j = 0}
  add_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

/-- Exact `F`-dimension of a coordinate-mask submodule equals the number of allowed coordinates. -/
lemma finrank_coordSub [Field F] (P : Fin m → Prop) [DecidablePred P] :
    Module.finrank F (coordSub (F := F) P) = (Finset.univ.filter P).card := by
  let e : coordSub (F := F) P ≃ₗ[F] ({j : Fin m // P j} → F) :=
    { toFun := fun x j => x.1.coeff j.1
      invFun := fun f =>
        ⟨⟨fun j => if h : P j then f ⟨j, h⟩ else 0⟩, fun j hj => by simp [hj]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext j
        by_cases h : P j
        · simp [h]
        · simp [h, hx j h]
      right_inv := fun f => by
        funext ⟨j, hj⟩
        simp [hj]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Module.finrank_self, smul_eq_mul, mul_one, Fintype.card_subtype]

/-- The `d`-th sharpness subring `F[[t^d]]/(t^m)` as an `F`-submodule of `TruncPoly F m`:
`{x | ∀ j, ¬ (d ∣ j) → x.coeff j = 0}`. -/
def sharpSubring [CommRing F] (d : ℕ) : Submodule F (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, ¬ (d ∣ j.1) → x.coeff j = 0}
  add_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

lemma one_mem_sharpSubring [CommRing F] (d : ℕ) :
    (1 : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) d := by
  intro j hj
  have hj0 : j.1 ≠ 0 := by
    intro h0
    apply hj
    rw [h0]
    exact dvd_zero d
  simp [hj0]

lemma mul_mem_sharpSubring [CommRing F] (d : ℕ) {a b : TruncPoly F m}
    (ha : a ∈ sharpSubring (F := F) (m := m) d)
    (hb : b ∈ sharpSubring (F := F) (m := m) d) :
    a * b ∈ sharpSubring (F := F) (m := m) d := by
  intro k hk
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hsum
  · by_cases hi : d ∣ i.1
    · have hj : ¬ d ∣ j.1 := by
        intro hjd
        apply hk
        rw [← hsum]
        exact dvd_add hi hjd
      rw [hb j hj, mul_zero]
    · rw [ha i hi, zero_mul]
  · rfl

/-- The `d`-th sharpness module `⨁_{r=0}^{d-2} t^r F[[t^d]]/(t^m)` as an `F`-submodule
of `TruncPoly F m`: `{x | ∀ j, j % d = d - 1 → x.coeff j = 0}`. -/
def sharpModule [CommRing F] (d : ℕ) : Submodule F (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, j.1 % d = d - 1 → x.coeff j = 0}
  add_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

/-- Proposition 1.2 (Invariance): `sharpModule d` is stable under multiplication by
any element of `sharpSubring d`. -/
theorem sharpModule_mul_invariant [CommRing F] (d : ℕ)
    {b x : TruncPoly F m}
    (hb : b ∈ sharpSubring (F := F) (m := m) d)
    (hx : x ∈ sharpModule (F := F) (m := m) d) :
    b * x ∈ sharpModule (F := F) (m := m) d := by
  intro k hk
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hsum
  · by_cases hi : d ∣ i.1
    · rcases hi with ⟨q, hq⟩
      have hjmod : j.1 % d = d - 1 := by
        have h1 : (d * q + j.1) % d = j.1 % d := Nat.mul_add_mod d q j.1
        rw [← hq, hsum, hk] at h1
        exact h1.symm
      rw [hx j hjmod, mul_zero]
    · rw [hb i hi, zero_mul]
  · rfl

/-- Proposition 1.2 (Exact zero `L²`-flattening): for any unit `b ∈ sharpSubring d`
(i.e. `b.coeff 0 ≠ 0`), `b · sharpModule d = sharpModule d`. -/
theorem sharpModule_unit_mul_eq [Field F] (d : ℕ) (hm : 0 < m)
    {b : TruncPoly F m}
    (hb : b ∈ sharpSubring (F := F) (m := m) d)
    (hb0 : b.coeff ⟨0, hm⟩ ≠ 0) :
    mulSub b (sharpModule (F := F) (m := m) d) = sharpModule (F := F) (m := m) d := by
  have hle : mulSub b (sharpModule (F := F) (m := m) d) ≤ sharpModule (F := F) (m := m) d := by
    rintro _ ⟨x, hx, rfl⟩
    exact sharpModule_mul_invariant d hb hx
  have hinj : Function.Injective (LinearMap.mulLeft F b) :=
    TruncPoly.mulLeft_injective_of_coeff_zero_ne_zero hm hb0
  let f : sharpModule (F := F) (m := m) d →ₗ[F] TruncPoly F m :=
    (LinearMap.mulLeft F b).domRestrict (sharpModule (F := F) (m := m) d)
  have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (hinj h)
  have hrange : LinearMap.range f = mulSub b (sharpModule (F := F) (m := m) d) := by
    ext y
    simp [f, mulSub, Submodule.mem_map]
  have hker : Module.finrank F (LinearMap.ker f) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hf_inj, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, add_zero] at hrn
  exact Submodule.eq_of_le_of_finrank_le hle hrn.ge

/-- Exact dimension of `sharpSubring d` when `d ∣ m` (`2 ≤ d`): `dim_F = m / d`. -/
theorem sharpSubring_finrank [Field F] {d : ℕ} (hd : 2 ≤ d) (hdm : d ∣ m) :
    Module.finrank F (sharpSubring (F := F) (m := m) d) = m / d := by
  have heq : sharpSubring (F := F) (m := m) d = coordSub (F := F) (fun j : Fin m => d ∣ j.1) := rfl
  rw [heq, finrank_coordSub]
  have hd0 : 0 < d := by omega
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
  let e : {j : Fin m // d ∣ j.1} ≃ Fin (m / d) :=
    { toFun := fun j => ⟨j.1.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm, hmul]; exact j.1.2)⟩
      invFun := fun k =>
        ⟨⟨d * k.1, by
          calc
            d * k.1 < d * (m / d) := Nat.mul_lt_mul_of_pos_left k.2 hd0
            _ = m := hmul⟩, dvd_mul_right d k.1⟩
      left_inv := fun ⟨⟨j, hj⟩, hdj⟩ => by
        apply Subtype.ext
        ext
        exact Nat.mul_div_cancel' hdj
      right_inv := fun ⟨k, hk⟩ => by
        ext
        exact Nat.mul_div_cancel_left k hd0 }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- Exact dimension of `sharpModule d` when `d ∣ m` (`2 ≤ d`): `dim_F = (d - 1) * (m / d)`. -/
theorem sharpModule_finrank [Field F] {d : ℕ} (hd : 2 ≤ d) (hdm : d ∣ m) :
    Module.finrank F (sharpModule (F := F) (m := m) d) = (d - 1) * (m / d) := by
  have heq :
      sharpModule (F := F) (m := m) d = coordSub (F := F) (fun j : Fin m => j.1 % d ≠ d - 1) := by
    ext x
    simp [sharpModule, coordSub]
  rw [heq, finrank_coordSub]
  have hd0 : 0 < d := by omega
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
  have hbad : (Finset.univ.filter (fun j : Fin m => j.1 % d = d - 1)).card = m / d := by
    let e : {j : Fin m // j.1 % d = d - 1} ≃ Fin (m / d) :=
      { toFun := fun j =>
          ⟨j.1.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm, hmul]; exact j.1.2)⟩
        invFun := fun k =>
          ⟨⟨d * k.1 + (d - 1), by
            have hk1 : k.1 + 1 ≤ m / d := k.2
            have hstep : d * k.1 + d ≤ d * (m / d) := by
              rw [← Nat.mul_succ]
              exact Nat.mul_le_mul_left d hk1
            omega⟩, by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
        left_inv := fun ⟨⟨j, hj⟩, hmod⟩ => by
          apply Subtype.ext
          ext
          dsimp only
          have hdiv := Nat.div_add_mod j d
          rw [hmod] at hdiv
          exact hdiv
        right_inv := fun ⟨k, hk⟩ => by
          ext
          dsimp only
          rw [Nat.mul_add_div hd0, Nat.div_eq_of_lt (by omega), add_zero] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hcomp :
      (Finset.univ.filter (fun j : Fin m => j.1 % d = d - 1)).card +
        (Finset.univ.filter (fun j : Fin m => j.1 % d ≠ d - 1)).card = m := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _j : Fin m, 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j.1 % d = d - 1 <;> simp [h]
    · simp
  have hsplit : (d - 1) * (m / d) + m / d = m := by
    calc
      (d - 1) * (m / d) + m / d = (d - 1 + 1) * (m / d) := by ring
      _ = d * (m / d) := by rw [Nat.sub_add_cancel (by omega)]
      _ = m := hmul
  omega

/-- Exact sharpness threshold `dim_F(sharpSubring d) + dim_F(sharpModule d) = m`
(matching `κ_ν + κ_σ = 1/d + (d - 1)/d = 1`) whenever `2 ≤ d` and `d ∣ m`. -/
theorem sharpSubring_add_sharpModule_finrank [Field F] {d : ℕ} (hd : 2 ≤ d) (hdm : d ∣ m) :
    Module.finrank F (sharpSubring (F := F) (m := m) d) +
      Module.finrank F (sharpModule (F := F) (m := m) d) = m := by
  rw [sharpSubring_finrank hd hdm, sharpModule_finrank hd hdm]
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
  calc
    m / d + (d - 1) * (m / d) = (1 + (d - 1)) * (m / d) := by ring
    _ = d * (m / d) := by rw [Nat.add_sub_of_le (by omega)]
    _ = m := hmul

end SharpnessFamily

end CharpSumProduct
