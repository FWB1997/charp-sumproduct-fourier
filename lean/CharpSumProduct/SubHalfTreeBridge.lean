module

public import CharpSumProduct.SubHalfConcrete
public import CharpSumProduct.SupercriticalParseval

/-!
# Quotient Twisted-Tree Bridge, Frostman Active-Valuation Density, and Corollary 1.7

This module bridges the sub-half `L²`-flattening engine (`SubHalfConcrete.lean`) and the
Frostman/pushforward machinery (`SupercriticalParseval.lean`) by proving unconditionally
(with ZERO `sorry`, ZERO custom axioms, and ZERO `native_decide`):

1. **Admissible Quotient Twisted-Tree Family & `d ≥ 2 ⇒ gcd = 1` Bridge**:
   - `subfieldSubalgebra`, `finrank_subfield_mul_finrank_eq`, `card_subfield_eq_pow_finrank`
   - `isAdmissibleTreeParam` and its exact equivalences `isAdmissibleTreeParam_iff_finrank_rel`,
     `isAdmissibleTreeParam_iff_finrank_zmod`, `isAdmissibleTreeParam_iff_finrank_div`
   - `isTwistedValuationTree_mono_L`, `isQuotientTwistedTree_mono_L`,
     `isQuotientTwistedTree_iff_of_max_activeVal`
   - `quotientTree_avoidance_imp_addSubgroup_closure_top`

2. **Frostman `σ`-Bound ⇒ Active-Valuation Density (`hDens`) and `M_*` Lower Bound**:
   - `pushProjUnit_frostman_imp_filter_bound`
   - `card_image_truncMap_le_unitQuotient`
   - `frostman_sigma_imp_activeVal_density`
   - `frostman_sigma_imp_M_star_lower_bound`

3. **Corollary 1.7(a) & (b) — Quotient Twisted-Tree Mass Upper Bounds**:
   - `quotientTree_proj_card_bound_nat`, `quotientTree_proj_card_bound`
   - `cor1_7a_quotientTree_mass_bound`, `cor1_7a_quotientTree_mass_bound_half`
   - `regularBranching_quotientTree_proj_card_bound`,
     `cor1_7b_regularBranching_quotientTree_mass_bound`
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace CharpSumProduct

/-! ### Section 1: Admissible Quotient Twisted-Tree Family & `d ≥ 2 ⇒ gcd = 1` Bridge -/

section AdmissibleTreeAndGcdBridge

/-- View a subfield `E : Subfield F` as a `ZMod p`-subalgebra of `F` when `p ≠ 0`. -/
def subfieldSubalgebra (p : ℕ) [NeZero p] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (E : Subfield F) : Subalgebra (ZMod p) F where
  carrier := (E : Set F)
  mul_mem' ha hb := E.mul_mem ha hb
  one_mem' := E.one_mem
  add_mem' ha hb := E.add_mem ha hb
  zero_mem' := E.zero_mem
  algebraMap_mem' c := by
    have hc : algebraMap (ZMod p) F c = (c.val : F) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact map_natCast (algebraMap (ZMod p) F) c.val
    rw [hc]
    induction c.val with
    | zero => simp [E.zero_mem]
    | succ k ih => simpa [Nat.cast_succ] using E.add_mem ih E.one_mem

lemma card_subfield_eq_card_subfieldSubalgebra (p : ℕ) [NeZero p]
    {F : Type*} [Field F] [Algebra (ZMod p) F] (E : Subfield F) :
    Nat.card E = Nat.card (subfieldSubalgebra p E) := by
  let e : E ≃ subfieldSubalgebra p E :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

lemma card_subfield_eq_pow_finrank (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (E : Subfield F) :
    Nat.card E = p ^ Module.finrank (ZMod p) (subfieldSubalgebra p E) := by
  classical
  rw [card_subfield_eq_card_subfieldSubalgebra p E, Nat.card_eq_fintype_card]
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := subfieldSubalgebra p E)
  simpa [ZMod.card] using hcard

lemma card_field_eq_pow_finrank (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] :
    Fintype.card F = p ^ Module.finrank (ZMod p) F := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hcard

lemma card_field_eq_card_subfield_pow {F : Type*} [Field F] [Fintype F] (E : Subfield F) :
    Fintype.card F = (Nat.card E) ^ Module.finrank E F := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := E) (V := F)

/-- Tower law for a subfield `E : Subfield F` over `ZMod p`:
`[E : ZMod p] * [F : E] = [F : ZMod p]`. -/
theorem finrank_subfield_mul_finrank_eq (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (E : Subfield F) :
    Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F =
      Module.finrank (ZMod p) F := by
  have h1 : p ^ (Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F) =
      p ^ Module.finrank (ZMod p) F := by
    rw [pow_mul, ← card_subfield_eq_pow_finrank p E, ← card_field_eq_card_subfield_pow E,
      card_field_eq_pow_finrank p]
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt h1

/-- A subfield `E : Subfield F` of a finite field `F` is proper iff `[F : E] ≥ 2`. -/
lemma subfield_ne_top_iff_two_le_finrank {F : Type*} [Field F] [Fintype F] (E : Subfield F) :
    E ≠ ⊤ ↔ 2 ≤ Module.finrank E F := by
  classical
  have hpos : 0 < Module.finrank E F := Module.finrank_pos
  constructor
  · intro hne
    by_contra hlt
    have h1 : Module.finrank E F = 1 := by omega
    have hcard : Fintype.card F = Fintype.card E := by
      rw [card_field_eq_card_subfield_pow E, h1, pow_one, Nat.card_eq_fintype_card]
    have huniv : (E : Set F) = Set.univ := by
      have hfin : (Finset.univ.filter (fun x : F => x ∈ E)).card = Fintype.card F := by
        rw [hcard, Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun x : F => x ∈ E) = Finset.univ :=
        Finset.eq_univ_of_card _ hfin
      ext x
      simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
      have hx : x ∈ Finset.univ.filter (fun x : F => x ∈ E) := by
        rw [hfilt]
        exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    apply hne
    ext x
    simp only [Subfield.mem_top, iff_true]
    have : x ∈ (E : Set F) := by rw [huniv]; trivial
    exact this
  · intro h2 htop
    have hcard : Nat.card E = Fintype.card F := by
      subst htop
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.Set.univ F)
    have hpow := card_field_eq_card_subfield_pow E
    rw [hcard] at hpow
    have hlt : 1 < Fintype.card F := Fintype.one_lt_card
    have h1 : Module.finrank E F = 1 := by
      have heq : (Fintype.card F) ^ 1 = (Fintype.card F) ^ Module.finrank E F := by
        simpa using hpow
      exact (Nat.pow_right_injective hlt heq).symm
    omega

/-- Admissible parameter predicate for the quotient twisted valuation tree family
`Q_{d, E, γ}(L)`: either the valuation step `d ≥ 2`, or `d = 1` with a proper subfield `E < F`. -/
def isAdmissibleTreeParam {F : Type*} [Field F] (d : ℕ) (E : Subfield F) : Prop :=
  2 ≤ d ∨ (d = 1 ∧ E ≠ ⊤)

/-- Equivalence `isAdmissibleTreeParam d E ↔ 1 ≤ d ∧ 2 ≤ d * [F : E]`. -/
theorem isAdmissibleTreeParam_iff_finrank_rel {F : Type*} [Field F] [Fintype F]
    (d : ℕ) (E : Subfield F) :
    isAdmissibleTreeParam d E ↔ 1 ≤ d ∧ 2 ≤ d * Module.finrank E F := by
  have hpos : 1 ≤ Module.finrank E F := Module.finrank_pos
  rw [isAdmissibleTreeParam, subfield_ne_top_iff_two_le_finrank]
  constructor
  · rintro (hd | ⟨rfl, hE⟩)
    · refine ⟨by omega, ?_⟩
      calc
        2 ≤ d * 1 := by omega
        _ ≤ d * Module.finrank E F := Nat.mul_le_mul_left d hpos
    · exact ⟨le_rfl, by simpa using hE⟩
  · rintro ⟨hd1, h2⟩
    by_cases hd2 : 2 ≤ d
    · exact Or.inl hd2
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      exact Or.inr ⟨rfl, by simpa using h2⟩

/-- Equivalence `isAdmissibleTreeParam d E ↔ 1 ≤ d ∧ 2 * [E : ZMod p] ≤ d * [F : ZMod p]`. -/
theorem isAdmissibleTreeParam_iff_finrank_zmod (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (d : ℕ) (E : Subfield F) :
    isAdmissibleTreeParam d E ↔
      1 ≤ d ∧
        2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤
          d * Module.finrank (ZMod p) F := by
  rw [isAdmissibleTreeParam_iff_finrank_rel]
  have he_pos : 0 < Module.finrank (ZMod p) (subfieldSubalgebra p E) := Module.finrank_pos
  have htower := finrank_subfield_mul_finrank_eq p E
  constructor
  · rintro ⟨hd1, h2⟩
    refine ⟨hd1, ?_⟩
    rw [← htower]
    calc
      2 * Module.finrank (ZMod p) (subfieldSubalgebra p E)
          ≤ (d * Module.finrank E F) * Module.finrank (ZMod p) (subfieldSubalgebra p E) :=
            Nat.mul_le_mul_right _ h2
      _ = d * (Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F) := by ring
  · rintro ⟨hd1, hmul⟩
    refine ⟨hd1, ?_⟩
    rw [← htower] at hmul
    have hmul' :
        2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤
          (d * Module.finrank E F) * Module.finrank (ZMod p) (subfieldSubalgebra p E) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    exact Nat.le_of_mul_le_mul_right hmul' he_pos

/-- Equivalence `isAdmissibleTreeParam d E ↔ 1 ≤ d ∧ 2 ≤ d * ([F : ZMod p] / [E : ZMod p])`. -/
theorem isAdmissibleTreeParam_iff_finrank_div (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (d : ℕ) (E : Subfield F) :
    isAdmissibleTreeParam d E ↔
      1 ≤ d ∧
        2 ≤ d * (Module.finrank (ZMod p) F /
          Module.finrank (ZMod p) (subfieldSubalgebra p E)) := by
  have he_pos : 0 < Module.finrank (ZMod p) (subfieldSubalgebra p E) := Module.finrank_pos
  have hdiv :
      Module.finrank (ZMod p) F / Module.finrank (ZMod p) (subfieldSubalgebra p E) =
        Module.finrank E F := by
    rw [← finrank_subfield_mul_finrank_eq p E, Nat.mul_div_cancel_left _ he_pos]
  rw [hdiv]
  exact isAdmissibleTreeParam_iff_finrank_rel d E

/-- Monotonicity of `isTwistedValuationTree` in the truncation depth `L`. -/
lemma isTwistedValuationTree_mono_L {F : Type*} [Field F] {m : ℕ}
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {S : Finset (TruncPoly F m)} (hT : isTwistedValuationTree d E γ L₂ S) :
    isTwistedValuationTree d E γ L₁ S :=
  fun x hx y hy v hv hzero hne => hT x hx y hy v (lt_of_lt_of_le hv hL) hzero hne

/-- Monotonicity of `isQuotientTwistedTree` in the truncation depth `L`. -/
lemma isQuotientTwistedTree_mono_L {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {B : Finset (TruncPoly F m)ˣ} (hQ : isQuotientTwistedTree d E γ L₂ B) :
    isQuotientTwistedTree d E γ L₁ B :=
  isTwistedValuationTree_mono_L hL hQ

/-- When `M_* < L₀` is an upper bound of `activeValuations (unitQuotientFinset B) (L₀ - 1)`,
there are no active valuations strictly between `M_*` and `L₀ - 1`, so the twisted-tree
predicate at depth `M_* + 1` is equivalent to that at depth `L₀`. -/
theorem isQuotientTwistedTree_iff_of_max_activeVal {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {M_star L₀ : ℕ} (hML : M_star < L₀)
    {B : Finset (TruncPoly F m)ˣ}
    (hmax : ∀ a ∈ activeValuations (unitQuotientFinset B) (L₀ - 1), a ≤ M_star) :
    isQuotientTwistedTree d E γ (M_star + 1) B ↔ isQuotientTwistedTree d E γ L₀ B := by
  constructor
  · intro hM x hx y hy v hv hzero hne
    have hv_le : v.1 ≤ L₀ - 1 := by omega
    have hv_mem : v.1 ∈ activeValuations (unitQuotientFinset B) (L₀ - 1) :=
      mem_activeValuations_of_sub hx hy hv_le hzero hne
    have hv_M : v.1 < M_star + 1 := Nat.lt_succ_of_le (hmax v.1 hv_mem)
    exact hM x hx y hy v hv_M hzero hne
  · exact isQuotientTwistedTree_mono_L (Nat.succ_le_of_lt hML)

/-- Bézout helper: if every `a ∈ S` casts into an additive subgroup `G ≤ ZMod M`,
then `S.gcd id` also casts into `G`. -/
private lemma natCast_finset_gcd_mem_addSubgroup {M : ℕ} (G : AddSubgroup (ZMod M))
    (S : Finset ℕ) (hS : ∀ a ∈ S, (a : ZMod M) ∈ G) :
    ((S.gcd id : ℕ) : ZMod M) ∈ G := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [G.zero_mem]
  | @insert a s _ ih =>
    rw [Finset.gcd_insert]
    have ha : (a : ZMod M) ∈ G := hS a (Finset.mem_insert_self a s)
    have hs : ((s.gcd id : ℕ) : ZMod M) ∈ G :=
      ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hbez :
        ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) =
          Nat.gcdA a (s.gcd id) • (a : ZMod M) +
            Nat.gcdB a (s.gcd id) • ((s.gcd id : ℕ) : ZMod M) := by
      have hz := congrArg (Int.cast : ℤ → ZMod M) (Nat.gcd_eq_gcd_ab a (s.gcd id))
      simpa [zsmul_eq_mul, mul_comm] using hz
    change ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) ∈ G
    rw [hbez]
    exact G.add_mem (G.zsmul_mem ha _) (G.zsmul_mem hs _)

/-- **Admissible Quotient Twisted-Tree Avoidance ⇒ Full Additive Generation & Subfield Avoidance**:
If `Bstar` avoids every admissible quotient twisted valuation tree `Q_{d, E, γ}(L₀)` and
`M_* < L₀` (`1 ≤ M_*`) is an upper bound of `activeValuations (Bstar / Bstar) (L₀ - 1)`
(in particular `M_* = max (activeValuations (Bstar / Bstar) (L₀ - 1))`), then:
1. the image of `A₀ := activeValuations (Bstar / Bstar) M_*` in `ZMod M_*` generates all of
   `ZMod M_*` as an additive subgroup, and
2. `Bstar` avoids `Q_{1, E, γ}(M_* + 1)` for every proper subfield `E < F` and every `γ : Fˣ`. -/
theorem quotientTree_avoidance_imp_addSubgroup_closure_top
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (Bstar : Finset (TruncPoly F m)ˣ) (L₀ M_star : ℕ)
    (hM_pos : 1 ≤ M_star) (hML : M_star < L₀)
    (hmax : ∀ a ∈ activeValuations (unitQuotientFinset Bstar) (L₀ - 1), a ≤ M_star)
    (hAvoid : ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ),
      isAdmissibleTreeParam d E → ¬ isQuotientTwistedTree d E γ L₀ Bstar) :
    let Q := unitQuotientFinset Bstar
    let A₀ := activeValuations Q M_star
    AddSubgroup.closure
      ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) :
        Set (ZMod M_star)) = ⊤ ∧
    (∀ (E : Subfield F), E ≠ ⊤ → ∀ γ : Fˣ,
      ¬ isQuotientTwistedTree 1 E γ (M_star + 1) Bstar) := by
  intro Q A₀
  have : NeZero M_star := ⟨by omega⟩
  constructor
  · set G : AddSubgroup (ZMod M_star) :=
      AddSubgroup.closure
        ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) :
          Set (ZMod M_star))
    set d : ℕ := Nat.gcd M_star (A₀.gcd id)
    have hd_dvd_M : d ∣ M_star := Nat.gcd_dvd_left _ _
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_M (by omega)
    have hd_eq_one : d = 1 := by
      by_contra hne
      have hd2 : 2 ≤ d := by omega
      apply hAvoid d ⊤ 1 (Or.inl hd2)
      intro x hx y hy v hv hzero hne_v
      have hv_le : v.1 ≤ L₀ - 1 := by omega
      have hv_L : v.1 ∈ activeValuations Q (L₀ - 1) :=
        mem_activeValuations_of_sub hx hy hv_le hzero hne_v
      have hv_M : v.1 ≤ M_star := hmax v.1 hv_L
      have hv_A : v.1 ∈ A₀ := mem_activeValuations_of_sub hx hy hv_M hzero hne_v
      have hd_v : d ∣ v.1 := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hv_A)
      exact ⟨hd_v, Subfield.mem_top _⟩
    have hA_mem : ∀ a ∈ A₀, (a : ZMod M_star) ∈ G := fun a ha =>
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    have hgcd_A : ((A₀.gcd id : ℕ) : ZMod M_star) ∈ G :=
      natCast_finset_gcd_mem_addSubgroup G A₀ hA_mem
    have hM_mem : (M_star : ZMod M_star) ∈ G := by
      rw [ZMod.natCast_self]
      exact G.zero_mem
    have hd_mem : ((d : ℕ) : ZMod M_star) ∈ G := by
      have hbez :
          ((d : ℕ) : ZMod M_star) =
            Nat.gcdA M_star (A₀.gcd id) • (M_star : ZMod M_star) +
              Nat.gcdB M_star (A₀.gcd id) • ((A₀.gcd id : ℕ) : ZMod M_star) := by
        have hz := congrArg (Int.cast : ℤ → ZMod M_star) (Nat.gcd_eq_gcd_ab M_star (A₀.gcd id))
        simpa [d, zsmul_eq_mul, mul_comm] using hz
      rw [hbez]
      exact G.add_mem (G.zsmul_mem hM_mem _) (G.zsmul_mem hgcd_A _)
    have h1_mem : (1 : ZMod M_star) ∈ G := by
      simpa [hd_eq_one] using hd_mem
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = x.val • (1 : ZMod M_star) := by
      simp [nsmul_eq_mul]
    rw [hx_eq]
    exact G.nsmul_mem h1_mem x.val
  · intro E hE γ htree
    exact hAvoid 1 E γ (Or.inr ⟨rfl, hE⟩)
      ((isQuotientTwistedTree_iff_of_max_activeVal hML hmax).mp htree)

end AdmissibleTreeAndGcdBridge

/-! ### Section 2: Frostman `σ`-Bound ⇒ Active-Valuation Density (`hDens`) and `M_*` Lower Bound -/

section FrostmanActiveValDensity

/-- A Frostman bound on `pushProjUnit hk σ` implies the corresponding fiber-sum bound on
any finite subset `Bstar : Finset (TruncPoly F m)ˣ` along `truncMap hk`. -/
lemma pushProjUnit_frostman_imp_filter_bound
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ0 : ∀ b, 0 ≤ σ b)
    (Bstar : Finset (TruncPoly F m)ˣ) {k : ℕ} (hk : k ≤ m) {C : ℝ} (hC0 : 0 ≤ C)
    (hpush : ∀ y : (TruncPoly F k)ˣ, pushProjUnit hk σ y ≤ C) :
    ∀ y : TruncPoly F k,
      (∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b) ≤ C := by
  intro y
  by_cases hne : (Bstar.filter (fun b => truncMap hk b.val = y)).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hb₀_eq : truncMap hk b₀.val = y := (Finset.mem_filter.mp hb₀).2
    let yu : (TruncPoly F k)ˣ := truncUnitHom hk b₀
    have hsub : Bstar.filter (fun b => truncMap hk b.val = y) ⊆
        Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = yu) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      apply Units.ext
      change truncMap hk b.val = truncMap hk b₀.val
      exact (Finset.mem_filter.mp hb).2.trans hb₀_eq.symm
    calc
      ∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b
          ≤ ∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = yu), σ b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hσ0 b)
      _ = pushProjUnit hk σ yu := rfl
      _ ≤ C := hpush yu
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact hC0

/-- For any nonempty finite set of units `Bstar : Finset (TruncPoly F m)ˣ` and `k ≤ m`,
left multiplication by `bstar⁻¹` embeds `π_k(Bstar)` injectively into `π_k(Bstar / Bstar)`. -/
lemma card_image_truncMap_le_unitQuotient
    {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (Bstar : Finset (TruncPoly F m)ˣ) (hB_ne : Bstar.Nonempty)
    {k : ℕ} (hk : k ≤ m) :
    (Bstar.image (fun b => truncMap hk b.val)).card ≤
      ((unitQuotientFinset Bstar).image (truncMap hk)).card := by
  obtain ⟨bstar, hbstar⟩ := hB_ne
  let u : (TruncPoly F k)ˣ := truncUnitHom hk bstar⁻¹
  let φ : TruncPoly F k → TruncPoly F k := fun y => (u : TruncPoly F k) * y
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ h
    have h' := congrArg (fun z => ((u⁻¹ : (TruncPoly F k)ˣ) : TruncPoly F k) * z) h
    simpa [φ, ← mul_assoc, Units.inv_mul] using h'
  have hsub : (Bstar.image (fun b => truncMap hk b.val)).image φ ⊆
      (unitQuotientFinset Bstar).image (truncMap hk) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨((b * bstar⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(b, bstar), Finset.mem_product.mpr ⟨hb, hbstar⟩, rfl⟩
    · change truncMap hk (b.val * (bstar⁻¹ : (TruncPoly F m)ˣ).val) =
        truncMap hk (bstar⁻¹ : (TruncPoly F m)ˣ).val * truncMap hk b.val
      rw [← truncRingHom_apply hk, map_mul, mul_comm]
      rfl
  calc
    (Bstar.image (fun b => truncMap hk b.val)).card
        = ((Bstar.image (fun b => truncMap hk b.val)).image φ).card :=
          (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ ((unitQuotientFinset Bstar).image (truncMap hk)).card :=
          Finset.card_le_card hsub

/-- Tree-branching cardinality bound on `π_k(Q)` in terms of active valuations `< k`:
`|(Q.image (truncMap hk))| ≤ |F| ^ |T₀.filter (· < k)|`, where `T₀ = activeValuations Q (m - 1)`. -/
lemma card_image_truncMap_le_pow_activeVal
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (Q : Finset (TruncPoly F m)) {k : ℕ} (hk : k ≤ m) :
    (Q.image (truncMap hk)).card ≤
      (Fintype.card F) ^ (((activeValuations Q (m - 1)).filter (· < k)).card) := by
  classical
  have htree := tree_branching_card_bound_truncMap (K := F) Q k hk
  have hle_sum :
      (∑ j : Fin k, Module.finrank F (leadDiffSpan (K := F) Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) ≤
        ((activeValuations Q (m - 1)).filter (· < k)).card := by
    have hterm :
        ∀ j : Fin k,
          Module.finrank F (leadDiffSpan (K := F) Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≤
            if j.1 ∈ activeValuations Q (m - 1) then 1 else 0 := by
      intro j
      split_ifs with hj
      · calc
          Module.finrank F (leadDiffSpan (K := F) Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
              ≤ Module.finrank F F := Submodule.finrank_le _
          _ = 1 := Module.finrank_self F
      · have hbot : leadDiffSpan (K := F) Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = ⊥ := by
          rw [leadDiffSpan, Submodule.span_eq_bot]
          intro c hc
          by_contra hc0
          apply hj
          have hjm : j.1 < m := lt_of_lt_of_le j.2 hk
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
              Or.inr ⟨hjm, c, Finset.mem_coe.mp hc, hc0⟩⟩
        rw [hbot, finrank_bot]
    calc
      (∑ j : Fin k, Module.finrank F (leadDiffSpan (K := F) Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩))
          ≤ ∑ j : Fin k, (if j.1 ∈ activeValuations Q (m - 1) then 1 else 0) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = (Finset.univ.filter (fun j : Fin k => j.1 ∈ activeValuations Q (m - 1))).card := by
            rw [Finset.card_filter]
      _ = ((activeValuations Q (m - 1)).filter (· < k)).card := by
            refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
            · intro j₁ _ j₂ _ h
              exact Fin.ext h
            · intro a ha
              rcases Finset.mem_filter.mp ha with ⟨haT, hak⟩
              exact ⟨⟨a, hak⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT⟩, rfl⟩
  exact le_trans htree (Nat.pow_le_pow_right Fintype.card_pos hle_sum)

/-- Helper: for `1 ≤ L₀ ≤ m`, `activeValuations Q (m - 1)` restricted to `< L₀` equals
`activeValuations Q (L₀ - 1)`. -/
lemma activeValuations_filter_lt_eq
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (Q : Finset (TruncPoly F m)) {L₀ : ℕ} (hL₀_pos : 1 ≤ L₀) (hL₀_le : L₀ ≤ m) :
    (activeValuations Q (m - 1)).filter (· < L₀) = activeValuations Q (L₀ - 1) := by
  ext a
  simp only [Finset.mem_filter, activeValuations, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, _⟩, hcond⟩, halt⟩
    exact ⟨⟨Nat.zero_le _, by omega⟩, hcond⟩
  · rintro ⟨⟨_, hale⟩, hcond⟩
    exact ⟨⟨⟨Nat.zero_le _, by omega⟩, hcond⟩, by omega⟩

/-- **Frostman `σ`-Bound ⇒ Active-Valuation Density (`hDens`) and `M_*` Lower Bound**:
Given a nonnegative weight `σ` on `(TruncPoly F m)ˣ` supported with mass `≥ q^{-ε_mass * m}` on a
nonempty set `Bstar` and satisfying the Frostman projection bound
`∑_{b ∈ Bstar, π_k(b) = y} σ(b) ≤ q^{-κ_σ k + ε_σ m}` for every `k ≤ m`:
with `Q := unitQuotientFinset Bstar`, `T₀ := activeValuations Q (m - 1)`, and `ε_B := ε_mass + ε_σ`:
- (a) for every `k ≤ m`, `q^{κ_σ k - ε_B m} ≤ |π_k(Q)|`;
- (b) for every `k ≤ m`, `κ_σ k - ε_B m ≤ |T₀ ∩ [0, k)|`;
- (c) for every `L₀ ≤ m` with `ε_B * m < κ_σ * L₀ - 1`, `M_* := max (activeValuations Q (L₀ - 1))`
  satisfies `1 ≤ M_*`, `M_* < L₀`, `M_* ∈ activeValuations Q M_*`,
  `activeValuations Q M_* = activeValuations Q (L₀ - 1)`, and
  `κ_σ * L₀ - ε_B * m - 1 ≤ M_*`. -/
theorem frostman_sigma_imp_activeVal_density
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (Bstar : Finset (TruncPoly F m)ˣ)
    (hB_ne : Bstar.Nonempty) (κ_σ ε_σ ε_mass : ℝ)
    (hσ_frost : ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      (∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b) ≤
        (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)))
    (hσ_mass : (Fintype.card F : ℝ) ^ (-ε_mass * (m : ℝ)) ≤ ∑ b ∈ Bstar, σ b) :
    let Q := unitQuotientFinset Bstar
    let T₀ := activeValuations Q (m - 1)
    let ε_B := ε_mass + ε_σ
    (∀ (k : ℕ) (hk : k ≤ m),
      (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_B * (m : ℝ)) ≤
        ((Q.image (truncMap hk)).card : ℝ)) ∧
    (∀ (k : ℕ), k ≤ m →
      κ_σ * (k : ℝ) - ε_B * (m : ℝ) ≤ ((T₀.filter (· < k)).card : ℝ)) ∧
    (∀ (L₀ : ℕ), L₀ ≤ m → ε_B * (m : ℝ) < κ_σ * (L₀ : ℝ) - 1 →
      let M_star := (activeValuations Q (L₀ - 1)).max' ⟨0, zero_mem_activeValuations Q (L₀ - 1)⟩
      1 ≤ M_star ∧ M_star < L₀ ∧ M_star ∈ activeValuations Q M_star ∧
        activeValuations Q M_star = activeValuations Q (L₀ - 1) ∧
        κ_σ * (L₀ : ℝ) - ε_B * (m : ℝ) - 1 ≤ (M_star : ℝ)) := by
  intro Q T₀ ε_B
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_trans zero_lt_one hq_gt_one
  have hpart_a :
      ∀ (k : ℕ) (hk : k ≤ m),
        (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_B * (m : ℝ)) ≤
          ((Q.image (truncMap hk)).card : ℝ) := by
    intro k hk
    have hsum_le :
        ∑ b ∈ Bstar, σ b ≤
          ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => truncMap hk b.val)
        (t := Bstar.image (fun b => truncMap hk b.val))
        (fun b hb => Finset.mem_image.mpr ⟨b, hb, rfl⟩)]
      calc
        ∑ y ∈ Bstar.image (fun b => truncMap hk b.val),
            ∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b
            ≤ ∑ _y ∈ Bstar.image (fun b => truncMap hk b.val),
                (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) :=
              Finset.sum_le_sum fun y _ => hσ_frost k hk y
        _ = ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) *
              (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hmass_le :
        (Fintype.card F : ℝ) ^ (-ε_mass * (m : ℝ)) ≤
          ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) :=
      le_trans hσ_mass hsum_le
    have hfac_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_σ * (m : ℝ)) :=
      Real.rpow_pos_of_pos hq_pos _
    have hmul := mul_le_mul_of_nonneg_right hmass_le hfac_pos.le
    have hlhs :
        (Fintype.card F : ℝ) ^ (-ε_mass * (m : ℝ)) *
            (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_σ * (m : ℝ)) =
          (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_B * (m : ℝ)) := by
      rw [← Real.rpow_add hq_pos]
      congr 1
      dsimp only [ε_B]
      ring
    have hrhs :
        ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) *
            (Fintype.card F : ℝ) ^ (κ_σ * (k : ℝ) - ε_σ * (m : ℝ)) =
          ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hq_pos]
      have hzero : (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)) + (κ_σ * (k : ℝ) - ε_σ * (m : ℝ)) = 0 := by
        ring
      rw [hzero, Real.rpow_zero, mul_one]
    rw [hlhs, hrhs] at hmul
    have hcard_le :
        ((Bstar.image (fun b => truncMap hk b.val)).card : ℝ) ≤
          ((Q.image (truncMap hk)).card : ℝ) := by
      exact_mod_cast card_image_truncMap_le_unitQuotient Bstar hB_ne hk
    exact le_trans hmul hcard_le
  have hpart_b :
      ∀ (k : ℕ), k ≤ m →
        κ_σ * (k : ℝ) - ε_B * (m : ℝ) ≤ ((T₀.filter (· < k)).card : ℝ) := by
    intro k hk
    have ha := hpart_a k hk
    have htree :
        ((Q.image (truncMap hk)).card : ℝ) ≤
          (Fintype.card F : ℝ) ^ (((T₀.filter (· < k)).card : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast card_image_truncMap_le_pow_activeVal Q hk
    exact (Real.rpow_le_rpow_left_iff hq_gt_one).mp (le_trans ha htree)
  refine ⟨hpart_a, hpart_b, ?_⟩
  intro L₀ hL₀_le hgap M_star
  have hbL := hpart_b L₀ hL₀_le
  have hcard_gt_one : (1 : ℝ) < ((T₀.filter (· < L₀)).card : ℝ) := by linarith
  have hL₀_pos : 1 ≤ L₀ := by
    by_contra h0
    have hL0 : L₀ = 0 := by omega
    subst hL0
    have hemp : T₀.filter (· < 0) = ∅ := by
      ext a
      simp
    rw [hemp, Finset.card_empty] at hcard_gt_one
    norm_num at hcard_gt_one
  have hfilt_eq : T₀.filter (· < L₀) = activeValuations Q (L₀ - 1) :=
    activeValuations_filter_lt_eq Q hL₀_pos hL₀_le
  have hM_mem_L : M_star ∈ activeValuations Q (L₀ - 1) := Finset.max'_mem _ _
  have hM_le_Lsub : M_star ≤ L₀ - 1 :=
    (Finset.mem_Icc.mp (activeValuations_subset_Icc Q (L₀ - 1) hM_mem_L)).2
  have hM_lt : M_star < L₀ := by omega
  have hsub_Icc : activeValuations Q (L₀ - 1) ⊆ Finset.Icc 0 M_star := fun a ha =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ a ha⟩
  have hcard_le : (activeValuations Q (L₀ - 1)).card ≤ M_star + 1 := by
    calc
      (activeValuations Q (L₀ - 1)).card ≤ (Finset.Icc 0 M_star).card :=
        Finset.card_le_card hsub_Icc
      _ = M_star + 1 := by simp
  have hcard_le_real : ((T₀.filter (· < L₀)).card : ℝ) ≤ (M_star : ℝ) + 1 := by
    rw [hfilt_eq]
    exact_mod_cast hcard_le
  have hM_lower : κ_σ * (L₀ : ℝ) - ε_B * (m : ℝ) - 1 ≤ (M_star : ℝ) := by linarith
  have hM_pos : 1 ≤ M_star := by
    have hM_gt0 : (0 : ℝ) < (M_star : ℝ) := by linarith
    have hM_nat : 0 < M_star := by exact_mod_cast hM_gt0
    omega
  have hA_eq : activeValuations Q M_star = activeValuations Q (L₀ - 1) := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_filter.mp ha with ⟨haI, hcond⟩
      have ha_le : a ≤ M_star := (Finset.mem_Icc.mp haI).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans ha_le hM_le_Lsub⟩, hcond⟩
    · intro ha
      rcases Finset.mem_filter.mp ha with ⟨_, hcond⟩
      have ha_le : a ≤ M_star := Finset.le_max' _ a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha_le⟩, hcond⟩
  have hM_mem_M : M_star ∈ activeValuations Q M_star := by
    rw [hA_eq]
    exact hM_mem_L
  exact ⟨hM_pos, hM_lt, hM_mem_M, hA_eq, hM_lower⟩

/-- Explicit `(5 / 6) * κ_σ * δ₀ * m ≤ M_*` specialization of
`frostman_sigma_imp_activeVal_density` at `L₀ = ⌈δ₀ m⌉`. -/
theorem frostman_sigma_imp_M_star_lower_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (Bstar : Finset (TruncPoly F m)ˣ)
    (hB_ne : Bstar.Nonempty) (κ_σ ε_σ ε_mass δ₀ : ℝ)
    (hκ_pos : 0 < κ_σ)
    (hσ_frost : ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      (∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b) ≤
        (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε_σ * (m : ℝ)))
    (hσ_mass : (Fintype.card F : ℝ) ^ (-ε_mass * (m : ℝ)) ≤ ∑ b ∈ Bstar, σ b)
    (hL₀_le : Nat.ceil (δ₀ * (m : ℝ)) ≤ m)
    (hε_small : ε_mass + ε_σ ≤ κ_σ * δ₀ / 12)
    (hm_large : 12 / κ_σ ≤ δ₀ * (m : ℝ)) :
    let Q := unitQuotientFinset Bstar
    let L₀ := Nat.ceil (δ₀ * (m : ℝ))
    let M_star := (activeValuations Q (L₀ - 1)).max' ⟨0, zero_mem_activeValuations Q (L₀ - 1)⟩
    1 ≤ M_star ∧ M_star < L₀ ∧ M_star ∈ activeValuations Q M_star ∧
      activeValuations Q M_star = activeValuations Q (L₀ - 1) ∧
      (5 / 6 : ℝ) * κ_σ * δ₀ * (m : ℝ) ≤ (M_star : ℝ) := by
  intro Q L₀ M_star
  have h12 : (12 : ℝ) ≤ κ_σ * (δ₀ * (m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hm_large hκ_pos.le
    rwa [mul_div_cancel₀ _ hκ_pos.ne'] at this
  have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hκL₀ : κ_σ * (δ₀ * (m : ℝ)) ≤ κ_σ * (L₀ : ℝ) :=
    mul_le_mul_of_nonneg_left hL₀_ge hκ_pos.le
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hεm : (ε_mass + ε_σ) * (m : ℝ) ≤ (κ_σ * δ₀ / 12) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hε_small hm_nonneg
  have hgap : (ε_mass + ε_σ) * (m : ℝ) < κ_σ * (L₀ : ℝ) - 1 := by linarith
  have hres := (frostman_sigma_imp_activeVal_density σ Bstar hB_ne κ_σ ε_σ ε_mass
    hσ_frost hσ_mass).2.2 L₀ hL₀_le hgap
  rcases hres with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  linarith

end FrostmanActiveValDensity

/-! ### Section 3: Corollary 1.7(a) & (b) — Quotient Twisted-Tree Mass Upper Bounds -/

section Corollary17

/-- Count of multiples of `d` in `{0, 1, ..., L - 1}` is `(L + d - 1) / d` for `1 ≤ d`. -/
lemma card_filter_dvd_fin {d : ℕ} (hd : 1 ≤ d) (L : ℕ) :
    (Finset.univ.filter (fun j : Fin L => d ∣ j.1)).card = (L + d - 1) / d := by
  have hd0 : 0 < d := by omega
  let e : {j : Fin L // d ∣ j.1} ≃ Fin ((L + d - 1) / d) :=
    { toFun := fun j =>
        ⟨j.1.1 / d, by
          have hj_lt : j.1.1 < L := j.1.2
          have hmul : d * (j.1.1 / d) = j.1.1 := Nat.mul_div_cancel' j.2
          have hle : d * (j.1.1 / d + 1) ≤ L + d - 1 := by
            rw [Nat.mul_add, mul_one, hmul]
            omega
          have hdiv : j.1.1 / d + 1 ≤ (L + d - 1) / d :=
            (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hle)
          omega⟩
      invFun := fun k =>
        ⟨⟨d * k.1, by
          have hk1 : k.1 + 1 ≤ (L + d - 1) / d := k.2
          have hmul : d * (k.1 + 1) ≤ d * ((L + d - 1) / d) := Nat.mul_le_mul_left d hk1
          have hle : d * ((L + d - 1) / d) ≤ L + d - 1 := Nat.mul_div_le (L + d - 1) d
          rw [Nat.mul_add, mul_one] at hmul
          omega⟩, dvd_mul_right d k.1⟩
      left_inv := fun ⟨⟨j, hj⟩, hdj⟩ => by
        apply Subtype.ext
        ext
        exact Nat.mul_div_cancel' hdj
      right_inv := fun ⟨k, hk⟩ => by
        ext
        exact Nat.mul_div_cancel_left k hd0 }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- Natural-number projection cardinality bound for any quotient twisted valuation tree:
if `isQuotientTwistedTree d E γ L B` with `1 ≤ d` and `L ≤ m`, then
`|π_L(B)| ≤ |E| ^ ((L + d - 1) / d)`. -/
theorem quotientTree_proj_card_bound_nat
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {d : ℕ} (hd : 1 ≤ d) (E : Subfield F) (γ : Fˣ) {L : ℕ} (hL : L ≤ m)
    (B : Finset (TruncPoly F m)ˣ) (hQ : isQuotientTwistedTree d E γ L B) :
    (B.image (fun b => truncMap hL b.val)).card ≤ (Nat.card E) ^ ((L + d - 1) / d) := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases hne : B.Nonempty
  · set Q := unitQuotientFinset B
    have hcard_B_Q : (B.image (fun b => truncMap hL b.val)).card ≤
        (Q.image (truncMap hL)).card :=
      card_image_truncMap_le_unitQuotient B hne hL
    have htree := tree_branching_card_bound_truncMap (K := E) Q L hL
    have hsum_le :
        (∑ j : Fin L, Module.finrank E (leadDiffSpan (K := E) Q ⟨j.1, lt_of_lt_of_le j.2 hL⟩)) ≤
          (L + d - 1) / d := by
      have hterm :
          ∀ j : Fin L,
            Module.finrank E (leadDiffSpan (K := E) Q ⟨j.1, lt_of_lt_of_le j.2 hL⟩) ≤
              if d ∣ j.1 then 1 else 0 := by
        intro j
        let s : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hL⟩
        split_ifs with hdj
        · have hle_span :
              leadDiffSpan (K := E) Q s ≤ Submodule.span E {((γ : F) ^ (j.1 / d))} := by
            rw [leadDiffSpan, Submodule.span_le]
            intro c hc
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨⟨x, y⟩, hxy, rfl⟩
            rcases Finset.mem_filter.mp hxy with ⟨hxyP, hagree⟩
            rcases Finset.mem_product.mp hxyP with ⟨hx, hy⟩
            by_cases hc0 : x.coeff s - y.coeff s = 0
            · rw [hc0]
              exact Submodule.zero_mem _
            · have hzero : ∀ i : Fin m, i.1 < s.1 → (x - y).coeff i = 0 := fun i hi => by
                rw [TruncPoly.sub_coeff, hagree i hi, sub_self]
              have hmemE : ((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s ∈ E :=
                (hQ x hx y hy s j.2 hzero hc0).2
              rw [SetLike.mem_coe, Submodule.mem_span_singleton]
              refine ⟨⟨((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s, hmemE⟩, ?_⟩
              change (((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s) * (γ : F) ^ (j.1 / d) =
                x.coeff s - y.coeff s
              calc
                (((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s) * (γ : F) ^ (j.1 / d)
                    = (((γ⁻¹ : Fˣ) : F) * (γ : F)) ^ (j.1 / d) * (x - y).coeff s := by
                      rw [mul_pow]; ring
                _ = 1 ^ (j.1 / d) * (x - y).coeff s := by
                      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
                _ = x.coeff s - y.coeff s := by simp
          calc
            Module.finrank E (leadDiffSpan (K := E) Q s)
                ≤ Module.finrank E (Submodule.span E {((γ : F) ^ (j.1 / d))}) :=
                  Submodule.finrank_mono hle_span
            _ ≤ 1 := by
                  simpa using finrank_span_le_card (R := E) ({((γ : F) ^ (j.1 / d))} : Set F)
        · have hbot : leadDiffSpan (K := E) Q s = ⊥ := by
            rw [leadDiffSpan, Submodule.span_eq_bot]
            intro c hc
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨⟨x, y⟩, hxy, rfl⟩
            rcases Finset.mem_filter.mp hxy with ⟨hxyP, hagree⟩
            rcases Finset.mem_product.mp hxyP with ⟨hx, hy⟩
            by_contra hc0
            have hzero : ∀ i : Fin m, i.1 < s.1 → (x - y).coeff i = 0 := fun i hi => by
              rw [TruncPoly.sub_coeff, hagree i hi, sub_self]
            exact hdj (hQ x hx y hy s j.2 hzero hc0).1
          rw [hbot, finrank_bot]
      calc
        (∑ j : Fin L, Module.finrank E (leadDiffSpan (K := E) Q ⟨j.1, lt_of_lt_of_le j.2 hL⟩))
            ≤ ∑ j : Fin L, (if d ∣ j.1 then 1 else 0) :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = (Finset.univ.filter (fun j : Fin L => d ∣ j.1)).card := by
              rw [Finset.card_filter]
        _ = (L + d - 1) / d := card_filter_dvd_fin hd L
    exact le_trans hcard_B_Q (le_trans htree (Nat.pow_le_pow_right Fintype.card_pos hsum_le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Quotient Twisted-Tree Projection Cardinality Bound**:
For any `d ≥ 1`, subfield `E : Subfield F`, `γ : Fˣ`, `L ≤ m`, and `B : Finset (TruncPoly F m)ˣ`
with `isQuotientTwistedTree d E γ L B`:
1. `|π_L(B)| ≤ p ^ ([E : ZMod p] * ((L + d - 1) / d))`, and
2. `|π_L(B)| ≤ |F| ^ (([E : ZMod p] / (d * [F : ZMod p])) * L + 1)`. -/
theorem quotientTree_proj_card_bound
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ}
    {d : ℕ} (hd : 1 ≤ d) (E : Subfield F) (γ : Fˣ) {L : ℕ} (hL : L ≤ m)
    (B : Finset (TruncPoly F m)ˣ) (hQ : isQuotientTwistedTree d E γ L B) :
    let e := Module.finrank (ZMod p) (subfieldSubalgebra p E)
    let f := Module.finrank (ZMod p) F
    ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
      (p : ℝ) ^ (e * ((L + d - 1) / d)) ∧
    ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
  intro e f
  have hnat := quotientTree_proj_card_bound_nat hd E γ hL B hQ
  rw [card_subfield_eq_pow_finrank p E, ← pow_mul] at hnat
  have h1 : ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
      (p : ℝ) ^ (e * ((L + d - 1) / d)) := by
    exact_mod_cast hnat
  refine ⟨h1, ?_⟩
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge_one
  have hf_pos : (0 : ℝ) < (f : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (ZMod p) F)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he_le_f : (e : ℝ) ≤ (f : ℝ) := by
    have htower := finrank_subfield_mul_finrank_eq p E
    have hrel : 1 ≤ Module.finrank E F := Module.finrank_pos
    have hnat_le : e ≤ f := by
      calc
        e = e * 1 := (mul_one e).symm
        _ ≤ e * Module.finrank E F := Nat.mul_le_mul_left e hrel
        _ = f := htower
    exact_mod_cast hnat_le
  have hdiv_le : (((L + d - 1) / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) + 1 := by
    have hmul_nat : d * ((L + d - 1) / d) ≤ L + d := by
      have := Nat.mul_div_le (L + d - 1) d
      omega
    have hmul_real : (d : ℝ) * (((L + d - 1) / d : ℕ) : ℝ) ≤ (L : ℝ) + (d : ℝ) := by
      exact_mod_cast hmul_nat
    have hdiv_step : (((L + d - 1) / d : ℕ) : ℝ) ≤ ((L : ℝ) + (d : ℝ)) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by linarith)
    calc
      (((L + d - 1) / d : ℕ) : ℝ) ≤ ((L : ℝ) + (d : ℝ)) / (d : ℝ) := hdiv_step
      _ = (L : ℝ) / (d : ℝ) + 1 := by
            rw [add_div, div_self hd_pos.ne']
  have hexp_le :
      ((e * ((L + d - 1) / d) : ℕ) : ℝ) ≤
        (f : ℝ) * (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
    push_cast
    have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hmul_e : (e : ℝ) * (((L + d - 1) / d : ℕ) : ℝ) ≤
        (e : ℝ) * ((L : ℝ) / (d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hdiv_le he_nonneg
    have hsimp :
        (f : ℝ) * (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) =
          (e : ℝ) * ((L : ℝ) / (d : ℝ)) + (f : ℝ) := by
      field_simp [hf_pos.ne', hd_pos.ne']
    rw [hsimp]
    linarith
  have hcardF : (Fintype.card F : ℝ) = (p : ℝ) ^ (f : ℝ) := by
    rw [card_field_eq_pow_finrank p]
    exact_mod_cast (Real.rpow_natCast (p : ℝ) f).symm
  calc
    ((B.image (fun b => truncMap hL b.val)).card : ℝ)
        ≤ (p : ℝ) ^ (e * ((L + d - 1) / d)) := h1
    _ = (p : ℝ) ^ ((e * ((L + d - 1) / d) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (p : ℝ) ^ ((f : ℝ) * (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge_one hexp_le
    _ = ((p : ℝ) ^ (f : ℝ)) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) :=
          Real.rpow_mul hp_pos.le _ _
    _ = (Fintype.card F : ℝ) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
          rw [hcardF]

/-- **Corollary 1.7(a) — Quotient Twisted-Tree Mass Upper Bound**:
If `σ : (TruncPoly F m)ˣ → ℝ` is nonnegative and satisfies the level-`L` Frostman bound
`pushProjUnit hL σ y ≤ |F|^{-κ_σ L + ε m}`, then for any `τ ≥ 1 / 2` (in particular
`τ_f = max(1/2, max_{E < F} [E:F_p]/[F:F_p]) = 1/2`), every admissible `(d, E)` with
`isAdmissibleTreeParam d E`, every `γ : Fˣ`, and every `B` with `isQuotientTwistedTree d E γ L B`:
`∑ b ∈ B, σ b ≤ |F| ^ (-(κ_σ - τ) * L + ε * m + 1)`. -/
theorem cor1_7a_quotientTree_mass_bound
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ0 : ∀ b, 0 ≤ σ b)
    {L : ℕ} (hL : L ≤ m) (κ_σ ε τ : ℝ) (hτ_half : (1 / 2 : ℝ) ≤ τ)
    (hσ_L : ∀ y : (TruncPoly F L)ˣ,
      pushProjUnit hL σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)))
    {d : ℕ} {E : Subfield F} (hadm : isAdmissibleTreeParam d E) (γ : Fˣ)
    (B : Finset (TruncPoly F m)ˣ) (hQ : isQuotientTwistedTree d E γ L B) :
    ∑ b ∈ B, σ b ≤ (Fintype.card F : ℝ) ^ (-(κ_σ - τ) * (L : ℝ) + ε * (m : ℝ) + 1) := by
  have hq_ge_one : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F).le
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge_one
  have hradm := (isAdmissibleTreeParam_iff_finrank_zmod p d E).mp hadm
  rcases hradm with ⟨hd1, h2e_le⟩
  have hcard_bound := (quotientTree_proj_card_bound p hd1 E γ hL B hQ).2
  set e := Module.finrank (ZMod p) (subfieldSubalgebra p E)
  set f := Module.finrank (ZMod p) F
  have hdf_pos : (0 : ℝ) < (d : ℝ) * (f : ℝ) := by
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hf0 : (0 : ℝ) < (f : ℝ) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (ZMod p) F)
    exact mul_pos hd0 hf0
  have hratio_le_half : (e : ℝ) / ((d : ℝ) * (f : ℝ)) ≤ 1 / 2 := by
    have h2e_real : 2 * (e : ℝ) ≤ (d : ℝ) * (f : ℝ) := by exact_mod_cast h2e_le
    rw [div_le_iff₀ hdf_pos]
    linarith
  have hratio_le_tau : (e : ℝ) / ((d : ℝ) * (f : ℝ)) ≤ τ :=
    le_trans hratio_le_half hτ_half
  have hexp_le :
      ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1 ≤ τ * (L : ℝ) + 1 := by
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have hcard_tau :
      ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ (τ * (L : ℝ) + 1) :=
    le_trans hcard_bound (Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp_le)
  have hC0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
    Real.rpow_nonneg hq_pos.le _
  have hfilt := pushProjUnit_frostman_imp_filter_bound σ hσ0 B hL hC0 hσ_L
  have hsum_le :
      ∑ b ∈ B, σ b ≤
        ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
          (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => truncMap hL b.val)
      (t := B.image (fun b => truncMap hL b.val))
      (fun b hb => Finset.mem_image.mpr ⟨b, hb, rfl⟩)]
    calc
      ∑ y ∈ B.image (fun b => truncMap hL b.val),
          ∑ b ∈ B.filter (fun b => truncMap hL b.val = y), σ b
          ≤ ∑ _y ∈ B.image (fun b => truncMap hL b.val),
              (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
            Finset.sum_le_sum fun y _ => hfilt y
      _ = ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ b ∈ B, σ b
        ≤ ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := hsum_le
    _ ≤ (Fintype.card F : ℝ) ^ (τ * (L : ℝ) + 1) *
          (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_tau hC0
    _ = (Fintype.card F : ℝ) ^ (-(κ_σ - τ) * (L : ℝ) + ε * (m : ℝ) + 1) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          ring

/-- Specialization of `cor1_7a_quotientTree_mass_bound` at the sharpest universal exponent
`τ = 1 / 2`. -/
theorem cor1_7a_quotientTree_mass_bound_half
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ0 : ∀ b, 0 ≤ σ b)
    {L : ℕ} (hL : L ≤ m) (κ_σ ε : ℝ)
    (hσ_L : ∀ y : (TruncPoly F L)ˣ,
      pushProjUnit hL σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)))
    {d : ℕ} {E : Subfield F} (hadm : isAdmissibleTreeParam d E) (γ : Fˣ)
    (B : Finset (TruncPoly F m)ˣ) (hQ : isQuotientTwistedTree d E γ L B) :
    ∑ b ∈ B, σ b ≤ (Fintype.card F : ℝ) ^ (-(κ_σ - 1 / 2) * (L : ℝ) + ε * (m : ℝ) + 1) :=
  cor1_7a_quotientTree_mass_bound p σ hσ0 hL κ_σ ε (1 / 2) le_rfl hσ_L hadm γ B hQ

/-- Arithmetic monotonicity: `(L + d - 1) / d ≤ (L + 1) / 2` for every `L` and `2 ≤ d`. -/
private lemma ceil_div_le_half {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    (L + d - 1) / d ≤ (L + 1) / 2 := by
  cases L with
  | zero =>
    have h1 : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    simpa using h1
  | succ L =>
    have hd0 : 0 < d := by omega
    have hleft : (L + 1 + d - 1) / d = L / d + 1 := by
      have heq : L + 1 + d - 1 = L + d := by omega
      rw [heq, Nat.add_div_right L hd0]
    have hright : (L + 1 + 1) / 2 = L / 2 + 1 := by
      have heq : L + 1 + 1 = L + 2 := by omega
      rw [heq, Nat.add_div_right L (by decide : 0 < 2)]
    rw [hleft, hright]
    exact Nat.add_le_add_right (Nat.div_le_div_left hd (by decide : 0 < 2)) 1

/-- **Regular-Branching Quotient Twisted-Tree Projection Cardinality Bound**:
If `supp : Finset (TruncPoly F m)ˣ` has level-wise branching factor `≤ p ^ β` (`0 ≤ β`) at every
level `k < L`, then for every `d ≥ 2`, `E : Subfield F`, `γ : Fˣ`, and `B ⊆ supp` satisfying
`isQuotientTwistedTree d E γ L B`,
`|π_L(B)| ≤ p ^ (β * ((L + 1) / 2))`. -/
theorem regularBranching_quotientTree_proj_card_bound
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {L : ℕ} (hL : L ≤ m) (β : ℝ) (hβ0 : 0 ≤ β)
    (supp : Finset (TruncPoly F m)ˣ)
    (hbranch : ∀ (k : ℕ) (hk : k < L) (y : TruncPoly F k),
      (((supp.image (fun b => truncMap (by omega : k + 1 ≤ m) b.val)).filter
        (fun z => truncMap (Nat.le_succ k) z = y)).card : ℝ) ≤ (p : ℝ) ^ β)
    {d : ℕ} (hd : 2 ≤ d) (E : Subfield F) (γ : Fˣ)
    (B : Finset (TruncPoly F m)ˣ) (hB_sub : B ⊆ supp)
    (hQ : isQuotientTwistedTree d E γ L B) :
    ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
      (p : ℝ) ^ (β * (((L + 1) / 2 : ℕ) : ℝ)) := by
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge_one
  have hind :
      ∀ (r : ℕ) (hrL : r ≤ L),
        ((B.image (fun b => truncMap (le_trans hrL hL) b.val)).card : ℝ) ≤
          (p : ℝ) ^ (β * (((Finset.univ.filter (fun j : Fin r => d ∣ j.1)).card : ℕ) : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro hrL
      have hcard0 : (B.image (fun b => truncMap (le_trans hrL hL) b.val)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
      have hcard0_r :
          ((B.image (fun b => truncMap (le_trans hrL hL) b.val)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard0
      simpa using hcard0_r
    | succ r ih =>
      intro hrL
      have hr_lt : r < L := hrL
      have hr' : r ≤ L := Nat.le_of_succ_le hrL
      have hr0_m : r ≤ m := le_trans hr' hL
      have hr1_m : r + 1 ≤ m := le_trans hrL hL
      set Br : Finset (TruncPoly F r) := B.image (fun b => truncMap hr0_m b.val)
      set Br1 : Finset (TruncPoly F (r + 1)) := B.image (fun b => truncMap hr1_m b.val)
      let step : TruncPoly F (r + 1) → TruncPoly F r := truncMap (Nat.le_succ r)
      have hcomp : Br1.image step = Br := by
        ext y
        simp only [Br1, Br, Finset.mem_image, step]
        constructor
        · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨b, hb, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨truncMap hr1_m b.val, ⟨b, hb, rfl⟩, rfl⟩
      have hdecomp : Br1.card = ∑ y ∈ Br, (Br1.filter (fun z => step z = y)).card := by
        rw [← hcomp]
        exact Finset.card_eq_sum_card_image step Br1
      have hfilt_step :
          (Finset.univ.filter (fun j : Fin (r + 1) => d ∣ j.1)).card =
            (Finset.univ.filter (fun j : Fin r => d ∣ j.1)).card +
              (if d ∣ r then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      by_cases hdr : d ∣ r
      · have hfib : ∀ y ∈ Br, ((Br1.filter (fun z => step z = y)).card : ℝ) ≤ (p : ℝ) ^ β := by
          intro y _
          have hsub : Br1.filter (fun z => step z = y) ⊆
              (supp.image (fun b => truncMap hr1_m b.val)).filter (fun z => step z = y) :=
            Finset.filter_subset_filter _ (Finset.image_subset_image hB_sub)
          have hle_c :
              ((Br1.filter (fun z => step z = y)).card : ℝ) ≤
                (((supp.image (fun b => truncMap hr1_m b.val)).filter
                  (fun z => step z = y)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact le_trans hle_c (hbranch r hr_lt y)
        have hstep_le : (Br1.card : ℝ) ≤ (Br.card : ℝ) * (p : ℝ) ^ β := by
          rw [hdecomp]
          push_cast
          calc
            ∑ y ∈ Br, ((Br1.filter (fun z => step z = y)).card : ℝ)
                ≤ ∑ _y ∈ Br, (p : ℝ) ^ β := Finset.sum_le_sum hfib
            _ = (Br.card : ℝ) * (p : ℝ) ^ β := by simp [Finset.sum_const, nsmul_eq_mul]
        calc
          (Br1.card : ℝ) ≤ (Br.card : ℝ) * (p : ℝ) ^ β := hstep_le
          _ ≤ (p : ℝ) ^ (β * (((Finset.univ.filter (fun j : Fin r => d ∣ j.1)).card : ℕ) : ℝ)) *
                (p : ℝ) ^ β :=
                mul_le_mul_of_nonneg_right (ih hr') (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^
                (β * (((Finset.univ.filter (fun j : Fin (r + 1) => d ∣ j.1)).card : ℕ) : ℝ)) := by
                rw [← Real.rpow_add hp_pos, hfilt_step]
                simp only [hdr, ↓reduceIte]
                push_cast
                congr 1
                ring
      · have hfib : ∀ y ∈ Br, (Br1.filter (fun z => step z = y)).card ≤ 1 := by
          intro y _
          rw [Finset.card_le_one]
          intro z₁ hz₁ z₂ hz₂
          rcases Finset.mem_filter.mp hz₁ with ⟨hz₁B, hz₁y⟩
          rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, hz₂y⟩
          rcases Finset.mem_image.mp hz₁B with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hz₂B with ⟨b₂, hb₂, rfl⟩
          set x : TruncPoly F m := ((b₁ * b₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)
          set w : TruncPoly F m := ((b₂ * b₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)
          have hxQ : x ∈ unitQuotientFinset B :=
            Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_product.mpr ⟨hb₁, hb₂⟩, rfl⟩
          have hwQ : w ∈ unitQuotientFinset B :=
            Finset.mem_image.mpr ⟨(b₂, b₂), Finset.mem_product.mpr ⟨hb₂, hb₂⟩, rfl⟩
          have hxsub : x - w = (b₁.val - b₂.val) * (b₂⁻¹ : (TruncPoly F m)ˣ).val := by
            have h1 : x = b₁.val * (b₂⁻¹ : (TruncPoly F m)ˣ).val := rfl
            have h2 : w = b₂.val * (b₂⁻¹ : (TruncPoly F m)ˣ).val := rfl
            rw [h1, h2, sub_mul]
          have hbsub : b₁.val - b₂.val = (x - w) * b₂.val := by
            rw [hxsub, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          have htr0 : truncMap hr0_m (b₁.val - b₂.val) = 0 := by
            change truncRingHom hr0_m (b₁.val - b₂.val) = 0
            rw [map_sub, sub_eq_zero]
            exact hz₁y.trans hz₂y.symm
          have htr0_xw : truncMap hr0_m (x - w) = 0 := by
            change truncRingHom hr0_m (x - w) = 0
            rw [hxsub, map_mul]
            change truncMap hr0_m (b₁.val - b₂.val) * _ = 0
            rw [htr0, zero_mul]
          have hzero : ∀ j : Fin m, j.1 < r → (x - w).coeff j = 0 := fun j hj => by
            have := congrArg (fun p : TruncPoly F r => p.coeff ⟨j.1, hj⟩) htr0_xw
            simpa [truncMap] using this
          have hrm : r < m := hr1_m
          have hcoeff_r : (x - w).coeff ⟨r, hrm⟩ = 0 := by
            by_contra hne_r
            exact hdr (hQ x hxQ w hwQ ⟨r, hrm⟩ hr_lt hzero hne_r).1
          have htr1_xw : truncMap hr1_m (x - w) = 0 := by
            ext j
            by_cases hj : j.1 < r
            · exact hzero ⟨j.1, lt_of_lt_of_le j.2 hr1_m⟩ hj
            · have hjr : j.1 = r := by omega
              have hfin : (⟨j.1, lt_of_lt_of_le j.2 hr1_m⟩ : Fin m) = ⟨r, hrm⟩ := Fin.ext hjr
              change (x - w).coeff ⟨j.1, lt_of_lt_of_le j.2 hr1_m⟩ = 0
              rw [hfin]
              exact hcoeff_r
          have htr1_sub : truncMap hr1_m (b₁.val - b₂.val) = 0 := by
            change truncRingHom hr1_m (b₁.val - b₂.val) = 0
            rw [hbsub, map_mul]
            change truncMap hr1_m (x - w) * _ = 0
            rw [htr1_xw, zero_mul]
          change truncRingHom hr1_m b₁.val = truncRingHom hr1_m b₂.val
          rw [← sub_eq_zero, ← map_sub]
          exact htr1_sub
        have hstep_le : Br1.card ≤ Br.card := by
          rw [hdecomp]
          calc
            ∑ y ∈ Br, (Br1.filter (fun z => step z = y)).card
                ≤ ∑ _y ∈ Br, 1 := Finset.sum_le_sum hfib
            _ = Br.card := by simp
        have hstep_real : (Br1.card : ℝ) ≤ (Br.card : ℝ) := by exact_mod_cast hstep_le
        calc
          (Br1.card : ℝ) ≤ (Br.card : ℝ) := hstep_real
          _ ≤ (p : ℝ) ^ (β * (((Finset.univ.filter (fun j : Fin r => d ∣ j.1)).card : ℕ) : ℝ)) :=
                ih hr'
          _ = (p : ℝ) ^
                (β * (((Finset.univ.filter (fun j : Fin (r + 1) => d ∣ j.1)).card : ℕ) : ℝ)) := by
                rw [hfilt_step]
                simp only [hdr, ↓reduceIte, add_zero]
  have hL_bound := hind L le_rfl
  rw [card_filter_dvd_fin (by omega : 1 ≤ d) L] at hL_bound
  have hdiv_le : (((L + d - 1) / d : ℕ) : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast ceil_div_le_half hd L
  exact le_trans hL_bound
    (Real.rpow_le_rpow_of_exponent_le hp_ge_one (mul_le_mul_of_nonneg_left hdiv_le hβ0))

/-- **Corollary 1.7(b) — Regular-Branching Quotient Twisted-Tree Mass Upper Bound**:
Over a prime field `F` (`Module.finrank (ZMod p) F = 1`), if `supp : Finset (TruncPoly F m)ˣ`
has level-wise branching factor `≤ p ^ β` (`0 ≤ β`) at every level `k < L`, and `σ` satisfies
`pushProjUnit hL σ y ≤ p ^ (-κ_σ * L + ε * m)`, then for every `d ≥ 2` and every `B ⊆ supp`
with `isQuotientTwistedTree d ⊤ 1 L B`:
1. `|π_L(B)| ≤ p ^ (β * ((L + 1) / 2))`, and
2. `∑ b ∈ B, σ b ≤ p ^ (-(κ_σ - β / 2) * L + ε * m + β)`. -/
theorem cor1_7b_regularBranching_quotientTree_mass_bound
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (_hf1 : Module.finrank (ZMod p) F = 1) {m : ℕ}
    (σ : (TruncPoly F m)ˣ → ℝ) (hσ0 : ∀ b, 0 ≤ σ b)
    {L : ℕ} (hL : L ≤ m) (κ_σ ε β : ℝ) (hβ0 : 0 ≤ β)
    (hσ_L : ∀ y : (TruncPoly F L)ˣ,
      pushProjUnit hL σ y ≤ (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)))
    (supp : Finset (TruncPoly F m)ˣ)
    (hbranch : ∀ (k : ℕ) (hk : k < L) (y : TruncPoly F k),
      (((supp.image (fun b => truncMap (by omega : k + 1 ≤ m) b.val)).filter
        (fun z => truncMap (Nat.le_succ k) z = y)).card : ℝ) ≤ (p : ℝ) ^ β)
    {d : ℕ} (hd : 2 ≤ d)
    (B : Finset (TruncPoly F m)ˣ) (hB_sub : B ⊆ supp)
    (hQ : isQuotientTwistedTree d ⊤ 1 L B) :
    ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
      (p : ℝ) ^ (β * (((L + 1) / 2 : ℕ) : ℝ)) ∧
    ∑ b ∈ B, σ b ≤ (p : ℝ) ^ (-(κ_σ - β / 2) * (L : ℝ) + ε * (m : ℝ) + β) := by
  have hcard := regularBranching_quotientTree_proj_card_bound p hL β hβ0 supp hbranch hd ⊤ 1
    B hB_sub hQ
  refine ⟨hcard, ?_⟩
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge_one
  have hhalf_le : (((L + 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 + 1 := by
    have hmul_nat : 2 * ((L + 1) / 2) ≤ L + 1 := Nat.mul_div_le (L + 1) 2
    have hmul_real : (2 : ℝ) * (((L + 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast hmul_nat
    linarith
  have hexp_le : β * (((L + 1) / 2 : ℕ) : ℝ) ≤ (β / 2) * (L : ℝ) + β := by
    have hmul := mul_le_mul_of_nonneg_left hhalf_le hβ0
    linarith
  have hcard_exp :
      ((B.image (fun b => truncMap hL b.val)).card : ℝ) ≤
        (p : ℝ) ^ ((β / 2) * (L : ℝ) + β) :=
    le_trans hcard (Real.rpow_le_rpow_of_exponent_le hp_ge_one hexp_le)
  have hC0 : (0 : ℝ) ≤ (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
    Real.rpow_nonneg hp_pos.le _
  have hfilt := pushProjUnit_frostman_imp_filter_bound σ hσ0 B hL hC0 hσ_L
  have hsum_le :
      ∑ b ∈ B, σ b ≤
        ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
          (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => truncMap hL b.val)
      (t := B.image (fun b => truncMap hL b.val))
      (fun b hb => Finset.mem_image.mpr ⟨b, hb, rfl⟩)]
    calc
      ∑ y ∈ B.image (fun b => truncMap hL b.val),
          ∑ b ∈ B.filter (fun b => truncMap hL b.val = y), σ b
          ≤ ∑ _y ∈ B.image (fun b => truncMap hL b.val),
              (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
            Finset.sum_le_sum fun y _ => hfilt y
      _ = ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
            (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ b ∈ B, σ b
        ≤ ((B.image (fun b => truncMap hL b.val)).card : ℝ) *
            (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) := hsum_le
    _ ≤ (p : ℝ) ^ ((β / 2) * (L : ℝ) + β) *
          (p : ℝ) ^ (-κ_σ * (L : ℝ) + ε * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_exp hC0
    _ = (p : ℝ) ^ (-(κ_σ - β / 2) * (L : ℝ) + ε * (m : ℝ) + β) := by
          rw [← Real.rpow_add hp_pos]
          congr 1
          ring

end Corollary17

end CharpSumProduct
