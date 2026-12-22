module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Kneser's Addition Theorem (1955) via DeVos's Short Proof (2013)

This standalone module provides a complete, unconditional, universe-polymorphic proof of
**Kneser's Addition Theorem (1955)** in arbitrary additive abelian groups `G`, following the
short inductive proof of Matt DeVos (*On a theorem of Kneser*, arXiv:1303.3539, 2013),
together with its specialization to finite cyclic groups `ZMod M`:

1. **`stabSubgroup`** and **`stabFinset`**:
   The additive stabilizer subgroup `H(S) = {g ∈ G | ∀ z, z ∈ S ↔ g + z ∈ S}` of a finite
   subset `S : Finset G`, and its finite set representation `stabFinset S ⊆ S - S` (exact
   for every nonempty `S`).
2. **`kneser_addition_theorem`**:
   For any additive abelian group `G : Type u` with `DecidableEq G` and any nonempty finite
   subsets `A, B : Finset G`, letting `H = stabSubgroup (A + B)` and `Hfin = stabFinset (A + B)`,
   we have `|A + Hfin| + |B + Hfin| ≤ |A + B| + |Hfin|`.
3. **`finiteCyclicKneser_proved`**:
   Direct specialization to `ZMod M` (`[NeZero M]`), discharging `FiniteCyclicKneserProp`.
-/

@[expose] public section

namespace CharpSumProduct.Kneser

open scoped Pointwise

universe u

/-! ### Section 1: Finite Stabilizers and Subgroup Coset Cardinalities -/

section StabilizerCore

variable {G : Type u} [AddCommGroup G]

/-- The additive stabilizer subgroup `{g : G | ∀ z, z ∈ S ↔ g + z ∈ S}` of `S : Finset G`. -/
def stabSubgroup (S : Finset G) : AddSubgroup G where
  carrier := {g : G | ∀ z : G, z ∈ S ↔ g + z ∈ S}
  zero_mem' z := by simp
  add_mem' {a b} ha hb z := by
    rw [hb z, ha (b + z), add_assoc]
  neg_mem' {a} ha z := by
    have h := ha (-a + z)
    simpa [add_neg_cancel_left] using h.symm

lemma mem_stabSubgroup_iff {S : Finset G} {g : G} :
    g ∈ stabSubgroup S ↔ ∀ z : G, z ∈ S ↔ g + z ∈ S :=
  Iff.rfl

end StabilizerCore

section StabilizerFinset

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

/-- Because `S` is finite and `z ↦ g + z` is injective, one-sided invariance implies full
stabilizer membership. -/
lemma mem_stabSubgroup_iff_subset {S : Finset G} {g : G} :
    g ∈ stabSubgroup S ↔ ∀ z ∈ S, g + z ∈ S := by
  constructor
  · intro hg z hz
    exact (hg z).mp hz
  · intro hsub
    have himg_sub : S.image (g + ·) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      exact hsub z hz
    have himg_card : (S.image (g + ·)).card = S.card :=
      Finset.card_image_of_injective S (add_right_injective g)
    have himg_eq : S.image (g + ·) = S :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    intro z
    constructor
    · exact hsub z
    · intro hgz
      rw [← himg_eq] at hgz
      rcases Finset.mem_image.mp hgz with ⟨y, hy, hyz⟩
      have : y = z := add_left_cancel hyz
      rwa [← this]

/-- The finite stabilizer set of `S : Finset G`, carved out of `S - S`. For nonempty `S`,
this coincides elementwise with `stabSubgroup S`. -/
def stabFinset (S : Finset G) : Finset G :=
  (S - S).filter (fun g => ∀ z ∈ S, g + z ∈ S)

lemma mem_stabFinset_iff {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ stabFinset S ↔ g ∈ stabSubgroup S := by
  rw [stabFinset, Finset.mem_filter, ← mem_stabSubgroup_iff_subset]
  constructor
  · exact fun h => h.2
  · intro hg
    refine ⟨?_, hg⟩
    rcases hS with ⟨s₀, hs₀⟩
    have hgs₀ : g + s₀ ∈ S := (hg s₀).mp hs₀
    exact Finset.mem_sub.mpr ⟨g + s₀, hgs₀, s₀, hs₀, add_sub_cancel_right g s₀⟩

lemma zero_mem_stabFinset {S : Finset G} (hS : S.Nonempty) : 0 ∈ stabFinset S :=
  (mem_stabFinset_iff hS).mpr (stabSubgroup S).zero_mem

lemma stabFinset_nonempty {S : Finset G} (hS : S.Nonempty) : (stabFinset S).Nonempty :=
  ⟨0, zero_mem_stabFinset hS⟩

lemma one_le_card_stabFinset {S : Finset G} (hS : S.Nonempty) : 1 ≤ (stabFinset S).card :=
  Finset.one_le_card.mpr (stabFinset_nonempty hS)

lemma add_singleton_zero (S : Finset G) : S + ({0} : Finset G) = S := by
  ext x
  simp [Finset.mem_add]

lemma card_vadd_eq (a : G) (S : Finset G) : (a +ᵥ S).card = S.card := by
  have heq : a +ᵥ S = S.image (a + ·) := by
    ext x
    rw [Finset.mem_vadd_finset, Finset.mem_image]
    rfl
  rw [heq, Finset.card_image_of_injective S (add_right_injective a)]

lemma stabFinset_eq_singleton_zero_iff_card_eq_one {S : Finset G} (hS : S.Nonempty) :
    stabFinset S = {0} ↔ (stabFinset S).card = 1 := by
  constructor
  · intro h
    rw [h, Finset.card_singleton]
  · intro hcard
    have hsub : ({0} : Finset G) ⊆ stabFinset S :=
      Finset.singleton_subset_iff.mpr (zero_mem_stabFinset hS)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton, hcard])).symm

lemma stabFinset_eq_singleton_zero_iff_bot {S : Finset G} (hS : S.Nonempty) :
    stabFinset S = {0} ↔ stabSubgroup S = ⊥ := by
  constructor
  · intro h
    ext g
    rw [← mem_stabFinset_iff hS, h, Finset.mem_singleton, AddSubgroup.mem_bot]
  · intro h
    ext g
    rw [mem_stabFinset_iff hS, h, AddSubgroup.mem_bot, Finset.mem_singleton]

lemma mem_vadd_subgroupFinset_iff {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) {a x : G} :
    x ∈ a +ᵥ Hfin ↔ x - a ∈ H := by
  rw [Finset.mem_vadd_finset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [vadd_eq_add, add_comm, add_sub_cancel_right]
    exact (hH h).mp hh
  · intro hxa
    refine ⟨x - a, (hH (x - a)).mpr hxa, ?_⟩
    rw [vadd_eq_add]
    exact add_sub_cancel a x

lemma vadd_subgroupFinset_eq_of_mem {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) {a b : G} (hb : b ∈ a +ᵥ Hfin) :
    b +ᵥ Hfin = a +ᵥ Hfin := by
  have hba : b - a ∈ H := (mem_vadd_subgroupFinset_iff hH).mp hb
  ext x
  rw [mem_vadd_subgroupFinset_iff hH, mem_vadd_subgroupFinset_iff hH]
  constructor
  · intro hxb
    have heq : x - a = (x - b) + (b - a) := by abel
    rw [heq]
    exact H.add_mem hxb hba
  · intro hxa
    have heq : x - b = (x - a) - (b - a) := by abel
    rw [heq]
    exact H.sub_mem hxa hba

lemma vadd_subgroupFinset_eq_or_disjoint {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (a b : G) :
    a +ᵥ Hfin = b +ᵥ Hfin ∨ Disjoint (a +ᵥ Hfin) (b +ᵥ Hfin) := by
  by_cases h : Disjoint (a +ᵥ Hfin) (b +ᵥ Hfin)
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨z, hza, hzb⟩
    exact (vadd_subgroupFinset_eq_of_mem hH hza).symm.trans (vadd_subgroupFinset_eq_of_mem hH hzb)

lemma add_subgroupFinset_eq_self {S : Finset G} {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (hHS : H ≤ stabSubgroup S) :
    S + Hfin = S := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_add.mp hx with ⟨s, hs, h, hh, rfl⟩
    rw [add_comm]
    exact (hHS ((hH h).mp hh) s).mp hs
  · intro hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, (hH 0).mpr H.zero_mem, add_zero x⟩

lemma subset_add_subgroupFinset (S : Finset G) {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) :
    S ⊆ S + Hfin := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, (hH 0).mpr H.zero_mem, add_zero x⟩

lemma vadd_subgroupFinset_subset_add {S : Finset G} {Hfin : Finset G} {a : G} (ha : a ∈ S) :
    a +ᵥ Hfin ⊆ S + Hfin := by
  intro x hx
  rcases Finset.mem_vadd_finset.mp hx with ⟨h, hh, rfl⟩
  exact Finset.mem_add.mpr ⟨a, ha, h, hh, rfl⟩

lemma vadd_subgroupFinset_subset_of_mem {S : Finset G} {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (hHS : H ≤ stabSubgroup S) {a : G} (ha : a ∈ S) :
    a +ᵥ Hfin ⊆ S := by
  calc
    a +ᵥ Hfin ⊆ S + Hfin := vadd_subgroupFinset_subset_add ha
    _ = S := add_subgroupFinset_eq_self hH hHS

/-- Quotient-fiber cardinality identity: `|S + Hfin| = |φ(S)| * |Hfin|` for `φ = mk' H`. -/
lemma card_add_subgroupFinset {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (S : Finset G) [DecidableEq (G ⧸ H)] :
    (S + Hfin).card = (S.image (QuotientAddGroup.mk' H)).card * Hfin.card := by
  set φ := QuotientAddGroup.mk' H
  have hmaps : ∀ x ∈ S + Hfin, φ x ∈ S.image φ := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨s, hs, h, hh, rfl⟩
    have hφh : φ h = 0 := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact (hH h).mp hh
    refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
    rw [map_add, hφh, add_zero]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ q ∈ S.image φ, ((S + Hfin).filter (fun x => φ x = q)).card = Hfin.card := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    have heq : (S + Hfin).filter (fun x => φ x = φ s) = s +ᵥ Hfin := by
      ext x
      rw [Finset.mem_filter, mem_vadd_subgroupFinset_iff hH]
      constructor
      · rintro ⟨_, hφ⟩
        have hsub : φ (x - s) = 0 := by rw [map_sub, hφ, sub_self]
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hsub
        exact hsub
      · intro hxs
        have hxmem : x ∈ S + Hfin := by
          refine Finset.mem_add.mpr ⟨s, hs, x - s, (hH (x - s)).mpr hxs, add_sub_cancel s x⟩
        have hφ : φ x = φ s := by
          have hsub : φ (x - s) = 0 := by
            rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
            exact hxs
          rw [map_sub, sub_eq_zero] at hsub
          exact hsub
        exact ⟨hxmem, hφ⟩
    rw [heq, card_vadd_eq]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

lemma card_subgroupFinset_dvd_card_add {H : AddSubgroup G} {Hfin : Finset G}
    (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (S : Finset G) :
    Hfin.card ∣ (S + Hfin).card := by
  let _ : DecidableEq (G ⧸ H) := Classical.decEq _
  rw [card_add_subgroupFinset hH S]
  exact dvd_mul_left Hfin.card _

lemma card_subgroupFinset_dvd_of_le {L H : AddSubgroup G} {Lfin Hfin : Finset G}
    (hL : ∀ g, g ∈ Lfin ↔ g ∈ L) (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (hLH : L ≤ H) :
    Lfin.card ∣ Hfin.card := by
  have hHL : Hfin + Lfin = Hfin := by
    refine add_subgroupFinset_eq_self hL ?_
    intro g hg
    rw [mem_stabSubgroup_iff_subset]
    intro z hz
    exact (hH (g + z)).mpr (H.add_mem (hLH hg) ((hH z).mp hz))
  rw [← hHL]
  exact card_subgroupFinset_dvd_card_add hL Hfin

/-- Coset intersection identity for `L ≤ H`: `(x +ᵥ Hfin) ∩ (S + Lfin) = (S ∩ (x +ᵥ Hfin)) + Lfin`. -/
lemma vadd_inter_add_subgroupFinset {L H : AddSubgroup G} {Lfin Hfin : Finset G}
    (hL : ∀ g, g ∈ Lfin ↔ g ∈ L) (hH : ∀ g, g ∈ Hfin ↔ g ∈ H) (hLH : L ≤ H)
    (x : G) (S : Finset G) :
    (x +ᵥ Hfin) ∩ (S + Lfin) = (S ∩ (x +ᵥ Hfin)) + Lfin := by
  ext z
  rw [Finset.mem_inter, mem_vadd_subgroupFinset_iff hH, Finset.mem_add, Finset.mem_add]
  constructor
  · rintro ⟨hzx, s, hs, l, hl, rfl⟩
    refine ⟨s, Finset.mem_inter.mpr ⟨hs, ?_⟩, l, hl, rfl⟩
    rw [mem_vadd_subgroupFinset_iff hH]
    have hlH : l ∈ H := hLH ((hL l).mp hl)
    have heq : s - x = (s + l - x) - l := by abel
    rw [heq]
    exact H.sub_mem hzx hlH
  · rintro ⟨s, hs, l, hl, rfl⟩
    rcases Finset.mem_inter.mp hs with ⟨hsS, hsx⟩
    rw [mem_vadd_subgroupFinset_iff hH] at hsx
    have hlH : l ∈ H := hLH ((hL l).mp hl)
    refine ⟨?_, s, hsS, l, hl, rfl⟩
    have heq : s + l - x = (s - x) + l := by abel
    rw [heq]
    exact H.add_mem hsx hlH

lemma stabSubgroup_le_stabSubgroup_add_right (A B : Finset G) :
    stabSubgroup B ≤ stabSubgroup (A + B) := by
  intro h hh
  rw [mem_stabSubgroup_iff_subset]
  intro z hz
  rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
  have hhb : h + b ∈ B := (hh b).mp hb
  refine Finset.mem_add.mpr ⟨a, ha, h + b, hhb, ?_⟩
  abel

lemma stabSubgroup_vadd (t : G) (S : Finset G) :
    stabSubgroup (t +ᵥ S) = stabSubgroup S := by
  ext g
  rw [mem_stabSubgroup_iff_subset, mem_stabSubgroup_iff_subset]
  constructor
  · intro hg s hs
    have hts : t + s ∈ t +ᵥ S := Finset.mem_vadd_finset.mpr ⟨s, hs, rfl⟩
    have hmem := hg (t + s) hts
    rcases Finset.mem_vadd_finset.mp hmem with ⟨s', hs', heq⟩
    have : s' = g + s := by
      have h1 : t + s' = t + (g + s) := by
        calc t + s' = g + (t + s) := heq
        _ = t + (g + s) := by abel
      exact add_left_cancel h1
    rwa [← this]
  · intro hg z hz
    rcases Finset.mem_vadd_finset.mp hz with ⟨s, hs, rfl⟩
    have hgs : g + s ∈ S := hg s hs
    refine Finset.mem_vadd_finset.mpr ⟨g + s, hgs, ?_⟩
    rw [vadd_eq_add, vadd_eq_add]
    abel

lemma add_vadd_finset (A B : Finset G) (t : G) :
    A + (t +ᵥ B) = t +ᵥ (A + B) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, t + b, ⟨b, hb, rfl⟩, by abel⟩

lemma image_add_hom {H : Type u} [AddCommGroup H] [DecidableEq H]
    (φ : G →+ H) (A B : Finset G) :
    (A + B).image φ = A.image φ + B.image φ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_add φ a b).symm⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add φ a b⟩

end StabilizerFinset

/-! ### Section 2: DeVos's Inductive Proof of Kneser's Addition Theorem -/

private lemma add_lt_of_dvd {d u v w : ℕ}
    (hu : d ∣ u) (hv : d ∣ v) (hw : d ∣ w) (hlt : u + v < w) :
    u + v + d ≤ w := by
  rcases hu with ⟨qu, rfl⟩
  rcases hv with ⟨qv, rfl⟩
  rcases hw with ⟨qw, rfl⟩
  have hmul : d * (qu + qv) < d * qw := by
    rw [mul_add]
    exact hlt
  have hq : qu + qv < qw := lt_of_mul_lt_mul_left hmul (Nat.zero_le d)
  have hq' : qu + qv + 1 ≤ qw := Nat.succ_le_of_lt hq
  calc
    d * qu + d * qv + d = d * (qu + qv + 1) := by ring
    _ ≤ d * qw := Nat.mul_le_mul_left d hq'

/-- Core strong-induction step of DeVos (2013) on `n ≥ |A + B| + |A|`, uniformly across
all additive abelian groups `G : Type u`. -/
private theorem kneser_ind (n : ℕ) :
    ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty →
      (A + B).card + A.card ≤ n →
      (A + stabFinset (A + B)).card + (B + stabFinset (A + B)).card ≤
        (A + B).card + (stabFinset (A + B)).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ A B hA hB hAB_le
    have hAB_ne : (A + B).Nonempty := hA.add hB
    set K : AddSubgroup G := stabSubgroup (A + B)
    set Kfin : Finset G := stabFinset (A + B)
    have hKfin_iff : ∀ g, g ∈ Kfin ↔ g ∈ K := fun _ => mem_stabFinset_iff hAB_ne
    have hK_pos : 1 ≤ Kfin.card := one_le_card_stabFinset hAB_ne
    -- Step 1: Nontrivial stabilizer (`1 < |Kfin|`) reduces to the quotient `G ⧸ K`.
    by_cases hK_gt1 : 1 < Kfin.card
    · let _ : DecidableEq (G ⧸ K) := Classical.decEq _
      set φ : G →+ G ⧸ K := QuotientAddGroup.mk' K
      set A' : Finset (G ⧸ K) := A.image φ
      set B' : Finset (G ⧸ K) := B.image φ
      have hA'_ne : A'.Nonempty := hA.image φ
      have hB'_ne : B'.Nonempty := hB.image φ
      have hAB'_eq : A' + B' = (A + B).image φ := (image_add_hom φ A B).symm
      have hAB'_ne : (A' + B').Nonempty := hA'_ne.add hB'_ne
      -- The image `(A + B) / K` has trivial stabilizer.
      have hstab'_bot : stabSubgroup (A' + B') = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro q hq
        rcases QuotientAddGroup.mk'_surjective K q with ⟨g, rfl⟩
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        rw [mem_stabSubgroup_iff_subset]
        intro z hz
        have hφz : φ z ∈ A' + B' := by
          rw [hAB'_eq]
          exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
        have hφgz : φ (g + z) ∈ A' + B' := by
          rw [map_add]
          exact (hq (φ z)).mp hφz
        rw [hAB'_eq] at hφgz
        rcases Finset.mem_image.mp hφgz with ⟨w, hw, hφw⟩
        have hdiff : (g + z) - w ∈ K := by
          rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub, hφw, sub_self]
        have hmem : ((g + z) - w) + w ∈ A + B := (hdiff w).mp hw
        rwa [sub_add_cancel] at hmem
      have hstab'_fin : stabFinset (A' + B') = {0} :=
        (stabFinset_eq_singleton_zero_iff_bot hAB'_ne).mpr hstab'_bot
      -- Strict drop in `|A' + B'| + |A'| < |A + B| + |A| ≤ n`.
      have hAB_card : (A + B).card = (A' + B').card * Kfin.card := by
        rw [hAB'_eq, ← card_add_subgroupFinset hKfin_iff (A + B),
          add_subgroupFinset_eq_self hKfin_iff le_rfl]
      have hAB'_pos : 0 < (A' + B').card := Finset.card_pos.mpr hAB'_ne
      have hAB'_lt : (A' + B').card < (A + B).card := by
        rw [hAB_card]
        exact lt_mul_of_one_lt_right hAB'_pos hK_gt1
      have hA'_le : A'.card ≤ A.card := Finset.card_image_le
      have hm_lt : (A' + B').card + A'.card < n := by omega
      have hIH := ih ((A' + B').card + A'.card) hm_lt A' B' hA'_ne hB'_ne le_rfl
      rw [hstab'_fin, add_singleton_zero, add_singleton_zero, Finset.card_singleton] at hIH
      have hmul := Nat.mul_le_mul_right Kfin.card hIH
      rw [Nat.add_mul, Nat.add_mul, one_mul] at hmul
      rwa [← card_add_subgroupFinset hKfin_iff A,
           ← card_add_subgroupFinset hKfin_iff B,
           ← hAB_card] at hmul
    · -- Step 2: Trivial stabilizer (`Kfin = {0}`, `K = ⊥`).
      have hK_one : Kfin.card = 1 := by omega
      have hKfin_zero : Kfin = {0} :=
        (stabFinset_eq_singleton_zero_iff_card_eq_one hAB_ne).mpr hK_one
      have hK_bot : K = ⊥ :=
        (stabFinset_eq_singleton_zero_iff_bot hAB_ne).mp hKfin_zero
      rw [hKfin_zero, add_singleton_zero, add_singleton_zero, Finset.card_singleton]
      -- Goal is now `A.card + B.card ≤ (A + B).card + 1`.
      by_cases hA1 : A.card = 1
      · rcases hA with ⟨a₀, ha₀⟩
        have hB_le : B.card ≤ (A + B).card := by
          have hsub : a₀ +ᵥ B ⊆ A + B := vadd_subgroupFinset_subset_add ha₀
          simpa [card_vadd_eq] using Finset.card_le_card hsub
        omega
      · -- `1 < A.card`: translate `B` so that `A ∩ B'` is nonempty and strictly smaller than `A`.
        have hA_gt1 : 1 < A.card := by
          have := Finset.one_le_card.mpr hA
          omega
        rcases Finset.one_lt_card.mp hA_gt1 with ⟨a, ha, a', ha', ha_ne⟩
        have hstabB_bot : stabSubgroup B = ⊥ := by
          rw [eq_bot_iff, ← hK_bot]
          exact stabSubgroup_le_stabSubgroup_add_right A B
        have hdiff_not_mem : a' - a ∉ stabSubgroup B := by
          rw [hstabB_bot, AddSubgroup.mem_bot]
          exact sub_ne_zero.mpr ha_ne.symm
        rw [mem_stabSubgroup_iff_subset] at hdiff_not_mem
        push Not at hdiff_not_mem
        rcases hdiff_not_mem with ⟨b₀, hb₀, hb₀_esc⟩
        set t : G := a - b₀
        set B' : Finset G := t +ᵥ B
        have hB'_ne : B'.Nonempty := by
          refine ⟨t + b₀, Finset.mem_vadd_finset.mpr ⟨b₀, hb₀, rfl⟩⟩
        have hB'_card : B'.card = B.card := card_vadd_eq t B
        have hAB'_eq : A + B' = t +ᵥ (A + B) := add_vadd_finset A B t
        have hAB'_card : (A + B').card = (A + B).card := by
          rw [hAB'_eq, card_vadd_eq]
        have hAB'_stab : stabSubgroup (A + B') = ⊥ := by
          rw [hAB'_eq, stabSubgroup_vadd]
          exact hK_bot
        have ha_mem_B' : a ∈ B' := by
          refine Finset.mem_vadd_finset.mpr ⟨b₀, hb₀, ?_⟩
          simp [t]
        have ha'_not_B' : a' ∉ B' := by
          intro hmem
          rcases Finset.mem_vadd_finset.mp hmem with ⟨b₁, hb₁, heq⟩
          have hb₁_eq : b₁ = (a' - a) + b₀ := by
            have : a - b₀ + b₁ = a' := heq
            calc b₁ = (a - b₀ + b₁) - a + b₀ := by abel
            _ = a' - a + b₀ := by rw [this]
          rw [hb₁_eq] at hb₁
          exact hb₀_esc hb₁
        have hI_ne : (A ∩ B').Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, ha_mem_B'⟩⟩
        have hI_lt : (A ∩ B').card < A.card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
          exact ⟨a', ha', fun hmem => ha'_not_B' (Finset.mem_inter.mp hmem).2⟩
        -- It suffices to prove `A.card + B'.card ≤ (A + B').card + 1`.
        suffices hmain : A.card + B'.card ≤ (A + B').card + 1 by
          rwa [hB'_card, hAB'_card] at hmain
        have hAB'_le : (A + B').card + A.card ≤ n := by omega
        have hAB'_ne : (A + B').Nonempty := hA.add hB'_ne
        have hAB'_stabFin : stabFinset (A + B') = {0} :=
          (stabFinset_eq_singleton_zero_iff_bot hAB'_ne).mpr hAB'_stab
        -- Step 3: Convergents and choice of minimal-stabilizer convergent `C`.
        let IsConv : Finset G → Prop := fun C =>
          C.Nonempty ∧ C ⊆ A + B' ∧
          (A ∩ B').card + ((A ∪ B') + stabFinset C).card ≤ C.card + (stabFinset C).card
        -- Existence: `C₀ = (A ∩ B') + (A ∪ B')` is a convergent.
        have hC₀_conv : IsConv ((A ∩ B') + (A ∪ B')) := by
          set C₀ := (A ∩ B') + (A ∪ B')
          have hU_ne : (A ∪ B').Nonempty := hA.mono Finset.subset_union_left
          have hC₀_ne : C₀.Nonempty := hI_ne.add hU_ne
          have hC₀_sub : C₀ ⊆ A + B' := by
            intro z hz
            rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
            rcases Finset.mem_inter.mp hx with ⟨hxA, hxB'⟩
            rcases Finset.mem_union.mp hy with hyA | hyB'
            · exact Finset.mem_add.mpr ⟨y, hyA, x, hxB', add_comm y x⟩
            · exact Finset.mem_add.mpr ⟨x, hxA, y, hyB', rfl⟩
          have hC₀_card : C₀.card ≤ (A + B').card := Finset.card_le_card hC₀_sub
          have hm₀_lt : C₀.card + (A ∩ B').card < n := by omega
          have hIH₀ := ih (C₀.card + (A ∩ B').card) hm₀_lt (A ∩ B') (A ∪ B') hI_ne hU_ne le_rfl
          change ((A ∩ B') + stabFinset C₀).card + ((A ∪ B') + stabFinset C₀).card ≤
            C₀.card + (stabFinset C₀).card at hIH₀
          have hI_le : (A ∩ B').card ≤ ((A ∩ B') + stabFinset C₀).card :=
            Finset.card_le_card (subset_add_subgroupFinset (A ∩ B') (fun _ => mem_stabFinset_iff hC₀_ne))
          exact ⟨hC₀_ne, hC₀_sub, by omega⟩
        -- Choose convergent `C` minimizing `(stabFinset C).card`.
        let _ : DecidablePred IsConv := Classical.decPred _
        set Conv : Finset (Finset G) := (A + B').powerset.filter IsConv
        have hConv_ne : Conv.Nonempty :=
          ⟨(A ∩ B') + (A ∪ B'),
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC₀_conv.2.1, hC₀_conv⟩⟩
        obtain ⟨C, hC_mem, hC_min_mem⟩ :=
          Finset.exists_min_image Conv (fun X => (stabFinset X).card) hConv_ne
        have hC_conv : IsConv C := (Finset.mem_filter.mp hC_mem).2
        have hC_ne : C.Nonempty := hC_conv.1
        have hC_sub : C ⊆ A + B' := hC_conv.2.1
        have hC_ineq : (A ∩ B').card + ((A ∪ B') + stabFinset C).card ≤
            C.card + (stabFinset C).card := hC_conv.2.2
        have hC_min : ∀ C' : Finset G, IsConv C' → (stabFinset C).card ≤ (stabFinset C').card := by
          intro C' hC'
          exact hC_min_mem C' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'.2.1, hC'⟩)
        set H : AddSubgroup G := stabSubgroup C
        set Hfin : Finset G := stabFinset C
        have hHfin_iff : ∀ g, g ∈ Hfin ↔ g ∈ H := fun _ => mem_stabFinset_iff hC_ne
        have hH_pos : 1 ≤ Hfin.card := one_le_card_stabFinset hC_ne
        -- If `|Hfin| = 1`, then `Hfin = {0}` and `hC_ineq` yields the goal immediately.
        by_cases hH1 : Hfin.card = 1
        · have hHfin_zero : Hfin = {0} :=
            (stabFinset_eq_singleton_zero_iff_card_eq_one hC_ne).mpr hH1
          rw [hHfin_zero, add_singleton_zero, Finset.card_singleton] at hC_ineq
          have hC_le : C.card ≤ (A + B').card := Finset.card_le_card hC_sub
          have hUI : (A ∪ B').card + (A ∩ B').card = A.card + B'.card :=
            Finset.card_union_add_card_inter A B'
          omega
        · -- Step 4: Assume `1 < Hfin.card` and derive a contradiction.
          exfalso
          have hH_gt1 : 1 < Hfin.card := by omega
          -- Since `stabFinset (A + B')` has card `1 < Hfin.card`, `A + B'` is not a convergent.
          have hAB'_not_conv : (A + B').card + 1 < (A ∩ B').card + (A ∪ B').card := by
            by_contra hle
            push Not at hle
            have hconv : IsConv (A + B') := by
              refine ⟨hAB'_ne, Finset.Subset.rfl, ?_⟩
              rw [hAB'_stabFin, add_singleton_zero, Finset.card_singleton]
              exact hle
            have hmin := hC_min (A + B') hconv
            rw [hAB'_stabFin, Finset.card_singleton] at hmin
            omega
          -- Since `H ≠ ⊥ = stabSubgroup (A + B')`, pick `a₀ ∈ A, b₀ ∈ B'` with `(a₀ + b₀) +ᵥ Hfin ⊈ A + B'`.
          have hex_coset : ∃ a ∈ A, ∃ b ∈ B', ¬ ((a + b) +ᵥ Hfin ⊆ A + B') := by
            have hH_ne_bot : H ≠ ⊥ := by
              intro hbot
              have h0 : Hfin = {0} := (stabFinset_eq_singleton_zero_iff_bot hC_ne).mpr hbot
              rw [h0, Finset.card_singleton] at hH_gt1
              omega
            have hH_ex : ∃ h ∈ H, h ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hH_ne_bot
              rw [AddSubgroup.eq_bot_iff_forall]
              exact hall
            rcases hH_ex with ⟨h, hhH, hh0⟩
            have hh_not : h ∉ stabSubgroup (A + B') := by
              rw [hAB'_stab, AddSubgroup.mem_bot]
              exact hh0
            rw [mem_stabSubgroup_iff_subset] at hh_not
            push Not at hh_not
            rcases hh_not with ⟨z, hz, hhz⟩
            rcases Finset.mem_add.mp hz with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
            refine ⟨a₁, ha₁, b₁, hb₁, ?_⟩
            intro hsub
            have hmem : h + (a₁ + b₁) ∈ (a₁ + b₁) +ᵥ Hfin := by
              refine Finset.mem_vadd_finset.mpr ⟨h, (hHfin_iff h).mpr hhH, ?_⟩
              rw [vadd_eq_add]
              abel
            exact hhz (hsub hmem)
          rcases hex_coset with ⟨a₀, ha₀, b₀, hb₀, hcoset_not_sub⟩
          -- `C` is disjoint from `(a₀ + b₀) +ᵥ Hfin`.
          have hC_disj_coset : Disjoint C ((a₀ + b₀) +ᵥ Hfin) := by
            rw [Finset.disjoint_left]
            intro x hxC hxcos
            apply hcoset_not_sub
            rw [← vadd_subgroupFinset_eq_of_mem hHfin_iff hxcos]
            exact Finset.Subset.trans (vadd_subgroupFinset_subset_of_mem hHfin_iff le_rfl hxC) hC_sub
          -- Define the four coset intersections.
          set A₁ : Finset G := A ∩ (a₀ +ᵥ Hfin)
          set A₂ : Finset G := A ∩ (b₀ +ᵥ Hfin)
          set B₁ : Finset G := B' ∩ (b₀ +ᵥ Hfin)
          set B₂ : Finset G := B' ∩ (a₀ +ᵥ Hfin)
          have hA₁_ne : A₁.Nonempty :=
            ⟨a₀, Finset.mem_inter.mpr ⟨ha₀, Finset.mem_vadd_finset.mpr
              ⟨0, (hHfin_iff 0).mpr H.zero_mem, by simp⟩⟩⟩
          have hB₁_ne : B₁.Nonempty :=
            ⟨b₀, Finset.mem_inter.mpr ⟨hb₀, Finset.mem_vadd_finset.mpr
              ⟨0, (hHfin_iff 0).mpr H.zero_mem, by simp⟩⟩⟩
          have hA₁B₁_coset : A₁ + B₁ ⊆ (a₀ + b₀) +ᵥ Hfin := by
            intro z hz
            rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
            have hxa : x - a₀ ∈ H := (mem_vadd_subgroupFinset_iff hHfin_iff).mp (Finset.mem_inter.mp hx).2
            have hyb : y - b₀ ∈ H := (mem_vadd_subgroupFinset_iff hHfin_iff).mp (Finset.mem_inter.mp hy).2
            rw [mem_vadd_subgroupFinset_iff hHfin_iff]
            have heq : x + y - (a₀ + b₀) = (x - a₀) + (y - b₀) := by abel
            rw [heq]
            exact H.add_mem hxa hyb
          have hA₂B₂_coset : A₂ + B₂ ⊆ (a₀ + b₀) +ᵥ Hfin := by
            intro z hz
            rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
            have hxb : x - b₀ ∈ H := (mem_vadd_subgroupFinset_iff hHfin_iff).mp (Finset.mem_inter.mp hx).2
            have hya : y - a₀ ∈ H := (mem_vadd_subgroupFinset_iff hHfin_iff).mp (Finset.mem_inter.mp hy).2
            rw [mem_vadd_subgroupFinset_iff hHfin_iff]
            have heq : x + y - (a₀ + b₀) = (x - b₀) + (y - a₀) := by abel
            rw [heq]
            exact H.add_mem hxb hya
          -- Helper lemma summarizing Claim 4.4 for any nonempty `(X, Y)` with `X ⊆ A`, `Y ⊆ B'`,
          -- `X + Y ⊆ (a₀ + b₀) +ᵥ Hfin`.
          have hstep : ∀ (X Y : Finset G),
              X ⊆ A → Y ⊆ B' → X.Nonempty → Y.Nonempty → X + Y ⊆ (a₀ + b₀) +ᵥ Hfin →
              let L := stabSubgroup (X + Y)
              let Lfin := stabFinset (X + Y)
              L ≤ H ∧
              ((A ∪ B') + Hfin).card + (X + Lfin).card + (Y + Lfin).card <
                ((A ∪ B') + Lfin).card + Hfin.card ∧
              X.card + Y.card + Lfin.card ≤ Hfin.card ∧
              X.card + Y.card ≤ (X + Y).card + Lfin.card ∧
              C.card + (X + Y).card ≤ (A + B').card := by
            intro X Y hXA hYB hXne hYne hXY_coset
            dsimp only
            set D : Finset G := X + Y
            set L : AddSubgroup G := stabSubgroup D
            set Lfin : Finset G := stabFinset D
            have hD_ne : D.Nonempty := hXne.add hYne
            have hLfin_iff : ∀ g, g ∈ Lfin ↔ g ∈ L := fun _ => mem_stabFinset_iff hD_ne
            have hD_sub_AB : D ⊆ A + B' := Finset.add_subset_add hXA hYB
            have hC_disj_D : Disjoint C D := Disjoint.mono_right hXY_coset hC_disj_coset
            have hCD_card : C.card + D.card ≤ (A + B').card := by
              rw [← Finset.card_union_of_disjoint hC_disj_D]
              exact Finset.card_le_card (Finset.union_subset hC_sub hD_sub_AB)
            -- `D` is strictly contained in `(a₀ + b₀) +ᵥ Hfin`.
            have hD_lt_H : D.card < Hfin.card := by
              have hne : D ≠ (a₀ + b₀) +ᵥ Hfin := by
                intro heq
                rw [← heq] at hcoset_not_sub
                exact hcoset_not_sub hD_sub_AB
              have hss : D ⊂ (a₀ + b₀) +ᵥ Hfin := ssubset_iff_subset_ne.mpr ⟨hXY_coset, hne⟩
              simpa [card_vadd_eq] using Finset.card_lt_card hss
            -- `L ≤ H`.
            have hLH : L ≤ H := by
              intro g hg
              rcases hD_ne with ⟨d, hd⟩
              have hgd : g + d ∈ D := (hg d).mp hd
              have hd_H : d - (a₀ + b₀) ∈ H :=
                (mem_vadd_subgroupFinset_iff hHfin_iff).mp (hXY_coset hd)
              have hgd_H : g + d - (a₀ + b₀) ∈ H :=
                (mem_vadd_subgroupFinset_iff hHfin_iff).mp (hXY_coset hgd)
              have heq : g = (g + d - (a₀ + b₀)) - (d - (a₀ + b₀)) := by abel
              rw [heq]
              exact H.sub_mem hgd_H hd_H
            -- `L < H`, hence `Lfin.card < Hfin.card`.
            have hL_lt_H : Lfin.card < Hfin.card := by
              have hsub : Lfin ⊆ Hfin := fun g hg =>
                (hHfin_iff g).mpr (hLH ((hLfin_iff g).mp hg))
              have hne : Lfin ≠ Hfin := by
                intro heq
                rcases hD_ne with ⟨d, hd⟩
                have hcos_eq : d +ᵥ Hfin = (a₀ + b₀) +ᵥ Hfin :=
                  vadd_subgroupFinset_eq_of_mem hHfin_iff (hXY_coset hd)
                have hcos_sub_D : (a₀ + b₀) +ᵥ Hfin ⊆ D := by
                  rw [← hcos_eq, ← heq]
                  exact vadd_subgroupFinset_subset_of_mem hLfin_iff le_rfl hd
                exact hcoset_not_sub (Finset.Subset.trans hcos_sub_D hD_sub_AB)
              exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            -- `stabSubgroup (C ∪ D) = L`.
            have hCD_ne : (C ∪ D).Nonempty := hC_ne.mono Finset.subset_union_left
            have hstab_CD : stabSubgroup (C ∪ D) = L := by
              ext g
              constructor
              · intro hg
                rw [mem_stabSubgroup_iff_subset]
                intro d hd
                have hgd_mem : g + d ∈ C ∪ D := (hg d).mp (Finset.mem_union_right C hd)
                by_contra hgd_notD
                have hgd_C : g + d ∈ C := by
                  rcases Finset.mem_union.mp hgd_mem with hC | hD
                  · exact hC
                  · exact absurd hD hgd_notD
                apply hcoset_not_sub
                intro y hy
                have hcos_eq : d +ᵥ Hfin = (a₀ + b₀) +ᵥ Hfin :=
                  vadd_subgroupFinset_eq_of_mem hHfin_iff (hXY_coset hd)
                rw [← hcos_eq, mem_vadd_subgroupFinset_iff hHfin_iff] at hy
                have hgy_C : g + y ∈ C := by
                  have heq : g + y = (y - d) + (g + d) := by abel
                  rw [heq]
                  exact (hy (g + d)).mp hgd_C
                have hy_CD : y ∈ C ∪ D := (hg y).mpr (Finset.mem_union_left D hgy_C)
                exact (Finset.union_subset hC_sub hD_sub_AB) hy_CD
              · intro hg
                rw [mem_stabSubgroup_iff_subset]
                intro z hz
                rcases Finset.mem_union.mp hz with hzC | hzD
                · exact Finset.mem_union_left D ((hLH hg z).mp hzC)
                · exact Finset.mem_union_right C ((hg z).mp hzD)
            have hstabFin_CD : stabFinset (C ∪ D) = Lfin := by
              ext g
              rw [mem_stabFinset_iff hCD_ne, hstab_CD, ← hLfin_iff]
            -- Since `|Lfin| < |Hfin|`, `C ∪ D` is not a convergent.
            have hCD_not_conv :
                C.card + D.card + Lfin.card < (A ∩ B').card + ((A ∪ B') + Lfin).card := by
              by_contra hle
              push Not at hle
              have hconv : IsConv (C ∪ D) := by
                refine ⟨hCD_ne, Finset.union_subset hC_sub hD_sub_AB, ?_⟩
                rw [hstabFin_CD, Finset.card_union_of_disjoint hC_disj_D]
                exact hle
              have hmin := hC_min (C ∪ D) hconv
              rw [hstabFin_CD] at hmin
              omega
            -- Apply IH to `(X, Y)`: `D.card < Hfin.card ≤ C.card ≤ (A + B').card`.
            have hH_le_C : Hfin.card ≤ C.card := by
              rcases hC_ne with ⟨c, hc⟩
              simpa [card_vadd_eq] using
                Finset.card_le_card (vadd_subgroupFinset_subset_of_mem hHfin_iff le_rfl hc)
            have hC_le_AB : C.card ≤ (A + B').card := Finset.card_le_card hC_sub
            have hX_le_A : X.card ≤ A.card := Finset.card_le_card hXA
            have hm_XY_lt : D.card + X.card < n := by omega
            have hIH_XY : (X + Lfin).card + (Y + Lfin).card ≤ D.card + Lfin.card :=
              ih (D.card + X.card) hm_XY_lt X Y hXne hYne le_rfl
            have heq1 : ((A ∪ B') + Hfin).card + (X + Lfin).card + (Y + Lfin).card <
                ((A ∪ B') + Lfin).card + Hfin.card := by omega
            -- Divisibility gives `eq2`: `(X + Lfin).card + (Y + Lfin).card + Lfin.card ≤ Hfin.card`.
            have hLsubH : Lfin ⊆ Hfin := fun g hg =>
              (hHfin_iff g).mpr (hLH ((hLfin_iff g).mp hg))
            have hUL_le_UH : ((A ∪ B') + Lfin).card ≤ ((A ∪ B') + Hfin).card :=
              Finset.card_le_card (Finset.add_subset_add_left hLsubH)
            have hXL_YL_lt : (X + Lfin).card + (Y + Lfin).card < Hfin.card := by omega
            have hXL_YL_L_le : (X + Lfin).card + (Y + Lfin).card + Lfin.card ≤ Hfin.card :=
              add_lt_of_dvd (card_subgroupFinset_dvd_card_add hLfin_iff X)
                (card_subgroupFinset_dvd_card_add hLfin_iff Y)
                (card_subgroupFinset_dvd_of_le hLfin_iff hHfin_iff hLH)
                hXL_YL_lt
            have hX_le_XL : X.card ≤ (X + Lfin).card :=
              Finset.card_le_card (subset_add_subgroupFinset X hLfin_iff)
            have hY_le_YL : Y.card ≤ (Y + Lfin).card :=
              Finset.card_le_card (subset_add_subgroupFinset Y hLfin_iff)
            exact ⟨hLH, heq1, by omega, by omega, hCD_card⟩
          -- Apply `hstep` to `(A₁, B₁)`.
          set L₁ : AddSubgroup G := stabSubgroup (A₁ + B₁)
          set L₁fin : Finset G := stabFinset (A₁ + B₁)
          have hL₁_iff : ∀ g, g ∈ L₁fin ↔ g ∈ L₁ := fun _ => mem_stabFinset_iff (hA₁_ne.add hB₁_ne)
          obtain ⟨hL₁H, heq1_1, heq2_1, hih_1, hCD_1⟩ :=
            hstep A₁ B₁ Finset.inter_subset_left Finset.inter_subset_left hA₁_ne hB₁_ne hA₁B₁_coset
          change ((A ∪ B') + Hfin).card + (A₁ + L₁fin).card + (B₁ + L₁fin).card <
            ((A ∪ B') + L₁fin).card + Hfin.card at heq1_1
          -- General coset lower bound for `((A ∪ B') + Hfin) \ ((A ∪ B') + L₁fin)`:
          have hcoset_lb : ∀ x ∈ A ∪ B',
              Hfin.card + ((A ∪ B') + L₁fin).card ≤
                ((A ∪ B') + Hfin).card + (((A ∪ B') ∩ (x +ᵥ Hfin)) + L₁fin).card := by
            intro x hx
            set Kx : Finset G := x +ᵥ Hfin
            set U₁ : Finset G := (A ∪ B') + L₁fin
            set E : Finset G := Kx \ U₁
            have hL₁subH : L₁fin ⊆ Hfin := fun g hg =>
              (hHfin_iff g).mpr (hL₁H ((hL₁_iff g).mp hg))
            have hU₁_sub : U₁ ⊆ (A ∪ B') + Hfin := Finset.add_subset_add_left hL₁subH
            have hKx_sub : Kx ⊆ (A ∪ B') + Hfin := vadd_subgroupFinset_subset_add hx
            have hE_disj : Disjoint E U₁ := Finset.sdiff_disjoint
            have hEU₁_le : E.card + U₁.card ≤ ((A ∪ B') + Hfin).card := by
              rw [← Finset.card_union_of_disjoint hE_disj]
              exact Finset.card_le_card (Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hKx_sub) hU₁_sub)
            have hKx_part : E.card + (Kx ∩ U₁).card = Hfin.card := by
              have hdisj : Disjoint E (Kx ∩ U₁) :=
                Disjoint.mono_right Finset.inter_subset_right Finset.sdiff_disjoint
              have hunion : E ∪ (Kx ∩ U₁) = Kx := by
                ext z
                simp only [E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                tauto
              rw [← Finset.card_union_of_disjoint hdisj, hunion, card_vadd_eq]
            have hinter_eq : Kx ∩ U₁ = ((A ∪ B') ∩ Kx) + L₁fin :=
              vadd_inter_add_subgroupFinset hL₁_iff hHfin_iff hL₁H x (A ∪ B')
            rw [hinter_eq] at hKx_part
            omega
          -- Rule out `B₂ = ∅`.
          have hB₂_ne : B₂.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hlb := hcoset_lb a₀ (Finset.mem_union_left B' ha₀)
            have hinter : (A ∪ B') ∩ (a₀ +ᵥ Hfin) = A₁ := by
              rw [Finset.union_inter_distrib_right]
              change A₁ ∪ B₂ = A₁
              rw [hempty, Finset.union_empty]
            rw [hinter] at hlb
            omega
          -- Rule out `A₂ = ∅`.
          have hA₂_ne : A₂.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hlb := hcoset_lb b₀ (Finset.mem_union_right A hb₀)
            have hinter : (A ∪ B') ∩ (b₀ +ᵥ Hfin) = B₁ := by
              rw [Finset.union_inter_distrib_right]
              change A₂ ∪ B₁ = B₁
              rw [hempty, Finset.empty_union]
            rw [hinter] at hlb
            omega
          -- Rule out `a₀ +ᵥ Hfin = b₀ +ᵥ Hfin`, establishing disjointness.
          have hcoset_disj : Disjoint (a₀ +ᵥ Hfin) (b₀ +ᵥ Hfin) := by
            rcases vadd_subgroupFinset_eq_or_disjoint hHfin_iff a₀ b₀ with heq | hdisj
            · exfalso
              have hlb := hcoset_lb a₀ (Finset.mem_union_left B' ha₀)
              have hB₂_eq : B₂ = B₁ := by
                change B' ∩ (a₀ +ᵥ Hfin) = B' ∩ (b₀ +ᵥ Hfin)
                rw [heq]
              have hinter : ((A ∪ B') ∩ (a₀ +ᵥ Hfin)) + L₁fin = (A₁ + L₁fin) ∪ (B₁ + L₁fin) := by
                rw [Finset.union_inter_distrib_right]
                change (A₁ ∪ B₂) + L₁fin = (A₁ + L₁fin) ∪ (B₁ + L₁fin)
                rw [hB₂_eq, Finset.union_add]
              rw [hinter] at hlb
              have hcard_le := Finset.card_union_le (A₁ + L₁fin) (B₁ + L₁fin)
              omega
            · exact hdisj
          -- Apply `hstep` to `(A₂, B₂)`.
          obtain ⟨_, _, heq2_2, hih_2, hCD_2⟩ :=
            hstep A₂ B₂ Finset.inter_subset_left Finset.inter_subset_left hA₂_ne hB₂_ne hA₂B₂_coset
          -- Define `S` and `T` and derive the final contradiction.
          set S : Finset G := (a₀ +ᵥ Hfin) \ (A₁ ∪ B₂)
          set T : Finset G := (b₀ +ᵥ Hfin) \ (A₂ ∪ B₁)
          have hS_sub : S ⊆ (A ∪ B') + Hfin :=
            Finset.Subset.trans Finset.sdiff_subset
              (vadd_subgroupFinset_subset_add (Finset.mem_union_left B' ha₀))
          have hT_sub : T ⊆ (A ∪ B') + Hfin :=
            Finset.Subset.trans Finset.sdiff_subset
              (vadd_subgroupFinset_subset_add (Finset.mem_union_right A hb₀))
          have hU_sub : A ∪ B' ⊆ (A ∪ B') + Hfin :=
            subset_add_subgroupFinset (A ∪ B') hHfin_iff
          have hST_disj : Disjoint S T :=
            Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hcoset_disj
          have hSU_disj : Disjoint S (A ∪ B') := by
            rw [Finset.disjoint_left]
            intro x hxS hxU
            rcases Finset.mem_sdiff.mp hxS with ⟨hxcos, hxnot⟩
            apply hxnot
            rcases Finset.mem_union.mp hxU with hxA | hxB'
            · exact Finset.mem_union_left B₂ (Finset.mem_inter.mpr ⟨hxA, hxcos⟩)
            · exact Finset.mem_union_right A₁ (Finset.mem_inter.mpr ⟨hxB', hxcos⟩)
          have hTU_disj : Disjoint T (A ∪ B') := by
            rw [Finset.disjoint_left]
            intro x hxT hxU
            rcases Finset.mem_sdiff.mp hxT with ⟨hxcos, hxnot⟩
            apply hxnot
            rcases Finset.mem_union.mp hxU with hxA | hxB'
            · exact Finset.mem_union_left B₁ (Finset.mem_inter.mpr ⟨hxA, hxcos⟩)
            · exact Finset.mem_union_right A₂ (Finset.mem_inter.mpr ⟨hxB', hxcos⟩)
          have hSTU_le : S.card + T.card + (A ∪ B').card ≤ ((A ∪ B') + Hfin).card := by
            have hdisj1 : Disjoint (S ∪ T) (A ∪ B') :=
              Finset.disjoint_union_left.mpr ⟨hSU_disj, hTU_disj⟩
            have hsub : (S ∪ T) ∪ (A ∪ B') ⊆ (A ∪ B') + Hfin :=
              Finset.union_subset (Finset.union_subset hS_sub hT_sub) hU_sub
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_union_of_disjoint hdisj1,
                 Finset.card_union_of_disjoint hST_disj] at hle
          have hcov_a : Hfin.card ≤ S.card + A₁.card + B₂.card := by
            have hsub : a₀ +ᵥ Hfin ⊆ S ∪ (A₁ ∪ B₂) := by
              intro x hx
              by_cases hmem : x ∈ A₁ ∪ B₂
              · exact Finset.mem_union_right S hmem
              · exact Finset.mem_union_left (A₁ ∪ B₂) (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
            have h1 : (a₀ +ᵥ Hfin).card ≤ (S ∪ (A₁ ∪ B₂)).card := Finset.card_le_card hsub
            rw [card_vadd_eq] at h1
            have h2 := Finset.card_union_le S (A₁ ∪ B₂)
            have h3 := Finset.card_union_le A₁ B₂
            omega
          have hcov_b : Hfin.card ≤ T.card + A₂.card + B₁.card := by
            have hsub : b₀ +ᵥ Hfin ⊆ T ∪ (A₂ ∪ B₁) := by
              intro x hx
              by_cases hmem : x ∈ A₂ ∪ B₁
              · exact Finset.mem_union_right T hmem
              · exact Finset.mem_union_left (A₂ ∪ B₁) (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
            have h1 : (b₀ +ᵥ Hfin).card ≤ (T ∪ (A₂ ∪ B₁)).card := Finset.card_le_card hsub
            rw [card_vadd_eq] at h1
            have h2 := Finset.card_union_le T (A₂ ∪ B₁)
            have h3 := Finset.card_union_le A₂ B₁
            omega
          -- Combining eq2 (i=1,2), eq3 (i=1,2), hcov_a, hcov_b yields an immediate contradiction!
          omega

/-! ### Section 3: Main Public Theorems -/

/-- **Kneser's Addition Theorem (1955)**:
For any nonempty finite subsets `A, B` of an additive abelian group `G`, let `H` be the
stabilizer subgroup of `A + B` and `Hfin` its finite set representation. Then
`|A + Hfin| + |B + Hfin| ≤ |A + B| + |Hfin|`. -/
theorem kneser_addition_theorem
    {G : Type u} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (H : AddSubgroup G) (Hfin : Finset G),
      (∀ h, h ∈ H ↔ ∀ z, z ∈ A + B ↔ h + z ∈ A + B) ∧
      (∀ z, z ∈ Hfin ↔ z ∈ H) ∧
      (A + Hfin).card + (B + Hfin).card ≤ (A + B).card + Hfin.card := by
  refine ⟨stabSubgroup (A + B), stabFinset (A + B), fun _ => Iff.rfl,
    fun _ => mem_stabFinset_iff (hA.add hB), ?_⟩
  exact kneser_ind ((A + B).card + A.card) A B hA hB le_rfl

/-- **Finite Cyclic Specialization of Kneser's Addition Theorem**:
Unconditionally discharges `FiniteCyclicKneserProp` on `ZMod M` for every `M` with `[NeZero M]`. -/
theorem finiteCyclicKneser_proved :
    ∀ (M : ℕ) [NeZero M] (X Y : Finset (ZMod M)), X.Nonempty → Y.Nonempty →
      ∃ H : AddSubgroup (ZMod M),
        (∀ h ∈ H, ∀ z : ZMod M, z ∈ X + Y ↔ h + z ∈ X + Y) ∧
        ∃ Hfin : Finset (ZMod M), (∀ z, z ∈ Hfin ↔ z ∈ H) ∧
          (X + Hfin).card + (Y + Hfin).card ≤ (X + Y).card + Hfin.card := by
  intro M _ X Y hX hY
  obtain ⟨H, Hfin, hHstab, hHfin, hcard⟩ := kneser_addition_theorem X Y hX hY
  exact ⟨H, fun h hh => (hHstab h).mp hh, Hfin, hHfin, hcard⟩

end CharpSumProduct.Kneser
