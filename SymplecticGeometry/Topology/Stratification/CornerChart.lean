/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import SymplecticGeometry.Topology.Instances.NNReal.Lemmas
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.Homeomorph.Prod

/-!
# Corner charts that read the strata off the positive coordinates

For a map `τ : Y → S` from a topological space to a preorder, `IsCornerChartedOn τ U n` says that
near every point `x` of `U` the space is modelled on an open subset of the corner
`(G → ℝ≥0) × ℝⁿ⁻ᵏ`, where `G` is the finite type of the elements of `S` that cover `τ x` and
`k` is its cardinality, through a chart in which `τ y` is the least element above `τ x` that lies
above every cover at which the chart gives `y` a positive coordinate. The model is the
stratification of the orthant `ι → ℝ≥0` by the support of a point, which Tau Ceti shows to be
cell-like (`TauCeti.isCellLike_support_pi_nnreal`). This is the local model of the regular locus
of an implicit atlas near a stratum of codimension `k` in [Pardon2016], where `k` faces meet as
the coordinate hyperplanes of a corner.

The predicate is not Tau Ceti's `TauCeti.IsCornerChartAt`, which says that a map is `C¹` in a
chart onto a corner ball `TauCeti.cornerBall`; here nothing is smooth, and the chart is asked to
carry the stratification `τ` to the one of the corner by supports.

## Main definitions and results

* `SymplecticGeometry.IsCornerChartedOn`: the predicate, with `isCornerChartedOn_def`.
* `SymplecticGeometry.IsCornerChartedOn.isOpen`: a set on which a map is corner charted is open.
* `SymplecticGeometry.IsCornerChartedOn.mono`: it passes to open subsets of `U`.
* `SymplecticGeometry.isCornerChartedOn_iUnion`: it passes to unions.
* `SymplecticGeometry.isCornerChartedOn_const`: a constant map on `ℝⁿ` is corner charted on the
  whole space, with no covers.
* `SymplecticGeometry.isCornerChartedOn_ne_zero`: the half-line `ℝ≥0`, stratified in `Prop` by
  whether a point is nonzero, is corner charted in dimension one; at the origin the chart uses
  the cover.
* `SymplecticGeometry.IsCornerChartedOn.congr`: the predicate depends only on the values of the
  map on `U`.
* `SymplecticGeometry.IsCornerChartedOn.comp_openPartialHomeomorph`: it pulls back along open
  partial homeomorphisms.
* `SymplecticGeometry.IsCornerChartedOn.comp_isOpenEmbedding`,
  `SymplecticGeometry.isCornerChartedOn_comp_homeomorph_iff` and
  `SymplecticGeometry.IsCornerChartedOn.image_of_isOpenEmbedding`: the predicate pulls back along
  open embeddings and homeomorphisms, and pushes forward along open embeddings.
* `SymplecticGeometry.IsCornerChartedOn.restrictPreimage_Iic`: the restriction to a closed
  stratum `τ ⁻¹' Iic s`, stratified by `Iic s`, is corner charted, in the dimension lowered by the
  number of covers that do not lie below `s` where that number is the same at every point. Its
  charts restrict those of `τ` to the face of the corner where the coordinates of those covers
  vanish; that the covers of a point in `Iic s` are its covers in `S` below `s` is Tau Ceti's
  `Set.OrdConnected.coe_covBy_coe`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §4.2 and §7
-/

public section

open Set NNReal

universe u

namespace SymplecticGeometry

variable {Y S : Type*} [TopologicalSpace Y] [Preorder S]

/-- A map `τ : Y → S` to a preorder is *corner charted* on `U` in dimension `n` if, for every
`x ∈ U`, the type `G` of the elements of `S` that cover `τ x` is finite and there are `N` with
`Nat.card G + N = n` and an open partial homeomorphism `e` from `Y` to `(G → ℝ≥0) × ℝᴺ` whose
source contains `x` and lies in `U`, such that for every `y` in the source, `τ x ≤ τ y`, and an
element `u ≥ τ x` lies above `τ y` exactly when it lies above every cover `g` at which `e y` has a
positive coordinate. So `τ y` is the least element above `τ x` that lies above those covers, and
`τ x` itself where `e y` has no positive coordinate. -/
def IsCornerChartedOn (τ : Y → S) (U : Set Y) (n : ℕ) : Prop :=
  ∀ x ∈ U, Finite {u : S // τ x ⋖ u} ∧ ∃ N : ℕ, Nat.card {u : S // τ x ⋖ u} + N = n ∧
    ∃ e : OpenPartialHomeomorph Y (({u : S // τ x ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N)),
      x ∈ e.source ∧ e.source ⊆ U ∧ ∀ y ∈ e.source, τ x ≤ τ y ∧
        ∀ u, τ x ≤ u → (τ y ≤ u ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ u)

/-- The body of `IsCornerChartedOn`. -/
theorem isCornerChartedOn_def (τ : Y → S) (U : Set Y) (n : ℕ) :
    IsCornerChartedOn τ U n ↔
      ∀ x ∈ U, Finite {u : S // τ x ⋖ u} ∧ ∃ N : ℕ, Nat.card {u : S // τ x ⋖ u} + N = n ∧
        ∃ e : OpenPartialHomeomorph Y (({u : S // τ x ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N)),
          x ∈ e.source ∧ e.source ⊆ U ∧ ∀ y ∈ e.source, τ x ≤ τ y ∧
            ∀ u, τ x ≤ u → (τ y ≤ u ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ u) :=
  Iff.rfl

/-- A map corner charted on `U` is corner charted on every open subset of `U`: restrict each
chart to that subset. -/
theorem IsCornerChartedOn.mono {τ : Y → S} {U V : Set Y} {n : ℕ} (h : IsCornerChartedOn τ U n)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsCornerChartedOn τ V n := by
  intro x hx
  obtain ⟨hfin, N, hN, e, hxe, -, he⟩ := h x (hVU hx)
  refine ⟨hfin, N, hN, e.restrOpen V hV, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxe, hx⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  · rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact he y hy.1

/-- A set on which a map is corner charted is open: each of its points lies in the source of a
chart, which is open and contained in the set. -/
theorem IsCornerChartedOn.isOpen {τ : Y → S} {U : Set Y} {n : ℕ} (h : IsCornerChartedOn τ U n) :
    IsOpen U :=
  isOpen_iff_forall_mem_open.2 fun x hx ↦
    let ⟨_, _, _, e, hxe, heU, _⟩ := h x hx
    ⟨e.source, heU, e.open_source, hxe⟩

/-- A map corner charted on each of a family of sets is corner charted on their union: a chart
at a point of one of them has its source in the union. -/
theorem isCornerChartedOn_iUnion {ι : Sort*} {τ : Y → S} {U : ι → Set Y} {n : ℕ}
    (h : ∀ i, IsCornerChartedOn τ (U i) n) : IsCornerChartedOn τ (⋃ i, U i) n := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h i x hi
  exact ⟨hfin, N, hN, e, hxe, heU.trans (subset_iUnion U i), he⟩

/-- A constant map to `PUnit` on `ℝⁿ` is corner charted on the whole space in dimension `n`: its
value is covered by nothing, and the chart is the identity, read in `(∅ → ℝ≥0) × ℝⁿ`. -/
theorem isCornerChartedOn_const (n : ℕ) :
    IsCornerChartedOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ PUnit.unit.{u + 1}) univ n := by
  intro x _
  have : IsEmpty {v : PUnit.{u + 1} // PUnit.unit ⋖ v} :=
    ⟨fun v ↦ v.prop.lt.ne (Subsingleton.elim _ _)⟩
  refine ⟨inferInstance, n, by simp,
    (Homeomorph.uniqueProd _ _).symm.toOpenPartialHomeomorph, by simp, subset_univ _,
    fun y _ ↦ ⟨le_rfl, fun v _ ↦ ?_⟩⟩
  exact iff_of_true le_rfl fun g _ ↦ isEmptyElim g

/-- **The half-line.** The half-line `ℝ≥0`, stratified in `Prop` by whether a point is nonzero, is
corner charted on the whole space in dimension one. At the origin the stratum `False` has the
one cover `True`, and the chart is the identity onto `{True} → ℝ≥0`, in which a point lies in the
stratum `True` exactly when its coordinate is positive; at a positive point there is no cover,
and the chart is `NNReal.coeOpenPartialHomeomorph`, the inclusion of the positive reals into
`ℝ`. -/
theorem isCornerChartedOn_ne_zero : IsCornerChartedOn (fun y : ℝ≥0 ↦ y ≠ 0) univ 1 := by
  intro x _
  by_cases hx : x = 0
  · subst hx
    have hG (u : Prop) : ((0 : ℝ≥0) ≠ 0) ⋖ u ↔ u := by
      rw [show ((0 : ℝ≥0) ≠ 0) = ⊥ by simp, bot_covBy_iff, isAtom_iff_eq_top]
      simp
    have : Unique {u : Prop // ((0 : ℝ≥0) ≠ 0) ⋖ u} :=
      { default := ⟨True, (hG True).2 trivial⟩
        uniq := fun u ↦ Subtype.ext (eq_true ((hG u.val).1 u.prop)) }
    refine ⟨inferInstance, 0, by rw [Nat.card_unique],
      ((Homeomorph.funUnique _ ℝ≥0).symm.trans
        (Homeomorph.prodUnique _ (EuclideanSpace ℝ (Fin 0))).symm).toOpenPartialHomeomorph,
      by simp, subset_univ _, fun y _ ↦ ⟨fun h ↦ (h rfl).elim, fun u _ ↦ ?_⟩⟩
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.trans_apply,
      Homeomorph.prodUnique_symm_apply_fst,
      Homeomorph.funUnique_symm_apply, Function.mem_support, le_Prop_eq]
    refine ⟨fun h g hg _ ↦ h ?_, fun h hy ↦ h default ?_ ((hG _).1 (Subtype.prop _))⟩
    · rwa [Subsingleton.elim g default, uniqueElim_default] at hg
    · rwa [uniqueElim_default]
  · -- The stratum `x ≠ 0` is `True`, which nothing covers.
    have : IsEmpty {u : Prop // (x ≠ 0) ⋖ u} := ⟨fun u ↦ u.prop.lt.not_ge fun _ ↦ hx⟩
    have hsource : (NNReal.coeOpenPartialHomeomorph.trans (Homeomorph.toOpenPartialHomeomorph
        ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
          ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm.trans
            (Homeomorph.uniqueProd ({u : Prop // (x ≠ 0) ⋖ u} → ℝ≥0) _).symm)))).source =
        Ioi (0 : ℝ≥0) := by
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ, NNReal.coeOpenPartialHomeomorph_source]
    refine ⟨inferInstance, 1, by simp, _, by rw [hsource]; exact mem_Ioi.2 (pos_iff_ne_zero.2 hx),
      subset_univ _, fun y hy ↦ ⟨fun _ ↦ ?_, fun u hu ↦ ?_⟩⟩
    · rw [hsource] at hy
      exact (mem_Ioi.1 hy).ne'
    exact iff_of_true (fun _ ↦ hu hx) fun g _ ↦ isEmptyElim g

/-- **Congruence.** Being corner charted on `U` depends only on the values of `τ` on `U`: if `τ`
is corner charted on `U` and `τ'` agrees with `τ` on `U`, then `τ'` is corner charted on `U` in
the same dimension, with the same charts. -/
theorem IsCornerChartedOn.congr {τ τ' : Y → S} {U : Set Y} {n : ℕ} (h : IsCornerChartedOn τ U n)
    (hτ : EqOn τ τ' U) : IsCornerChartedOn τ' U n := by
  intro x hx
  rw [← hτ hx]
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h x hx
  exact ⟨hfin, N, hN, e, hxe, heU, fun y hy ↦ hτ (heU hy) ▸ he y hy⟩

section Transport

variable {Y' : Type*} [TopologicalSpace Y']

/-- **Pull-back along an open partial homeomorphism.** If `τ` is corner charted on `U` and
`φ : Y' → Y` is an open partial homeomorphism, then `τ ∘ φ` is corner charted on
`φ.source ∩ φ ⁻¹' U` in the same dimension: a chart `e` of `Y` at `φ x` gives the chart
`φ.trans e` of `Y'` at `x`. -/
theorem IsCornerChartedOn.comp_openPartialHomeomorph {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n) (φ : OpenPartialHomeomorph Y' Y) :
    IsCornerChartedOn (τ ∘ φ) (φ.source ∩ φ ⁻¹' U) n := by
  rintro x ⟨hxφ, hx⟩
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h (φ x) hx
  refine ⟨hfin, N, hN, φ.trans e, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hxφ, hxe⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_inter_right _ (preimage_mono heU)
  · rw [OpenPartialHomeomorph.trans_source] at hy
    rw [OpenPartialHomeomorph.coe_trans]
    exact he (φ y) hy.2

/-- **Pull-back along an open embedding.** If `f : Y' → Y` is an open embedding and `τ` is corner
charted on `U`, then `τ ∘ f` is corner charted on `f ⁻¹' U` in the same dimension: a chart `e` of
`Y` at `f x` gives the chart of `Y'` at `x` obtained by composing `e` with `f`, read as an open
partial homeomorphism onto the open set `range f`. -/
theorem IsCornerChartedOn.comp_isOpenEmbedding {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n) {f : Y' → Y} (hf : Topology.IsOpenEmbedding f) :
    IsCornerChartedOn (τ ∘ f) (f ⁻¹' U) n := by
  rcases isEmpty_or_nonempty Y' with hY' | hY'
  · exact fun x ↦ isEmptyElim x
  · simpa using h.comp_openPartialHomeomorph (hf.toOpenPartialHomeomorph f)

/-- **Pull-back along a homeomorphism.** For a homeomorphism `h : Y' ≃ₜ Y`, the map `τ ∘ h` is
corner charted on `h ⁻¹' U` exactly when `τ` is corner charted on `U`, in the same dimension. -/
theorem isCornerChartedOn_comp_homeomorph_iff {τ : Y → S} {U : Set Y} {n : ℕ} (h : Y' ≃ₜ Y) :
    IsCornerChartedOn (τ ∘ h) (h ⁻¹' U) n ↔ IsCornerChartedOn τ U n := by
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ hτ.comp_isOpenEmbedding h.isOpenEmbedding⟩
  have := hτ.comp_isOpenEmbedding h.symm.isOpenEmbedding
  rwa [Function.comp_assoc, h.self_comp_symm, Function.comp_id, ← preimage_comp,
    h.self_comp_symm, preimage_id] at this

/-- **Push-forward along an open embedding.** If `f : Y' → Y` is an open embedding, `τ` is corner
charted on `U` and `τ'` agrees with `τ` along `f` on `U`, then `τ'` is corner charted on `f '' U`
in the same dimension: a chart `e` of `Y'` at `x` gives the chart `e.liftOpenEmbedding hf` of `Y`
at `f x`, which is `e` read through the inverse of `f` on `range f`. -/
theorem IsCornerChartedOn.image_of_isOpenEmbedding {τ : Y' → S} {τ' : Y → S} {U : Set Y'}
    {n : ℕ} (h : IsCornerChartedOn τ U n) {f : Y' → Y} (hf : Topology.IsOpenEmbedding f)
    (hτ : EqOn (τ' ∘ f) τ U) : IsCornerChartedOn τ' (f '' U) n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := (h.congr hτ.symm) x hx
  refine ⟨hfin, N, hN, e.liftOpenEmbedding hf, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    exact mem_image_of_mem f hxe
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    exact image_mono heU
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    rintro _ ⟨z, hz, rfl⟩
    rw [e.liftOpenEmbedding_apply hf]
    exact he z hz

end Transport

section RestrictPreimageIic

variable {s : S}

/-- The coordinates of a point of the corner `{u : S // b ⋖ u} → ℝ≥0` at the covers of `b` that
lie below `s`, indexed by the covers of `a` in `Iic s`, for `a : Iic s` over `b`. -/
private def faceRestrict (a : Iic s) (b : S) (ha : (a : S) = b) (z : {u : S // b ⋖ u} → ℝ≥0) :
    {u : Iic s // a ⋖ u} → ℝ≥0 :=
  fun g ↦ z ⟨g.val, ha ▸ OrdConnected.coe_covBy_coe.2 g.prop⟩

open Classical in
/-- The inverse of `faceRestrict` on the face of the corner where the coordinates of the covers of
`b` that do not lie below `s` vanish: it sets those coordinates to zero. -/
private noncomputable def faceExtend (a : Iic s) (b : S) (ha : (a : S) = b)
    (z : {u : Iic s // a ⋖ u} → ℝ≥0) : {u : S // b ⋖ u} → ℝ≥0 :=
  fun g ↦ if h : g.val ≤ s then
    z ⟨⟨g.val, h⟩, OrdConnected.coe_covBy_coe.1 (ha ▸ g.prop : (a : S) ⋖ g.val)⟩ else 0

variable {a : Iic s} {b : S} (ha : (a : S) = b)
include ha

private theorem continuous_faceRestrict : Continuous (faceRestrict a b ha) :=
  continuous_pi fun _ ↦ continuous_apply _

private theorem continuous_faceExtend : Continuous (faceExtend a b ha) :=
  continuous_pi fun g ↦ by
    unfold faceExtend
    split_ifs
    exacts [continuous_apply _, continuous_const]

private theorem faceRestrict_faceExtend (z : {u : Iic s // a ⋖ u} → ℝ≥0) :
    faceRestrict a b ha (faceExtend a b ha z) = z :=
  funext fun g ↦ by simp [faceRestrict, faceExtend, mem_Iic.1 g.val.prop]

private theorem le_of_mem_support_faceExtend {z : {u : Iic s // a ⋖ u} → ℝ≥0}
    {g : {u : S // b ⋖ u}} (hg : g ∈ Function.support (faceExtend a b ha z)) : g.val ≤ s := by
  by_contra h
  exact hg (by simp [faceExtend, h])

private theorem faceExtend_faceRestrict {z : {u : S // b ⋖ u} → ℝ≥0}
    (hz : ∀ g ∈ Function.support z, g.val ≤ s) : faceExtend a b ha (faceRestrict a b ha z) = z := by
  funext g
  by_cases h : g.val ≤ s
  · simp [faceExtend, faceRestrict, h]
  · simp only [faceExtend, h, dite_false]
    exact (Function.notMem_support.1 fun hg ↦ h (hz g hg)).symm

/-- On the face, the covers at which `faceRestrict` has a positive coordinate are those at which
the point of the corner has one. -/
private theorem forall_mem_support_faceRestrict_iff {z : {u : S // b ⋖ u} → ℝ≥0}
    (hz : ∀ g ∈ Function.support z, g.val ≤ s) (u : Iic s) :
    (∀ g ∈ Function.support (faceRestrict a b ha z), g.val ≤ u) ↔
      ∀ g ∈ Function.support z, g.val ≤ u := by
  refine ⟨fun H g hg ↦ ?_, fun H g hg ↦ Subtype.coe_le_coe.1 (H _ hg)⟩
  subst ha
  exact Subtype.coe_le_coe.2 (H ⟨⟨g.val, hz g hg⟩, OrdConnected.coe_covBy_coe.1 g.prop⟩ hg)

/-- The covers of `a` in `Iic s` are those of `b` that lie below `s`, so there are finitely many
when `b` has finitely many covers, and their number is that of the covers of `b` less the number of
those that do not lie below `s`. -/
private theorem finite_and_card_covBy_eq [Finite {u : S // b ⋖ u}] :
    Finite {u : Iic s // a ⋖ u} ∧ Nat.card {u : S // b ⋖ u} =
      Nat.card {u : Iic s // a ⋖ u} + Nat.card {u : S // b ⋖ u ∧ ¬ u ≤ s} := by
  subst ha
  classical
  let f : {u : Iic s // a ⋖ u} ≃ {g : {u : S // (a : S) ⋖ u} // g.val ≤ s} :=
    { toFun := fun g ↦ ⟨⟨g.val.val, OrdConnected.coe_covBy_coe.2 g.prop⟩, g.val.prop⟩
      invFun := fun g ↦ ⟨⟨g.val.val, g.prop⟩, OrdConnected.coe_covBy_coe.1 g.val.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨Finite.of_equiv _ f.symm, ?_⟩
  rw [← Nat.card_congr (Equiv.sumCompl fun g : {u : S // (a : S) ⋖ u} ↦ g.val ≤ s),
    Nat.card_sum, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (¬ · ≤ s)),
    Nat.card_congr f]

omit ha

variable {E : Type*} [TopologicalSpace E] {τ : Y → S}

/-- A chart `e` of `Y` onto an open subset of the corner `({u // b ⋖ u} → ℝ≥0) × E`, in which a
point of the source lies over `Iic s` exactly when its coordinates at the covers of `b` that do not
lie below `s` vanish, restricts to a chart of the subspace `τ ⁻¹' Iic s` onto an open subset of
`({u : Iic s // a ⋖ u} → ℝ≥0) × E`, for `a : Iic s` over `b`. The point `y₀` is the value of the
inverse off the target. -/
private noncomputable def faceChart (ha : (a : S) = b)
    (e : OpenPartialHomeomorph Y (({u : S // b ⋖ u} → ℝ≥0) × E))
    (hface : ∀ y ∈ e.source, τ y ≤ s ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ s)
    (y₀ : τ ⁻¹' Iic s) :
    OpenPartialHomeomorph (τ ⁻¹' Iic s) (({u : Iic s // a ⋖ u} → ℝ≥0) × E) := by
  classical
  -- The inverse of `e` maps the points of the target in the face to points over `Iic s`.
  have hinv (p : ({u : Iic s // a ⋖ u} → ℝ≥0) × E)
      (hp : (faceExtend a b ha p.1, p.2) ∈ e.target) :
      τ (e.symm (faceExtend a b ha p.1, p.2)) ≤ s := by
    refine (hface _ (e.map_target hp)).2 fun g hg ↦ ?_
    rw [e.right_inv hp] at hg
    exact le_of_mem_support_faceExtend ha hg
  -- The coordinates of a point of the source over `Iic s` lie in the face.
  have hmem (y : τ ⁻¹' Iic s) (hy : y.val ∈ e.source) :
      (faceExtend a b ha (faceRestrict a b ha (e y).1), (e y).2) = e y := by
    rw [faceExtend_faceRestrict ha ((hface y hy).1 y.prop)]
  exact
    { toFun := fun y ↦ (faceRestrict a b ha (e y).1, (e y).2)
      invFun := fun p ↦ if hp : τ (e.symm (faceExtend a b ha p.1, p.2)) ≤ s then
        ⟨e.symm (faceExtend a b ha p.1, p.2), hp⟩ else y₀
      source := Subtype.val ⁻¹' e.source
      target := (fun p ↦ (faceExtend a b ha p.1, p.2)) ⁻¹' e.target
      map_source' := fun y hy ↦ by
        simpa [mem_preimage, hmem y hy] using e.map_source hy
      map_target' := fun p hp ↦ by
        simp only [hinv p hp, dite_true, mem_preimage]
        exact e.map_target hp
      left_inv' := fun y hy ↦ by
        have hys : τ y ≤ s := y.prop
        simp only [hmem y hy, e.left_inv hy, hys, dite_true]
      right_inv' := fun p hp ↦ by
        simp only [hinv p hp, dite_true, e.right_inv hp, faceRestrict_faceExtend]
      open_source := e.open_source.preimage continuous_subtypeVal
      open_target := e.open_target.preimage
        (((continuous_faceExtend ha).comp continuous_fst).prodMk continuous_snd)
      continuousOn_toFun := by
        have := e.continuousOn.comp (continuous_subtypeVal (p := (· ∈ τ ⁻¹' Iic s))).continuousOn
          (mapsTo_preimage _ _)
        exact (((continuous_faceRestrict ha).comp continuous_fst).prodMk
          continuous_snd).comp_continuousOn this
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine (e.continuousOn_symm.comp
          (((continuous_faceExtend ha).comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun p hp ↦ hp)).congr fun p hp ↦ ?_
        simp [hinv p hp] }

private theorem faceChart_source (ha : (a : S) = b)
    (e : OpenPartialHomeomorph Y (({u : S // b ⋖ u} → ℝ≥0) × E))
    (hface : ∀ y ∈ e.source, τ y ≤ s ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ s)
    (y₀ : τ ⁻¹' Iic s) : (faceChart ha e hface y₀).source = Subtype.val ⁻¹' e.source :=
  rfl

private theorem faceChart_apply (ha : (a : S) = b)
    (e : OpenPartialHomeomorph Y (({u : S // b ⋖ u} → ℝ≥0) × E))
    (hface : ∀ y ∈ e.source, τ y ≤ s ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ s)
    (y₀ : τ ⁻¹' Iic s) (y : τ ⁻¹' Iic s) :
    faceChart ha e hface y₀ y = (faceRestrict a b ha (e y).1, (e y).2) :=
  rfl

/-- **Restriction to a closed stratum.** If `τ : Y → S` is corner charted on `U` in dimension
`n`, then for `s : S` the map `(Iic s).restrictPreimage τ`, which reads `τ` on the subspace
`τ ⁻¹' Iic s` as a map to `Iic s`, is corner charted on the points of `U` in that subspace, in
dimension `n - k`, provided that at every point `x` of `U` with `τ x ≤ s` exactly `k` of the covers
of `τ x` do not lie below `s`. The covers of `τ x` in `Iic s` are those in `S` that lie below `s`,
and the chart at `x` is the chart of `τ` restricted to the subspace, which lands in the face of the
corner where the coordinates of the other `k` covers vanish.

The hypothesis on `k` is there because `IsCornerChartedOn` asks for one dimension at every point,
while the number of covers of `τ x` that the restriction loses may depend on `x`. Where the strata
above each point form the boolean lattice of its covers, as for a cell-like stratification, `k` is
the codimension of the closed stratum of `s`, and `n - k` its dimension. -/
theorem IsCornerChartedOn.restrictPreimage_Iic {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n) (s : S) {k : ℕ}
    (hk : ∀ x ∈ U, τ x ≤ s → Nat.card {u : S // τ x ⋖ u ∧ ¬ u ≤ s} = k) :
    IsCornerChartedOn ((Iic s).restrictPreimage τ) (Subtype.val ⁻¹' U) (n - k) := by
  rintro ⟨x, hxs⟩ hxU
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h x hxU
  have ha : ((Iic s).restrictPreimage τ ⟨x, hxs⟩ : S) = τ x := by rw [restrictPreimage_mk]
  -- A point of the source lies over `Iic s` exactly when its coordinates vanish off the face.
  have hface (y : Y) (hy : y ∈ e.source) :
      τ y ≤ s ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ s :=
    (he y hy).2 s hxs
  obtain ⟨hfin', hcard⟩ := finite_and_card_covBy_eq ha
  refine ⟨hfin', N, by have := hk x hxU hxs; omega, faceChart ha e hface ⟨x, hxs⟩,
    by rwa [faceChart_source], fun y hy ↦ heU (by rwa [faceChart_source] at hy), fun y hy ↦ ?_⟩
  rw [faceChart_source] at hy
  obtain ⟨y, hys⟩ := y
  have hy' : ((Iic s).restrictPreimage τ ⟨y, hys⟩ : S) = τ y := by rw [restrictPreimage_mk]
  refine ⟨Subtype.coe_le_coe.1 (ha ▸ hy' ▸ (he y hy).1), fun u hu ↦ ?_⟩
  rw [faceChart_apply, forall_mem_support_faceRestrict_iff ha ((hface y hy).1 hys),
    ← Subtype.coe_le_coe, hy', ← (he y hy).2 u (ha ▸ Subtype.coe_le_coe.2 hu)]

end RestrictPreimageIic

end SymplecticGeometry

end
