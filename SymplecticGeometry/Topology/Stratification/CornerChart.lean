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
* `SymplecticGeometry.isCornerChartedOn_support`: the orthant model, the support of the first
  component on `(ι → ℝ≥0) × ℝᴺ` for finite `ι`, is corner charted in dimension `Nat.card ι + N`;
  at a point with support `s`, the chart uses all the covers `insert i s`, `i ∉ s`.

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

/-- **The orthant model.** For a finite type `ι`, the map that sends a point of
`(ι → ℝ≥0) × ℝᴺ` to the support of its first component, with values in `Set ι` ordered by
inclusion, is corner charted on the whole space in dimension `Nat.card ι + N`. At a point whose
first component has support `s`, the covers of `s` are the sets `insert i s` with `i ∉ s`; the
chart keeps the coordinates off `s`, indexed by these covers, and sends the coordinates in `s`,
which are positive near the point, into the Euclidean factor through the coercion `ℝ≥0 → ℝ`,
which then has dimension `Nat.card s + N`. -/
theorem isCornerChartedOn_support (ι : Type u) [Finite ι] (N : ℕ) :
    IsCornerChartedOn (fun y : (ι → ℝ≥0) × EuclideanSpace ℝ (Fin N) ↦ Function.support y.1)
      univ (Nat.card ι + N) := by
  classical
  intro x _
  set s := Function.support x.1
  have hφ : Function.Bijective
      fun i : {i // i ∉ s} ↦
        (⟨insert i.val s, covBy_insert i.property⟩ : {t : Set ι // s ⋖ t}) := by
    refine ⟨fun i j h ↦ Subtype.ext ?_, fun t ↦ ?_⟩
    · have h' : insert i.val s = insert j.val s := congrArg Subtype.val h
      have hi : i.val ∈ insert j.val s := h' ▸ mem_insert _ _
      exact (mem_insert_iff.1 hi).resolve_right i.property
    · obtain ⟨i, hi, ht⟩ := t.property.exists_set_insert
      exact ⟨⟨i, hi⟩, Subtype.ext ht⟩
  set φ := Equiv.ofBijective _ hφ
  let e₁ := (Homeomorph.piEquivPiSubtypeProd (· ∈ s) fun _ ↦ ℝ≥0).prodCongr
    (Homeomorph.refl (EuclideanSpace ℝ (Fin N)))
  let e₂ := ((OpenPartialHomeomorph.pi fun _ : {i // i ∈ s} ↦
    NNReal.coeOpenPartialHomeomorph).prod
      (OpenPartialHomeomorph.refl ({i // i ∉ s} → ℝ≥0))).prod
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin N)))
  let e₃ := ((Homeomorph.prodComm ({i // i ∈ s} → ℝ) ({i // i ∉ s} → ℝ≥0)).prodCongr
      (Homeomorph.refl (EuclideanSpace ℝ (Fin N)))).trans
    ((Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ≥0) φ).prodCongr
        (((Homeomorph.refl _).prodCongr (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph).trans
          (Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
            ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (Finite.equivFin _)).trans
              (EuclideanSpace.equiv _ ℝ).toHomeomorph.symm)))))
  let e := e₁.toOpenPartialHomeomorph.trans (e₂.trans e₃.toOpenPartialHomeomorph)
  have hsource : e.source = {y | ∀ i ∈ s, 0 < y.1 i} := by
    ext y
    simp [e, e₁, e₂]
  have happly (y : (ι → ℝ≥0) × EuclideanSpace ℝ (Fin N)) (i : {i // i ∉ s}) :
      (e y).1 (φ i) = y.1 i := by
    simp [e, e₁, e₂, e₃]
  have hval (i : {i // i ∉ s}) : (φ i).val = insert i.val s := by
    simp [φ]
  refine ⟨Finite.of_equiv _ φ, Nat.card ({i // i ∈ s} ⊕ Fin N), ?_, e, ?_, subset_univ _,
    fun y hy ↦ ?_⟩
  · have hc := Nat.card_congr (Equiv.sumCompl (· ∈ s))
    rw [Nat.card_sum] at hc
    rw [← Nat.card_congr φ, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]
    omega
  · rw [hsource]
    exact fun i hi ↦ pos_iff_ne_zero.2 hi
  rw [hsource] at hy
  refine ⟨fun i hi ↦ (hy i hi).ne', fun u hsu ↦ ?_⟩
  rw [← φ.forall_congr_right]
  simp only [Function.mem_support, happly, hval]
  refine ⟨fun h i hi ↦ insert_subset (h hi) hsu, fun h j hj ↦ ?_⟩
  by_cases hjs : j ∈ s
  · exact hsu hjs
  · exact insert_subset_iff.1 (h ⟨j, hjs⟩ hj) |>.1

end SymplecticGeometry

end
