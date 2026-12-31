/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Topology.Stratification.CellLike
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import SymplecticGeometry.Data.Set.CovBy
import SymplecticGeometry.Order.Interval.Set.CovBy
import SymplecticGeometry.Order.Cover
import SymplecticGeometry.Order.Prod.CovBy
import SymplecticGeometry.Topology.Instances.NNReal.Lemmas
import TauCeti.Geometry.Manifold.Boundary.Corner.Basic
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Stratification.Orthant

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
* `SymplecticGeometry.isCornerChartedOn_of_equiv`: a chart may index its orthant coordinates by
  any finite type with a bijection onto the covers, reading the covers through that bijection.
* `SymplecticGeometry.IsCornerChartedOn.prodMap`: for partial orders, the product of two corner
  charted maps is corner charted on the product of the sets, in the sum of the dimensions.
* `SymplecticGeometry.isCornerChartedOn_const`: a constant map on `ℝⁿ` is corner charted on the
  whole space, with no covers.
* `SymplecticGeometry.isCornerChartedOn_ne_zero`: the half-line `ℝ≥0`, stratified in `Prop` by
  whether a point is nonzero, is corner charted in dimension one; at the origin the chart uses
  the cover.
* `SymplecticGeometry.isCornerChartedOn_support`: the orthant model, the support of the first
  component on `(ι → ℝ≥0) × ℝᴺ` for finite `ι`, is corner charted in dimension `Nat.card ι + N`;
  at a point with support `s`, the chart uses all the covers `insert i s`, `i ∉ s`.
* `SymplecticGeometry.IsCornerChartedOn.congr`: the predicate depends only on the values of the
  map on `U`.
* `SymplecticGeometry.IsCornerChartedOn.orderIso_comp` and
  `SymplecticGeometry.isCornerChartedOn_orderIso_comp_iff`: the predicate is unchanged when the
  poset is replaced by an order isomorphic one, as the change of poset of a cell-like
  stratification of an implicit atlas
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.comap`) needs.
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
  vanish, by Tau Ceti's `OpenPartialHomeomorph.subtypeCoord`; the covers of a point in `Iic s`
  are matched with its covers in `S` below `s` by `Set.OrdConnected.covByEquiv`.
* `SymplecticGeometry.cornerBallToOrthant`, `SymplecticGeometry.range_cornerBallToOrthant` and
  `SymplecticGeometry.isOpenEmbedding_cornerBallToOrthant`: Tau Ceti's corner ball
  `TauCeti.cornerBall ι F δ`, that is `[0, δ)^ι × B(0, δ)`, is an open subset of the orthant model
  `(ι → ℝ≥0) × F`.
* `SymplecticGeometry.exists_openPartialHomeomorph_orthant_of_homeomorph_cornerBall`: a
  homeomorphism from an open set onto a corner ball, such as
  `TauCeti.exists_homeomorph_cornerBall_of_injOn` gives, is a chart onto the orthant model.
* `SymplecticGeometry.exists_cornerChart_of_homeomorph_cornerBall` and
  `SymplecticGeometry.isCornerChartedOn_of_homeomorph_cornerBall`: such a chart, through which
  `τ` reads the strata off the positive coordinates, is a chart as `IsCornerChartedOn` asks.
* `SymplecticGeometry.IsCornerChartedOn.isCellLikeOn`: a corner charted map is cell-like
  (`TauCeti.IsCellLikeOn`), with the dimension of a stratum `n` minus its number of covers, when
  at each point the elements above its stratum form the boolean lattice of sets of its covers.
  The charts carry the closed strata to the faces of the orthant, so this follows from
  `TauCeti.isCellLike_support_pi_nnreal` through Tau Ceti's
  `TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_prod`. The covers are counted by
  `OrderIso.natCard_covBy_add_ncard`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §4.2, §6.1 and §7
-/

public section

open Set NNReal

universe u v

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

/-- **Charts indexed by an equivalent type.** A map `τ : Y → S` is corner charted on `U` in
dimension `n` if at every `x ∈ U` there are a finite type `G` with a bijection `φ` onto the covers
of `τ x`, an `N` with `Nat.card G + N = n`, and an open partial homeomorphism `c` from `Y` to
`(G → ℝ≥0) × ℝᴺ` whose source contains `x` and lies in `U`, such that for every `y` in the source,
`τ x ≤ τ y`, and an element `u ≥ τ x` lies above `τ y` exactly when it lies above `φ g` for every
`g` at which `c y` has a positive coordinate. The chart that `IsCornerChartedOn` asks for is `c`
followed by the reindexing of the orthant coordinates along `φ`. -/
theorem isCornerChartedOn_of_equiv {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : ∀ x ∈ U, ∃ (G : Type v) (_ : Finite G) (φ : G ≃ {u : S // τ x ⋖ u}) (N : ℕ),
      Nat.card G + N = n ∧ ∃ c : OpenPartialHomeomorph Y ((G → ℝ≥0) × EuclideanSpace ℝ (Fin N)),
        x ∈ c.source ∧ c.source ⊆ U ∧ ∀ y ∈ c.source, τ x ≤ τ y ∧
          ∀ u, τ x ≤ u → (τ y ≤ u ↔ ∀ g ∈ Function.support (c y).1, (φ g).val ≤ u)) :
    IsCornerChartedOn τ U n := by
  intro x hx
  obtain ⟨G, _, φ, N, hN, c, hxc, hcU, hc⟩ := h x hx
  let H := (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ≥0) φ).prodCongr
    (Homeomorph.refl (EuclideanSpace ℝ (Fin N)))
  have hsource : (c.trans H.toOpenPartialHomeomorph).source = c.source := by
    simp [H]
  refine ⟨.of_equiv G φ, N, by rw [← Nat.card_congr φ, hN], c.trans H.toOpenPartialHomeomorph,
    hsource ▸ hxc, hsource ▸ hcU, fun y hy ↦ ?_⟩
  rw [hsource] at hy
  refine (hc y hy).imp_right fun hy u hu ↦ (hy u hu).trans ?_
  rw [← φ.forall_congr_right]
  simp [H, Homeomorph.piCongrLeft_apply_apply]

section Prod

variable {Y₁ Y₂ S₁ S₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [PartialOrder S₁]
  [PartialOrder S₂]

/-- **Products.** If `τ₁ : Y₁ → S₁` is corner charted on `U₁` in dimension `n₁` and
`τ₂ : Y₂ → S₂` on `U₂` in dimension `n₂`, for partial orders `S₁` and `S₂`, then
`Prod.map τ₁ τ₂` is corner charted on `U₁ ×ˢ U₂` in dimension `n₁ + n₂`, for the product order
on `S₁ × S₂`. The covers of `(τ₁ x₁, τ₂ x₂)` are those of `τ₁ x₁` and those of `τ₂ x₂`
(`Prod.sumCovByEquiv`), and the chart at `(x₁, x₂)` is the product of the two charts, with the
orthant coordinates and the Euclidean coordinates regrouped. -/
theorem IsCornerChartedOn.prodMap {τ₁ : Y₁ → S₁} {τ₂ : Y₂ → S₂} {U₁ : Set Y₁} {U₂ : Set Y₂}
    {n₁ n₂ : ℕ} (h₁ : IsCornerChartedOn τ₁ U₁ n₁) (h₂ : IsCornerChartedOn τ₂ U₂ n₂) :
    IsCornerChartedOn (Prod.map τ₁ τ₂) (U₁ ×ˢ U₂) (n₁ + n₂) := by
  refine isCornerChartedOn_of_equiv ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  obtain ⟨hfin₁, N₁, hN₁, e₁, hxe₁, heU₁, he₁⟩ := h₁ x₁ hx₁
  obtain ⟨hfin₂, N₂, hN₂, e₂, hxe₂, heU₂, he₂⟩ := h₂ x₂ hx₂
  rw [Prod.map_apply]
  -- The chart of the product: the product chart, with its coordinates regrouped.
  let H : (({u // τ₁ x₁ ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N₁)) ×
      (({u // τ₂ x₂ ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N₂)) ≃ₜ
      ({u // τ₁ x₁ ⋖ u} ⊕ {u // τ₂ x₂ ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
    (Homeomorph.prodProdProdComm _ _ _ _).trans <| Homeomorph.prodCongr
      Homeomorph.sumArrowHomeomorphProdArrow.symm EuclideanSpace.finAddEquivProd.symm.toHomeomorph
  have hH (p) : (H p).1 = Sum.elim p.1.1 p.2.1 := by
    ext s; simp [H, Homeomorph.prodProdProdComm]
  refine ⟨_, inferInstance, Prod.sumCovByEquiv (τ₁ x₁, τ₂ x₂), N₁ + N₂, ?_,
    (e₁.prod e₂).trans H.toOpenPartialHomeomorph, ?_, ?_, ?_⟩
  · rw [Nat.card_sum, ← hN₁, ← hN₂]
    ring
  · simp [hxe₁, hxe₂]
  · simpa [OpenPartialHomeomorph.prod_source] using prod_mono heU₁ heU₂
  rintro ⟨y₁, y₂⟩ hy
  simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, OpenPartialHomeomorph.prod_source, mem_prod] at hy
  obtain ⟨hτ₁, he₁⟩ := he₁ y₁ hy.1
  obtain ⟨hτ₂, he₂⟩ := he₂ y₂ hy.2
  refine ⟨⟨hτ₁, hτ₂⟩, fun u hu ↦ ?_⟩
  rw [Prod.map_apply, Prod.le_def, he₁ u.1 hu.1, he₂ u.2 hu.2]
  simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
    Function.comp_apply, OpenPartialHomeomorph.prod_apply, Function.mem_support, hH, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Prod.le_def]
  refine and_congr (forall₂_congr fun a _ ↦ ?_) (forall₂_congr fun b _ ↦ ?_)
  · rw [Prod.coe_sumCovByEquiv_inl, and_iff_left hu.2]
  · rw [Prod.coe_sumCovByEquiv_inr, and_iff_right hu.1]

end Prod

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
theorem isCornerChartedOn_support (ι : Type*) [Finite ι] (N : ℕ) :
    IsCornerChartedOn (fun y : (ι → ℝ≥0) × EuclideanSpace ℝ (Fin N) ↦ Function.support y.1)
      univ (Nat.card ι + N) := by
  classical
  refine isCornerChartedOn_of_equiv fun x _ ↦ ?_
  set s := Function.support x.1
  -- The chart keeps the coordinates off `s`, which index the covers of `s`, and sends those in
  -- `s` through `ℝ≥0 → ℝ` into the Euclidean factor.
  let e₁ := (Homeomorph.piEquivPiSubtypeProd (· ∈ s) fun _ ↦ ℝ≥0).prodCongr
    (Homeomorph.refl (EuclideanSpace ℝ (Fin N)))
  let e₂ := ((OpenPartialHomeomorph.pi fun _ : {i // i ∈ s} ↦
    NNReal.coeOpenPartialHomeomorph).prod
      (OpenPartialHomeomorph.refl ({i // i ∉ s} → ℝ≥0))).prod
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin N)))
  let e₃ := ((Homeomorph.prodComm ({i // i ∈ s} → ℝ) ({i // i ∉ s} → ℝ≥0)).prodCongr
      (Homeomorph.refl (EuclideanSpace ℝ (Fin N)))).trans
    ((Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl _).prodCongr
        (((Homeomorph.refl _).prodCongr (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph).trans
          (Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
            ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (Finite.equivFin _)).trans
              (EuclideanSpace.equiv _ ℝ).toHomeomorph.symm)))))
  let e := e₁.toOpenPartialHomeomorph.trans (e₂.trans e₃.toOpenPartialHomeomorph)
  have hsource : e.source = {y | ∀ i ∈ s, 0 < y.1 i} := by
    ext y
    simp [e, e₁, e₂]
  have happly (y : (ι → ℝ≥0) × EuclideanSpace ℝ (Fin N)) (i : {i // i ∉ s}) :
      (e y).1 i = y.1 i := by
    simp [e, e₁, e₂, e₃]
  refine ⟨_, inferInstance, s.covByEquiv, Nat.card ({i // i ∈ s} ⊕ Fin N), ?_, e, ?_,
    subset_univ _, fun y hy ↦ ?_⟩
  · have hc : Nat.card {i // i ∈ s} + Nat.card ↥sᶜ = Nat.card ι := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.Set.sumCompl s)
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]
    omega
  · rw [hsource]
    exact fun i hi ↦ pos_iff_ne_zero.2 (Function.mem_support.1 hi)
  -- The condition on covers, read off the coordinates off `s`.
  rw [hsource] at hy
  refine ⟨fun i hi ↦ Function.mem_support.2 (hy i hi).ne', fun u hsu ↦ ?_⟩
  simp only [Function.mem_support, happly, Set.coe_covByEquiv_apply]
  refine ⟨fun h i hi ↦ insert_subset (h (Function.mem_support.2 hi)) hsu, fun h j hj ↦ ?_⟩
  by_cases hjs : j ∈ s
  · exact hsu hjs
  · exact insert_subset_iff.1 (h ⟨j, hjs⟩ (Function.mem_support.1 hj)) |>.1

/-- **Congruence.** Being corner charted on `U` depends only on the values of `τ` on `U`: if `τ`
is corner charted on `U` and `τ'` agrees with `τ` on `U`, then `τ'` is corner charted on `U` in
the same dimension, with the same charts. -/
theorem IsCornerChartedOn.congr {τ τ' : Y → S} {U : Set Y} {n : ℕ} (h : IsCornerChartedOn τ U n)
    (hτ : EqOn τ τ' U) : IsCornerChartedOn τ' U n := by
  intro x hx
  rw [← hτ hx]
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h x hx
  exact ⟨hfin, N, hN, e, hxe, heU, fun y hy ↦ hτ (heU hy) ▸ he y hy⟩

section OrderIso

variable {S' : Type*} [Preorder S']

/-- **Change of poset.** If `τ : Y → S` is corner charted on `U` in dimension `n` and
`e : S ≃o S'` is an order isomorphism, then `e ∘ τ` is corner charted on `U` in dimension `n`.
At `x`, the covers of `e (τ x)` are the images under `e` of those of `τ x`
(`apply_covBy_apply_iff`), and the chart is the chart of `τ` with its orthant coordinates
reindexed along this bijection. -/
theorem IsCornerChartedOn.orderIso_comp {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n) (e : S ≃o S') : IsCornerChartedOn (e ∘ τ) U n := by
  refine isCornerChartedOn_of_equiv fun x hx ↦ ?_
  obtain ⟨hfin, N, hN, c, hxc, hcU, hc⟩ := h x hx
  refine ⟨_, hfin, e.toEquiv.subtypeEquiv fun u ↦ (apply_covBy_apply_iff e).symm, N, hN, c, hxc,
    hcU, fun y hy ↦ ?_⟩
  obtain ⟨hle, hc⟩ := hc y hy
  refine ⟨e.monotone hle, fun u' hu' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  replace hu' : τ x ≤ u := e.le_iff_le.1 hu'
  simp only [Function.comp_apply, e.le_iff_le, hc u hu', Equiv.subtypeEquiv_apply,
    OrderIso.coe_toEquiv]

/-- Being corner charted is unchanged by an order isomorphism `e : S ≃o S'` of the poset: `e ∘ τ`
is corner charted on `U` in dimension `n` exactly when `τ` is. -/
theorem isCornerChartedOn_orderIso_comp_iff {τ : Y → S} {U : Set Y} {n : ℕ} (e : S ≃o S') :
    IsCornerChartedOn (e ∘ τ) U n ↔ IsCornerChartedOn τ U n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.orderIso_comp e⟩
  exact (h.orderIso_comp e.symm).congr fun y _ ↦ by simp

end OrderIso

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
  fun g ↦ z ⟨OrdConnected.covByEquiv a g, ha ▸ (OrdConnected.covByEquiv a g).prop.1⟩

open Classical in
/-- The inverse of `faceRestrict` on the face of the corner where the coordinates of the covers of
`b` that do not lie below `s` vanish: it sets those coordinates to zero. -/
private noncomputable def faceExtend (a : Iic s) (b : S) (ha : (a : S) = b)
    (z : {u : Iic s // a ⋖ u} → ℝ≥0) : {u : S // b ⋖ u} → ℝ≥0 :=
  fun g ↦ if h : g.val ≤ s then
    z ((OrdConnected.covByEquiv a).symm ⟨g.val, (ha ▸ g.prop : (a : S) ⋖ g.val), h⟩) else 0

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
  refine ⟨fun H g hg ↦ ?_, fun H g hg ↦ by simpa using H _ hg⟩
  subst ha
  have := Subtype.coe_le_coe.2 (H ((OrdConnected.covByEquiv a).symm ⟨g.val, g.prop, hz g hg⟩)
    (by simpa [faceRestrict] using hg))
  rwa [OrdConnected.coe_coe_covByEquiv_symm_apply] at this

omit ha

variable {τ : Y → S}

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
  set a := (Iic s).restrictPreimage τ ⟨x, hxs⟩
  -- A point of the source lies over `Iic s` exactly when its coordinates vanish off the face.
  have hface (y : Y) (hy : y ∈ e.source) :
      τ y ≤ s ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ s :=
    (he y hy).2 s hxs
  have : Finite {u : S // (a : S) ⋖ u} := ha ▸ hfin
  have hcard := OrdConnected.card_covBy_eq_add a
  simp only [ha, mem_Iic] at hcard
  -- The chart is that of `τ` restricted to the subspace, through the face of the corner.
  refine ⟨OrdConnected.finite_covBy a, N, by have := hk x hxU hxs; omega,
    e.subtypeCoord (τ ⁻¹' Iic s) ⟨⟨x, hxs⟩⟩ (fun p ↦ (faceExtend a _ ha p.1, p.2))
      (fun q ↦ (faceRestrict a _ ha q.1, q.2))
      (fun {p} hp ↦ (hface _ (e.map_target hp)).2 fun g hg ↦
        le_of_mem_support_faceExtend ha (by rwa [e.right_inv hp] at hg))
      (fun {y} hy hys ↦ by rw [faceExtend_faceRestrict ha ((hface y hy).1 hys)])
      (Function.LeftInverse.leftInvOn (fun p ↦ by simp only [faceRestrict_faceExtend]) _)
      (((continuous_faceExtend ha).comp continuous_fst).prodMk continuous_snd)
      (((continuous_faceRestrict ha).comp continuous_fst).prodMk continuous_snd).continuousOn,
    ?_, ?_, ?_⟩ <;> rw [OpenPartialHomeomorph.subtypeCoord_source]
  · exact hxe
  · exact fun y hy ↦ heU hy
  rintro ⟨y, hys⟩ hy
  rw [mem_preimage] at hy
  have hy' : ((Iic s).restrictPreimage τ ⟨y, hys⟩ : S) = τ y := by rw [restrictPreimage_mk]
  refine ⟨Subtype.coe_le_coe.1 (ha ▸ hy' ▸ (he y hy).1), fun u hu ↦ ?_⟩
  rw [OpenPartialHomeomorph.subtypeCoord_apply,
    forall_mem_support_faceRestrict_iff ha ((hface y hy).1 hys), ← Subtype.coe_le_coe, hy',
    ← (he y hy).2 u (ha ▸ Subtype.coe_le_coe.2 hu)]

end RestrictPreimageIic

section CornerBall

variable {ι F : Type*} [PseudoMetricSpace F] [Zero F]

variable (ι F) in
/-- The corner ball `[0, δ)^ι × B(0, δ)` of Tau Ceti (`TauCeti.cornerBall`) as a subset of the
orthant model `(ι → ℝ≥0) × F`: its coordinates in `ι` are nonnegative, and are read in `ℝ≥0`. -/
noncomputable def cornerBallToOrthant (δ : ℝ) (p : TauCeti.cornerBall ι F δ) : (ι → ℝ≥0) × F :=
  (fun i ↦ ⟨(p : (ι → ℝ) × F).1 i, ((TauCeti.mem_cornerBall.1 p.property).1 i).1⟩,
    (p : (ι → ℝ) × F).2)

@[simp]
theorem coe_cornerBallToOrthant_fst_apply (δ : ℝ) (p : TauCeti.cornerBall ι F δ) (i : ι) :
    ((cornerBallToOrthant ι F δ p).1 i : ℝ) = (p : (ι → ℝ) × F).1 i :=
  (rfl)

@[simp]
theorem cornerBallToOrthant_snd (δ : ℝ) (p : TauCeti.cornerBall ι F δ) :
    (cornerBallToOrthant ι F δ p).2 = (p : (ι → ℝ) × F).2 :=
  (rfl)

/-- The image of the corner ball `[0, δ)^ι × B(0, δ)` in the orthant model: the points whose
coordinates in `ι` are less than `δ` and whose component in `F` lies in `B(0, δ)`, that is the
preimage of `(-∞, δ)^ι × B(0, δ)` under the inclusion of the orthant model in `(ι → ℝ) × F`. -/
theorem range_cornerBallToOrthant (δ : ℝ) :
    range (cornerBallToOrthant ι F δ) = Prod.map (Pi.map fun _ ↦ ((↑) : ℝ≥0 → ℝ)) id ⁻¹'
      ((univ.pi fun _ ↦ Iio δ) ×ˢ Metric.ball 0 δ) := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    have hp := TauCeti.mem_cornerBall.1 p.property
    exact ⟨fun i _ ↦ (hp.1 i).2, hp.2⟩
  · refine ⟨⟨((fun i ↦ (y.1 i : ℝ)), y.2), TauCeti.mem_cornerBall.2
      ⟨fun i ↦ ⟨(y.1 i).coe_nonneg, hy.1 i (mem_univ i)⟩, hy.2⟩⟩, ?_⟩
    exact Prod.ext (funext fun i ↦ NNReal.eq (coe_cornerBallToOrthant_fst_apply δ _ i))
      (cornerBallToOrthant_snd δ _)

/-- For finite `ι`, the corner ball `[0, δ)^ι × B(0, δ)` is an open subset of the orthant model
`(ι → ℝ≥0) × F`, through `cornerBallToOrthant`; its image is described by
`range_cornerBallToOrthant`. -/
theorem isOpenEmbedding_cornerBallToOrthant [Finite ι] (δ : ℝ) :
    Topology.IsOpenEmbedding (cornerBallToOrthant ι F δ) := by
  -- The inclusion of the orthant model into `(ι → ℝ) × F`, which `cornerBallToOrthant` lifts.
  let g : (ι → ℝ≥0) × F → (ι → ℝ) × F := Prod.map (Pi.map fun _ ↦ ((↑) : ℝ≥0 → ℝ)) id
  have hg : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.piMap fun _ ↦ NNReal.isEmbedding_coe).prodMap
      Topology.IsEmbedding.id
  have hcomp : g ∘ cornerBallToOrthant ι F δ = Subtype.val :=
    funext fun p ↦ Prod.ext (funext (coe_cornerBallToOrthant_fst_apply δ p))
      (cornerBallToOrthant_snd δ p)
  have hemb : Topology.IsEmbedding (cornerBallToOrthant ι F δ) :=
    ⟨(hg.isInducing.of_comp_iff).1 (hcomp ▸ Topology.IsInducing.subtypeVal),
      fun p q h ↦ Subtype.ext (congrArg g h)⟩
  refine ⟨hemb, ?_⟩
  rw [range_cornerBallToOrthant]
  exact ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Iio).prod Metric.isOpen_ball).preimage
    hg.continuous

variable {L : Type*} [TopologicalSpace L]

/-- **Charts onto the orthant model from corner balls.** A homeomorphism `χ` from a nonempty open
set `O` of `L` onto the corner ball `[0, δ)^ι × B(0, δ)`, for finite `ι`, gives an open partial
homeomorphism `e` from `L` to the orthant model `(ι → ℝ≥0) × F` with source `O`: on `O`, the
coordinate of `e` at `i` is the coordinate of `χ` at `i`, and the component of `e` in `F` is that
of `χ`. To index the coordinates by another type, first reindex `χ` with
`TauCeti.cornerBallCongr`. -/
theorem exists_openPartialHomeomorph_orthant_of_homeomorph_cornerBall [Finite ι] {O : Set L}
    (hO : IsOpen O) [Nonempty O] {δ : ℝ} (χ : O ≃ₜ TauCeti.cornerBall ι F δ) :
    ∃ e : OpenPartialHomeomorph L ((ι → ℝ≥0) × F), e.source = O ∧
      ∀ ρ : O, (∀ i, ((e ρ).1 i : ℝ) = (χ ρ : (ι → ℝ) × F).1 i) ∧
        (e ρ).2 = (χ ρ : (ι → ℝ) × F).2 := by
  have hf : Topology.IsOpenEmbedding (cornerBallToOrthant ι F δ ∘ χ) :=
    (isOpenEmbedding_cornerBallToOrthant δ).comp χ.isOpenEmbedding
  refine ⟨(hf.toOpenPartialHomeomorph _).liftOpenEmbedding hO.isOpenEmbedding_subtypeVal, ?_,
    fun ρ ↦ ?_⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, image_univ, Subtype.range_coe]
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_apply,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ⟨coe_cornerBallToOrthant_fst_apply δ (χ ρ), cornerBallToOrthant_snd δ (χ ρ)⟩

variable {S : Type*} [Preorder S] {N : ℕ}

/-- **Corner charts from corner balls.** Let `τ : L → S` be a map to a preorder, `w` a point of
`L`, `σ` a bijection from a finite type `ι` onto the type of the covers of `τ w`, and
`χ : O ≃ₜ [0, δ)^ι × B(0, δ)` a homeomorphism from an open neighbourhood `O` of `w` onto a corner
ball in `(ι → ℝ) × ℝᴺ`, such as `TauCeti.exists_homeomorph_cornerBall_of_injOn` gives. Suppose
that `τ` reads the strata off the positive coordinates of `χ`: for `ρ ∈ O`, `τ w ≤ τ ρ`, and an
element `u ≥ τ w` lies above `τ ρ` exactly when it lies above `σ i` for every `i` at which `χ ρ`
has a positive coordinate. Then there is a chart at `w` as `IsCornerChartedOn` asks, with source
`O`: an open partial homeomorphism `e` from `L` to `({u // τ w ⋖ u} → ℝ≥0) × ℝᴺ` such that for
every `y` in its source, `τ w ≤ τ y` and `u ≥ τ w` lies above `τ y` exactly when it lies above
every cover at which `e y` has a positive coordinate. -/
theorem exists_cornerChart_of_homeomorph_cornerBall [Finite ι] {τ : L → S} {w : L}
    (σ : ι ≃ {u : S // τ w ⋖ u}) {O : Set L} (hO : IsOpen O) (hw : w ∈ O) {δ : ℝ}
    (χ : O ≃ₜ TauCeti.cornerBall ι (EuclideanSpace ℝ (Fin N)) δ)
    (hτ : ∀ ρ : O, τ w ≤ τ ρ ∧ ∀ u, τ w ≤ u →
      (τ ρ ≤ u ↔ ∀ i, 0 < (χ ρ : (ι → ℝ) × EuclideanSpace ℝ (Fin N)).1 i → (σ i).val ≤ u)) :
    ∃ e : OpenPartialHomeomorph L
        (({u : S // τ w ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N)),
      e.source = O ∧ ∀ y ∈ e.source, τ w ≤ τ y ∧
        ∀ u, τ w ≤ u → (τ y ≤ u ↔ ∀ g ∈ Function.support (e y).1, g.val ≤ u) := by
  have : Nonempty O := ⟨⟨w, hw⟩⟩
  have : Finite {u : S // τ w ⋖ u} := .of_equiv ι σ
  obtain ⟨e, he, hχ⟩ := exists_openPartialHomeomorph_orthant_of_homeomorph_cornerBall hO
    (χ.trans (TauCeti.cornerBallCongr σ δ))
  refine ⟨e, he, fun y hy ↦ ?_⟩
  rw [he] at hy
  obtain ⟨hle, hτ⟩ := hτ ⟨y, hy⟩
  refine ⟨hle, fun u hu ↦ ?_⟩
  rw [hτ u hu, ← σ.forall_congr_right]
  refine forall_congr' fun i ↦ ?_
  have hi := (hχ ⟨y, hy⟩).1 (σ i)
  simp only [Homeomorph.trans_apply, TauCeti.coe_cornerBallCongr_apply, Function.comp_apply,
    Equiv.symm_apply_apply] at hi
  rw [Function.mem_support, ← pos_iff_ne_zero, ← NNReal.coe_pos, hi]

/-- **Corner charted maps from corner balls.** A map `τ : L → S` to a preorder is corner charted
on `U` in dimension `n` if at every `x ∈ U` there are a finite type `ι` with a bijection `σ` onto
the covers of `τ x`, an `N` with `Nat.card {u // τ x ⋖ u} + N = n`, and a homeomorphism `χ` from an
open neighbourhood `O ⊆ U` of `x` onto a corner ball `[0, δ)^ι × B(0, δ)` in `(ι → ℝ) × ℝᴺ`
through which `τ` reads the strata off the positive coordinates, as in
`exists_cornerChart_of_homeomorph_cornerBall`. -/
theorem isCornerChartedOn_of_homeomorph_cornerBall {τ : L → S} {U : Set L} {n : ℕ}
    (h : ∀ x ∈ U, ∃ (ι : Type) (_ : Finite ι) (σ : ι ≃ {u : S // τ x ⋖ u}) (N : ℕ),
      Nat.card {u : S // τ x ⋖ u} + N = n ∧
      ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ TauCeti.cornerBall ι (EuclideanSpace ℝ (Fin N)) δ),
        IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∀ ρ : O, τ x ≤ τ ρ ∧ ∀ u, τ x ≤ u →
          (τ ρ ≤ u ↔ ∀ i, 0 < (χ ρ : (ι → ℝ) × EuclideanSpace ℝ (Fin N)).1 i →
            (σ i).val ≤ u)) :
    IsCornerChartedOn τ U n := by
  intro x hx
  obtain ⟨ι, _, σ, N, hN, O, δ, χ, hO, hxO, hOU, hτ⟩ := h x hx
  obtain ⟨e, he, hτe⟩ := exists_cornerChart_of_homeomorph_cornerBall σ hO hxO χ hτ
  exact ⟨.of_equiv ι σ, N, hN, e, he ▸ hxO, he ▸ hOU, hτe⟩

end CornerBall

open TauCeti in
/-- **Corner charts give a cell-like stratification.** Let `τ` be corner charted on `U` in
dimension `n`, and suppose that at each `x ∈ U` the elements above `τ x` are the sets of covers
of `τ x`: sending `u ≥ τ x` to the covers of `τ x` below `u` is an order isomorphism `φ` from
`Ici (τ x)` onto `Set {u // τ x ⋖ u}`. Then `τ` is cell-like on `U` (`TauCeti.IsCellLikeOn`), the
stratum `s` having dimension `n` minus the number of covers of `s`. In a chart at a point of the
closed stratum of `s`, that closed stratum and its boundary are read as the face of the orthant
whose support lies in `φ s` and the boundary of that face, times `ℝᴺ`, so the claim follows from
Tau Ceti's `TauCeti.isCellLike_support_pi_nnreal`.

The hypothesis on `φ` is not implied by the corner charts alone: the constant map from `ℝⁿ` to `ℝ`
with value `0` is corner charted on the whole space, since no real number covers another, but the
closed stratum of `1` and its boundary are then both the whole space, which is not a manifold with
boundary. -/
theorem IsCornerChartedOn.isCellLikeOn {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n)
    (hτ : ∀ x ∈ U, ∃ φ : Ici (τ x) ≃o Set {u : S // τ x ⋖ u}, ∀ u g, g ∈ φ u ↔ g.val ≤ u.val) :
    IsCellLikeOn τ U fun s ↦ n - Nat.card {u : S // s ⋖ u} := by
  refine isCellLikeOn_iff.2 fun s ↦ isManifoldBoundaryPair_iff.2 ?_
  refine ⟨inter_subset_inter_right _ (preimage_mono Iio_subset_Iic_self), fun x hx ↦ ?_⟩
  obtain ⟨hxU, hxs⟩ := hx
  rw [mem_preimage, mem_Iic] at hxs
  obtain ⟨hfin, N, hN, e, hxe, heU, he⟩ := h x hxU
  obtain ⟨φ, hφ⟩ := hτ x hxU
  set A : Set {u : S // τ x ⋖ u} := {g | g.val ≤ s}
  have hA : φ ⟨s, hxs⟩ = A := by ext g; simp [hφ, A]
  -- In the chart, the stratum of `y` is read off the support of `e y`.
  have hsupp (y) (hy : y ∈ e.source) :
      φ ⟨τ y, (he y hy).1⟩ = Function.support (e y).1 := by
    have key (v : Ici (τ x)) :
        (⟨τ y, (he y hy).1⟩ : Ici (τ x)) ≤ v ↔ Function.support (e y).1 ⊆ φ v := by
      rw [Subtype.mk_le_mk, (he y hy).2 v v.property]
      simp only [subset_def, hφ]
    refine le_antisymm ?_ ((key _).1 le_rfl)
    have h₁ := (key (φ.symm (Function.support (e y).1))).2 (by simp)
    simpa using φ.monotone h₁
  have hP (y) (hy : y ∈ e.source) :
      y ∈ U ∩ τ ⁻¹' Iic s ↔ (e y).1 ∈ Function.support ⁻¹' Iic A := by
    simp [heU hy, (he y hy).2 s hxs, subset_def, A]
  have hQ (y) (hy : y ∈ e.source) :
      y ∈ U ∩ τ ⁻¹' Iio s ↔ (e y).1 ∈ Function.support ⁻¹' Iio A := by
    have : τ y < s ↔ (⟨τ y, (he y hy).1⟩ : Ici (τ x)) < ⟨s, hxs⟩ := Subtype.mk_lt_mk.symm
    simp only [mem_inter_iff, heU hy, mem_preimage, mem_Iio, this, ← φ.lt_iff_lt, hsupp y hy,
      hA, true_and]
  have hcard : Nat.card {u : S // s ⋖ u} + A.ncard = Nat.card {u : S // τ x ⋖ u} :=
    hA ▸ φ.natCard_covBy_add_ncard hxs
  rcases ((isCellLike_support_pi_nnreal (ι := {u : S // τ x ⋖ u})).isManifoldBoundaryPair
      A).exists_openPartialHomeomorph_prod e hP hQ hxe ⟨hxU, hxs⟩ with
    ⟨m, hm, c, hxc, -, hcQ, -⟩ | ⟨m, hm, c, hxc, -, hcQ, -⟩
  · refine Or.inl ⟨m + N, by push_cast; omega,
      c.transHomeomorph EuclideanSpace.finAddEquivProd.symm.toHomeomorph, hxc,
      fun z hz hzQ ↦ disjoint_left.1 hcQ hz hzQ⟩
  · refine Or.inr ⟨m + N, by push_cast; omega,
      c.transHomeomorph (euclideanHalfSpaceProdEuclideanSpaceHomeomorph m N), hxc,
      fun z hz ↦ ?_⟩
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero]
    exact hcQ z hz

end SymplecticGeometry

end
