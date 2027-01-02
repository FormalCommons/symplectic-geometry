/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import SymplecticGeometry.Topology.Category.TopTriple

/-!
# Charts on a topological manifold with boundary inside a space

Tau Ceti's `TauCeti.IsManifoldBoundaryPair Y B n` says that a subset `Y` of a space `X`, of
dimension `n`, has boundary `B`: each point of `Y` has a chart of the
subspace `Y`, either into `ℝⁿ` and missing `B`, or into the half-space `EuclideanHalfSpace n` with
`B` read as the hyperplane `x₀ = 0`. It is a property, with no charts singled out. This file
chooses such charts and puts them together into a `ChartedSpace` on `Y` with a model with
corners, so that the manifold interior and boundary of `ModelWithCorners`, and the orientation
sheaf `SymplecticGeometry.orientationSheaf` of Pardon, Definition A.6.2, apply to `Y`.

Both kinds of charts land in the model space `SymplecticGeometry.HalfSpaceOrSelf n` (for
`n ≥ 0`) of `SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace`, with the model
with corners `SymplecticGeometry.modelWithCornersHalfSpaceOrSelf n`: the half-space
`{x | 0 ≤ x₀}` of `ULift.{w} (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and the one-point space for
`n = 0`. So dimension zero and an empty boundary need no separate case. The space `X` lives in a
universe `Type w`, and the `ULift` puts the model there too, as `orientationSheaf` asks.

## Main definitions and results

* `TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_halfSpaceOrSelf`: at each point of
  `Y`, a chart of `Y` with values in `HalfSpaceOrSelf n.toNat`, in which a point lies in `B`
  exactly when the model does not send it into the interior of its range. The charts into `ℝⁿ`
  and into the half-space, read as charts into a product with `Unit`, are carried to the model
  space by `SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod`.
* `TauCeti.IsManifoldBoundaryPair.chartedSpace h`: the charted space on `Y` made of the charts
  above, chosen one at each point, a definition to be used as a local instance. An empty `Y` gets
  the empty atlas. Each of its charts reads `B` as the points that the model does not send into
  the interior of its range (`TauCeti.IsManifoldBoundaryPair.coe_mem_iff_of_mem_atlas`).
* `TauCeti.IsManifoldBoundaryPair.interior_chartedSpace` and
  `TauCeti.IsManifoldBoundaryPair.boundary_chartedSpace`: for these charts, the manifold interior
  of `Y` is the set of its points outside `B`, and its manifold boundary the set of its points in
  `B`. So a local homeomorphism of two manifolds with boundary of the same dimension sends a
  point into the boundary exactly when the point lies in the boundary
  (`TauCeti.IsManifoldBoundaryPair.coe_apply_mem_iff_of_isLocalHomeomorph`).
* `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph h hf`: for `n ≥ 1`, where the functional
  `f = halfSpaceFunctionalOrZero n.toNat` is nonzero and the model of the charts is the half-space
  of `f`, the homeomorphism `y ↦ y` from the manifold boundary of `Y` for that model onto `B`.
  It is natural under homeomorphisms of pairs
  (`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph_restrictModelWithCornersBoundary_apply`).
  Through it, the map of pairs from `B` into an inner pair `(P, Q)` of subsets of `Y` given by
  the inclusion `B → Y` factors through the inclusion of the manifold boundary
  (`TauCeti.IsManifoldBoundaryPair.ofSubsetInnerPairMap_inclusion_eq_ofSubsetMap_comp`).
  `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph h hf C` is its restriction to the
  points of the manifold boundary that lie in a set `C` of `X`, onto `B ↓∩ C`.

`TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` is this construction for the regular
loci of an implicit atlas with boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open Set Topology SymplecticGeometry Set.Notation

universe u w

namespace TauCeti.IsManifoldBoundaryPair

variable {X : Type w} [TopologicalSpace X] {Y B : Set X} {n : ℤ}

/-- Where the functional `halfSpaceFunctionalOrZero n.toNat` vanishes, that is for `n ≤ 0`, a
manifold with boundary `(Y, B)` of dimension `n` has empty boundary `B`. -/
theorem boundary_eq_empty_of_halfSpaceFunctionalOrZero_eq_zero (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{u} n.toNat = 0) : B = ∅ :=
  h.boundary_eq_empty_of_nonpos <| by
    have := halfSpaceFunctionalOrZero_eq_zero_iff.1 hf
    omega

/-- **Charts of a manifold with boundary on the model space.** If `(Y, B)` is a manifold with
boundary of dimension `n`, each point of `Y` lies in the source of a chart of `Y` with values in
`HalfSpaceOrSelf n.toNat`, in which a point lies in `B` exactly when the model does not send it
into the interior of its range. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf (h : IsManifoldBoundaryPair Y B n) (y : Y) :
    ∃ e : OpenPartialHomeomorph Y (HalfSpaceOrSelf.{w} n.toNat), y ∈ e.source ∧
      ∀ z ∈ e.source, ((z : X) ∈ B ↔ modelWithCornersHalfSpaceOrSelf _ (e z) ∉
        interior (range (modelWithCornersHalfSpaceOrSelf n.toNat))) := by
  -- Read both charts of `h` as charts into a product with `Unit`, apply the shared lemma for
  -- the preimage of `B` in `Y`, then drop the `Unit` factor.
  obtain ⟨c, hyc, hc, -⟩ := exists_openPartialHomeomorph_halfSpaceOrSelf_prod.{w}
      (B := Subtype.val ⁻¹' B) (g := fun _ : Y ↦ ()) (x := y) <| by
    rcases (isManifoldBoundaryPair_iff.1 h).2 y y.property with
      ⟨m, hm, e, hye, hB⟩ | ⟨m, hm, e, hye, hB⟩
    · refine .inl ⟨m, hm, e.transHomeomorph (Homeomorph.prodUnique _ Unit).symm, ?_, ?_,
        fun _ _ ↦ Subsingleton.elim _ _⟩
      · rwa [OpenPartialHomeomorph.transHomeomorph_source]
      · rw [OpenPartialHomeomorph.transHomeomorph_source]
        exact disjoint_left.2 hB
    · refine .inr ⟨m, hm, e.transHomeomorph (Homeomorph.prodUnique _ Unit).symm, ?_,
        fun z hz ↦ ?_, fun _ _ ↦ Subsingleton.elim _ _⟩
      · rwa [OpenPartialHomeomorph.transHomeomorph_source]
      · rw [OpenPartialHomeomorph.transHomeomorph_source] at hz
        have hfst := (Homeomorph.prodUnique (EuclideanHalfSpace (m + 1)) Unit).apply_symm_apply
          (e z)
        rw [Homeomorph.coe_prodUnique] at hfst
        rw [mem_preimage, hB z hz, OpenPartialHomeomorph.transHomeomorph_apply,
          Function.comp_apply, hfst]
  refine ⟨c.transHomeomorph (Homeomorph.prodUnique _ Unit), ?_, fun z hz ↦ ?_⟩
  · rwa [OpenPartialHomeomorph.transHomeomorph_source]
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hz
    rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.coe_prodUnique]
    exact hc z hz

/-- **The charts of a manifold with boundary** `(Y, B)` of dimension `n`, modelled on
`HalfSpaceOrSelf n.toNat` with the model `modelWithCornersHalfSpaceOrSelf`: at each point of `Y`
a chart of `exists_openPartialHomeomorph_halfSpaceOrSelf`, chosen. A chart at a point outside `B`
reads it in the interior of the range of the model, and a half-space chart at a point of `B` reads
it on the hyperplane `x₀ = 0`, so the manifold boundary of `Y` is `B`
(`TauCeti.IsManifoldBoundaryPair.boundary_chartedSpace`). -/
@[instance_reducible]
noncomputable def chartedSpace (h : IsManifoldBoundaryPair Y B n) :
    ChartedSpace (HalfSpaceOrSelf.{w} n.toNat) Y where
  atlas := range fun y ↦ (h.exists_openPartialHomeomorph_halfSpaceOrSelf y).choose
  chartAt y := (h.exists_openPartialHomeomorph_halfSpaceOrSelf y).choose
  mem_chart_source y := (h.exists_openPartialHomeomorph_halfSpaceOrSelf y).choose_spec.1
  chart_mem_atlas y := mem_range_self y

/-- Each chart of `h.chartedSpace` reads `B`: a point of its source lies in `B` exactly when the
model does not send its image into the interior of its range. -/
theorem coe_mem_iff_of_mem_atlas (h : IsManifoldBoundaryPair Y B n)
    {e : OpenPartialHomeomorph Y (HalfSpaceOrSelf.{w} n.toNat)}
    (he : e ∈ @atlas _ _ _ _ h.chartedSpace) {z : Y} (hz : z ∈ e.source) :
    (z : X) ∈ B ↔ modelWithCornersHalfSpaceOrSelf _ (e z) ∉
      interior (range (modelWithCornersHalfSpaceOrSelf n.toNat)) := by
  obtain ⟨y, rfl⟩ := he
  exact (h.exists_openPartialHomeomorph_halfSpaceOrSelf y).choose_spec.2 z hz

/-- The chart of `h.chartedSpace` at `y` reads `B`: a point of its source lies in `B` exactly when
the model does not send its image into the interior of its range. -/
theorem coe_mem_iff_chartAt (h : IsManifoldBoundaryPair Y B n) {y z : Y}
    (hz : z ∈ (@chartAt _ _ _ _ h.chartedSpace y).source) :
    (z : X) ∈ B ↔ modelWithCornersHalfSpaceOrSelf _ (@chartAt _ _ _ _ h.chartedSpace y z) ∉
      interior (range (modelWithCornersHalfSpaceOrSelf n.toNat)) :=
  h.coe_mem_iff_of_mem_atlas (@chart_mem_atlas _ _ _ _ h.chartedSpace y) hz

/-- **The manifold interior of a manifold with boundary** `(Y, B)`, for the charts
`h.chartedSpace`, is the set of points of `Y` outside `B`. -/
theorem interior_chartedSpace (h : IsManifoldBoundaryPair Y B n) :
    letI := h.chartedSpace
    (modelWithCornersHalfSpaceOrSelf n.toNat).interior Y = {y : Y | (y : X) ∉ B} := by
  let := h.chartedSpace
  ext y
  rw [ModelWithCorners.interior, mem_ofPred_eq, mem_ofPred_eq,
    h.coe_mem_iff_chartAt (mem_chart_source _ y), not_not, ModelWithCorners.IsInteriorPoint,
    extChartAt_coe, Function.comp_apply]

/-- **The manifold boundary of a manifold with boundary** `(Y, B)`, for the charts
`h.chartedSpace`, is the set of points of `Y` in `B`. -/
theorem boundary_chartedSpace (h : IsManifoldBoundaryPair Y B n) :
    letI := h.chartedSpace
    (modelWithCornersHalfSpaceOrSelf n.toNat).boundary Y = {y : Y | (y : X) ∈ B} := by
  let := h.chartedSpace
  rw [← ModelWithCorners.compl_interior, h.interior_chartedSpace]
  ext y
  simp

/-- **A local homeomorphism of manifolds with boundary of the same dimension keeps the
boundary.** If `(Y', B')` and `(Y, B)` are manifolds with boundary of the same dimension `n`, a
local homeomorphism `f : Y' → Y` sends a point into `B` exactly when the point lies in `B'`. This
is the topological invariance of the boundary
(`IsLocalHomeomorph.mem_modelWithCorners_boundary_iff`) for the charts `h'.chartedSpace` and
`h.chartedSpace`. -/
theorem coe_apply_mem_iff_of_isLocalHomeomorph {X' : Type u} [TopologicalSpace X']
    {Y' B' : Set X'} (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n)
    {f : Y' → Y} (hf : IsLocalHomeomorph f) (y : Y') :
    ((f y : Y) : X) ∈ B ↔ (y : X') ∈ B' := by
  let := h.chartedSpace
  let := h'.chartedSpace
  simpa [h.boundary_chartedSpace, h'.boundary_chartedSpace] using
    hf.mem_modelWithCorners_boundary_iff (modelWithCornersHalfSpaceOrSelf.{u} n.toNat)
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (by simp) y

/-- For the charts `h.chartedSpace`, the manifold boundary of `Y` for the half-space model of the
nonzero functional `f = halfSpaceFunctionalOrZero n.toNat` is the set of points of `Y` that lie in
`B`, the range of the inclusion `B → Y`. -/
theorem boundary_halfSpaceModelWithCorners (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    letI := h.chartedSpace
    ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y =
      range (inclusion h.subset) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, h.boundary_chartedSpace,
    range_inclusion]

/-- For the charts `h.chartedSpace`, a point of `Y` lies in the manifold boundary of `Y` for the
half-space model of the nonzero functional `halfSpaceFunctionalOrZero n.toNat` exactly when it
lies in `B`. -/
theorem mem_boundary_halfSpaceModelWithCorners_iff (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (y : Y) :
    letI := h.chartedSpace
    y ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ↔
      (y : X) ∈ B := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, h.boundary_chartedSpace, mem_ofPred_eq]

/-- The homeomorphism from the manifold boundary of `Y`, for the charts `h.chartedSpace` and the
half-space model of the nonzero functional `halfSpaceFunctionalOrZero n.toNat`, onto `B`, sending
a point to itself. -/
noncomputable def boundaryHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    letI := h.chartedSpace
    ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ≃ₜ B :=
  letI := h.chartedSpace
  (Homeomorph.setCongr (h.boundary_halfSpaceModelWithCorners hf)).trans
    (IsEmbedding.inclusion h.subset).toHomeomorph.symm

/-- The homeomorphism `boundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_boundaryHomeomorph_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    (y : letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y) :
    (h.boundaryHomeomorph hf y : X) = ((y : Y) : X) := by
  let := h.chartedSpace
  obtain ⟨b, hb⟩ := (h.boundary_halfSpaceModelWithCorners hf).le y.property
  have : h.boundaryHomeomorph hf y = b := by
    rw [boundaryHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
    exact Subtype.ext hb.symm
  rw [this]
  simpa using congrArg Subtype.val hb

/-- The inverse of `boundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_boundaryHomeomorph_symm_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (b : B) :
    (((h.boundaryHomeomorph hf).symm b : Y) : X) = b := by
  conv_rhs => rw [← (h.boundaryHomeomorph hf).apply_symm_apply b]
  rw [coe_boundaryHomeomorph_apply]

/-- The inverse of `boundaryHomeomorph`, read in `Y`, is the inclusion `B → Y`. -/
theorem boundaryHomeomorph_symm_apply_eq_inclusion (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (b : B) :
    ((h.boundaryHomeomorph hf).symm b : Y) = inclusion h.subset b :=
  Subtype.ext (h.coe_boundaryHomeomorph_symm_apply hf b)

open CategoryTheory in
/-- **The inclusion of `B` through the manifold boundary.** Let `Q ⊆ P` be subsets of `Y`, with
`P` containing the manifold boundary `∂Y` of the charts `h.chartedSpace` for the half-space model
of `halfSpaceFunctionalOrZero n.toNat`, and `Q` containing a subset `S` of `∂Y`. Let `B' ⊆ B` be
sent into `S` by the inverse of `boundaryHomeomorph hf : ∂Y ≃ₜ B`. Then the map of pairs
`(B, B') ⟶ (P, Q)` given by the inclusion `B → Y` is the map of pairs `(B, B') ⟶ (∂Y, S)` of
`(boundaryHomeomorph hf).symm`, followed by the map of pairs `(∂Y, S) ⟶ (P, Q)` given by the
inclusion `∂Y → Y`. -/
theorem ofSubsetInnerPairMap_inclusion_eq_ofSubsetMap_comp (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) {P Q : Set Y} (hQP : Q ⊆ P) {B' : Set B}
    {S : Set (letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)}
    (hS : MapsTo (h.boundaryHomeomorph hf).symm B' S)
    (hBP : letI := h.chartedSpace
      ∀ y : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y,
        y.val ∈ P)
    (hSQ : MapsTo Subtype.val S Q) :
    TopTriple.ofSubsetInnerPairMap hQP (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (fun b ↦ (h.boundaryHomeomorph_symm_apply_eq_inclusion hf b ▸ hBP _ :
          inclusion h.subset b ∈ P))
        (fun b hb ↦ (h.boundaryHomeomorph_symm_apply_eq_inclusion hf b ▸ hSQ (hS hb) :
          inclusion h.subset b ∈ Q)) =
      TopPair.ofSubsetMap (TopCat.ofHom (h.boundaryHomeomorph hf).symm.toContinuousMap) hS ≫
        TopTriple.ofSubsetInnerPairMap hQP (TopCat.ofHom (ContinuousMap.subtypeVal _)) hBP
          hSQ := by
  refine Eq.trans ?_ (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap hQP _ _ _ _ _).symm
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun b ↦ Subtype.ext ?_)
  refine (TopTriple.ofSubsetInnerPairMap_fst_apply hQP _ _ _ b).trans
    (Eq.trans ?_ (TopTriple.ofSubsetInnerPairMap_fst_apply hQP _ _ _ b).symm)
  exact (h.boundaryHomeomorph_symm_apply_eq_inclusion hf b).symm

/-- The restriction of `boundaryHomeomorph` to the points of the manifold boundary of `Y` that lie
in a set `C` of `X`: a homeomorphism from `{x : ∂Y | ↑x ∈ Y ↓∩ C}` onto `B ↓∩ C`, built with
`Homeomorph.sets`, which sends a point to itself. -/
noncomputable def boundaryPreimageHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (C : Set X) :
    letI := h.chartedSpace
    {x : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y |
      (x : Y) ∈ Y ↓∩ C} ≃ₜ B ↓∩ C :=
  letI := h.chartedSpace
  (h.boundaryHomeomorph hf).sets (by ext x; simp)

/-- `boundaryPreimageHomeomorph` is `boundaryHomeomorph` on the underlying points of `B`. -/
@[simp]
theorem coe_boundaryPreimageHomeomorph_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (C : Set X)
    (x : letI := h.chartedSpace
      {x : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y |
        (x : Y) ∈ Y ↓∩ C}) :
    (h.boundaryPreimageHomeomorph hf C x : B) = h.boundaryHomeomorph hf x :=
  (rfl)

/-- The inverse of `boundaryPreimageHomeomorph` is the inverse of `boundaryHomeomorph` on the
underlying points of the manifold boundary of `Y`. -/
@[simp]
theorem coe_boundaryPreimageHomeomorph_symm_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (C : Set X) (b : B ↓∩ C) :
    letI := h.chartedSpace
    ((h.boundaryPreimageHomeomorph hf C).symm b :
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y) =
      (h.boundaryHomeomorph hf).symm b :=
  (rfl)

/-- `boundaryHomeomorph` is natural under homeomorphisms of pairs. Let `φ : Y' ≃ₜ Y` be a
homeomorphism from a second manifold with boundary `(Y', B')` of dimension `n`, and `ψ : B' ≃ₜ B`
one that agrees with `φ` on `B'`, read in `X`. Then the restriction of `φ` to the manifold
boundaries, followed by `boundaryHomeomorph` of `h`, is `boundaryHomeomorph` of `h'` followed by
`ψ`. -/
theorem boundaryHomeomorph_restrictModelWithCornersBoundary_apply {X' : Type w}
    [TopologicalSpace X'] {Y' B' : Set X'} (h' : IsManifoldBoundaryPair Y' B' n)
    (h : IsManifoldBoundaryPair Y B n) (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    (φ : Y' ≃ₜ Y) (ψ : B' ≃ₜ B) (hψ : ∀ z, (ψ z : X) = φ (inclusion h'.subset z))
    (y : letI := h'.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y') :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    h.boundaryHomeomorph hf (φ.restrictModelWithCornersBoundary
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl y) =
        ψ (h'.boundaryHomeomorph hf y) := by
  let := h'.chartedSpace
  let := h.chartedSpace
  have hy : inclusion h'.subset (h'.boundaryHomeomorph hf y) = (y : Y') :=
    Subtype.ext (h'.coe_boundaryHomeomorph_apply hf y)
  apply Subtype.ext
  simp [hψ, hy]

end TauCeti.IsManifoldBoundaryPair
