/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import SymplecticGeometry.Topology.Sets.Opens.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A manifold re-modelled along a diffeomorphism of model spaces

Let `Φ : H ≃ₘ^n⟮I, I'⟯ H'` be a `C^n` diffeomorphism between two model spaces, and let `M` be a
space charted on `H`. Composing the charts of `M` with `Φ` charts `M` on `H'`
(Tau Ceti's `Homeomorph.chartedSpaceComp`), and a `C^n` manifold modelled on `I` becomes a
`C^n` manifold modelled on `I'` (Tau Ceti's `Diffeomorph.isManifold_chartedSpaceComp`). This
file names that manifold, as a type synonym of `M` carrying the new atlas as an instance, and the
identity of `M` as a `C^n` diffeomorphism onto it (the inverse of Tau Ceti's
`Diffeomorph.chartedSpaceCompDiffeomorph`). For instance, a product of an interval and a
manifold over `ℝⁿ`, or an open subset of `ℂ`, can so be modelled on a Euclidean space
`EuclideanSpace ℝ (Fin m)`, as a piece of a gluing over it.

## Main definitions

* `SymplecticGeometry.Remodel Φ M`: the space `M`, with charts in `H'`.
* `SymplecticGeometry.remodelHomeomorph Φ M`: the identity of `M`, as a homeomorphism onto
  `Remodel Φ M`.
* `SymplecticGeometry.remodelDiffeomorph Φ M`: the identity of `M`, as a `C^n` diffeomorphism
  from the model `I` to the model `I'`, sending each point to itself
  (`SymplecticGeometry.remodelDiffeomorph_apply`); it maps the complement of a finite set in `M`
  onto that of the same set in the copy
  (`SymplecticGeometry.mem_complOpens_iff_remodelDiffeomorph_mem`), and a map on the complement
  in the copy, composed with the restriction of `remodelDiffeomorph Φ M` (Tau Ceti's
  `Diffeomorph.subtype`), is the same map read on the complement in `M`
  (`SymplecticGeometry.comp_subtype_remodelDiffeomorph`).
* `SymplecticGeometry.remodelChart Φ c`: a chart `c` of `M` followed by `Φ`, as a chart of
  `Remodel Φ M`, in its maximal atlas when `c` is in that of `M`
  (`SymplecticGeometry.remodelChart_mem_maximalAtlas`).
* `SymplecticGeometry.instIsManifoldRestrictScalars` and
  `SymplecticGeometry.remodelChart_mem_maximalAtlas_restrictScalars`: when `Φ` is a diffeomorphism
  of normed spaces over `𝕜`, the same for manifolds over a subfield `𝕜'` of `𝕜`, such as a real
  manifold charted on a complex vector space.
* `SymplecticGeometry.remodelDiffeomorphRestrictScalars 𝕜' Ψ M`: in that setting, the identity of
  `M` as a `C^n` diffeomorphism over `𝕜'` onto `Remodel Ψ M`.
* `ContinuousLinearEquiv.toDiffeomorphModelProd e`: a continuous linear equivalence
  `e : (E × F) ≃L[𝕜] (E' × F')`, as a smooth diffeomorphism from the model `ModelProd E F` to
  `ModelProd E' F'`, both with their product models with corners.

## Main results

Suppose that the models have no boundary and that `Φ` reads as a continuous linear equivalence
`e : E ≃L[𝕜] E'` in coordinates, `I' (Φ y) = e (I y)`, as `e.toDiffeomorph` does on `𝓘(𝕜, E)`
and `ContinuousLinearEquiv.toDiffeomorphModelProd` does on product models.

* `SymplecticGeometry.mfderiv_remodelDiffeomorph` and
  `SymplecticGeometry.mfderiv_remodelDiffeomorph_symm`:
  the derivative of `remodelDiffeomorph Φ M` is `e` at every point, and that of its inverse is
  `e.symm`, read through the identifications of the tangent spaces with `E` and `E'`.
* `SymplecticGeometry.mdifferentiableAt_remodelHomeomorph_comp_iff`,
  `SymplecticGeometry.mfderiv_remodelHomeomorph_comp`: a map into `M` stays differentiable, or
  not, when read into `Remodel Φ M`, and its derivative is followed by `e`.
* `SymplecticGeometry.mdifferentiableAt_comp_remodelHomeomorph_symm_iff`,
  `SymplecticGeometry.mfderiv_comp_remodelHomeomorph_symm`: the same for a map out of `M`, whose
  derivative is preceded by `e.symm`.

The derivatives are computed in the extended charts, as in Tau Ceti's
`TauCeti.BoundarylessModel.mfderiv_source` and `TauCeti.BoundarylessModel.mfderiv_target` for
another change of model; `ContinuousLinearEquiv.toDiffeomorphModelProd` transports smoothness
along `modelWithCornersSelf_prod` as Tau Ceti's `EuclideanSpace.consDiffeomorph` does.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 1 (smooth structures and the smooth manifold chart lemma).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  (Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*) [TopologicalSpace M]

/-- A space `M` charted on `H`, to be charted on `H'` through a diffeomorphism of models
`Φ : H ≃ₘ^n⟮I, I'⟯ H'`: a copy of `M`, with the same points and topology, whose charts are those
of `M` followed by `Φ`. -/
@[expose, nolint unusedArguments]
def Remodel (_Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*) : Type _ := M

instance : TopologicalSpace (Remodel Φ M) := inferInstanceAs (TopologicalSpace M)

instance [T1Space M] : T1Space (Remodel Φ M) := inferInstanceAs (T1Space M)

instance [T2Space M] : T2Space (Remodel Φ M) := inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (Remodel Φ M) := inferInstanceAs (CompactSpace M)

instance [SecondCountableTopology M] : SecondCountableTopology (Remodel Φ M) :=
  inferInstanceAs (SecondCountableTopology M)

instance [Nonempty M] : Nonempty (Remodel Φ M) := inferInstanceAs (Nonempty M)

instance [PreconnectedSpace M] : PreconnectedSpace (Remodel Φ M) :=
  inferInstanceAs (PreconnectedSpace M)

instance [ConnectedSpace M] : ConnectedSpace (Remodel Φ M) := inferInstanceAs (ConnectedSpace M)

instance [PathConnectedSpace M] : PathConnectedSpace (Remodel Φ M) :=
  inferInstanceAs (PathConnectedSpace M)

/-- The charts of `Remodel Φ M` are the charts of `M` followed by `Φ`. -/
instance [ChartedSpace H M] : ChartedSpace H' (Remodel Φ M) :=
  Φ.toHomeomorph.chartedSpaceComp M

instance [ChartedSpace H M] [IsManifold I n M] : IsManifold I' n (Remodel Φ M) :=
  Φ.isManifold_chartedSpaceComp M

/-- The identity of `M`, as a homeomorphism onto its copy `Remodel Φ M`. -/
def remodelHomeomorph : M ≃ₜ Remodel Φ M := Homeomorph.refl M

/-- The homeomorphism sends each point of `M` to the same point of the copy. -/
theorem coe_remodelHomeomorph : ⇑(remodelHomeomorph Φ M) = id := (rfl)

/-- The inverse homeomorphism sends each point of the copy to the same point of `M`. -/
theorem coe_remodelHomeomorph_symm : ⇑(remodelHomeomorph Φ M).symm = id := (rfl)

/-- The homeomorphism sends a point `x` of `M` to `x`, as a point of the copy. -/
theorem remodelHomeomorph_apply (x : M) : remodelHomeomorph Φ M x = (x : Remodel Φ M) := (rfl)

/-- The inverse homeomorphism sends a point `x` of the copy to `x`, as a point of `M`. -/
theorem remodelHomeomorph_symm_apply (x : Remodel Φ M) :
    (remodelHomeomorph Φ M).symm x = (x : M) := (rfl)

variable {M} in
/-- A chart `c` of `M`, carried to `Remodel Φ M`: `c` followed by `Φ`. -/
def remodelChart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (Remodel Φ M) H' :=
  c.trans Φ.toHomeomorph.toOpenPartialHomeomorph

section RemodelChart

variable {Φ M} (c : OpenPartialHomeomorph M H)

theorem remodelChart_def :
    remodelChart Φ c =
      (c.trans Φ.toHomeomorph.toOpenPartialHomeomorph : OpenPartialHomeomorph (Remodel Φ M) H') :=
  (rfl)

@[simp]
theorem remodelChart_apply (x : Remodel Φ M) :
    remodelChart Φ c x = Φ (c ((remodelHomeomorph Φ M).symm x)) :=
  (rfl)

@[simp]
theorem remodelChart_symm_apply (y : H') :
    (remodelChart Φ c).symm y = remodelHomeomorph Φ M (c.symm (Φ.symm y)) :=
  (rfl)

@[simp]
theorem remodelChart_source :
    (remodelChart Φ c).source = (remodelHomeomorph Φ M).symm ⁻¹' c.source := by
  rw [remodelChart_def, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  rfl

@[simp]
theorem remodelChart_target : (remodelChart Φ c).target = Φ.symm ⁻¹' c.target := by
  rw [remodelChart_def, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, Set.univ_inter]
  rfl

end RemodelChart

variable [ChartedSpace H M]

variable {Φ M} in
/-- A chart `c` of the maximal `C^n` atlas of `M`, carried to `Remodel Φ M`, is a chart of the
maximal `C^n` atlas of `Remodel Φ M`. The proof follows that of Tau Ceti's
`Diffeomorph.isManifold_chartedSpaceComp`. -/
theorem remodelChart_mem_maximalAtlas {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I n M) :
    remodelChart Φ c ∈ IsManifold.maximalAtlas I' n (Remodel Φ M) := by
  -- The same statement on `M` itself, carrying the charts of `Remodel Φ M`, as Tau Ceti states
  -- its lemmas on `Φ.toHomeomorph.chartedSpaceComp M`.
  rw [remodelChart_def]
  let := Φ.toHomeomorph.chartedSpaceComp M
  suffices c.trans Φ.toHomeomorph.toOpenPartialHomeomorph ∈
      (contDiffGroupoid n I').maximalAtlas M from this
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff] at hc
  rw [mem_maximalAtlas_iff, Φ.toHomeomorph.atlas_chartedSpaceComp M]
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨h₁, h₂⟩ := hc d hd
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc c.symm]
    exact Φ.symm_trans_trans_mem_contDiffGroupoid h₁
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc d.symm]
    exact Φ.symm_trans_trans_mem_contDiffGroupoid h₂

section RestrictScalars

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜' 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜' 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜' 𝕜 F'] (Ψ : F ≃ₘ^n⟮𝓘(𝕜, F), 𝓘(𝕜, F')⟯ F') [ChartedSpace F M]

/-- Re-modelling along a `C^n` diffeomorphism `Ψ` of normed spaces over `𝕜` turns a `C^n`
manifold over a subfield `𝕜'` of `𝕜`, such as a real manifold charted on a complex vector space,
into a `C^n` manifold over `𝕜'`, since `Ψ` is also a `C^n` diffeomorphism over `𝕜'`. -/
instance instIsManifoldRestrictScalars [IsManifold 𝓘(𝕜', F) n M] :
    IsManifold 𝓘(𝕜', F') n (Remodel Ψ M) := by
  have h := (Ψ.restrictScalars' 𝕜').isManifold_chartedSpaceComp M
  rw [Diffeomorph.restrictScalars'_toHomeomorph] at h
  exact h

variable {Ψ M} in
/-- A chart `c` of the maximal `C^n` atlas of `M` over a subfield `𝕜'` of `𝕜`, carried to
`Remodel Ψ M` along a diffeomorphism `Ψ` over `𝕜`, is a chart of the maximal `C^n` atlas of
`Remodel Ψ M` over `𝕜'`. -/
theorem remodelChart_mem_maximalAtlas_restrictScalars {c : OpenPartialHomeomorph M F}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜', F) n M) :
    remodelChart Ψ c ∈ IsManifold.maximalAtlas 𝓘(𝕜', F') n (Remodel Ψ M) := by
  -- Both sides are about `M` itself, with the charts of `M` followed by `Ψ`, which restricting
  -- the scalars of `Ψ` does not change.
  have h : c.trans (Ψ.restrictScalars' 𝕜').toHomeomorph.toOpenPartialHomeomorph ∈
      @StructureGroupoid.maximalAtlas F' M _ _
        ((Ψ.restrictScalars' 𝕜').toHomeomorph.chartedSpaceComp M) (contDiffGroupoid n 𝓘(𝕜', F')) :=
    remodelChart_mem_maximalAtlas (Φ := Ψ.restrictScalars' 𝕜') hc
  rw [Diffeomorph.restrictScalars'_toHomeomorph] at h
  exact h

end RestrictScalars

/-- The identity of `M`, as a `C^n` diffeomorphism from `M`, modelled on `I`, to `Remodel Φ M`,
modelled on `I'`. -/
def remodelDiffeomorph : M ≃ₘ^n⟮I, I'⟯ Remodel Φ M :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  (Φ.chartedSpaceCompDiffeomorph M).symm

theorem remodelDiffeomorph_def :
    remodelDiffeomorph Φ M =
      letI := Φ.toHomeomorph.chartedSpaceComp M
      (Φ.chartedSpaceCompDiffeomorph M).symm :=
  (rfl)

@[simp]
theorem coe_remodelDiffeomorph : ⇑(remodelDiffeomorph Φ M) = remodelHomeomorph Φ M := by
  rw [remodelDiffeomorph_def, coe_remodelHomeomorph]
  -- `exact`, not `rw`: Tau Ceti states the lemma on `M`, whose type synonym is `Remodel Φ M`.
  exact Φ.coe_chartedSpaceCompDiffeomorph_symm M

@[simp]
theorem coe_remodelDiffeomorph_symm :
    ⇑(remodelDiffeomorph Φ M).symm = (remodelHomeomorph Φ M).symm := by
  rw [remodelDiffeomorph_def, coe_remodelHomeomorph_symm]
  -- `exact`, not `rw`: Tau Ceti states the lemma on `M`, whose type synonym is `Remodel Φ M`,
  -- and the double inverse of a diffeomorphism is the diffeomorphism itself by definition.
  exact Φ.coe_chartedSpaceCompDiffeomorph M

/-- `remodelDiffeomorph Φ M` sends a point `x` of `M` to `x`, as a point of the copy. -/
theorem remodelDiffeomorph_apply (x : M) : remodelDiffeomorph Φ M x = (x : Remodel Φ M) := by
  rw [coe_remodelDiffeomorph, remodelHomeomorph_apply]

/-- A point `x` of `M` lies off a finite set `B` of `Remodel Φ M`, seen as a set of `M`, exactly
when `remodelDiffeomorph Φ M x` lies off `B`. -/
theorem mem_complOpens_iff_remodelDiffeomorph_mem [T1Space M] (B : Finset (Remodel Φ M))
    (x : M) : x ∈ (B : Finset M).complOpens ↔ remodelDiffeomorph Φ M x ∈ B.complOpens := by
  rw [remodelDiffeomorph_apply]
  exact (Finset.mem_complOpens (X := M)).trans (Finset.mem_complOpens (X := Remodel Φ M)).symm

/-- A map `π` on the complement of a finite set `B` in `Remodel Φ M`, composed with the restriction
of `remodelDiffeomorph Φ M` to the complement of `B` in `M`, is the same map read on that
complement. -/
theorem comp_subtype_remodelDiffeomorph [T1Space M] (B : Finset (Remodel Φ M)) {Z : Type*}
    (π : B.complOpens → Z) :
    π ∘ (remodelDiffeomorph Φ M).subtype (mem_complOpens_iff_remodelDiffeomorph_mem Φ M B) =
      fun x : (B : Finset M).complOpens ↦ π ⟨x, x.property⟩ :=
  funext fun x ↦ congrArg π (Subtype.ext
    (((remodelDiffeomorph Φ M).subtype_apply_coe _ x).trans
      (remodelDiffeomorph_apply Φ M x.val)))

section RestrictScalarsDiffeomorph

variable (𝕜' : Type*) [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜' 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜' 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜' 𝕜 F'] (Ψ : F ≃ₘ^n⟮𝓘(𝕜, F), 𝓘(𝕜, F')⟯ F')
  (X : Type*) [TopologicalSpace X] [ChartedSpace F X]

/-- The identity of `X`, as a `C^n` diffeomorphism over a subfield `𝕜'` of `𝕜` from `X` to
`Remodel Ψ X`, for a diffeomorphism `Ψ` of normed spaces over `𝕜`: for instance, for a real
manifold charted on a complex vector space. -/
def remodelDiffeomorphRestrictScalars : X ≃ₘ^n⟮𝓘(𝕜', F), 𝓘(𝕜', F')⟯ Remodel Ψ X :=
  (remodelDiffeomorph Ψ X).restrictScalars' 𝕜'

theorem remodelDiffeomorphRestrictScalars_def :
    remodelDiffeomorphRestrictScalars 𝕜' Ψ X = (remodelDiffeomorph Ψ X).restrictScalars' 𝕜' :=
  (rfl)

@[simp]
theorem coe_remodelDiffeomorphRestrictScalars :
    ⇑(remodelDiffeomorphRestrictScalars 𝕜' Ψ X) = remodelHomeomorph Ψ X := by
  rw [remodelDiffeomorphRestrictScalars_def, Diffeomorph.coe_restrictScalars',
    coe_remodelDiffeomorph]

@[simp]
theorem coe_remodelDiffeomorphRestrictScalars_symm :
    ⇑(remodelDiffeomorphRestrictScalars 𝕜' Ψ X).symm = (remodelHomeomorph Ψ X).symm := by
  rw [remodelDiffeomorphRestrictScalars_def, Diffeomorph.restrictScalars'_symm,
    Diffeomorph.coe_restrictScalars', coe_remodelDiffeomorph_symm]

end RestrictScalarsDiffeomorph

/-- The chart of `Remodel Φ M` at a point is the chart of `M` at the same point, followed by
`Φ`. -/
theorem chartAt_remodel (x : Remodel Φ M) :
    chartAt H' x = remodelChart Φ (chartAt H ((remodelHomeomorph Φ M).symm x)) :=
  Φ.toHomeomorph.chartAt_chartedSpaceComp (M := M) x

section Derivatives

/-! ### Derivatives along a diffeomorphism of models that is linear in coordinates

Here the two models have no boundary, and `Φ` reads, in the coordinates `I` and `I'`, as a
continuous linear equivalence `e : E ≃L[𝕜] E'`: `I' (Φ y) = e (I y)`. This holds for
`e.toDiffeomorph` on `𝓘(𝕜, E)` (`ContinuousLinearEquiv.modelWithCornersSelf_toDiffeomorph`) and
for `ContinuousLinearEquiv.toDiffeomorphModelProd` on product models
(`ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd`). Then the extended
charts of `Remodel Φ M` are those of `M` followed by `e`, and the derivative of the identity
`M → Remodel Φ M` is `e` at every point, read through the identifications of the tangent spaces
with `E` and `E'` (`tangentSpaceCastModel`). -/

open Function

variable {Φ M} {e : E ≃L[𝕜] E'}

/-- When `Φ` reads as `e` in coordinates, the extended chart of `Remodel Φ M` at a point is the
extended chart of `M` at the same point, followed by `e`. -/
theorem extChartAt_remodel (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    ⇑(extChartAt I' x) =
      e ∘ extChartAt I ((remodelHomeomorph Φ M).symm x) ∘ (remodelHomeomorph Φ M).symm := by
  funext y
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_remodel, PartialEquiv.coe_trans,
    OpenPartialHomeomorph.toFun_eq_coe, ModelWithCorners.toPartialEquiv_coe, comp_apply,
    remodelChart_apply, hΦ]

/-- When `Φ` reads as `e` in coordinates between models without boundary, the inverse of the
extended chart of `Remodel Φ M` at a point is `e.symm` followed by the inverse of the extended
chart of `M` at the same point. -/
theorem extChartAt_remodel_symm [I.Boundaryless] [I'.Boundaryless]
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    ⇑(extChartAt I' x).symm =
      remodelHomeomorph Φ M ∘ (extChartAt I ((remodelHomeomorph Φ M).symm x)).symm ∘ e.symm := by
  funext v
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_remodel,
    PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm, comp_apply,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, remodelChart_symm_apply]
  congr 2
  refine Φ.toEquiv.symm_apply_eq.2 (I'.injective ?_)
  rw [Diffeomorph.coe_toEquiv, hΦ, I'.right_inv (by simp [I'.range_eq_univ]),
    I.right_inv (by simp [I.range_eq_univ]), e.apply_symm_apply]

/-- When `Φ` reads as `e` in coordinates, the identity `M → Remodel Φ M` has derivative `e` at
every point. -/
theorem hasMFDerivAt_remodelHomeomorph (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : M) :
    HasMFDerivAt I I' (remodelHomeomorph Φ M) x
      ((tangentSpaceCastModel I' (remodelHomeomorph Φ M x)).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I x).toContinuousLinearMap) := by
  refine ⟨(remodelHomeomorph Φ M).continuous.continuousAt, ?_⟩
  have hw : writtenInExtChartAt I I' x (remodelHomeomorph Φ M) =
      e ∘ writtenInExtChartAt I I x id := by
    rw [writtenInExtChartAt, writtenInExtChartAt, extChartAt_remodel hΦ,
      Homeomorph.symm_apply_apply]
    -- Both sides are `e ∘ extChartAt I x ∘ (extChartAt I x).symm`, up to the type synonym.
    rfl
  rw [hw]
  convert e.hasFDerivAt.comp_hasFDerivWithinAt _ (hasMFDerivAt_id (I := I) x).2 using 1
  ext v
  simp

/-- When `Φ` reads as `e` in coordinates between models without boundary, the identity
`Remodel Φ M → M` has derivative `e.symm` at every point. -/
theorem hasMFDerivAt_remodelHomeomorph_symm [I.Boundaryless] [I'.Boundaryless]
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    HasMFDerivAt I' I (remodelHomeomorph Φ M).symm x
      ((tangentSpaceCastModel I ((remodelHomeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
        (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap) := by
  set y := (remodelHomeomorph Φ M).symm x
  have h := (hasMFDerivAt_id (I := I) y).2
  refine ⟨(remodelHomeomorph Φ M).symm.continuous.continuousAt, ?_⟩
  have hw : writtenInExtChartAt I' I x (remodelHomeomorph Φ M).symm =
      writtenInExtChartAt I I y id ∘ e.symm := by
    rw [writtenInExtChartAt, writtenInExtChartAt, extChartAt_remodel_symm hΦ]
    -- Both sides are `extChartAt I y ∘ (extChartAt I y).symm ∘ e.symm`, up to the type synonym.
    rfl
  have hp : extChartAt I' x x = e (extChartAt I y y) := by
    rw [extChartAt_remodel hΦ, comp_apply, comp_apply]
  rw [hw, hp, I'.range_eq_univ, hasFDerivWithinAt_univ]
  rw [I.range_eq_univ, hasFDerivWithinAt_univ, ← e.symm_apply_apply (extChartAt I y y)] at h
  convert h.comp (e (extChartAt I y y)) e.symm.hasFDerivAt using 1
  ext v
  -- `y` is the point `(remodelHomeomorph Φ M).symm x` of both identifications.
  exact (tangentSpaceCastModel I y).apply_symm_apply _

/-- When `Φ` reads as `e` in coordinates, the derivative of the identity `M → Remodel Φ M` is `e`
at every point. -/
theorem mfderiv_remodelHomeomorph (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : M) :
    mfderiv I I' (remodelHomeomorph Φ M) x =
      (tangentSpaceCastModel I' (remodelHomeomorph Φ M x)).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I x).toContinuousLinearMap :=
  (hasMFDerivAt_remodelHomeomorph hΦ x).mfderiv

/-- When `Φ` reads as `e` in coordinates between models without boundary, the derivative of the
identity `Remodel Φ M → M` is `e.symm` at every point. -/
theorem mfderiv_remodelHomeomorph_symm [I.Boundaryless] [I'.Boundaryless]
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    mfderiv I' I (remodelHomeomorph Φ M).symm x =
      (tangentSpaceCastModel I ((remodelHomeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
        (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap :=
  (hasMFDerivAt_remodelHomeomorph_symm hΦ x).mfderiv

/-- When `Φ` reads as `e` in coordinates, the derivative of `remodelDiffeomorph Φ M` is `e` at
every point. -/
theorem mfderiv_remodelDiffeomorph (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : M) :
    mfderiv I I' (remodelDiffeomorph Φ M) x =
      (tangentSpaceCastModel I' (remodelDiffeomorph Φ M x)).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I x).toContinuousLinearMap := by
  rw [coe_remodelDiffeomorph]
  exact mfderiv_remodelHomeomorph hΦ x

/-- When `Φ` reads as `e` in coordinates between models without boundary, the derivative of the
inverse of `remodelDiffeomorph Φ M` is `e.symm` at every point. -/
theorem mfderiv_remodelDiffeomorph_symm [I.Boundaryless] [I'.Boundaryless]
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    mfderiv I' I (remodelDiffeomorph Φ M).symm x =
      (tangentSpaceCastModel I ((remodelDiffeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
        (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap := by
  rw [coe_remodelDiffeomorph_symm]
  exact mfderiv_remodelHomeomorph_symm hΦ x

variable [I.Boundaryless] [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- When `Φ` reads as `e` in coordinates between models without boundary, a map `f : N → M`
followed by the identity `M → Remodel Φ M` is differentiable at a point exactly when `f` is. -/
theorem mdifferentiableAt_remodelHomeomorph_comp_iff (hΦ : ∀ y, I' (Φ y) = e (I y))
    {f : N → M} {x : N} :
    MDifferentiableAt J I' (remodelHomeomorph Φ M ∘ f) x ↔ MDifferentiableAt J I f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasMFDerivAt_remodelHomeomorph hΦ (f x)).mdifferentiableAt.comp x h⟩
  have h' := (hasMFDerivAt_remodelHomeomorph_symm hΦ _).mdifferentiableAt.comp x h
  rwa [← comp_assoc, Homeomorph.symm_comp_self, id_comp] at h'

/-- When `Φ` reads as `e` in coordinates between models without boundary, the derivative of a map
`f : N → M` followed by the identity `M → Remodel Φ M` is the derivative of `f` followed by
`e`. -/
theorem mfderiv_remodelHomeomorph_comp (hΦ : ∀ y, I' (Φ y) = e (I y)) (f : N → M) (x : N) :
    mfderiv J I' (remodelHomeomorph Φ M ∘ f) x =
      (tangentSpaceCastModel I' (remodelHomeomorph Φ M (f x))).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I (f x)).toContinuousLinearMap ∘L
          mfderiv J I f x := by
  by_cases h : MDifferentiableAt J I f x
  · exact ((hasMFDerivAt_remodelHomeomorph hΦ (f x)).comp x h.hasMFDerivAt).mfderiv
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_remodelHomeomorph_comp_iff hΦ).1 h')),
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- When `Φ` reads as `e` in coordinates between models without boundary, a map `g : M → N` read
on `Remodel Φ M` is differentiable at a point exactly when `g` is differentiable at the same
point of `M`. -/
theorem mdifferentiableAt_comp_remodelHomeomorph_symm_iff (hΦ : ∀ y, I' (Φ y) = e (I y))
    {g : M → N} {x : Remodel Φ M} :
    MDifferentiableAt I' J (g ∘ (remodelHomeomorph Φ M).symm) x ↔
      MDifferentiableAt I J g ((remodelHomeomorph Φ M).symm x) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.comp x (hasMFDerivAt_remodelHomeomorph_symm hΦ x).mdifferentiableAt⟩
  have h' := h.comp _ (hasMFDerivAt_remodelHomeomorph hΦ ((remodelHomeomorph Φ M).symm x)
    ).mdifferentiableAt
  rwa [comp_assoc, Homeomorph.symm_comp_self, comp_id] at h'

/-- When `Φ` reads as `e` in coordinates between models without boundary, the derivative of a map
`g : M → N` read on `Remodel Φ M` is `e.symm` followed by the derivative of `g` at the same point
of `M`. -/
theorem mfderiv_comp_remodelHomeomorph_symm (hΦ : ∀ y, I' (Φ y) = e (I y)) (g : M → N)
    (x : Remodel Φ M) :
    mfderiv I' J (g ∘ (remodelHomeomorph Φ M).symm) x =
      mfderiv I J g ((remodelHomeomorph Φ M).symm x) ∘L
        (tangentSpaceCastModel I ((remodelHomeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
          (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap := by
  by_cases h : MDifferentiableAt I J g ((remodelHomeomorph Φ M).symm x)
  · exact (h.hasMFDerivAt.comp x (hasMFDerivAt_remodelHomeomorph_symm hΦ x)).mfderiv
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_comp_remodelHomeomorph_symm_iff hΦ).1 h')),
      ContinuousLinearMap.zero_comp]

end Derivatives

end SymplecticGeometry

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- `e.toDiffeomorph` reads as `e` in the coordinates of `𝓘(𝕜, E)` and `𝓘(𝕜, E')`: the hypothesis
of the derivative lemmas of `SymplecticGeometry.Remodel` for re-modelling along
`e.toDiffeomorph`. -/
theorem modelWithCornersSelf_toDiffeomorph (e : E ≃L[𝕜] E') (y : E) :
    𝓘(𝕜, E') (e.toDiffeomorph y) = e (𝓘(𝕜, E) y) := by
  simp

/-- A continuous linear equivalence `(E × F) ≃L[𝕜] (E' × F')`, as a smooth diffeomorphism
between the models `ModelProd E F` and `ModelProd E' F'` with their product models with corners. -/
def toDiffeomorphModelProd (e : (E × F) ≃L[𝕜] (E' × F')) :
    ModelProd E F ≃ₘ⟮𝓘(𝕜, E).prod 𝓘(𝕜, F), 𝓘(𝕜, E').prod 𝓘(𝕜, F')⟯ ModelProd E' F' where
  toEquiv := e.toEquiv
  -- The models `𝓘(𝕜, E × F)` and `𝓘(𝕜, E).prod 𝓘(𝕜, F)` are equal, but not definitionally:
  -- the smoothness of `e` is transported along `modelWithCornersSelf_prod`.
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
    exact e.contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
    exact e.symm.contDiff.contMDiff

@[simp]
theorem coe_toDiffeomorphModelProd (e : (E × F) ≃L[𝕜] (E' × F')) :
    ⇑e.toDiffeomorphModelProd = e :=
  (rfl)

@[simp]
theorem coe_toDiffeomorphModelProd_symm (e : (E × F) ≃L[𝕜] (E' × F')) :
    ⇑e.toDiffeomorphModelProd.symm = e.symm :=
  (rfl)

/-- `e.toDiffeomorphModelProd` reads as `e` in the coordinates of the product models: the
hypothesis of the derivative lemmas of `SymplecticGeometry.Remodel` for re-modelling along it,
such as along `e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)` for `e : E ≃L[𝕜] E'`. -/
theorem modelWithCornersSelf_prod_toDiffeomorphModelProd (e : (E × F) ≃L[𝕜] (E' × F'))
    (y : ModelProd E F) :
    (𝓘(𝕜, E').prod 𝓘(𝕜, F')) (e.toDiffeomorphModelProd y) = e ((𝓘(𝕜, E).prod 𝓘(𝕜, F)) y) := by
  simp only [modelWithCorners_prod_coe, coe_toDiffeomorphModelProd, modelWithCornersSelf_coe,
    Prod.map_id, id_eq]

end ContinuousLinearEquiv

end
