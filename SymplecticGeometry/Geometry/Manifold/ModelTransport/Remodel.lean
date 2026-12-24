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
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Prod.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import SymplecticGeometry.Geometry.Manifold.Algebra.SMul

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
* An action on `M` acts on `Remodel Φ M` by the same maps, so that `remodelHomeomorph Φ M`
  commutes with it (`SymplecticGeometry.remodelHomeomorph_smul`,
  `SymplecticGeometry.remodelHomeomorph_symm_smul`); an action on `M` by `C^n` maps is one by
  `C^n` maps on `Remodel Φ M`, by `ContMDiffConstSMul.of_diffeomorph`.

## Main results

Suppose that `Φ` reads as a continuous linear equivalence `e : E ≃L[𝕜] E'` in coordinates,
`I' (Φ y) = e (I y)`, as `e.toDiffeomorph` does on `𝓘(𝕜, E)` and
`ContinuousLinearEquiv.toDiffeomorphModelProd` does on product models.

* `SymplecticGeometry.mfderiv_remodelDiffeomorph` and
  `SymplecticGeometry.mfderiv_remodelDiffeomorph_symm`:
  the derivative of `remodelDiffeomorph Φ M` is `e` at every point, and that of its inverse
  is `e.symm`, read through the identifications of the tangent
  spaces with `E` and `E'`.
* `SymplecticGeometry.mfderiv_remodelHomeomorph_comp`: the derivative of a map into `M`, read
  into `Remodel Φ M`, is its derivative followed by `e`.
* `SymplecticGeometry.mfderiv_comp_remodelHomeomorph_symm`: the derivative of a map out of `M`,
  read on `Remodel Φ M`, is its derivative preceded by `e.symm`.
* `SymplecticGeometry.mfderiv_remodelDiffeomorph_prodCongr_apply`,
  `SymplecticGeometry.mfderiv_remodelDiffeomorph_prodCongr_symm_apply` and
  `SymplecticGeometry.mfderiv_remodelHomeomorph_prodCongr_comp_apply`: for
  `Φ = (e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n` on product models,
  these derivatives apply `e` or `e.symm` to the first component of a tangent vector and keep the
  second.

For any `Φ` of nonzero smoothness, a map into or out of `M` is differentiable at a point exactly
when it is so read into or on `Remodel Φ M`
(`SymplecticGeometry.mdifferentiableAt_remodelHomeomorph_comp_iff`,
`SymplecticGeometry.mdifferentiableAt_comp_remodelHomeomorph_symm_iff`); these and the two
derivatives of composites follow from Tau Ceti's
`Diffeomorph.mdifferentiableAt_diffeomorph_comp_iff`,
`Diffeomorph.mfderiv_diffeomorph_comp`, `IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff` and
`IsLocalDiffeomorphAt.mfderiv_comp`. The identity of `M` is `C^n` both ways
(`SymplecticGeometry.contMDiff_remodelHomeomorph`,
`SymplecticGeometry.contMDiff_remodelHomeomorph_symm`), and, for `m ≤ n`, a map into or out of
`M` is `C^m` exactly when it is so read into or on `Remodel Φ M`
(`SymplecticGeometry.contMDiff_remodelHomeomorph_comp_iff`,
`SymplecticGeometry.contMDiff_comp_remodelHomeomorph_symm_iff`), by Mathlib's
`Diffeomorph.contMDiff_diffeomorph_comp_iff` and `Diffeomorph.contMDiff_comp_diffeomorph_iff`;
Tau Ceti's `Diffeomorph.contMDiff_chartedSpaceComp_iff` and
`Diffeomorph.contMDiff_chartedSpaceComp_left_iff` state the case `m = n` for the atlas
`Φ.toHomeomorph.chartedSpaceComp M` on `M` itself.

The derivatives are computed in the extended charts, as in Tau Ceti's
`TauCeti.BoundarylessModel.mfderiv_source` and `TauCeti.BoundarylessModel.mfderiv_target` for
another change of model.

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

/-- An action on `M` acts on its copy `Remodel Φ M` by the same maps. -/
instance {α : Type*} [SMul α M] : SMul α (Remodel Φ M) := inferInstanceAs (SMul α M)

instance {α : Type*} [Monoid α] [MulAction α M] : MulAction α (Remodel Φ M) :=
  inferInstanceAs (MulAction α M)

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

/-- The homeomorphism onto the copy commutes with an action on `M`. -/
theorem remodelHomeomorph_smul {α : Type*} [SMul α M] (a : α) (x : M) :
    remodelHomeomorph Φ M (a • x) = a • remodelHomeomorph Φ M x := (rfl)

/-- The inverse homeomorphism commutes with an action on `M`. -/
theorem remodelHomeomorph_symm_smul {α : Type*} [SMul α M] (a : α) (x : Remodel Φ M) :
    (remodelHomeomorph Φ M).symm (a • x) = a • (remodelHomeomorph Φ M).symm x := (rfl)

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

/-- If an action on `M` is by `C^n` maps, then so is the same action on `Remodel Φ M`. -/
instance {α : Type*} [SMul α M] [ContMDiffConstSMul I n α M] :
    ContMDiffConstSMul I' n α (Remodel Φ M) :=
  .of_diffeomorph (remodelDiffeomorph Φ M).symm contMDiff_const_smul fun a x ↦ by
    rw [coe_remodelDiffeomorph_symm, remodelHomeomorph_symm_smul]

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

variable {Φ M} in
/-- The chart of `Remodel Φ M` at a point is the chart of `M` at the same point, followed by
`Φ`. -/
theorem chartAt_remodel (x : Remodel Φ M) :
    chartAt H' x = remodelChart Φ (chartAt H ((remodelHomeomorph Φ M).symm x)) :=
  Φ.toHomeomorph.chartAt_chartedSpaceComp (M := M) x

section Derivatives

/-! ### Derivatives along a diffeomorphism of models that is linear in coordinates

Here `Φ` reads, in the coordinates `I` and `I'`, as a continuous linear equivalence
`e : E ≃L[𝕜] E'`: `I' (Φ y) = e (I y)`. This holds for
`e.toDiffeomorph` on `𝓘(𝕜, E)` (`ContinuousLinearEquiv.modelWithCornersSelf_toDiffeomorph`) and
for `ContinuousLinearEquiv.toDiffeomorphModelProd` on product models
(`ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd`). Then the extended
charts of `Remodel Φ M` are those of `M` followed by `e`, and the derivative of the identity
`M → Remodel Φ M` is `e` at every point, read through the identifications of the tangent spaces
with `E` and `E'` (`tangentSpaceCastModel`). For the inverse, `e.symm` maps the range of
`I'` into that of `I` (`Diffeomorph.mapsTo_range_continuousLinearEquiv_symm`), and the inverse
of the extended chart agrees with `e.symm` there, which is all a derivative within the range of
`I'` needs. -/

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

/-- When `Φ` reads as `e` in coordinates, the inverse of the extended chart of `Remodel Φ M` at a
point agrees, on the range of `I'`, with `e.symm` followed by the inverse of the extended chart
of `M` at the same point. -/
theorem extChartAt_remodel_symm (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    Set.EqOn (extChartAt I' x).symm
      (remodelHomeomorph Φ M ∘ (extChartAt I ((remodelHomeomorph Φ M).symm x)).symm ∘ e.symm)
      (Set.range I') := fun v hv => by
  obtain ⟨w, hw⟩ := Φ.mapsTo_range_continuousLinearEquiv_symm hΦ hv
  have hv' : I' (Φ w) = v := by rw [hΦ, hw, e.apply_symm_apply]
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_remodel,
    PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm, comp_apply,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, remodelChart_symm_apply]
  rw [← hw, ← hv', I'.left_inv, Φ.symm_apply_apply, I.left_inv]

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

/-- When `Φ` reads as `e` in coordinates, the identity `Remodel Φ M → M` has derivative
`e.symm` at every point. -/
theorem hasMFDerivAt_remodelHomeomorph_symm
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    HasMFDerivAt I' I (remodelHomeomorph Φ M).symm x
      ((tangentSpaceCastModel I ((remodelHomeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
        (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap) := by
  set y := (remodelHomeomorph Φ M).symm x
  have h := (hasMFDerivAt_id (I := I) y).2
  refine ⟨(remodelHomeomorph Φ M).symm.continuous.continuousAt, ?_⟩
  have hw : Set.EqOn (writtenInExtChartAt I I y id ∘ e.symm)
      (writtenInExtChartAt I' I x (remodelHomeomorph Φ M).symm) (Set.range I') := fun v hv => by
    simp only [writtenInExtChartAt, comp_apply]
    rw [extChartAt_remodel_symm hΦ x hv]
    -- Both sides are `extChartAt I y ((extChartAt I y).symm (e.symm v))`, up to the type synonym.
    rfl
  have hp : extChartAt I' x x = e (extChartAt I y y) := by
    rw [extChartAt_remodel hΦ, comp_apply, comp_apply]
  rw [← e.symm_apply_apply (extChartAt I y y)] at h
  have hc := HasFDerivWithinAt.congr'
    (h.comp (e (extChartAt I y y)) e.symm.hasFDerivAt.hasFDerivWithinAt
      (Φ.mapsTo_range_continuousLinearEquiv_symm hΦ)) hw.symm (hp ▸ Set.mem_range_self _)
  rw [hp]
  convert hc using 1
  ext v
  -- What is left is the cast at `(remodelHomeomorph Φ M).symm x`, which is `y`, after the inverse
  -- cast at `y`: both send each vector to itself.
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply, id_eq]
  rw [tangentSpaceCastModel_apply, tangentSpaceCastModel_symm_apply]

/-- When `Φ` reads as `e` in coordinates, the derivative of the identity `M → Remodel Φ M` is `e`
at every point. -/
theorem mfderiv_remodelHomeomorph (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : M) :
    mfderiv I I' (remodelHomeomorph Φ M) x =
      (tangentSpaceCastModel I' (remodelHomeomorph Φ M x)).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I x).toContinuousLinearMap :=
  (hasMFDerivAt_remodelHomeomorph hΦ x).mfderiv

/-- When `Φ` reads as `e` in coordinates, the derivative of the identity `Remodel Φ M → M` is
`e.symm` at every point. -/
theorem mfderiv_remodelHomeomorph_symm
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

/-- When `Φ` reads as `e` in coordinates, the derivative of the inverse of
`remodelDiffeomorph Φ M` is `e.symm` at every point. -/
theorem mfderiv_remodelDiffeomorph_symm
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M) :
    mfderiv I' I (remodelDiffeomorph Φ M).symm x =
      (tangentSpaceCastModel I ((remodelDiffeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
        (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap := by
  rw [coe_remodelDiffeomorph_symm]
  exact mfderiv_remodelHomeomorph_symm hΦ x

/-- When `Φ` reads as `e` in coordinates, the derivative of `remodelDiffeomorph Φ M` sends a
tangent vector `v` to `e v`. -/
theorem mfderiv_remodelDiffeomorph_apply (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : M)
    (v : TangentSpace I x) : mfderiv I I' (remodelDiffeomorph Φ M) x v = e v := by
  rw [mfderiv_remodelDiffeomorph hΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    tangentSpaceCastModel_apply, tangentSpaceCastModel_symm_apply]

/-- When `Φ` reads as `e` in coordinates, the derivative of the inverse of
`remodelDiffeomorph Φ M` sends a tangent vector `v` to `e.symm v`. -/
theorem mfderiv_remodelDiffeomorph_symm_apply (hΦ : ∀ y, I' (Φ y) = e (I y)) (x : Remodel Φ M)
    (v : TangentSpace I' x) : mfderiv I' I (remodelDiffeomorph Φ M).symm x v = e.symm v := by
  rw [mfderiv_remodelDiffeomorph_symm hΦ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, tangentSpaceCastModel_apply, tangentSpaceCastModel_symm_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map `f : N → M` followed by the identity `M → Remodel Φ M` is differentiable at a point
exactly when `f` is. -/
theorem mdifferentiableAt_remodelHomeomorph_comp_iff (hn : n ≠ 0) {f : N → M} {x : N} :
    MDifferentiableAt J I' (remodelHomeomorph Φ M ∘ f) x ↔ MDifferentiableAt J I f x := by
  rw [← coe_remodelDiffeomorph]
  exact (remodelDiffeomorph Φ M).mdifferentiableAt_diffeomorph_comp_iff hn

/-- When `Φ` reads as `e` in coordinates, the derivative of a map `f : N → M` followed by the
identity `M → Remodel Φ M` is the derivative of `f` followed by `e`. -/
theorem mfderiv_remodelHomeomorph_comp (hn : n ≠ 0) (hΦ : ∀ y, I' (Φ y) = e (I y)) (f : N → M)
    (x : N) :
    mfderiv J I' (remodelHomeomorph Φ M ∘ f) x =
      (tangentSpaceCastModel I' (remodelHomeomorph Φ M (f x))).symm.toContinuousLinearMap ∘L
        (e : E →L[𝕜] E') ∘L (tangentSpaceCastModel I (f x)).toContinuousLinearMap ∘L
          mfderiv J I f x := by
  rw [← coe_remodelDiffeomorph, (remodelDiffeomorph Φ M).mfderiv_diffeomorph_comp hn,
    mfderiv_remodelDiffeomorph hΦ, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

/-- When `Φ` reads as `e` in coordinates, the derivative of a map `f : N → M` followed by the
identity `M → Remodel Φ M` sends a tangent vector `v` to `e` applied to the image of `v` under
the derivative of `f`. -/
theorem mfderiv_remodelHomeomorph_comp_apply (hn : n ≠ 0) (hΦ : ∀ y, I' (Φ y) = e (I y))
    (f : N → M) (x : N) (v : TangentSpace J x) :
    mfderiv J I' (remodelHomeomorph Φ M ∘ f) x v = e (mfderiv J I f x v) := by
  rw [← coe_remodelDiffeomorph, (remodelDiffeomorph Φ M).mfderiv_diffeomorph_comp hn,
    ContinuousLinearMap.comp_apply, mfderiv_remodelDiffeomorph_apply hΦ]

/-- A map `g : M → N` read on `Remodel Φ M` is differentiable at a point exactly when `g` is
differentiable at the same point of `M`. -/
theorem mdifferentiableAt_comp_remodelHomeomorph_symm_iff (hn : n ≠ 0) {g : M → N}
    {x : Remodel Φ M} :
    MDifferentiableAt I' J (g ∘ (remodelHomeomorph Φ M).symm) x ↔
      MDifferentiableAt I J g ((remodelHomeomorph Φ M).symm x) := by
  rw [← coe_remodelDiffeomorph_symm]
  exact ((remodelDiffeomorph Φ M).symm.isLocalDiffeomorph x).mdifferentiableAt_comp_iff hn

/-- When `Φ` reads as `e` in coordinates, the derivative of a map `g : M → N` read on
`Remodel Φ M` is `e.symm` followed by the derivative of `g` at the same point of `M`. -/
theorem mfderiv_comp_remodelHomeomorph_symm (hn : n ≠ 0)
    (hΦ : ∀ y, I' (Φ y) = e (I y)) (g : M → N) (x : Remodel Φ M) :
    mfderiv I' J (g ∘ (remodelHomeomorph Φ M).symm) x =
      mfderiv I J g ((remodelHomeomorph Φ M).symm x) ∘L
        (tangentSpaceCastModel I ((remodelHomeomorph Φ M).symm x)).symm.toContinuousLinearMap ∘L
          (e.symm : E' →L[𝕜] E) ∘L (tangentSpaceCastModel I' x).toContinuousLinearMap := by
  rw [← coe_remodelDiffeomorph_symm,
    ((remodelDiffeomorph Φ M).symm.isLocalDiffeomorph x).mfderiv_comp hn,
    mfderiv_remodelDiffeomorph_symm hΦ]

end Derivatives

section ProdCongr

/-! ### Re-modelling the first factor of a product model along a linear equivalence

For `e : E ≃L[𝕜] E'` and a normed space `F`, the diffeomorphism
`(e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n` of product models
re-models a manifold charted on `ModelProd E F` on `ModelProd E' F`. The derivatives above then
apply `e` or `e.symm` to the first component of a tangent vector and leave the second one as it
is. -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {e : E ≃L[𝕜] E'} {M}
  [ChartedSpace (ModelProd E F) M]

/-- The derivative of the identity `M → Remodel Ψ M`, for
`Ψ = (e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n`, sends a tangent
vector `v` to `(e v.1, v.2)`. -/
theorem mfderiv_remodelDiffeomorph_prodCongr_apply (x : M)
    (v : TangentSpace (𝓘(𝕜, E).prod 𝓘(𝕜, F)) x) :
    mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, F)) (𝓘(𝕜, E').prod 𝓘(𝕜, F))
        (remodelDiffeomorph
          ((e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n) M) x v =
      (e v.1, v.2) :=
  -- `prodCongr_apply` gives `(e v.1, ContinuousLinearEquiv.refl 𝕜 F v.2)`, which is `(e v.1, v.2)`
  -- by definition: `ContinuousLinearEquiv.refl_apply` does not rewrite it, since the motive would
  -- apply `Prod.snd` to a vector of the tangent space. The same holds in the two lemmas below.
  (mfderiv_remodelDiffeomorph_apply
    (ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd _ n) x v).trans
      (e.prodCongr_apply _ v)

/-- The derivative of the identity `Remodel Ψ M → M`, for
`Ψ = (e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n`, sends a tangent
vector `v` to `(e.symm v.1, v.2)`. -/
theorem mfderiv_remodelDiffeomorph_prodCongr_symm_apply
    (x : Remodel ((e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n) M)
    (v : TangentSpace (𝓘(𝕜, E').prod 𝓘(𝕜, F)) x) :
    mfderiv (𝓘(𝕜, E').prod 𝓘(𝕜, F)) (𝓘(𝕜, E).prod 𝓘(𝕜, F))
        (remodelDiffeomorph
          ((e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n) M).symm x v =
      (e.symm v.1, v.2) :=
  (mfderiv_remodelDiffeomorph_symm_apply
    (ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd _ n) x v).trans
      (by rw [ContinuousLinearEquiv.prodCongr_symm]; exact e.symm.prodCongr_apply _ v)

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N]

/-- For `n ≠ 0` and `Ψ = (e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n`,
the derivative of a map `f : N → M` followed by the identity `M → Remodel Ψ M` sends a tangent
vector `v` to the image of `v` under the derivative of `f`, with `e` applied to its first
component. -/
theorem mfderiv_remodelHomeomorph_prodCongr_comp_apply (hn : n ≠ 0) (f : N → M) (x : N)
    (v : TangentSpace J x) :
    mfderiv J (𝓘(𝕜, E').prod 𝓘(𝕜, F))
        (remodelHomeomorph
          ((e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).toDiffeomorphModelProd n) M ∘ f) x v =
      (e (mfderiv J (𝓘(𝕜, E).prod 𝓘(𝕜, F)) f x v).1,
        (mfderiv J (𝓘(𝕜, E).prod 𝓘(𝕜, F)) f x v).2) :=
  (mfderiv_remodelHomeomorph_comp_apply hn
    (ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd _ n) f x v).trans
      (e.prodCongr_apply _ _)

end ProdCongr

section ContMDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {m : ℕ∞ω} {Φ M}

/-- The identity `M → Remodel Φ M` is `C^n`, from the model `I` to the model `I'`. -/
theorem contMDiff_remodelHomeomorph : ContMDiff I I' n (remodelHomeomorph Φ M) := by
  rw [← coe_remodelDiffeomorph]
  exact (remodelDiffeomorph Φ M).contMDiff

/-- The identity `Remodel Φ M → M` is `C^n`, from the model `I'` to the model `I`. -/
theorem contMDiff_remodelHomeomorph_symm : ContMDiff I' I n (remodelHomeomorph Φ M).symm := by
  rw [← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph Φ M).symm.contMDiff

/-- For `m ≤ n`, a map `f : N → M` followed by the identity `M → Remodel Φ M` is `C^m` exactly
when `f` is. -/
theorem contMDiff_remodelHomeomorph_comp_iff (hm : m ≤ n) {f : N → M} :
    ContMDiff J I' m (remodelHomeomorph Φ M ∘ f) ↔ ContMDiff J I m f := by
  rw [← coe_remodelDiffeomorph]
  exact (remodelDiffeomorph Φ M).contMDiff_diffeomorph_comp_iff hm

/-- For `m ≤ n`, a map `g : M → N` read on `Remodel Φ M` is `C^m` exactly when `g` is. -/
theorem contMDiff_comp_remodelHomeomorph_symm_iff (hm : m ≤ n) {g : M → N} :
    ContMDiff I' J m (g ∘ (remodelHomeomorph Φ M).symm) ↔ ContMDiff I J m g := by
  rw [← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph Φ M).symm.contMDiff_comp_diffeomorph_iff hm

end ContMDiff

end SymplecticGeometry

end
