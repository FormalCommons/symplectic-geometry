/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Pullback
public import TauCeti.Topology.FiberBundle.Pullback.Section
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Vertical
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Orthogonal
import TauCeti.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Topology.VectorBundle.Pullback

/-!
# The pull-back of the flat sphere bundle to a surface

This file pulls the flat sphere bundle `SymplecticGeometry.flatSphereBundle` over the torus
(`SphereBundle/Flat/Basic.lean`) back along a smooth map from a surface, with its atlas, its
pulled-back unit section and the vertical Chern number of that section.

For a closed connected oriented surface `S` and a smooth map `f : S → torus`, the flat sphere
bundle pulls back to `S` as the unit vectors `SymplecticGeometry.flatSphereBundle.pullback f` of
the pulled-back vector bundle `f *ᵖ flatVectorBundleCore.Fiber`, whose fibre over `x` is that of
the flat bundle over `f x`, with the same inner product; it is again an abbreviation of
`UnitVectors`. It maps smoothly to the flat sphere bundle over `f`
(`SymplecticGeometry.flatSphereBundle.pullback.lift`,
`SymplecticGeometry.flatSphereBundle.pullback.proj_lift`,
`SymplecticGeometry.flatSphereBundle.pullback.continuous_lift`, `contMDiff_lift`). Since the
vector bundle, not the sphere bundle, is pulled back, `UnitVectors` applies again over `S`: the
pull-back is a smooth vector bundle (Mathlib's `ContMDiffVectorBundle.pullback`) and a smooth
Riemannian bundle (`Bundle.Pullback.instIsContMDiffRiemannianBundle`, `Riemannian/Pullback.lean`),
so its unit vectors are a smooth manifold, and its charts are the pull-backs of those of the flat
bundle. These preserve the norms, and over `x` their coordinate changes are those of the flat
bundle over `f x` (`Bundle.Trivialization.coordChangeL_pullback`), of determinant one
(`SymplecticGeometry.flatSphereBundle.pullback.det_coordChangeL_trivializationAt`).
So the atlas `unitVectorsAtlas` of the pull-back is smooth
(`SymplecticGeometry.flatSphereBundle.pullback.isContMDiff_unitVectorsAtlas`) with structure group
`diffPlus` (`SymplecticGeometry.flatSphereBundle.pullback.hasStructureGroup_unitVectorsAtlas`),
and its coordinate changes are locally constant and preserve `OnePoint.fubiniStudyForm`, under
the same names as for the flat sphere bundle.
Examples apply `SymplecticGeometry.verticalChernNumber` and the classification to it.

The unit section pulls back to the smooth section `f^*ŝ`
(`SymplecticGeometry.flatSphereBundle.pullback.unitSection`,
`SymplecticGeometry.flatSphereBundle.pullback.contMDiff_unitSection`), the normalization of
`x ↦ s (f x)`, whose vector at `x` is `ŝ (f x)`. The fibre of `f *ᵖ ŝ^⊥` over `x` is then the
orthogonal complement of that vector
(`SymplecticGeometry.flatSphereBundle.pullback.unitSectionOrthogonalEquiv`), so the same steps as
over the torus identify it with the vertical space at `f^*ŝ x`
(`SymplecticGeometry.flatSphereBundle.pullback.unitSectionVerticalEquiv`), smoothly in `x`
(`SymplecticGeometry.flatSphereBundle.pullback.contMDiff_unitSectionVerticalEquiv`). Here the
general statement of `SphereBundle/Vertical.lean` is read through the identity from the pull-back
structure of `f *ᵖ ŝ^⊥` to its structure as a subbundle of `f *ᵖ ℝ³`, smooth since both include
smoothly in `f *ᵖ ℝ³` (Tau Ceti's `Bundle.Pullback.contMDiff_fiberwise`). With the pulled-back
form `f^* ω` of `SymplecticGeometry.flatUnitSOrthogonalForm` and
`SymplecticGeometry.Bundle.symplecticChernNumber_pullback`, the vertical Chern number along
`f^*ŝ` is congruent modulo `2` to `deg f` times the first Chern number of `ŝ^⊥` with
`w ↦ ŝ × w` (`SymplecticGeometry.flatSphereBundle.pullback.verticalChernNumber_unitSection_modEq`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open scoped Manifold ContDiff TauCeti.ComplexManifold

attribute [local instance] Complex.fact_finrank_fin_two_fun_eq_two_mul_finrank_self

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

/-- The pull-back of the flat sphere bundle along a smooth map `f : S → torus`: the unit vectors
`SymplecticGeometry.Bundle.UnitVectors` of the pull-back `f *ᵖ flatVectorBundleCore.Fiber` of the
flat rank-three bundle, whose fibre over `x` is the fibre of `flatVectorBundleCore` over `f x` with
the inner product of `ℝ³`. Its topology, its smooth structure and its projection are those of
`UnitVectors`, since the pull-back is a smooth Riemannian bundle over `S`
(`Bundle.Pullback.instIsContMDiffRiemannianBundle`). -/
abbrev flatSphereBundle.pullback : Type :=
  SymplecticGeometry.Bundle.UnitVectors (EuclideanSpace ℝ (Fin 3))
    ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)

namespace flatSphereBundle.pullback

open SymplecticGeometry.Bundle (UnitVectors unitVectorsAtlas)

/-- The map of the pull-back of the flat sphere bundle to the flat sphere bundle over `f`: a unit
vector of the fibre over `x` is a unit vector of the fibre of the flat bundle over `f x`. -/
noncomputable def lift (p : pullback f) : flatSphereBundle :=
  UnitVectors.mk (Pullback.lift f p.val) p.norm_val

/-- The map to the flat sphere bundle is `Bundle.Pullback.lift f` on the underlying vectors. -/
theorem lift_def (p : pullback f) : lift f p = UnitVectors.mk (Pullback.lift f p.val) p.norm_val :=
  (rfl)

/-- The map to the flat sphere bundle lies over `f`. -/
@[simp]
theorem proj_lift (p : pullback f) : UnitVectors.proj (lift f p) = f (UnitVectors.proj p) := by
  rw [lift_def, UnitVectors.proj_def p]
  exact (UnitVectors.proj_mk _ _).trans (Pullback.lift_proj _ _)

/-- The map to the flat sphere bundle is continuous. -/
theorem continuous_lift : Continuous (lift f) :=
  UnitVectors.continuous_mk ((Pullback.continuous_lift _ _ f).comp UnitVectors.continuous_val) _

/-- The map to the flat sphere bundle is smooth: on the total spaces it is the smooth map
`Bundle.Pullback.lift f`. -/
theorem contMDiff_lift :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (lift f) :=
  UnitVectors.isSmoothEmbedding_val.contMDiff_iff_comp.2
    (((Pullback.contMDiff_lift f f.contMDiff).comp UnitVectors.contMDiff_val).congr fun p ↦ by
      rw [Function.comp_apply, lift_def]; exact UnitVectors.val_mk _ _)

/-- The charts `trivializationAt ℝ³ _ x` of the pull-back of the flat rank-three bundle preserve
the norms of the fibres, as the charts of the flat bundle at `f x` do. -/
theorem norm_trivializationAt_snd (x : S)
    (q : TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)) :
    ‖(trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x q).2‖ = ‖q.snd‖ := by
  rw [Pullback.trivializationAt_snd]
  exact (isQuotientCoveringMap_npowTorus 2).norm_trivializationAt_associatedCore_snd _
    norm_kleinFourRep_apply (f x) (Pullback.lift f q)

/-- The atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the pull-back of the flat sphere
bundle, whose chart at `x` is the pull-back of the chart `trivializationAt ℝ³ _ (f x)` of the
flat rank-three bundle on unit vectors, is smooth. -/
theorem isContMDiff_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).IsContMDiff ∞ (𝓡 2)
      𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) :=
  SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas (I := 𝓡 2)
    ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) fun x q _ ↦ norm_trivializationAt_snd f x q

/-- The linear coordinate changes of the charts `trivializationAt ℝ³ _ b` of the pull-back of the
flat rank-three bundle have determinant one: over `x` they are those of the flat bundle over
`f x` (`Bundle.Trivialization.coordChangeL_pullback`). -/
theorem det_coordChangeL_trivializationAt {b b' x : S}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) b).baseSet)
    (hx' : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) b').baseSet) :
    LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) b).coordChangeL ℝ
        (trivializationAt (EuclideanSpace ℝ (Fin 3))
          ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) b') x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  -- The charts of the pull-back are the pull-backs of the charts of the flat bundle
  -- (`FiberBundle.pullback`), whose base sets are preimages under `f`.
  simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_baseSet,
    Set.mem_preimage] at hx hx'
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.coordChangeL_pullback]
  exact det_coordChangeL_trivializationAt_flatVectorBundleCore hx hx'

/-- The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the
pull-back of the flat sphere bundle are orientation-preserving diffeomorphisms of `OnePoint ℂ`:
over `x` they are those of the flat sphere bundle over `f x`, the half-turns `kleinFourRep k` read
on the Riemann sphere. -/
theorem hasStructureGroup_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).HasStructureGroup
      diffPlus :=
  SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun _ _ _ ↦ det_coordChangeL_trivializationAt f

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle preserve the Fubini–Study form `OnePoint.fubiniStudyForm`: over `x` they are those of the
flat sphere bundle over `f x`, half-turns of the Riemann sphere. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) :=
  SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun _ _ _ ↦ det_coordChangeL_trivializationAt f

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle are locally constant in the base point: over `y` they are those of the flat sphere bundle
over `f y`. -/
theorem coordChangeLocallyConstant_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).CoordChangeLocallyConstant :=
  SymplecticGeometry.Bundle.coordChangeLocallyConstant_unitVectorsAtlas _ fun b b' x hx hx' ↦ by
    simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_baseSet,
      Set.mem_preimage] at hx hx'
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.coordChangeL_pullback]
    exact (f.contMDiff.continuous.tendsto x).eventually
      (eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore hx hx')

/-- The vertical Chern number of `SymplecticGeometry.verticalChernNumber` is defined for the
sections of the pull-back of the flat sphere bundle. -/
noncomputable example (s : S → pullback f)
    (hs : ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞ s) :
    ℤ :=
  verticalChernNumber (isContMDiff_unitVectorsAtlas f) (hasStructureGroup_unitVectorsAtlas f) s
    hs

/-- The classification `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface` applies to
the pull-back of the flat sphere bundle: it is diffeomorphic over `S` to exactly one of
`S × OnePoint ℂ` and `ruledSurface S`. -/
example :
    Xor (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
          ∀ y, (Φ y).1 = UnitVectors.proj y)
      (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
          ∀ y, ruledSurface.proj S (Φ y) = UnitVectors.proj y) :=
  exists_diffeomorph_prod_xor_ruledSurface (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_unitVectorsAtlas f)

/-! ### The pulled-back unit section and its vertical bundle -/

/-- The pull-back `f^*ŝ` of the unit section: over `x`, the unit vector `ŝ (f x)` of the fibre of
the flat bundle over `f x`, as the normalization of the pulled-back section `x ↦ s (f x)`. -/
noncomputable def unitSection : S → pullback f :=
  UnitVectors.normalizedSection (EuclideanSpace ℝ (Fin 3))
    (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (sectionPullback (f : S → torus) flatSectionS)
    fun x ↦ by rw [sectionPullback_apply]; exact flatSectionS_ne_zero (f x)

/-- `f^*ŝ` is the normalization of the pulled-back section `x ↦ s (f x)`. -/
theorem unitSection_def :
    unitSection f = UnitVectors.normalizedSection (EuclideanSpace ℝ (Fin 3))
      (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
      (sectionPullback (f : S → torus) flatSectionS)
      fun x ↦ by rw [sectionPullback_apply]; exact flatSectionS_ne_zero (f x) :=
  (rfl)

/-- The vector of `f^*ŝ` at `x` is `ŝ (f x)`. -/
@[simp]
theorem val_unitSection (x : S) :
    (unitSection f x).val =
      ⟨x, sectionPullback (f : S → torus) flatUnitS x⟩ := by
  rw [unitSection_def]
  -- The two sides differ only in the norm and scalar multiplication instances, those of the
  -- pull-back fibre against those of the fibre over `f x`, which agree by definition.
  exact (UnitVectors.val_normalizedSection _ _ x).trans
    (by rw [sectionPullback_apply, sectionPullback_apply, flatUnitS_eq_normalize]; rfl)

/-- `f^*ŝ` is a section of the pull-back of the flat sphere bundle. -/
@[simp]
theorem proj_unitSection (x : S) : UnitVectors.proj (unitSection f x) = x := by
  rw [UnitVectors.proj_def, val_unitSection]

/-- The map to the flat sphere bundle sends `f^*ŝ x` to `ŝ (f x)`. -/
theorem lift_unitSection (x : S) :
    lift f (unitSection f x) = flatSphereBundle.unitSection (f x) := by
  ext1
  rw [lift_def, flatSphereBundle.val_unitSection]
  refine (UnitVectors.val_mk _ _).trans ?_
  rw [val_unitSection, sectionPullback_apply]
  rfl

/-- The pulled-back section `sectionPullback f s` of `f *ᵖ flatVectorBundleCore.Fiber` is
smooth. -/
private theorem contMDiff_flatSectionS_comp :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x
        (sectionPullback (f : S → torus) flatSectionS x) :=
  (Bundle.Pullback.contMDiff_mk_iff f f.contMDiff).2 (by
    simpa only [sectionPullback_apply, Function.comp_def] using
      contMDiff_flatSectionS.comp f.contMDiff)

/-- `f^*ŝ` is a smooth section of the pull-back of the flat sphere bundle. -/
theorem contMDiff_unitSection :
    ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (unitSection f) :=
  UnitVectors.contMDiff_normalizedSection le_rfl (contMDiff_flatSectionS_comp f) _

/-- The fibre of `f *ᵖ ŝ^⊥` over `x`, the plane `ŝ^⊥` over `f x`, is the orthogonal complement of
`ŝ (f x)` in the fibre of `f *ᵖ flatVectorBundleCore.Fiber` over `x`: the identity on vectors. -/
noncomputable def unitSectionOrthogonalEquiv (x : S) :
    ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x ≃L[ℝ]
      ((ℝ ∙ sectionPullback (f : S → torus) flatUnitS x)ᗮ :
        Submodule ℝ (((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x)) :=
  ContinuousLinearEquiv.ofEq _ _
    (by rw [sectionPullback_apply]; exact flatUnitSOrthogonal_def (f x))

/-- `unitSectionOrthogonalEquiv f x` does not change the underlying vector. -/
@[simp]
theorem coe_unitSectionOrthogonalEquiv_apply (x : S)
    (w : ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x) :
    (unitSectionOrthogonalEquiv f x w : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x) =
      (w : flatUnitSOrthogonal (f x)).val :=
  ContinuousLinearEquiv.coe_ofEq_apply _ w

/-- The fibre of `f *ᵖ ŝ^⊥` over `x` is isomorphic to the vertical space of the pull-back of the
flat sphere bundle at `f^*ŝ x`, the kernel of the derivative of its projection there: by
`unitSectionOrthogonalEquiv` and the inverse of
`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv`. -/
noncomputable def unitSectionVerticalEquiv (x : S) :
    ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x ≃L[ℝ]
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        (𝓡 2) UnitVectors.proj (unitSection f x)).ker :=
  ((unitSectionOrthogonalEquiv f x).trans
    (Bundle.orthogonalSpanEquivOfEq (val_unitSection f x))).trans
    (UnitVectors.mfderivProjKerEquiv (unitSection f x)).symm

/-- `unitSectionVerticalEquiv f x` is the inverse of `mfderivProjKerEquiv` at `f^*ŝ x`, after
`unitSectionOrthogonalEquiv f x`. -/
theorem unitSectionVerticalEquiv_def (x : S) :
    unitSectionVerticalEquiv f x =
      ((unitSectionOrthogonalEquiv f x).trans
        (Bundle.orthogonalSpanEquivOfEq (val_unitSection f x))).trans
        (UnitVectors.mfderivProjKerEquiv (unitSection f x)).symm :=
  (rfl)

/-- The vertical vector `unitSectionVerticalEquiv f x w` at `f^*ŝ x` is the derivative, at
`ŝ (f x)`, of the inclusion of the fibre over `x`, applied to `w`. -/
@[simp]
theorem mfderiv_val_unitSectionVerticalEquiv_apply (x : S)
    (w : ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (fun p : pullback f ↦ p.val) (unitSection f x)
        (unitSectionVerticalEquiv f x w).val =
      mfderiv 𝓘(ℝ, ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x)
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (TotalSpace.mk x : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x →
          TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber))
        (sectionPullback (f : S → torus) flatUnitS x)
        (w : flatUnitSOrthogonal (f x)).val := by
  rw [unitSectionVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]
  exact UnitVectors.mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply
    (val_unitSection f x) _

/-- **`f *ᵖ ŝ^⊥` is the vertical bundle along `f^*ŝ`.** For any proof `hD` that the vertical
spaces of the pull-back of the flat sphere bundle form a smooth distribution, the isomorphisms
`unitSectionVerticalEquiv f x` form a smooth map from the total space of `f *ᵖ ŝ^⊥` to that of
the pull-back along `f^*ŝ` of the vertical bundle, with the bundle structure that `hD` gives. -/
theorem contMDiff_unitSectionVerticalEquiv
    (hD : IsContMDiffDistribution
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) -
        finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun p : pullback f ↦
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
          (𝓡 2) UnitVectors.proj p).ker) :
    letI := hD.fiberBundle
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ))
      ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
      (fun v : TotalSpace (Fin 2 → ℝ) ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) ↦
        TotalSpace.mk' (Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
            EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
          (E := ((⟨unitSection f, (contMDiff_unitSection f).continuous⟩ : C(S, pullback f)) :
              S → pullback f) *ᵖ fun p ↦
            (mfderiv
              𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
              (𝓡 2) UnitVectors.proj p).ker)
          v.proj (unitSectionVerticalEquiv f v.proj v.snd)) := by
  let := hD.fiberBundle
  have hσ : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x
        (sectionPullback (f : S → torus) flatUnitS x) :=
    (UnitVectors.contMDiff_val.comp (contMDiff_unitSection f)).congr
      fun x ↦ (val_unitSection f x).symm
  have hW := Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton hσ
    (fun x ↦ by rw [sectionPullback_apply]; exact flatUnitS_ne_zero (f x))
    (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (k := 2) (by simp)
  let := subbundleTopology (EuclideanSpace ℝ (Fin 3)) (F' := Fin 2 → ℝ)
    (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    fun x ↦ (ℝ ∙ sectionPullback (f : S → torus) flatUnitS x)ᗮ
  let := hW.fiberBundle
  -- The identity on vectors is smooth from `f *ᵖ ŝ^⊥` to the subbundle `x ↦ (ℝ ∙ ŝ (f x))ᗮ` of
  -- `f *ᵖ ℝ³`: both include smoothly in `f *ᵖ ℝ³`.
  have hΦ := hW.contMDiff_totalSpace_mk le_rfl
    (Bundle.Pullback.contMDiff_fiberwise (fun y (w : flatUnitSOrthogonal y) ↦
        (w : flatVectorBundleCore.Fiber y))
      hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiff_totalSpace_inclusion f
      f.contMDiff)
    fun v ↦ (unitSectionOrthogonalEquiv f v.proj v.snd).property
  refine (UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq
    (contMDiff_unitSection f) (val_unitSection f) hW hD |>.comp hΦ).congr fun v ↦ ?_
  rw [unitSectionVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]
  -- What is left is that `unitSectionOrthogonalEquiv` sends `v.snd` to the vector `v.snd` of
  -- the subbundle, which `coe_unitSectionOrthogonalEquiv_apply` gives.
  rw [Function.comp_apply]
  exact congrArg _ (congrArg _ (congrArg _
    (Subtype.ext (coe_unitSectionOrthogonalEquiv_apply f v.proj v.snd))))

section ChernNumber

/-- **The vertical Chern number along `f^*ŝ` and the degree.** The vertical Chern number of the
pull-back of the flat sphere bundle along `f^*ŝ` is congruent modulo `2` to the mapping degree of
`f` times the first Chern number of `ŝ^⊥` with the complex structure `w ↦ ŝ × w`, for the
orientations of `S` and of the torus. -/
theorem verticalChernNumber_unitSection_modEq :
    verticalChernNumber (isContMDiff_unitVectorsAtlas f) (hasStructureGroup_unitVectorsAtlas f)
        (unitSection f) (contMDiff_unitSection f) ≡
      degree S.o torus.o f * Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber
        [ZMOD 2] := by
  have hD := (isContMDiff_unitVectorsAtlas f).isContMDiffDistribution_ker_mfderiv
    (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  have h := verticalChernNumber_modEq_symplecticChernNumber (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_unitVectorsAtlas f) (unitSection f) (contMDiff_unitSection f) hD (by simp)
    ℂ _ (contMDiff_unitSectionVerticalEquiv f hD)
    (isNondegenerate_flatUnitSOrthogonalForm.pullback f f.contMDiff)
  rwa [Bundle.symplecticChernNumber_pullback _ finrank_euclideanSpace_fin ℂ _
      finrank_euclideanSpace_fin isNondegenerate_flatUnitSOrthogonalForm,
    symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal tames_flatUnitSOrthogonalForm,
    Manifold.Orientation.degree_toHomologicalOrientation_eq_degree
      (E := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin _ _ (f.contMDiff.of_le (by simp))
      (map_continuous f).isProperMap] at h


end ChernNumber

end flatSphereBundle.pullback

end SymplecticGeometry

end
