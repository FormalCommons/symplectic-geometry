/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
import SymplecticGeometry.Topology.VectorBundle.Pullback

/-!
# The fibre form of the flat sphere bundle

The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the flat
sphere bundle `SymplecticGeometry.flatSphereBundle` over the torus are the half-turns
`SymplecticGeometry.kleinFourRep k` read on the Riemann sphere. They are locally constant in the
base point (`SymplecticGeometry.flatSphereBundle.eventuallyEq_coordChange_unitVectorsAtlas`, from
Tau Ceti's `IsQuotientCoveringMap.eventually_associatedCore_coordChange_eq` through
`SymplecticGeometry.eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore` and
`SymplecticGeometry.Bundle.eventuallyEq_coordChange_unitVectorsAtlas`), and they preserve the
Fubini–Study form `σ₀ = OnePoint.fubiniStudyForm`
(`SymplecticGeometry.flatSphereBundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`, by
`SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`). So the
pull-backs of `σ₀` along the fibre coordinates of the charts agree where two charts overlap, and
they define one smooth two-form `Θ`, `SymplecticGeometry.flatSphereBundle.fiberForm`: at a point
`x`, the pull-back of `σ₀` along the fibre coordinate of the chart over the projection of `x`.

By `TauCeti.MapFiber.Atlas.glueForm_apply_eq_mpullback_snd_trivAt` (`FiberBundle/RestrictsTo.lean`),
`Θ` is the form glued from `σ₀` by any partition of unity of the torus subordinate to the base sets
(`SymplecticGeometry.flatSphereBundle.fiberForm_val_eq_glueForm`), and every chart reads it as the
pull-back of `σ₀` along its fibre coordinate on its source
(`SymplecticGeometry.flatSphereBundle.fiberForm_apply_eq_mpullback_snd_trivAt`), also after a
pull-back along any differentiable map
(`SymplecticGeometry.flatSphereBundle.mpullback_fiberForm_apply_eq_mpullback_snd_trivAt`). Hence
`Θ` is closed (`SymplecticGeometry.flatSphereBundle.isClosed_fiberForm`), since `σ₀` is
(`OnePoint.mextDeriv_fubiniStudyForm`), it has square zero
(`SymplecticGeometry.flatSphereBundle.wedge_fiberForm_self`), since `σ₀ ∧ σ₀` is a four-form on a
surface, and it restricts to `σ₀` on every fibre
(`SymplecticGeometry.flatSphereBundle.restrictsTo_fiberForm`).

The same holds for the pull-back `SymplecticGeometry.flatSphereBundle.pullback f` of the flat
sphere bundle along a smooth map `f` from a surface to the torus: the linear coordinate changes of
its charts are those of the flat bundle at the images under `f`
(`Bundle.Trivialization.coordChangeL_pullback`), so they are locally constant too, and the form
`SymplecticGeometry.flatSphereBundle.pullback.fiberForm f` is built and characterized in the same
way. It is the pull-back of `Θ` along the map `SymplecticGeometry.flatSphereBundle.pullback.lift f`
to the flat sphere bundle
(`SymplecticGeometry.flatSphereBundle.pullback.mpullback_lift_fiberForm`): that map is smooth
(`SymplecticGeometry.flatSphereBundle.pullback.contMDiff_lift`), and the chart of the pull-back
at `b` reads a unit vector as the chart of the flat sphere bundle at `f b` reads its image
(`SymplecticGeometry.flatSphereBundle.pullback.snd_trivAt_unitVectorsAtlas_lift`).

The form `σ₀` vanishes nowhere (Tau Ceti's `OnePoint.fubiniStudyForm_apply_ne_zero`), is positive
for the orientation `complexCurveOrientation ℂ (OnePoint ℂ)` of the Riemann sphere
(`OnePoint.isPositive_fubiniStudyForm`, `Instances/OnePoint.lean`), and has integral `1` for it
(Tau Ceti's `OnePoint.integralTopForm_fubiniStudyForm`).

## Main definitions

* `SymplecticGeometry.flatSphereBundle.fiberForm`: the closed two-form `Θ` on the flat sphere
  bundle that every chart reads as the Fubini–Study form of the fibre.
* `SymplecticGeometry.flatSphereBundle.pullback.fiberForm`: the same form on the pull-back of the
  flat sphere bundle along a smooth map to the torus.

## Main results

* `SymplecticGeometry.flatSphereBundle.fiberForm_apply_eq_mpullback_snd_trivAt`: every chart
  reads `Θ` on its source as the pull-back of `σ₀` along its fibre coordinate.
* `SymplecticGeometry.flatSphereBundle.isClosed_fiberForm`,
  `SymplecticGeometry.flatSphereBundle.wedge_fiberForm_self`: `Θ` is closed and `Θ ∧ Θ = 0`.
* `SymplecticGeometry.flatSphereBundle.restrictsTo_fiberForm`: `Θ` restricts to `σ₀` on the
  fibres.
* The same statements for `SymplecticGeometry.flatSphereBundle.pullback.fiberForm f`, and
  `SymplecticGeometry.flatSphereBundle.pullback.mpullback_lift_fiberForm`: it is the pull-back of
  `Θ` along `lift f`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti TauCeti.MapFiber.Atlas ClosedConnectedOrientedSurface
open SymplecticGeometry.Bundle (UnitVectors unitVectorsAtlas)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

/-- The linear coordinate changes of the charts `trivializationAt ℝ³ _ b` of the flat rank-three
bundle are locally constant in the base point: they are values of `kleinFourRep` at the locally
constant deck transformations between the local sections of the square map. -/
theorem eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore {b b' x : torus}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).baseSet)
    (hx' :
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b').baseSet) :
    (fun y ↦ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).coordChangeL
        ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b') y) =ᶠ[𝓝 x]
      fun _ ↦
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).coordChangeL
          ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b') x := by
  filter_upwards [(isQuotientCoveringMap_npowTorus 2).eventually_associatedCore_coordChange_eq
      kleinFourRep (e := flatVectorBundleCore.indexAt b) (e' := flatVectorBundleCore.indexAt b')
      ⟨hx, hx'⟩,
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).open_baseSet.mem_nhds
      hx,
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber
      b').open_baseSet.mem_nhds hx'] with y hy hyb hyb'
  refine ContinuousLinearEquiv.coe_inj.1 ?_
  rw [VectorBundleCore.trivializationAt_coordChangeL _ ⟨hyb, hyb'⟩,
    VectorBundleCore.trivializationAt_coordChangeL _ ⟨hx, hx'⟩, hy]

namespace flatSphereBundle

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the flat sphere bundle are locally
constant in the base point: they are the half-turns `kleinFourRep k`, read on the Riemann sphere,
of the locally constant transitions of the flat bundle. -/
theorem eventuallyEq_coordChange_unitVectorsAtlas {b b' x : torus}
    (hx : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).baseSet)
    (hx' : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b').baseSet) :
    (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).coordChange
        ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b') y) =ᶠ[𝓝 x]
      fun _ ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).coordChange
        ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b') x := by
  rw [Bundle.unitVectorsAtlas_trivAt_baseSet] at hx hx'
  exact Bundle.eventuallyEq_coordChange_unitVectorsAtlas
    (fun q _ ↦ norm_trivializationAt_snd b q)
    (fun q _ ↦ norm_trivializationAt_snd b' q) hx hx'
    (eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore hx hx')

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the flat sphere bundle preserve the
Fubini–Study form `OnePoint.fubiniStudyForm`: they are half-turns of the Riemann sphere. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas :
    (unitVectorsAtlas flatVectorBundleCore.Fiber).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) :=
  Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas flatVectorBundleCore.Fiber
    (fun b q _ ↦ norm_trivializationAt_snd b q) fun _ _ _ ↦
      det_coordChangeL_trivializationAt_flatVectorBundleCore

/-- There is a partition of unity of the torus subordinate to the base sets of the charts of
`unitVectorsAtlas`. -/
theorem exists_isSubordinate_baseSet_unitVectorsAtlas :
    ∃ ρ : SmoothPartitionOfUnity torus (𝓡 2) torus Set.univ,
      ρ.IsSubordinate fun i ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt i).baseSet :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ _
    (fun b ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).open_baseSet) fun b _ ↦
      Set.mem_iUnion.2 ⟨b, (unitVectorsAtlas flatVectorBundleCore.Fiber).mem_baseSet_trivAt b⟩

/-- The form glued from the Fubini–Study form along `unitVectorsAtlas` is, at a point `x`, the
pull-back of the Fubini–Study form along the fibre coordinate of the chart over the projection
of `x`. -/
private theorem glueForm_apply_eq {ρ : SmoothPartitionOfUnity torus (𝓡 2) torus Set.univ}
    (hρ : ρ.IsSubordinate fun i ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt i).baseSet)
    (x : flatSphereBundle) :
    glueForm (unitVectorsAtlas flatVectorBundleCore.Fiber) ρ
        (fun _ ↦ OnePoint.fubiniStudyForm.val) x =
      TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (UnitVectors.proj x) y).2)
        OnePoint.fubiniStudyForm.val x :=
  glueForm_apply_eq_mpullback_snd_trivAt isContMDiff_unitVectorsAtlas (by simp)
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas) hρ
    (((unitVectorsAtlas _).trivAt _).mem_source.2 ((unitVectorsAtlas _).mem_baseSet_trivAt _))

/-- The **fibre form** `Θ` of the flat sphere bundle: at a point `x`, the pull-back of the
Fubini–Study form `OnePoint.fubiniStudyForm` of the Riemann sphere along the fibre coordinate of
the chart of `unitVectorsAtlas` over the projection of `x`. Every chart reads it in this way on its
source (`fiberForm_apply_eq_mpullback_snd_trivAt`). -/
noncomputable def fiberForm :
    SmoothForm 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      flatSphereBundle ℝ 2 :=
  ⟨fun x ↦ TauCeti.mpullback
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (UnitVectors.proj x) y).2)
      OnePoint.fubiniStudyForm.val x, by
    obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
    have h := isSmoothForm_glueForm isContMDiff_unitVectorsAtlas hρ
      fun _ ↦ OnePoint.fubiniStudyForm
    rw [funext (glueForm_apply_eq hρ)] at h
    exact h.mem_smoothBundleForms⟩

/-- The value of the fibre form `Θ` at a point, by definition. -/
theorem fiberForm_apply (x : flatSphereBundle) :
    fiberForm.val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (UnitVectors.proj x) y).2)
      OnePoint.fubiniStudyForm.val x :=
  (rfl)

/-- The fibre form `Θ` is the form glued from the Fubini–Study form by any partition of unity of
the torus subordinate to the base sets of the charts. -/
theorem fiberForm_val_eq_glueForm {ρ : SmoothPartitionOfUnity torus (𝓡 2) torus Set.univ}
    (hρ : ρ.IsSubordinate fun i ↦
      ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt i).baseSet) :
    fiberForm.val =
      glueForm (unitVectorsAtlas flatVectorBundleCore.Fiber) ρ
        fun _ ↦ OnePoint.fubiniStudyForm.val :=
  funext fun x ↦ (fiberForm_apply x).trans (glueForm_apply_eq hρ x).symm

/-- Every chart of `unitVectorsAtlas` reads the fibre form `Θ` on its source as the pull-back of
the Fubini–Study form along its fibre coordinate. -/
theorem fiberForm_apply_eq_mpullback_snd_trivAt {b : torus} {x : flatSphereBundle}
    (hx : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).source) :
    fiberForm.val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b y).2)
      OnePoint.fubiniStudyForm.val x := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
  rw [fiberForm_val_eq_glueForm hρ]
  exact glueForm_apply_eq_mpullback_snd_trivAt isContMDiff_unitVectorsAtlas (by simp)
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas) hρ hx

/-- For a map `Φ` to the flat sphere bundle, differentiable at `p`, with `Φ p` in the source of
the chart `trivAt b` of `unitVectorsAtlas`, the pull-back of the fibre form `Θ` along `Φ` at `p`
is the pull-back of the Fubini–Study form along `q ↦ (trivAt b (Φ q)).2`. -/
theorem mpullback_fiberForm_apply_eq_mpullback_snd_trivAt {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] {Φ : X → flatSphereBundle} {p : X}
    (hΦ : MDifferentiableAt IX
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) Φ p)
    {b : torus} (hp : Φ p ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).source) :
    TauCeti.mpullback IX _ Φ fiberForm.val p = TauCeti.mpullback IX 𝓘(ℝ, ℂ)
      (fun q ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b (Φ q)).2)
      OnePoint.fubiniStudyForm.val p := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
  rw [fiberForm_val_eq_glueForm hρ]
  exact mpullback_glueForm_apply_eq_mpullback_snd_trivAt isContMDiff_unitVectorsAtlas (by simp)
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas) hρ hΦ hp

/-- The fibre form `Θ` is closed. -/
theorem isClosed_fiberForm : fiberForm.IsClosed := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
  rw [SmoothForm.isClosed_def, fiberForm_val_eq_glueForm hρ]
  exact mextDeriv_glueForm_eq_zero isContMDiff_unitVectorsAtlas
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas) hρ
    ((SmoothForm.isClosed_def _).2 OnePoint.mextDeriv_fubiniStudyForm)

/-- The fibre form `Θ` has square zero: `Θ ∧ Θ = 0`. -/
theorem wedge_fiberForm_self : RoughForm.wedge fiberForm.val fiberForm.val = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
  rw [fiberForm_val_eq_glueForm hρ]
  -- On the Riemann sphere, a surface, `σ₀ ∧ σ₀` is a four-form, so it vanishes.
  exact wedge_glueForm_self_eq_zero isContMDiff_unitVectorsAtlas (by simp)
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas) hρ
    (funext fun _ ↦ ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp))

/-- The fibre form `Θ` restricts to the Fubini–Study form along `unitVectorsAtlas`: its pull-back
along the fibre inclusion of every chart over every point of its base set is
`OnePoint.fubiniStudyForm`. -/
theorem restrictsTo_fiberForm :
    (unitVectorsAtlas flatVectorBundleCore.Fiber).RestrictsTo OnePoint.fubiniStudyForm
      fiberForm := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas
  exact restrictsTo_glueForm isContMDiff_unitVectorsAtlas
    hasStructureGroup_fubiniStudyForm_unitVectorsAtlas hρ (fiberForm_val_eq_glueForm hρ)

end flatSphereBundle

/-! ### The pull-back to a surface -/

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

namespace flatSphereBundle.pullback

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle are locally constant in the base point: over `y` they are those of the flat sphere bundle
over `f y`. -/
theorem eventuallyEq_coordChange_unitVectorsAtlas {b b' x : S}
    (hx : x ∈ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).baseSet)
    (hx' :
      x ∈ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b').baseSet) :
    (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        b).coordChange
          ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b') y)
      =ᶠ[𝓝 x] fun _ ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        b).coordChange
          ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b') x := by
  rw [Bundle.unitVectorsAtlas_trivAt_baseSet] at hx hx'
  refine Bundle.eventuallyEq_coordChange_unitVectorsAtlas
    (fun q _ ↦ norm_trivializationAt_snd f b q) (fun q _ ↦ norm_trivializationAt_snd f b' q) hx hx'
    ?_
  -- The charts of the pull-back are the pull-backs of the charts of the flat bundle
  -- (`FiberBundle.pullback`), whose base sets are preimages under `f`.
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_baseSet, Set.mem_preimage] at hx hx' ⊢
  simp only [Trivialization.coordChangeL_pullback]
  exact (f.contMDiff.continuous.tendsto x).eventually
    (eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore hx hx')

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle preserve the Fubini–Study form `OnePoint.fubiniStudyForm`: over `x` they are those of the
flat sphere bundle over `f x`, half-turns of the Riemann sphere. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) := by
  refine Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun b b' x hx hx' ↦ ?_
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_baseSet, Set.mem_preimage] at hx hx' ⊢
  rw [Trivialization.coordChangeL_pullback]
  exact det_coordChangeL_trivializationAt_flatVectorBundleCore hx hx'

/-- There is a partition of unity of `S` subordinate to the base sets of the charts of
`unitVectorsAtlas` of the pull-back of the flat sphere bundle. -/
theorem exists_isSubordinate_baseSet_unitVectorsAtlas :
    ∃ ρ : SmoothPartitionOfUnity S (𝓡 2) S Set.univ, ρ.IsSubordinate fun i ↦
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt i).baseSet :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ _
    (fun b ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
      b).open_baseSet) fun b _ ↦ Set.mem_iUnion.2
        ⟨b, (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).mem_baseSet_trivAt b⟩

/-- The form glued from the Fubini–Study form along `unitVectorsAtlas` of the pull-back is, at a
point `x`, the pull-back of the Fubini–Study form along the fibre coordinate of the chart over the
projection of `x`. -/
private theorem glueForm_apply_eq {ρ : SmoothPartitionOfUnity S (𝓡 2) S Set.univ}
    (hρ : ρ.IsSubordinate fun i ↦
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt i).baseSet)
    (x : pullback f) :
    glueForm (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)) ρ
        (fun _ ↦ OnePoint.fubiniStudyForm.val) x =
      TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
          (UnitVectors.proj x) y).2)
        OnePoint.fubiniStudyForm.val x :=
  glueForm_apply_eq_mpullback_snd_trivAt (isContMDiff_unitVectorsAtlas f) (by simp)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas f) hρ
    (((unitVectorsAtlas _).trivAt _).mem_source.2 ((unitVectorsAtlas _).mem_baseSet_trivAt _))

/-- The **fibre form** of the pull-back of the flat sphere bundle along `f`: at a point `x`, the
pull-back of the Fubini–Study form `OnePoint.fubiniStudyForm` along the fibre coordinate of the
chart of `unitVectorsAtlas` over the projection of `x`. Every chart reads it in this way on its
source (`fiberForm_apply_eq_mpullback_snd_trivAt`). -/
noncomputable def fiberForm :
    SmoothForm 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      (pullback f) ℝ 2 :=
  ⟨fun x ↦ TauCeti.mpullback
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        (UnitVectors.proj x) y).2)
      OnePoint.fubiniStudyForm.val x, by
    obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
    have h := isSmoothForm_glueForm (isContMDiff_unitVectorsAtlas f) hρ
      fun _ ↦ OnePoint.fubiniStudyForm
    rw [funext (glueForm_apply_eq f hρ)] at h
    exact h.mem_smoothBundleForms⟩

/-- The value of the fibre form of the pull-back at a point, by definition. -/
theorem fiberForm_apply (x : pullback f) :
    (fiberForm f).val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        (UnitVectors.proj x) y).2)
      OnePoint.fubiniStudyForm.val x :=
  (rfl)

/-- The fibre form of the pull-back is the form glued from the Fubini–Study form by any partition
of unity of `S` subordinate to the base sets of the charts. -/
theorem fiberForm_val_eq_glueForm {ρ : SmoothPartitionOfUnity S (𝓡 2) S Set.univ}
    (hρ : ρ.IsSubordinate fun i ↦
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt i).baseSet) :
    (fiberForm f).val =
      glueForm (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)) ρ
        fun _ ↦ OnePoint.fubiniStudyForm.val :=
  funext fun x ↦ (fiberForm_apply f x).trans (glueForm_apply_eq f hρ x).symm

/-- Every chart of `unitVectorsAtlas` of the pull-back reads its fibre form on its source as the
pull-back of the Fubini–Study form along its fibre coordinate. -/
theorem fiberForm_apply_eq_mpullback_snd_trivAt {b : S} {x : pullback f}
    (hx : x ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).source) :
    (fiberForm f).val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b y).2)
      OnePoint.fubiniStudyForm.val x := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
  rw [fiberForm_val_eq_glueForm f hρ]
  exact glueForm_apply_eq_mpullback_snd_trivAt (isContMDiff_unitVectorsAtlas f) (by simp)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas f) hρ hx

/-- For a map `Φ` to the pull-back of the flat sphere bundle, differentiable at `p`, with `Φ p`
in the source of the chart `trivAt b` of `unitVectorsAtlas`, the pull-back of the fibre form along
`Φ` at `p` is the pull-back of the Fubini–Study form along `q ↦ (trivAt b (Φ q)).2`. -/
theorem mpullback_fiberForm_apply_eq_mpullback_snd_trivAt {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] {Φ : X → pullback f} {p : X}
    (hΦ : MDifferentiableAt IX
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) Φ p)
    {b : S}
    (hp : Φ p ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).source) :
    TauCeti.mpullback IX _ Φ (fiberForm f).val p = TauCeti.mpullback IX 𝓘(ℝ, ℂ)
      (fun q ↦
        ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b (Φ q)).2)
      OnePoint.fubiniStudyForm.val p := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
  rw [fiberForm_val_eq_glueForm f hρ]
  exact mpullback_glueForm_apply_eq_mpullback_snd_trivAt (isContMDiff_unitVectorsAtlas f)
    (by simp) (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas f) hρ hΦ hp

/-- The fibre form of the pull-back is closed. -/
theorem isClosed_fiberForm : (fiberForm f).IsClosed := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
  rw [SmoothForm.isClosed_def, fiberForm_val_eq_glueForm f hρ]
  exact mextDeriv_glueForm_eq_zero (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas f) hρ
    ((SmoothForm.isClosed_def _).2 OnePoint.mextDeriv_fubiniStudyForm)

/-- The fibre form of the pull-back has square zero. -/
theorem wedge_fiberForm_self : RoughForm.wedge (fiberForm f).val (fiberForm f).val = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
  rw [fiberForm_val_eq_glueForm f hρ]
  -- On the Riemann sphere, a surface, `σ₀ ∧ σ₀` is a four-form, so it vanishes.
  exact wedge_glueForm_self_eq_zero (isContMDiff_unitVectorsAtlas f) (by simp)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (fun _ _ _ ↦ eventuallyEq_coordChange_unitVectorsAtlas f) hρ
    (funext fun _ ↦ ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp))

/-- The fibre form of the pull-back restricts to the Fubini–Study form along `unitVectorsAtlas`:
its pull-back along the fibre inclusion of every chart over every point of its base set is
`OnePoint.fubiniStudyForm`. -/
theorem restrictsTo_fiberForm :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).RestrictsTo
      OnePoint.fubiniStudyForm (fiberForm f) := by
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate_baseSet_unitVectorsAtlas f
  exact restrictsTo_glueForm (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f) hρ (fiberForm_val_eq_glueForm f hρ)

/-! ### The fibre form of the pull-back as a pull-back -/

/-- The map `lift f` from the pull-back of the flat sphere bundle to the flat sphere bundle is
smooth: on the total spaces it is the smooth map `Bundle.Pullback.lift f`. -/
theorem contMDiff_lift :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (lift f) :=
  UnitVectors.isSmoothEmbedding_val.contMDiff_iff_comp.2
    (((Pullback.contMDiff_lift f f.contMDiff).comp UnitVectors.contMDiff_val).congr fun p ↦ by
      rw [Function.comp_apply, lift_def]; exact UnitVectors.val_mk _ _)

/-- Over the base set of the chart of `unitVectorsAtlas` at `b`, the fibre coordinate of a unit
vector `q` of the pull-back is that of `lift f q` in the chart of the flat sphere bundle at
`f b`. -/
theorem snd_trivAt_unitVectorsAtlas_lift {b : S} {q : pullback f}
    (hq : UnitVectors.proj q ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).baseSet) :
    ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (f b) (lift f q)).2 =
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b q).2 := by
  rw [Bundle.unitVectorsAtlas_trivAt_baseSet] at hq
  have hq' : f (UnitVectors.proj q) ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber (f b)).baseSet := by
    simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_baseSet, Set.mem_preimage] using hq
  rw [Bundle.unitVectorsAtlas_trivAt, Bundle.unitVectorsAtlas_trivAt,
    Trivialization.transFiberHomeomorph_apply, Trivialization.transFiberHomeomorph_apply]
  refine congrArg _ (Subtype.ext ?_)
  rw [Trivialization.coe_unitVectors_apply_snd _ _
      (by rw [UnitVectors.proj_val, proj_lift]; exact hq')
      ((flatSphereBundle.norm_trivializationAt_snd _ _).trans (lift f q).norm_val),
    Trivialization.coe_unitVectors_apply_snd _ _ (by rwa [UnitVectors.proj_val])
      ((norm_trivializationAt_snd f _ _).trans q.norm_val),
    Pullback.trivializationAt_snd, lift_def]
  exact congrArg (fun z ↦ (trivializationAt _ _ (f b) z).2) (UnitVectors.val_mk _ _)

/-- The fibre form of the pull-back of the flat sphere bundle along `f` is the pull-back of the
fibre form `Θ` of the flat sphere bundle along `lift f`. -/
theorem mpullback_lift_fiberForm :
    TauCeti.mpullback
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      (lift f) flatSphereBundle.fiberForm.val = (fiberForm f).val := by
  funext p
  have hp : UnitVectors.proj p ∈ ((unitVectorsAtlas ((f : S → torus) *ᵖ
      flatVectorBundleCore.Fiber)).trivAt (UnitVectors.proj p)).baseSet :=
    (unitVectorsAtlas _).mem_baseSet_trivAt _
  have hsrc : lift f p ∈
      ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (f (UnitVectors.proj p))).source :=
    ((unitVectorsAtlas _).trivAt _).mem_source.2 (by
      rw [proj_lift]; exact (unitVectorsAtlas _).mem_baseSet_trivAt _)
  rw [flatSphereBundle.mpullback_fiberForm_apply_eq_mpullback_snd_trivAt
    (((contMDiff_lift f) p).mdifferentiableAt (by simp)) hsrc, fiberForm_apply]
  -- Near `p`, the two fibre coordinates agree.
  have hev : (fun q ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt
      (f (UnitVectors.proj p)) (lift f q)).2) =ᶠ[𝓝 p] fun q ↦
        ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
          (UnitVectors.proj p) q).2 := by
    filter_upwards [(((unitVectorsAtlas _).trivAt (UnitVectors.proj p)).open_baseSet.preimage
      (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).continuous_proj).mem_nhds
        hp] with q hq
    exact snd_trivAt_unitVectorsAtlas_lift f hq
  rw [hev.mpullback_eq]

end flatSphereBundle.pullback

end SymplecticGeometry

end
