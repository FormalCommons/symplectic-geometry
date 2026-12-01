/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat.Pullback
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
import SymplecticGeometry.Topology.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint
import SymplecticGeometry.Geometry.Symplectic.Fibration.ProductCompatible

/-!
# The fibre form of the flat sphere bundle

The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the flat
sphere bundle `SymplecticGeometry.flatSphereBundle` over the torus are locally constant in the
base point (`SymplecticGeometry.flatSphereBundle.coordChangeLocallyConstant_unitVectorsAtlas`), and
they preserve the Fubini–Study form `σ₀ = OnePoint.fubiniStudyForm`
(`SymplecticGeometry.flatSphereBundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`), both
in `SphereBundle/Flat/Basic.lean`. So `σ₀` descends to the flat sphere bundle: the form
`SymplecticGeometry.flatSphereBundle.fiberForm`, written `Θ`, is
`TauCeti.MapFiber.Atlas.descendForm` (`FiberBundle/RestrictsTo.lean`) of this atlas. Every chart
reads `Θ` on its source as the pull-back of `σ₀` along its fibre coordinate
(`SymplecticGeometry.flatSphereBundle.fiberForm_apply_eq_mpullback_snd_trivAt`), also after a
pull-back along any differentiable map
(`SymplecticGeometry.flatSphereBundle.mpullback_fiberForm_apply_eq_mpullback_snd_trivAt`). Hence
`Θ` is closed (`SymplecticGeometry.flatSphereBundle.isClosed_fiberForm`), since `σ₀` is
(`OnePoint.mextDeriv_fubiniStudyForm`), it has square zero
(`SymplecticGeometry.flatSphereBundle.wedge_fiberForm_self`), since `σ₀ ∧ σ₀` is a four-form on a
surface, and it restricts to `σ₀` on every fibre
(`SymplecticGeometry.flatSphereBundle.restrictsTo_fiberForm`).

The same holds for the pull-back `SymplecticGeometry.flatSphereBundle.pullback f` of the flat
sphere bundle along a smooth map `f` from a surface to the torus
(`SphereBundle/Flat/Pullback.lean`), whose atlas has the same two properties under the same names
in the namespace `SymplecticGeometry.flatSphereBundle.pullback`:
its form is `SymplecticGeometry.flatSphereBundle.pullback.fiberForm f`. It is the pull-back of `Θ`
along the smooth map `SymplecticGeometry.flatSphereBundle.pullback.lift f` to the flat sphere
bundle (`SymplecticGeometry.flatSphereBundle.pullback.mpullback_lift_fiberForm`, and
`SymplecticGeometry.flatSphereBundle.pullback.smoothForm_mpullback_lift_fiberForm` for the smooth
pull-back), since the chart of the pull-back at `b` reads a unit vector as the chart of the flat
sphere bundle at `f b` reads its image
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
* `flatSphereBundle.pullback.isOrientedCompatible_smul_mpullback_add_smul_fiberForm`
  and its variant `..._of_neg`: for an area form `β` on `S` positive for `S.o`, `κ > 0` and
  `t ≠ 0`, the form `κ π^* β + t Θ` on the pull-back is compatible with the oriented atlas
  `unitVectorsAtlas`, for `S.o` on the base and, on the fibre, the complex orientation of the
  Riemann sphere when `t > 0` and its opposite when `t < 0`. Every chart reads it as the product
  of the area forms `κ β` and `t σ₀`, so this is a case of
  `TauCeti.MapFiber.Atlas.IsOrientedCompatible.of_apply_eq_mpullback_snd_trivAt`
  (`Fibration/ProductCompatible.lean`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti TauCeti.MapFiber.Atlas ClosedConnectedOrientedSurface
open SymplecticGeometry.Bundle (UnitVectors unitVectorsAtlas)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace flatSphereBundle

/-- The **fibre form** `Θ` of the flat sphere bundle: the Fubini–Study form
`OnePoint.fubiniStudyForm` of the Riemann sphere, descended along `unitVectorsAtlas`. At a point
`x` it is the pull-back of the Fubini–Study form along the fibre coordinate of the chart over the
projection of `x`, and every chart reads it in this way on its source
(`fiberForm_apply_eq_mpullback_snd_trivAt`). -/
noncomputable def fiberForm :
    SmoothForm 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      flatSphereBundle ℝ 2 :=
  descendForm isContMDiff_unitVectorsAtlas hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    coordChangeLocallyConstant_unitVectorsAtlas

theorem fiberForm_def :
    fiberForm = descendForm isContMDiff_unitVectorsAtlas
      hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
      coordChangeLocallyConstant_unitVectorsAtlas :=
  (rfl)

/-- Every chart of `unitVectorsAtlas` reads the fibre form `Θ` on its source as the pull-back of
the Fubini–Study form along its fibre coordinate. -/
theorem fiberForm_apply_eq_mpullback_snd_trivAt {b : torus} {x : flatSphereBundle}
    (hx : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).source) :
    fiberForm.val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b y).2)
      OnePoint.fubiniStudyForm.val x :=
  descendForm_apply_eq_mpullback_snd_trivAt hx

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
      OnePoint.fubiniStudyForm.val p :=
  mpullback_descendForm_apply_eq_mpullback_snd_trivAt hΦ hp

/-- The fibre form `Θ` is closed. -/
theorem isClosed_fiberForm : fiberForm.IsClosed :=
  isClosed_descendForm ((SmoothForm.isClosed_def _).2 OnePoint.mextDeriv_fubiniStudyForm)

/-- The fibre form `Θ` has square zero: `Θ ∧ Θ = 0`. -/
theorem wedge_fiberForm_self : RoughForm.wedge fiberForm.val fiberForm.val = 0 :=
  -- On the Riemann sphere, a surface, `σ₀ ∧ σ₀` is a four-form, so it vanishes.
  wedge_descendForm_self (funext fun _ ↦ ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp))

/-- The fibre form `Θ` restricts to the Fubini–Study form along `unitVectorsAtlas`: its pull-back
along the fibre inclusion of every chart over every point of its base set is
`OnePoint.fubiniStudyForm`. -/
theorem restrictsTo_fiberForm :
    (unitVectorsAtlas flatVectorBundleCore.Fiber).RestrictsTo OnePoint.fubiniStudyForm
      fiberForm :=
  restrictsTo_descendForm

end flatSphereBundle

/-! ### The pull-back to a surface -/

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

namespace flatSphereBundle.pullback

/-- The **fibre form** of the pull-back of the flat sphere bundle along `f`: the Fubini–Study
form `OnePoint.fubiniStudyForm`, descended along `unitVectorsAtlas`. At a point `x` it is the
pull-back of the Fubini–Study form along the fibre coordinate of the chart over the projection of
`x`, and every chart reads it in this way on its source
(`fiberForm_apply_eq_mpullback_snd_trivAt`). -/
noncomputable def fiberForm :
    SmoothForm 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      (pullback f) ℝ 2 :=
  descendForm (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
    (coordChangeLocallyConstant_unitVectorsAtlas f)

theorem fiberForm_def :
    fiberForm f = descendForm (isContMDiff_unitVectorsAtlas f)
      (hasStructureGroup_fubiniStudyForm_unitVectorsAtlas f)
      (coordChangeLocallyConstant_unitVectorsAtlas f) :=
  (rfl)

/-- Every chart of `unitVectorsAtlas` of the pull-back reads its fibre form on its source as the
pull-back of the Fubini–Study form along its fibre coordinate. -/
theorem fiberForm_apply_eq_mpullback_snd_trivAt {b : S} {x : pullback f}
    (hx : x ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).source) :
    (fiberForm f).val x = TauCeti.mpullback
        𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b y).2)
      OnePoint.fubiniStudyForm.val x :=
  descendForm_apply_eq_mpullback_snd_trivAt hx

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
      OnePoint.fubiniStudyForm.val p :=
  mpullback_descendForm_apply_eq_mpullback_snd_trivAt hΦ hp

/-- The fibre form of the pull-back is closed. -/
theorem isClosed_fiberForm : (fiberForm f).IsClosed :=
  isClosed_descendForm ((SmoothForm.isClosed_def _).2 OnePoint.mextDeriv_fubiniStudyForm)

/-- The fibre form of the pull-back has square zero. -/
theorem wedge_fiberForm_self : RoughForm.wedge (fiberForm f).val (fiberForm f).val = 0 :=
  -- On the Riemann sphere, a surface, `σ₀ ∧ σ₀` is a four-form, so it vanishes.
  wedge_descendForm_self (funext fun _ ↦ ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp))

/-- The fibre form of the pull-back restricts to the Fubini–Study form along `unitVectorsAtlas`:
its pull-back along the fibre inclusion of every chart over every point of its base set is
`OnePoint.fubiniStudyForm`. -/
theorem restrictsTo_fiberForm :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).RestrictsTo
      OnePoint.fubiniStudyForm (fiberForm f) :=
  restrictsTo_descendForm

/-! ### The fibre form of the pull-back as a pull-back -/

/-- Over the base set of the chart of `unitVectorsAtlas` at `b`, the fibre coordinate of a unit
vector `q` of the pull-back is that of `lift f q` in the chart of the flat sphere bundle at
`f b`. -/
theorem snd_trivAt_unitVectorsAtlas_lift {b : S} {q : pullback f}
    (hq : UnitVectors.proj q ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).baseSet) :
    ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt (f b) (lift f q)).2 =
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b q).2 := by
  rw [Bundle.unitVectorsAtlas_trivAt_baseSet] at hq
  simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_baseSet,
    Set.mem_preimage] at hq
  rw [Bundle.unitVectorsAtlas_trivAt, Bundle.unitVectorsAtlas_trivAt,
    Trivialization.transFiberHomeomorph_apply, Trivialization.transFiberHomeomorph_apply]
  refine congrArg _ (Subtype.ext ?_)
  rw [Trivialization.coe_unitVectors_apply_snd _ _
      (by rw [UnitVectors.proj_val, proj_lift]; exact hq)
      ((flatSphereBundle.norm_trivializationAt_snd _ _).trans (lift f q).norm_val),
    Trivialization.coe_unitVectors_apply_snd _ _
      (by simpa only [UnitVectors.proj_val, FiberBundle.pullback_trivializationAt',
        Trivialization.pullback_baseSet, Set.mem_preimage] using hq)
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
    (((contMDiff_lift f) p).mdifferentiableAt (by simp)) hsrc,
    fiberForm_apply_eq_mpullback_snd_trivAt f (((unitVectorsAtlas _).trivAt _).mem_source.2 hp)]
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

/-- The fibre form of the pull-back of the flat sphere bundle along `f` is the smooth pull-back
of the fibre form `Θ` of the flat sphere bundle along `lift f`. -/
theorem smoothForm_mpullback_lift_fiberForm :
    SmoothForm.mpullback (lift f) (contMDiff_lift f) flatSphereBundle.fiberForm = fiberForm f :=
  Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (mpullback_lift_fiberForm f))


/-! ### Compatible forms on the pull-back -/

/-- The form `κ π^* β + t Θ` on the pull-back of the flat sphere bundle along `f` is compatible
with the oriented atlas `unitVectorsAtlas`, for `S.o` on the base and an orientation `oF` of the
fibre for which `t σ₀` is positive. -/
private theorem isOrientedCompatible_smul_mpullback_add_smul_fiberForm_of_isPositive
    {β : SmoothTwoForm (𝓡 2) S} (hβ : S.o.IsPositive β.val) {κ : ℝ} (hκ : 0 < κ) (t : ℝ)
    {oF : Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2)}
    (hoF : oF.IsPositive (t • OnePoint.fubiniStudyForm.val)) :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).IsOrientedCompatible
      (isContMDiff_unitVectorsAtlas f) S.o oF
      (κ • SmoothForm.mpullback _ (isContMDiff_unitVectorsAtlas f).contMDiff_proj β +
        t • fiberForm f) := by
  rw [add_comm, ← map_smul]
  refine .of_apply_eq_mpullback_snd_trivAt _ (σ := t • OnePoint.fubiniStudyForm) hoF
    ((isClosed_fiberForm f).smul t) (fun b x hx ↦ ?_) (hβ.smul hκ)
  rw [Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, TauCeti.mpullback_smul,
    Pi.smul_apply, fiberForm_apply_eq_mpullback_snd_trivAt f hx]

/-- **Compatible forms on the pull-back of the flat sphere bundle.** For a two-form `β` on `S`
positive for `S.o`, `κ > 0` and `t > 0`, the form `κ π^* β + t Θ` on the pull-back of the flat
sphere bundle along `f`, for its projection `π` and its fibre form `Θ`, is compatible with the
oriented atlas `unitVectorsAtlas`, for `S.o` on the base and the complex orientation
`complexCurveOrientation ℂ (OnePoint ℂ)` on the fibre. -/
theorem isOrientedCompatible_smul_mpullback_add_smul_fiberForm {β : SmoothTwoForm (𝓡 2) S}
    (hβ : S.o.IsPositive β.val) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).IsOrientedCompatible
      (isContMDiff_unitVectorsAtlas f) S.o (complexCurveOrientation ℂ (OnePoint ℂ))
      (κ • SmoothForm.mpullback _ (isContMDiff_unitVectorsAtlas f).contMDiff_proj β +
        t • fiberForm f) :=
  isOrientedCompatible_smul_mpullback_add_smul_fiberForm_of_isPositive f hβ hκ t
    (OnePoint.isPositive_fubiniStudyForm.smul ht)

/-- **Compatible forms on the pull-back of the flat sphere bundle, for a negative fibre
coefficient.** For a two-form `β` on `S` positive for `S.o`, `κ > 0` and `t < 0`, the form
`κ π^* β + t Θ` on the pull-back of the flat sphere bundle along `f` is compatible with the
oriented atlas `unitVectorsAtlas`, for `S.o` on the base and the opposite
`-complexCurveOrientation ℂ (OnePoint ℂ)` of the complex orientation on the fibre. -/
theorem isOrientedCompatible_smul_mpullback_add_smul_fiberForm_of_neg
    {β : SmoothTwoForm (𝓡 2) S} (hβ : S.o.IsPositive β.val) {κ t : ℝ} (hκ : 0 < κ) (ht : t < 0) :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).IsOrientedCompatible
      (isContMDiff_unitVectorsAtlas f) S.o (-complexCurveOrientation ℂ (OnePoint ℂ))
      (κ • SmoothForm.mpullback _ (isContMDiff_unitVectorsAtlas f).contMDiff_proj β +
        t • fiberForm f) :=
  isOrientedCompatible_smul_mpullback_add_smul_fiberForm_of_isPositive f hβ hκ t (by
    simpa using (OnePoint.isPositive_fubiniStudyForm.smul (neg_pos.2 ht)).neg)
end flatSphereBundle.pullback

end SymplecticGeometry

end
