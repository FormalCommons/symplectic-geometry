/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Symplectic.Manifold.Surface
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Symplectic.Orientation
import SymplecticGeometry.LinearAlgebra.Symplectic.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Forms that every chart reads as a product of area forms

Let `A` be a smooth atlas of `proj : M → B` with model fibre `F`, where `B` and `F` are surfaces
oriented by `oB` and `oF`. Let `τ` be a closed two-form on `M` that every chart `A.trivAt b`
reads on its source as the pull-back of a two-form `σ` on `F` along its fibre coordinate, and let
`β` be a two-form on `B`. If `σ` is positive for `oF` and `β` for `oB`, then `τ + proj^* β` is
compatible with the oriented atlas
(`TauCeti.MapFiber.Atlas.IsOrientedCompatible.of_apply_eq_mpullback_snd_trivAt`).

Through the derivative `D` of a chart at a point `x` with `e x = (b', u)`, the form at `x` on
`D⁻¹ (a₁, w₁)` and `D⁻¹ (a₂, w₂)` is `β_{b'}(a₁, a₂) + σ_u(w₁, w₂)`: the pull-back of the product
of the area forms `β_{b'}` and `σ_u`. It is so nondegenerate, and `D` carries its symplectic
orientation to the product of those of `β_{b'}` and `σ_u`, which are `oB` and `oF`. These are the
shear lemmas `TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear` and
`TauCeti.SymplecticForm.map_orientation_of_apply_symm_eq_prod_shear` with the shear `0`. The
proof follows that of
`SymplecticGeometry.IsCircleConnectionForm.isOrientedCompatible_smul_associatedForm_add`
(`Fibration/WeinsteinCompatible.lean`), where the shear is not `0`.

## Main results

* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.of_apply_eq_mpullback_snd_trivAt`: a closed form
  that the charts read as the pull-back of a positive area form of the fibre, plus the pull-back
  of a positive area form of the base, is compatible with the oriented atlas.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.2
  (Definition 6.2.1).
-/

public section

open Bundle Manifold
open scoped Manifold ContDiff

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M}

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] [FiniteDimensional ℝ EM] in
/-- Let `x` be a point of the source of the chart `e = A.trivAt b`, at which `e` reads `τ` as the
pull-back of `σ` along its fibre coordinate, and `D` the derivative of `e` at `x`. Then
`τ + proj^* β` on `D⁻¹ X` and `D⁻¹ Y` is `β(X.1, Y.1) + σ(X.2, Y.2)`. -/
private theorem add_mpullback_apply_mfderiv_symm (hA : A.IsContMDiff ∞ IB IF IM)
    (β : SmoothTwoForm IB B) {b : B} {x : M} (hx : x ∈ (A.trivAt b).source)
    (hτ : τ.val x = TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x)
    (X Y : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2) :
    (τ + SmoothForm.mpullback proj hA.contMDiff_proj β).bilinFormAt x
        (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).symm X)
        (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).symm Y) =
      β.bilinFormAt _ X.1 Y.1 + σ.bilinFormAt _ X.2 Y.2 := by
  have hd := hA.mdifferentiable_trivAt (by simp) b
  -- The derivative of `e` after `D⁻¹` is the identity.
  have hD (Z : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2) :
      mfderiv IM (IB.prod IF) (A.trivAt b) x ((hd.mfderiv hx).symm Z) = Z :=
    (hd.mfderiv hx).apply_symm_apply Z
  -- The derivative of the projection after `D⁻¹` is the first projection.
  have hπ (Z : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2) :
      mfderiv IM IB proj x ((hd.mfderiv hx).symm Z) = Z.1 := by
    rw [(A.trivAt b).mfderiv_proj_apply hx (hd.mdifferentiableAt hx), hD]
  -- The derivative of the fibre coordinate after `D⁻¹` is the second projection.
  have hsnd (Z : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2) :
      mfderiv IM IF (fun y ↦ ((A.trivAt b) y).2) x ((hd.mfderiv hx).symm Z) = Z.2 := by
    rw [show (fun y ↦ ((A.trivAt b) y).2) = Prod.snd ∘ (A.trivAt b) from rfl,
      mfderiv_comp (f := (A.trivAt b : M → B × F)) x mdifferentiableAt_snd
        (hd.mdifferentiableAt hx), mfderiv_snd]
    -- `ContinuousLinearMap.snd` acts on the tangent spaces of `B` and `F`, which make up the
    -- tangent space of `B × F` only by definition, so `ContinuousLinearMap.comp_apply` does not
    -- match.
    exact congrArg Prod.snd (hD Z)
  have hpx : proj x = ((A.trivAt b) x).1 := ((A.trivAt b).coe_fst hx).symm
  rw [SmoothForm.bilinFormAt_add, SmoothForm.bilinFormAt_mpullback, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.BilinForm.comp_apply, ContinuousLinearMap.coe_coe, hπ, hπ, hpx,
    add_comm]
  congr 1
  simp only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, hτ,
    TauCeti.mpullback_apply_pair, hsnd]

/-- **Forms that the charts read as products of positive area forms are compatible.** Let `A` be
a smooth atlas of `proj : M → B` with a surface `F` as model fibre, over a surface `B`, and let
`oB` and `oF` orient `B` and `F`. Let `σ` be a two-form on `F` positive for `oF`, and `τ` a closed
two-form on `M` that every chart `A.trivAt b` reads at each point of its source as the pull-back
of `σ` along its fibre coordinate `y ↦ (A.trivAt b y).2`. Then for every two-form `β` on `B`
positive for `oB`, the form `τ + proj^* β` is compatible with the oriented atlas `A`, for `oB` on
the base and `oF` on the fibre. -/
theorem IsOrientedCompatible.of_apply_eq_mpullback_snd_trivAt (hA : A.IsContMDiff ∞ IB IF IM)
    {oB : TauCeti.Manifold.Orientation IB B (Fin 2)}
    {oF : TauCeti.Manifold.Orientation IF F (Fin 2)} (hσ : oF.IsPositive σ.val)
    (hτc : τ.IsClosed)
    (hτ : ∀ b, ∀ x ∈ (A.trivAt b).source,
      τ.val x = TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x)
    {β : SmoothTwoForm IB B} (hβ : oB.IsPositive β.val) :
    A.IsOrientedCompatible hA oB oF (τ + SmoothForm.mpullback proj hA.contMDiff_proj β) := by
  have hEB : Module.finrank ℝ EB = 2 := by simpa using oB.card_eq.symm
  have hEF : Module.finrank ℝ EF = 2 := by simpa using oF.card_eq.symm
  have hσ' : σ.IsNondegenerate := hσ.isSymplectic.isNondegenerate
  have hβ' : β.IsNondegenerate := hβ.isSymplectic.isNondegenerate
  have hd (b : B) := hA.mdifferentiable_trivAt (by simp) b
  -- The form restricts to `σ` on the fibres, since `proj^* β` vanishes there.
  have hR : A.RestrictsTo σ (τ + SmoothForm.mpullback proj hA.contMDiff_proj β) :=
    (restrictsTo_add_iff (restrictsTo_of_apply_eq_mpullback_snd_trivAt hA hτ) _).2
      fun b _ hb' ↦ by
        rw [SmoothForm.coe_mpullback]
        exact (A.trivAt b).mpullback_fiberInclusionMap_mpullback_eq_zero hb' two_ne_zero
          β.val
  -- Through the derivative of a chart, the form is the product of the area forms of `β` and `σ`.
  have key (b : B) {x : M} (hx : x ∈ (A.trivAt b).source)
      (X Y : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2) :
      (τ + SmoothForm.mpullback proj hA.contMDiff_proj β).bilinFormAt x
          (((hd b).mfderiv hx).toLinearEquiv.symm X) (((hd b).mfderiv hx).toLinearEquiv.symm Y) =
        hβ'.symplecticFormAt ((A.trivAt b) x).1 X.1 Y.1 +
          hσ'.symplecticFormAt ((A.trivAt b) x).2 (X.2 + (0 : _ →ₗ[ℝ] _) X.1)
            (Y.2 + (0 : _ →ₗ[ℝ] _) Y.1) := by
    rw [TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero, add_zero]
    exact add_mpullback_apply_mfderiv_symm hA β hx (hτ b x hx) X Y
  have hω : SmoothTwoForm.IsNondegenerate
      (τ + SmoothForm.mpullback proj hA.contMDiff_proj β) := by
    refine SmoothTwoForm.isNondegenerate_def.2 fun x ↦ ?_
    exact TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear _ _ 0 _
      (key _ ((A.trivAt _).mem_source.2 (A.mem_baseSet_trivAt _)))
  have hP : Module.finrank ℝ (EB × EF) = 2 + 2 := by rw [Module.finrank_prod, hEB, hEF]
  have hM (b : B) {x : M} (hx : x ∈ (A.trivAt b).source) : Module.finrank ℝ EM = 2 + 2 := by
    -- The tangent space of `M` at `x` is `EM` by definition.
    exact ((hd b).mfderiv hx).toLinearEquiv.finrank_eq.trans hP
  refine .of_isPositive_mpullback
    ⟨hτc.add ((SmoothForm.isClosed_of_finrank_le hEB.le β).mpullback _ _), hω⟩
    (fun b _ hb' ↦ by rw [hR.mpullback_fiberInclusionMap_eq hA hb']; exact hσ)
    fun b x hx ↦ ⟨hM b hx, ?_⟩
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨(hd b).mfderiv hx, ContinuousLinearMap.ext fun u ↦ congrFun ((hd b).coe_mfderiv hx) u,
    ?_⟩
  -- The two area forms have the orientations `oB` and `oF`, being positive for them.
  have h₁ : oB.orientationAt ((A.trivAt b) x).1 =
      (hβ'.symplecticFormAt ((A.trivAt b) x).1).orientation hEB := by
    rw [← hβ'.orientation_eq_of_isPositive hEB hβ,
      TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation]
  have h₂ : oF.orientationAt ((A.trivAt b) x).2 =
      (hσ'.symplecticFormAt ((A.trivAt b) x).2).orientation hEF := by
    rw [← hσ'.orientation_eq_of_isPositive hEF hσ,
      TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation]
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
    TauCeti.Manifold.Orientation.orientationAt_prod, h₁, h₂]
  refine TauCeti.SymplecticForm.map_orientation_of_apply_symm_eq_prod_shear
    (V := TangentSpace IM x) _ _ 0 _ (hω.symplecticFormAt x) ?_ hEB hEF (hM b hx)
  intro X Y
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt]
  exact key b hx X Y

end TauCeti.MapFiber.Atlas

end
