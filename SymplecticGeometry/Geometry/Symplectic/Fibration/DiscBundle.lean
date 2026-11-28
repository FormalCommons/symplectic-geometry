/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Associated
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.MomentMap
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Topology.VectorBundle.Basic

/-!
# The model form on the total space of a complex line bundle of weight `k`

Let `Q → B` be a smooth principal `Circle`-bundle with a connection form `A`, let `k` be an
integer and let `τ` be a two-form on `B`. The complex line bundle `L = PowerBundle Q k` of
weight `k` is the associated bundle `Q ×_{Circle} ℂ` for the action `g • z = g ^ k z`, whose area
form `σ` and moment map `μ z = π k ‖z‖² · ξ₁*` are those of
`Geometry/Symplectic/AsymptoticallyHolomorphic/Power/MomentMap.lean`. This file defines the
**model form** on the total space of `L`,

  `π^* τ + ω_A`,

where `π` is the bundle projection and `ω_A` the descent to `L` of Weinstein's form `σ + d ⟨μ, A⟩`
(`SymplecticGeometry.associatedForm`). Its pull-back to `Q × ℂ` is `π^* τ + σ + d ((k r² / 2) α)`,
where `r = ‖z‖` and `α` is the coordinate of `A` along `circleLieGenerator`.

## Main definitions

* `SymplecticGeometry.PowerBundle.zeroSection Q k`: the zero section `B → L`, as a map into the
  charted total space of `L`.
* `SymplecticGeometry.PowerBundle.modelForm k τ hA`: the model form `π^* τ + ω_A` on the total
  space of `L`.

## Main results

* `SymplecticGeometry.PowerBundle.isClosed_modelForm`: the model form is closed when `τ` is.
* `SymplecticGeometry.PowerBundle.mpullback_zeroSection_modelForm`: its pull-back along the zero
  section is `τ`.
* `SymplecticGeometry.PowerBundle.mpullback_fiber_modelForm`: its pull-back along each fibre
  inclusion `z ↦ [q, z]` is the area form of `ℂ`; along the zero section, the model form is thus
  the area form on the normal directions.

## Implementation notes

The vanishing of the pull-back of `ω_A` along the zero section is checked on `Q`: the zero section
composed with the projection of `Q` is the composite of `q ↦ (q, 0)` with the quotient map
`Q × ℂ → L`, so the pull-back to `Q` is that of Weinstein's form along `q ↦ (q, 0)`, which
vanishes since `μ 0 = 0` and the fundamental vector fields vanish at `0`. The projection of `Q` is
a surjective submersion, so pulling back along it is injective.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3
  (the form (6.3.1) and Theorem 6.3.3).
* [A. Weinstein, *A universal phase space for particles in Yang–Mills fields*][Weinstein1978].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017].
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Lie
open TauCeti.PrincipalBundle (IsConnectionForm)
open TauCeti.ManifoldTotalSpace (projContMDiffMap surjective_projContMDiffMap
  isSubmersion_projContMDiffMap)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  (Q : B → Type*) [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] (k : ℤ)

/-! ### The zero section -/

/-- The **zero section** `b ↦ [q, 0]` of the line bundle `PowerBundle Q k` of weight `k`, as a map
into the charted total space. -/
def zeroSection (b : B) : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k) :=
  ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
    (Bundle.zeroSection (PowerModel k) (PowerBundle Q k) b)

theorem zeroSection_def (b : B) :
    zeroSection Q k b = ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
      (Bundle.zeroSection (PowerModel k) (PowerBundle Q k) b) :=
  (rfl)

variable (IB) in
omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] in
/-- The zero section of `PowerBundle Q k` is smooth. -/
theorem contMDiff_zeroSection :
    ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞ (zeroSection Q k) :=
  (ManifoldTotalSpace.contMDiff_homeomorph ∞ (PowerModel k) (PowerBundle Q k) IB).comp
    (Bundle.contMDiff_zeroSection ℝ (PowerBundle Q k))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] in
/-- The zero section is a section: its composite with the projection is the identity. -/
theorem projContMDiffMap_comp_zeroSection :
    projContMDiffMap ∞ (PowerModel k) (PowerBundle Q k) IB 𝓘(ℝ, PowerModel k) ∘
      zeroSection Q k = id :=
  funext fun b ↦ by simp [zeroSection_def]

variable {Q k}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] in
/-- The zero section composed with the projection of `Q` is the class `q ↦ [q, 0]`. -/
theorem zeroSection_comp_projContMDiffMap :
    zeroSection Q k ∘ projContMDiffMap ∞ Circle Q IB (𝓡 1) =
      AssociatedBundle.chartedMk Circle (PowerModel k) Q ∘ fun q ↦ (q, 0) := by
  funext q
  simp [zeroSection_def, Bundle.zeroSection_def, AssociatedBundle.chartedMk_apply,
    AssociatedBundle.mk_zero]

/-! ### The model form -/

variable [FiniteDimensional ℝ EB] [IB.Boundaryless]

variable (k) in
/-- The **model form** on the total space of the line bundle `PowerBundle Q k` of weight `k`, for
a two-form `τ` on `B` and a connection form `A` on `Q`: the sum `π^* τ + ω_A` of the pull-back of
`τ` along the projection and of the descent `ω_A` of Weinstein's form `σ + d ⟨μ, A⟩`, for the area
form `σ` of `ℂ` and the moment map `μ z = π k ‖z‖² · ξ₁*` of the action of weight `k`. -/
def modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm (IB.prod 𝓘(ℝ, PowerModel k)) (ManifoldTotalSpace (PowerModel k) (PowerBundle Q k))
      ℝ 2 :=
  SmoothForm.mpullback _
      (projContMDiffMap ∞ (PowerModel k) (PowerBundle Q k) IB 𝓘(ℝ, PowerModel k)).contMDiff τ +
    associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
      (PowerModel.mpullback_smul_areaForm k) hA

theorem modelForm_def (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    modelForm k τ hA =
      SmoothForm.mpullback _
          (projContMDiffMap ∞ (PowerModel k) (PowerBundle Q k) IB 𝓘(ℝ, PowerModel k)).contMDiff
          τ +
        associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
          (PowerModel.mpullback_smul_areaForm k) hA :=
  (rfl)

/-- The model form is **closed** when `τ` is. -/
theorem isClosed_modelForm {τ : SmoothForm IB B ℝ 2} (hτ : τ.IsClosed)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    (modelForm k τ hA).IsClosed := by
  rw [modelForm_def]
  exact
    (hτ.mpullback _ _).add
      (isClosed_associatedForm (PowerModel.isSymplectic_areaForm k).isClosed _ _ hA)

omit [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q] [FiniteDimensional ℝ EB]
  [IB.Boundaryless] in
/-- Weinstein's form of the action of weight `k` vanishes along `Q × {0}`: its pull-back along
`q ↦ (q, 0)` is zero, since the moment map and the fundamental vector fields vanish at `0`. -/
theorem mpullback_prodMk_zero_weinsteinForm
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1} :
    SmoothForm.mpullback (fun q : ManifoldTotalSpace Circle Q ↦ (q, (0 : PowerModel k)))
        (contMDiff_id.prodMk contMDiff_const)
        (weinsteinForm (PowerModel.areaForm k) (PowerModel.momentMap k)
          (PowerModel.isEquivariantMomentMap_neg_momentMap k).toIsMomentMap.contMDiff_of_neg A) =
      0 := by
  -- The values of `A` lie in the model space of the Lie algebra.
  have hX (ξ : EuclideanSpace ℝ (Fin 1)) :
      fundamentalVectorField (I := 𝓡 1) (G := Circle) 𝓘(ℝ, PowerModel k) ξ (0 : PowerModel k) =
        0 := by
    have h := PowerModel.fundamentalVectorField_apply k ξ 0
    rwa [smul_zero, NormedSpace.fromTangentSpace_apply] at h
  refine SmoothBundleForm.ext_eval₂ fun q a b ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply_pair,
    weinsteinForm_apply (PowerModel.isEquivariantMomentMap_neg_momentMap k),
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left,
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left]
  rw [hX, hX]
  -- `μ 0` vanishes on the values of the curvature, which lie in the model space of the Lie algebra.
  have h0 (ξ : EuclideanSpace ℝ (Fin 1)) : PowerModel.momentMap k 0 ξ = 0 := by
    rw [PowerModel.momentMap_zero]
    exact LinearMap.zero_apply (ξ : GroupLieAlgebra (𝓡 1) Circle)
  simp only [add_zero]
  rw [h0, ((PowerModel.areaForm k).val 0).map_coord_zero 0 rfl]
  simp

/-- The **model form restricts to `τ` on the zero section**: its pull-back along the zero section
of `PowerBundle Q k` is `τ`. -/
@[simp]
theorem mpullback_zeroSection_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm.mpullback (zeroSection Q k) (contMDiff_zeroSection IB Q k) (modelForm k τ hA) =
      τ := by
  -- The pull-back of the descended form is checked on `Q`, through `q ↦ (q, 0)`.
  have hω : SmoothForm.mpullback (zeroSection Q k) (contMDiff_zeroSection IB Q k)
      (associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
        (PowerModel.mpullback_smul_areaForm k) hA) = 0 := by
    refine SmoothForm.mpullback_injective_of_surjective
      (projContMDiffMap ∞ Circle Q IB (𝓡 1)).contMDiff
      (surjective_projContMDiffMap ∞ Circle Q IB (𝓡 1))
      ((isSubmersion_projContMDiffMap ∞ Circle Q IB (𝓡 1)).surjective_mfderiv (by simp))
      ?_
    rw [map_zero, SmoothForm.mpullback_mpullback_of_comp_eq _ _
      (contMDiff_id.prodMk contMDiff_const) (AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _)
      zeroSection_comp_projContMDiffMap, mpullback_chartedMk_associatedForm]
    exact mpullback_prodMk_zero_weinsteinForm
  rw [modelForm_def, map_add, hω, add_zero, SmoothForm.mpullback_mpullback_of_comp_eq _ _
    contMDiff_id contMDiff_id (projContMDiffMap_comp_zeroSection Q k), SmoothForm.mpullback_id,
    LinearMap.id_apply, LinearMap.id_apply]

/-- The **model form restricts to the area form on the fibres**: for every point `q` of `Q`, its
pull-back along the fibre inclusion `z ↦ [q, z]` is the area form of `ℂ`. -/
@[simp]
theorem mpullback_fiber_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (q : ManifoldTotalSpace Circle Q) :
    SmoothForm.mpullback (fun z : PowerModel k ↦ AssociatedBundle.chartedMk Circle _ Q (q, z))
        (AssociatedBundle.contMDiff_chartedMk_right ∞ IB (𝓡 1) _ q) (modelForm k τ hA) =
      PowerModel.areaForm k := by
  rw [modelForm_def, map_add, mpullback_associatedForm_fiber, add_eq_right,
    SmoothForm.mpullback_mpullback]
  -- The fibre inclusion followed by the projection is constant.
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, Submodule.coe_zero]
  convert TauCeti.mpullback_const two_ne_zero
    ((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj τ.val using 2
  funext z
  simp

end PowerBundle

end SymplecticGeometry

end
