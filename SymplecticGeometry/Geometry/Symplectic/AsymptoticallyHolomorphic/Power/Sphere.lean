/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Principal
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Polar
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.BasicForm
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField
import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.FundamentalVectorField
import SymplecticGeometry.Geometry.Manifold.DeRham.Circle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic

/-!
# The connection form on the unit circle bundle of a power of a principal circle bundle

Let `Q → B` be a smooth principal `Circle`-bundle and `k` an integer. The unit circle bundle of
the complex line bundle `PowerBundle Q k` is its bundle of unitary frames
`S = ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)`, the smooth
principal `Circle`-bundle of `Bundle.contMDiffFiberBundle_circleFiber`
(`Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`); a frame `φ` stands for its unit
vector `φ 1`, as in `Bundle.circleBundleDiffeomorph`. Polar coordinates on the fibres,
`Bundle.sphereScale`, are in `Geometry/Manifold/VectorBundle/Hermitian/Polar.lean`.

For a real one-form `α` on the total space of `Q`, this file defines the one-form
`PowerBundle.sphereConnectionFormAt α k` on `S`. Along the projection `p : S → B`, the frames
carry the tautological vector `V = (φ ↦ φ 1)`; differentiating it along `p` with the connection
`D_k = powerConnection α k`, by Tau Ceti's `CovariantDerivative.alongMap`, gives at each frame `φ`
a linear map from the tangent space at `φ` to the fibre of `φ`, and the form is
`ξ ↦ ⟪i φ 1, D_k V ξ⟫` for the real inner product. No separate notion of vertical part is needed.
Along a section `τ` of `S` over `B` with unit vectors `u = τ 1`, it pulls back to `⟪i u, D_k u⟫`,
the phase form `(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u`
(`PowerBundle.sphereConnectionFormAt_apply_mfderiv`), by Tau Ceti's
`CovariantDerivative.alongMap_comp` and `CovariantDerivative.alongMap_id`. Over the domain `U` of
a smooth local section, `u` and `i u` are a real orthonormal frame of the fibres, so
`V = a • u + b • i u` along `p` with smooth real functions `a`, `b`
(`Bundle.contMDiffOn_real_inner_smul_frame_one`) such that `a² + b² = 1`, and the form is
`a db - b da + p^* ⟪i u, D_k u⟫` there
(`PowerBundle.sphereConnectionFormAt_apply_eq_of_contMDiffOn`). When `α` is a connection
form, the last term is smooth by `contMDiffAt_phaseForm_powerConnection`, so the form is
smooth (`PowerBundle.isSmoothForm_sphereConnectionFormAt`): this is
`PowerBundle.sphereConnectionForm hα k`.

The right action of `z : Circle` on frames fixes the base point, and with it the differential of
the projection (`TauCeti.PrincipalBundle.proj_comp_op_smul`,
`TauCeti.PrincipalBundle.mfderiv_projContMDiffMap_op_smul`), and multiplies the unit vector of a
frame by `z`, which rotates its real coordinates by `z`
(`TauCeti.OrthonormalFrameBundle.Fiber.real_inner_frame_one_op_circle_smul`). In the local
formula above, it rotates `(a, b)` by the angle of `z` and leaves the last term unchanged, so the
form is invariant under the action, for every real one-form `α`
(`PowerBundle.sphereConnectionFormAt_op_smul_apply_mfderiv`,
`PowerBundle.mpullback_op_smul_sphereConnectionForm`).

On the fundamental vector field of `circleLieGenerator`, the derivative `D_k V` is `i φ 1` for any
connection (`CovariantDerivative.alongMap_frame_one_rightFundamentalVectorField`, in
`Geometry/Manifold/VectorBundle/Hermitian/FundamentalVectorField.lean`), so the form takes the
value `‖φ 1‖ ^ 2 = 1` there
(`PowerBundle.sphereConnectionFormAt_apply_rightFundamentalVectorField`).

When `α` is a connection form with curvature `F_α`, the curvature of `sphereConnectionForm hα k`
is `k F_α` (`PowerBundle.curvature_sphereConnectionForm`), so that its exterior derivative is the
pull-back of `k F_α` to `S` (`PowerBundle.mextDerivₗ_sphereConnectionForm`). Near a point of
`B`, both curvatures are computed along a smooth local section `τ` of `S`
(`IsCircleConnectionForm.curvature_apply_eq_mextDeriv_mpullback`): there the pull-back of the
form is the phase form of `u = τ 1`, whose exterior derivative is `k F_α` by
`mextDeriv_phaseForm_powerConnection_apply`.

The points of `Q` give frames of `S`: a point `q` over `b` gives the unitary frame `z ↦ [q, z]`
of the fibre of `PowerBundle Q k` over `b` (`PowerBundle.unitFrameAt`), the inverse of the
coordinate `PowerBundle.frameEquiv q` in the frame `[q, 1]`. Since `[q, 1]` has norm one (Tau
Ceti's `AssociatedBundle.norm_mk`), it is the library's `Bundle.normalizedFrame` of `[q, 1]`
(`PowerBundle.unitFrameAt_eq_normalizedFrame`). This is the unit frame map
`PowerBundle.unitFrame k : Q → S`, the map
`Bundle.normalizedFrameMap id` of the family `q ↦ [q, 1]` over the identity of `B`, so that it lies
over `B` (`PowerBundle.projContMDiffMap_comp_unitFrame`). It is smooth
(`PowerBundle.contMDiff_unitFrame`), by `Bundle.contMDiff_normalizedFrameMap` and the smoothness
of `q ↦ [q, 1]` (`AssociatedBundle.contMDiff_chartedMk_left`). Since `[q · g, z] = g ^ k • [q, z]`
(`PowerBundle.mk_op_smul`), it is equivariant with weight `k`, by
`Bundle.normalizedFrameMap_op_smul`:
`unitFrame k (q · g) = unitFrame k q · g ^ k` (`PowerBundle.unitFrame_op_smul`). Followed by the
scaling map, it gives the classes: `sphereScale (unitFrame k q, r) = [q, r]`
(`PowerBundle.sphereScale_unitFrame`, `PowerBundle.homeomorph_sphereScale_unitFrame`).

Along the unit frame map, `sphereConnectionForm hα k` pulls back to `k α`
(`PowerBundle.mpullback_unitFrame_sphereConnectionForm`). Near a point of `Q`, take a smooth local
section `σ` of `Q` and the local section `τ = unitFrameAt k ∘ σ` of `S`, whose unit vector is
`u = [σ, 1]`. Write `θ = σ⁻¹ q` for the fibre coordinate of the trivialization that `σ` gives.
Since `[q, 1] = θ(q) ^ k • [σ, 1]` (`PowerBundle.mk_eq_smul_mk`), the
coefficients `a`, `b` of the local formula above, composed with the unit frame map, are the real
and imaginary parts of `θ ^ k` (`PowerBundle.real_inner_smul_frame_unitFrameAt`). So `a db - b da`
pulls back to `(θ ^ k)^* dθ = k θ^* dθ`
(`TauCeti.mpullback_circleAngularForm_apply_eq_re_mul_sub` and Tau Ceti's
`TauCeti.mpullback_fun_zpow_circleAngularForm_apply`), and the last term to `k π^* σ^* α`, since
`⟪i u, D_k u⟫ = k σ^* α` (`phaseForm_powerConnection_apply_eq_frame`). Their sum is `k α`, by the
local form `α = θ^* dθ + π^* σ^* α` of a connection form
(`IsCircleConnectionForm.apply_eq_mpullback_add_mpullback`).

For `k ≠ 0` the unit frame map is a surjective submersion. A frame over `b` is the unit frame of
a point over `b` acted on by some `g : Circle`, and `g = h ^ k` for some `h`
(`PowerBundle.surjective_unitFrame`). By the equivariance, the differential sends the fundamental
vector field of `Q` to `k` times that of `S`
(`PowerBundle.mfderiv_unitFrame_rightFundamentalVectorField`), so its image contains the vertical
vectors of `S`, which are the multiples of this field
(`exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero`); since the map lies over
`B`, its image also maps onto the tangent space of `B` (`PowerBundle.surjective_mfderiv_unitFrame`).
Pulling smooth forms back along it, or along `(q, r) ↦ (unitFrame k q, r)` on the products with
`ℝ`, is then injective (`PowerBundle.mpullback_unitFrame_injective`,
`PowerBundle.mpullback_prodMap_unitFrame_id_injective`), by Tau Ceti's
`SmoothForm.mpullback_injective_of_surjective`. For `k = 0` the map is not surjective: the unit
vector `[q, 1]` of its frames is then the same for all `q` over `b`.

## Main definitions

* `SymplecticGeometry.PowerBundle.sphereConnectionFormAt`: the one-form `ξ ↦ ⟪i φ 1, D_k V ξ⟫`
  on `S`.
* `SymplecticGeometry.PowerBundle.sphereConnectionForm`: the same form, as a smooth form, for a
  connection form `α`.
* `SymplecticGeometry.PowerBundle.unitFrame`: the unit frame map `q ↦ (z ↦ [q, z])` from the total
  space of `Q` to `S`.

## Main results

* `SymplecticGeometry.PowerBundle.isSmoothForm_sphereConnectionFormAt`: for a connection form
  `α`, the form `sphereConnectionFormAt α k` is smooth.
* `SymplecticGeometry.PowerBundle.mpullback_sphereConnectionForm_apply`: along a section `τ` of
  `S`, the connection form pulls back to `⟪i u, D_k u⟫`, for the unit section `u = τ 1`.
* `SymplecticGeometry.PowerBundle.sphereConnectionFormAt_op_smul_apply_mfderiv`,
  `SymplecticGeometry.PowerBundle.mpullback_op_smul_sphereConnectionForm`: the form is invariant
  under the right action of `Circle` on frames.
* `SymplecticGeometry.PowerBundle.sphereConnectionFormAt_apply_rightFundamentalVectorField`: the
  form takes the value `1` on the fundamental vector field of `circleLieGenerator`, for every
  `α`.
* `SymplecticGeometry.PowerBundle.isCircleConnectionForm_sphereConnectionForm`: for a connection
  form `α`, `sphereConnectionForm hα k` is a connection form on `S`.
* `SymplecticGeometry.PowerBundle.curvature_sphereConnectionForm`: its curvature is `k F_α`.
* `SymplecticGeometry.PowerBundle.mextDerivₗ_sphereConnectionForm`: its exterior derivative is
  the pull-back of `k F_α` along the projection.
* `SymplecticGeometry.PowerBundle.contMDiff_unitFrame`,
  `SymplecticGeometry.PowerBundle.unitFrame_op_smul`,
  `SymplecticGeometry.PowerBundle.sphereScale_unitFrame`: the unit frame map is smooth,
  equivariant with weight `k`, and followed by `sphereScale` gives the classes `[q, r]`.
* `SymplecticGeometry.PowerBundle.sphereConnectionFormAt_unitFrame_apply_mfderiv`,
  `SymplecticGeometry.PowerBundle.mpullback_unitFrame_sphereConnectionForm`: along the unit frame
  map, the connection form of the frame bundle pulls back to `k α`.
* `SymplecticGeometry.PowerBundle.surjective_unitFrame`,
  `SymplecticGeometry.PowerBundle.surjective_mfderiv_unitFrame`: for `k ≠ 0`, the unit frame map
  is a surjective submersion.
* `SymplecticGeometry.PowerBundle.mpullback_unitFrame_injective`,
  `SymplecticGeometry.PowerBundle.mpullback_prodMap_unitFrame_id_injective`: for `k ≠ 0`, pulling
  smooth forms back along it, or along its product with the identity of `ℝ`, is injective.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Set Manifold MulOpposite TauCeti TauCeti.Manifold OrthonormalFrameBundle
open scoped Manifold ContDiff InnerProductSpace Topology

namespace SymplecticGeometry

namespace PowerBundle

attribute [local instance] finrank_real_complex_fact' Bundle.contMDiffFiberBundle_circleFiber

variable {B : Type*} [TopologicalSpace B] {Q : B → Type*}
  [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q]
  [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)]
  (α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1) (k : ℤ)

/-- The real one-form on the bundle `S` of unitary frames of `PowerBundle Q k` that sends a
tangent vector `ξ` at a frame `φ` to `⟪i φ 1, D_k V ξ⟫`. Here `V` is the tautological vector
`φ ↦ φ 1` along the projection `p : S → B`, and `D_k V` its covariant derivative along `p` for
`D_k = powerConnection α k` (Tau Ceti's `CovariantDerivative.alongMap`), whose value on `ξ` lies
in the fibre of `φ`. For a connection form `α` it is the smooth form
`PowerBundle.sphereConnectionForm`. -/
def sphereConnectionFormAt
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    TangentSpace (IB.prod (𝓡 1)) φ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
    ((innerSL ℝ (Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)).comp
      ((powerConnection α k).alongMap (IB.prod (𝓡 1))
        (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
        (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1) φ))

omit [∀ b, Nonempty (Q b)] in
/-- The value of `sphereConnectionFormAt` at a frame `φ` on a tangent vector `v`:
`⟪i φ 1, D_k V v⟫`, for the covariant derivative of `V = (φ ↦ φ 1)` along the projection. -/
theorem sphereConnectionFormAt_apply
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (v : TangentSpace (IB.prod (𝓡 1)) φ) :
    sphereConnectionFormAt α k φ ![v] =
      ⟪Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1,
        (powerConnection α k).alongMap (IB.prod (𝓡 1))
          (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1) φ v⟫_ℝ := by
  simp [sphereConnectionFormAt]

omit [∀ b, Nonempty (Q b)] in
/-- Let `τ` be a section of the frame bundle `S` over `B`, differentiable at `y`, and
`u = (x ↦ (τ x) 1)` the unit section of `PowerBundle Q k` that it gives. On the image of `v`
under the differential of `τ`, `sphereConnectionFormAt` is the phase form
`(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y v = ⟪i u y, D_k u y v⟫`. -/
theorem sphereConnectionFormAt_apply_mfderiv
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x} {y : B}
    (hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y)
    (v : TangentSpace IB y) :
    sphereConnectionFormAt α k (ManifoldTotalSpace.homeomorph _ _ ⟨y, τ y⟩)
        ![mfderiv IB (IB.prod (𝓡 1))
          (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y v] =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun x ↦ (τ x).frame 1) y v := by
  set h := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
  -- The section `τ` read back in the total space is `x ↦ ⟨x, τ x⟩`.
  have hg : (fun x ↦ h.symm (h ⟨x, τ x⟩)) = fun x ↦ ⟨x, τ x⟩ :=
    funext fun x ↦ h.symm_apply_apply _
  have hV := Bundle.contMDiff_circleFiber_frame_one (I := IB) (n := 1) (F := PowerModel k)
    (V := PowerBundle Q k)
  have hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun x ↦ TotalSpace.mk' (PowerModel k) x ((τ x).frame 1)) y :=
    ((hV.mdifferentiableAt one_ne_zero).comp y hτ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ congrArg
        (fun q : TotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
          TotalSpace.mk' (PowerModel k) q.proj (q.snd.frame 1))
        (h.symm_apply_apply ⟨x, τ x⟩).symm)
  have hc := (powerConnection α k).alongMap_comp (J := IB.prod (𝓡 1))
    (fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
      (h.symm φ).proj) (fun φ ↦ (h.symm φ).snd.frame 1) (K := IB) hτ
    ((ManifoldTotalSpace.contMDiff_proj 1 _ _ IB (𝓡 1) _).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_sectionCoord _ _ (hV _ |>.mdifferentiableAt one_ne_zero)
      (mem_baseSet_trivializationAt _ _ _))
  -- Along `x ↦ ⟨x, τ x⟩`, the projection is the identity and `V` is `u`. The fibre of the
  -- covariant derivative along a map depends on the map, so the real value is moved along `hg`.
  rw [sphereConnectionFormAt_apply, ← ContinuousLinearMap.comp_apply, ← hc,
    CovariantDerivative.phaseForm_apply, smul_apply,
    ContinuousLinearMap.id_apply, ← (powerConnection α k).alongMap_id hσ]
  exact congrArg (fun g : B → TotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ⟪Complex.I • (g y).snd.frame 1,
      (powerConnection α k).alongMap IB (fun x ↦ (g x).proj) (fun x ↦ (g x).snd.frame 1) y v⟫_ℝ) hg

omit [∀ b, Nonempty (Q b)] in
/-- **The connection form of the frame bundle on the fundamental vector field.** At every frame
`φ`, `sphereConnectionFormAt α k` takes the value `1` on the fundamental vector field of the
generator `circleLieGenerator` of the Lie algebra of `Circle`, for every real one-form `α` on the
total space of `Q`. -/
theorem sphereConnectionFormAt_apply_rightFundamentalVectorField
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    sphereConnectionFormAt α k φ
      ![rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ] = 1 := by
  rw [sphereConnectionFormAt_apply,
    CovariantDerivative.alongMap_frame_one_rightFundamentalVectorField,
    real_inner_self_eq_norm_sq]
  simp [norm_smul]

/-- **The connection form of the frame bundle in a local frame.** Let `τ` be a smooth section of
the frame bundle `S` over an open set `U`, `u = (x ↦ (τ x) 1)` the unit section it gives, and
write `V = a • u + b • i u` along the projection `p`, with the real functions
`a = ⟪u ∘ p, V⟫` and `b = ⟪i u ∘ p, V⟫`. Over `U`, `sphereConnectionFormAt` is
`a db - b da + p^* ⟪i u, D_k u⟫`, the last term being the phase form of `u` at `p φ`
applied to the differential of `p`. -/
theorem sphereConnectionFormAt_apply_eq_of_contMDiffOn {U : Set B} (hU : IsOpen U)
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x}
    (hτ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) U)
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj ∈ U)
    (ξ : TangentSpace (IB.prod (𝓡 1)) φ) :
    sphereConnectionFormAt α k φ ![ξ] =
      ⟪(τ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj).frame 1,
          ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ *
          mvfderiv (IB.prod (𝓡 1)) (fun φ ↦
            ⟪Complex.I • (τ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj).frame 1,
              ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ) φ ξ -
        ⟪Complex.I • (τ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj).frame 1,
          ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ *
          mvfderiv (IB.prod (𝓡 1)) (fun φ ↦
            ⟪(τ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj).frame 1,
              ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ) φ ξ +
        (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun x ↦ (τ x).frame 1)
          ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (mfderiv (IB.prod (𝓡 1)) IB
            (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj) φ ξ) := by
  set p := fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
  set V : ∀ φ, PowerBundle Q k (p φ) :=
    fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1 with hV_def
  set u : ∀ x, PowerBundle Q k x := fun x ↦ (τ x).frame 1 with hu_def
  have ha := Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ 1
  have hb := Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ Complex.I
  simp only [one_smul] at ha
  set a := fun φ ↦ ⟪u (p φ), V φ⟫_ℝ
  set b := fun φ ↦ ⟪Complex.I • u (p φ), V φ⟫_ℝ
  have hp : ContMDiff (IB.prod (𝓡 1)) IB ∞ p := ManifoldTotalSpace.contMDiff_proj _ _ _ IB (𝓡 1)
  have hpU : p ⁻¹' U ∈ 𝓝 φ := (hU.preimage hp.continuous).mem_nhds hφ
  have hu : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (u x)) U :=
    (Bundle.contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ
  have hIu : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (Complex.I • u x)) U :=
    contMDiffOn_const.smul_totalSpace hu
  have hun (x : B) : ‖u x‖ = 1 := by simp [hu_def]
  have hcoord {W : ∀ x, PowerBundle Q k x}
      (hW : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun x ↦ TotalSpace.mk' (PowerModel k) x (W x)) U) :
      MDifferentiableAt (IB.prod (𝓡 1)) 𝓘(ℝ, PowerModel k)
        (sectionCoord ℝ (F := PowerModel k) p (fun φ ↦ W (p φ)) (p φ)) φ :=
    mdifferentiableAt_sectionCoord _ _
      (((hW.comp hp.contMDiffOn fun _ h ↦ h).contMDiffAt hpU).mdifferentiableAt (by simp))
      (mem_baseSet_trivializationAt _ _ _)
  have hcoord'
      {c : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) → ℝ}
      (hc : ContMDiffOn (IB.prod (𝓡 1)) 𝓘(ℝ) ∞ c (p ⁻¹' U))
      {W : ∀ x, PowerBundle Q k x}
      (hW : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun x ↦ TotalSpace.mk' (PowerModel k) x (W x)) U) :
      MDifferentiableAt (IB.prod (𝓡 1)) 𝓘(ℝ, PowerModel k)
        (sectionCoord ℝ (F := PowerModel k) p (fun φ ↦ c φ • W (p φ)) (p φ)) φ :=
    mdifferentiableAt_sectionCoord _ _
      (((hc.smul_totalSpace (hW.comp hp.contMDiffOn fun _ h ↦ h)).contMDiffAt
        hpU).mdifferentiableAt (by simp))
      (mem_baseSet_trivializationAt _ _ _)
  have hdiff {W : ∀ x, PowerBundle Q k x}
      (hW : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun x ↦ TotalSpace.mk' (PowerModel k) x (W x)) U) :
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
        (fun x ↦ TotalSpace.mk' (PowerModel k) x (W x)) (p φ) :=
    (hW.contMDiffAt (hU.mem_nhds hφ)).mdifferentiableAt (by simp)
  -- In the real basis `u, i u` of each fibre, `V = a • u + b • i u` along `p`.
  have hdec : V = fun φ ↦ a φ • u (p φ) + b φ • (Complex.I • u (p φ)) :=
    funext fun φ ↦ eq_real_inner_smul_add_real_inner_I_smul_smul
      (PowerBundle.finrank_eq_one Q k _) (hun _) (V φ)
  -- The Leibniz rule along `p`, and `D_k (i u) = i D_k u`.
  have hA : (powerConnection α k).alongMap (IB.prod (𝓡 1)) p V φ =
      a φ • (powerConnection α k u (p φ)).comp (mfderiv (IB.prod (𝓡 1)) IB p φ) +
        (mvfderiv (IB.prod (𝓡 1)) a φ).smulRight (u (p φ)) +
      (b φ • (Complex.I • (powerConnection α k u (p φ))).comp
          (mfderiv (IB.prod (𝓡 1)) IB p φ) +
        (mvfderiv (IB.prod (𝓡 1)) b φ).smulRight (Complex.I • u (p φ))) := by
    have hpφ : MDifferentiableAt (IB.prod (𝓡 1)) IB p φ := hp.mdifferentiableAt (by simp)
    rw [hdec, CovariantDerivative.alongMap_fun_add _ _ _ _ (hcoord' ha hu) (hcoord' hb hIu),
      CovariantDerivative.alongMap_fun_smul _ _ _ _
        ((ha.contMDiffAt hpU).mdifferentiableAt (by simp)) (hcoord hu),
      CovariantDerivative.alongMap_fun_smul _ _ _ _
        ((hb.contMDiffAt hpU).mdifferentiableAt (by simp)) (hcoord hIu),
      (powerConnection α k).alongMap_pullback p hpφ (hdiff hu),
      show (fun φ ↦ Complex.I • u (p φ)) = fun φ ↦ (Complex.I • u) (p φ) from
        funext fun _ ↦ (Pi.smul_apply _ _ _).symm,
      (powerConnection α k).alongMap_pullback (X := Complex.I • u) p hpφ (hdiff hIu),
      powerConnection_const_smul α k _ (hdiff hu)]
  -- `D_k u = (i β) • u` for the unit section `u`, and `i • i • u = -u`.
  have hD : powerConnection α k u (p φ) (mfderiv (IB.prod (𝓡 1)) IB p φ ξ) =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u (p φ)
        (mfderiv (IB.prod (𝓡 1)) IB p φ ξ) • Complex.I • u (p φ) := by
    have h := powerConnection_eq_I_mul_phaseForm_smul α k (hdiff hu) (.of_forall hun)
      (mfderiv (IB.prod (𝓡 1)) IB p φ ξ)
    rwa [mul_comm, ← smul_smul, Complex.coe_smul] at h
  set β := (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u (p φ)
    (mfderiv (IB.prod (𝓡 1)) IB p φ ξ)
  have hII : Complex.I • Complex.I • u (p φ) = -u (p φ) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hVφ : V φ = a φ • u (p φ) + b φ • Complex.I • u (p φ) := congrFun hdec φ
  have hnV : ‖V φ‖ = 1 := by simp [hV_def]
  -- `a ^ 2 + b ^ 2 = ‖i • V‖ ^ 2 = 1`.
  have hab : a φ ^ 2 + b φ ^ 2 = 1 := by
    have h := real_inner_I_smul_smul_add_smul (u (p φ)) (a φ) (b φ) (-b φ) (a φ)
    rw [show -b φ • u (p φ) + a φ • Complex.I • u (p φ) =
        Complex.I • (a φ • u (p φ) + b φ • Complex.I • u (p φ)) by
      rw [smul_add, smul_comm Complex.I (a φ), smul_comm Complex.I (b φ), hII]; module,
      ← hVφ, real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul, hnV, hun] at h
    linear_combination -h
  have hform : sphereConnectionFormAt α k φ ![ξ] =
      ⟪Complex.I • V φ, (powerConnection α k).alongMap (IB.prod (𝓡 1)) p V φ ξ⟫_ℝ :=
    sphereConnectionFormAt_apply α k φ ξ
  rw [hform, hA, hVφ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [hD, show a φ • β • Complex.I • u (p φ) + mvfderiv (IB.prod (𝓡 1)) a φ ξ • u (p φ) +
      (b φ • Complex.I • β • Complex.I • u (p φ) +
        mvfderiv (IB.prod (𝓡 1)) b φ ξ • Complex.I • u (p φ)) =
      (mvfderiv (IB.prod (𝓡 1)) a φ ξ - b φ * β) • u (p φ) +
        (mvfderiv (IB.prod (𝓡 1)) b φ ξ + a φ * β) • Complex.I • u (p φ) by
    rw [smul_comm Complex.I β, hII]; module, real_inner_I_smul_smul_add_smul, hun]
  linear_combination β * hab

variable {α} in
/-- **The connection form of the frame bundle is smooth**, for a connection form `α`. Near a
frame, it is the smooth form `a db - b da + p^* ⟪i u, D_k u⟫` of
`sphereConnectionFormAt_apply_eq_of_contMDiffOn`, for a smooth local section `τ` of the frame
bundle (`Bundle.exists_contMDiffOn_circleFiber`), whose last term is smooth by
`contMDiffAt_phaseForm_powerConnection`. -/
theorem isSmoothForm_sphereConnectionFormAt (hα : IsCircleConnectionForm α) :
    IsSmoothForm (IB.prod (𝓡 1)) ∞ (sphereConnectionFormAt α k) := by
  rw [isSmoothForm_def]
  intro φ₀
  set p := fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
  obtain ⟨U, hU, hx₀, τ, hτ⟩ := Bundle.exists_contMDiffOn_circleFiber (I := IB) (n := ∞)
    (F := PowerModel k) (V := PowerBundle Q k) (p φ₀)
  have hp : ContMDiff (IB.prod (𝓡 1)) IB ∞ p := ManifoldTotalSpace.contMDiff_proj _ _ _ IB (𝓡 1)
  have hx₀' := (hU.preimage hp.continuous).mem_nhds hx₀
  have ha := (Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ 1).contMDiffAt hx₀'
  have hb := (Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ Complex.I).contMDiffAt hx₀'
  simp only [one_smul] at ha
  -- `∞ + 1 = ∞`, so smooth functions have smooth differentials.
  have htop : (∞ : ℕ∞ω) + 1 = ∞ := rfl
  have hβ := contMDiffAt_phaseForm_powerConnection α k hα le_rfl
    (htop ▸ ((Bundle.contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ).contMDiffAt
      (hU.mem_nhds hx₀)) (.of_forall fun x ↦ by simp)
  have hab := (ha.smul_section (htop ▸ hb).contMDiffAt_totalSpaceMk_mvfderiv).sub_section
    (hb.smul_section (htop ▸ ha).contMDiffAt_totalSpaceMk_mvfderiv)
  refine ((contMDiffAt_ofSubsingleton_iff.2 hab).add_section
    (hβ.mpullback_form (hp φ₀) (by rw [htop]))).congr_of_eventuallyEq ?_
  filter_upwards [hx₀'] with φ hφ
  simp only [TotalSpace.mk_inj]
  refine ContinuousAlternatingMap.ext_fin_one fun w ↦ ?_
  rw [sphereConnectionFormAt_apply_eq_of_contMDiffOn α k hU hτ hφ]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    TauCeti.mpullback_apply, Pi.sub_apply,
    sub_apply, Pi.smul_apply', smul_apply, smul_eq_mul, p]

variable {α} in
/-- **The connection form of the frame bundle of a power.** For a connection form `α` on `Q` and
`k : ℤ`, the smooth real one-form on the bundle `S` of unitary frames of `PowerBundle Q k` whose
value at a frame `φ` on `ξ` is `⟪i φ 1, D_k V ξ⟫`, for the covariant derivative of the
tautological vector `V = (φ ↦ φ 1)` along the projection, with `D_k = powerConnection α k`. -/
def sphereConnectionForm (hα : IsCircleConnectionForm α) (k : ℤ) :
    SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) ℝ 1 :=
  ⟨sphereConnectionFormAt α k, (isSmoothForm_sphereConnectionFormAt k hα).mem_smoothBundleForms⟩

variable {α}

/-- The underlying form of `sphereConnectionForm` is `sphereConnectionFormAt`. -/
@[simp]
theorem sphereConnectionForm_val (hα : IsCircleConnectionForm α) :
    (sphereConnectionForm hα k).val = sphereConnectionFormAt α k :=
  (rfl)

/-- The value of the connection form of the frame bundle at a frame `φ` on a tangent vector `v`:
`⟪i φ 1, D_k V v⟫`, for the covariant derivative of `V = (φ ↦ φ 1)` along the projection. -/
theorem sphereConnectionForm_apply (hα : IsCircleConnectionForm α)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (v : TangentSpace (IB.prod (𝓡 1)) φ) :
    (sphereConnectionForm hα k).val φ ![v] =
      ⟪Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1,
        (powerConnection α k).alongMap (IB.prod (𝓡 1))
          (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1) φ v⟫_ℝ := by
  rw [sphereConnectionForm_val, sphereConnectionFormAt_apply]

/-- **The pull-back of the connection form along a local section.** Let `τ` be a section of the
frame bundle over `B`, differentiable at `y`, and `u = (x ↦ (τ x) 1)` the unit section of
`PowerBundle Q k` that it gives. The pull-back of `sphereConnectionForm hα k` along `τ` is
the phase form `(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y v`, that is
`⟪i u y, D_k u y v⟫`, at `y`. -/
theorem mpullback_sphereConnectionForm_apply (hα : IsCircleConnectionForm α)
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x} {y : B}
    (hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y)
    (v : TangentSpace IB y) :
    TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _))
        (sphereConnectionForm hα k).val y ![v] =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun x ↦ (τ x).frame 1) y v := by
  rw [TauCeti.mpullback_apply, sphereConnectionForm_val,
    ← sphereConnectionFormAt_apply_mfderiv α k hτ]
  congr 1
  funext i
  rw [Subsingleton.elim i 0, Matrix.cons_val_zero, Matrix.cons_val_zero]

variable (α) in
/-- **The form `sphereConnectionFormAt α k` is invariant under the circle action**, for every
real one-form `α`: for `z : Circle`, its value at the frame `op z • φ` on the image of `ξ` under
the differential of `ψ ↦ op z • ψ` is its value at `φ` on `ξ`. -/
theorem sphereConnectionFormAt_op_smul_apply_mfderiv (z : Circle)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (ξ : TangentSpace (IB.prod (𝓡 1)) φ) :
    sphereConnectionFormAt α k (op z • φ)
        ![mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (fun ψ ↦ op z • ψ) φ ξ] =
      sphereConnectionFormAt α k φ ![ξ] := by
  set p := fun ψ ↦ ((ManifoldTotalSpace.homeomorph Circle
    (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)).symm ψ).proj
  set g := fun ψ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    op z • ψ
  obtain ⟨U, hU, hx₀, τ, hτ⟩ := Bundle.exists_contMDiffOn_circleFiber (I := IB) (n := ∞)
    (F := PowerModel k) (V := PowerBundle Q k) (p φ)
  have hpg : p ∘ g = p := by
    simpa using PrincipalBundle.proj_comp_op_smul (IB := IB) (IG := 𝓡 1) (n := ∞) z
  have hφ' : p (g φ) ∈ U := by rwa [← Function.comp_apply (f := p), hpg]
  rw [sphereConnectionFormAt_apply_eq_of_contMDiffOn α k hU hτ hφ',
    sphereConnectionFormAt_apply_eq_of_contMDiffOn α k hU hτ hx₀]
  set a := fun ψ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ⟪(τ ((ManifoldTotalSpace.homeomorph _ _).symm ψ).proj).frame 1,
    ((ManifoldTotalSpace.homeomorph _ _).symm ψ).snd.frame 1⟫_ℝ with ha_def
  set b := fun ψ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ⟪Complex.I • (τ ((ManifoldTotalSpace.homeomorph _ _).symm ψ).proj).frame 1,
    ((ManifoldTotalSpace.homeomorph _ _).symm ψ).snd.frame 1⟫_ℝ with hb_def
  -- The action multiplies the unit vector of a frame by `z`, so it rotates `(a, b)` by `z`.
  have hag (ψ) : a (g ψ) = (z : ℂ).re * a ψ - (z : ℂ).im * b ψ := by
    simp only [ha_def, hb_def, g]
    rw [ManifoldTotalSpace.homeomorph_symm_smul, Fiber.real_inner_frame_one_op_circle_smul]
  have hbg (ψ) : b (g ψ) = (z : ℂ).re * b ψ + (z : ℂ).im * a ψ := by
    simp only [ha_def, hb_def, g]
    rw [ManifoldTotalSpace.homeomorph_symm_smul, Fiber.real_inner_frame_one_op_circle_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left]
    ring
  have hp : ContMDiff (IB.prod (𝓡 1)) IB ∞ p := ManifoldTotalSpace.contMDiff_proj _ _ _ IB (𝓡 1)
  have hdiff {ψ} (hψ : p ψ ∈ U) {c : ℂ} : MDifferentiableAt (IB.prod (𝓡 1)) 𝓘(ℝ)
      (fun ψ ↦ ⟪c • (τ (p ψ)).frame 1,
        ((ManifoldTotalSpace.homeomorph _ _).symm ψ).snd.frame 1⟫_ℝ) ψ :=
    ((Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ c).contMDiffAt
      ((hU.preimage hp.continuous).mem_nhds hψ)).mdifferentiableAt (by simp)
  -- The action preserves the differential of the projection.
  have hdp := PrincipalBundle.mfderiv_projContMDiffMap_op_smul (IB := IB) (n := ∞) z φ ξ
  rw [ManifoldTotalSpace.coe_projContMDiffMap] at hdp
  -- `a` and `b` are the coefficients that `sphereConnectionFormAt_apply_eq_of_contMDiffOn` writes
  -- out, at `g φ` on the left and at `φ` on the right.
  change a (g φ) * _ - b (g φ) * _ + _ = a φ * _ - b φ * _ + _
  rw [mul_mvfderiv_sub_mul_mvfderiv_comp_of_rotation (Circle.re_sq_add_im_sq z)
    ((contMDiff_const_smul (op z)).mdifferentiableAt (n := ∞) (by simp))
    (by simpa using hdiff hφ' (c := 1))
    (hdiff hφ') hag hbg, hdp]
  -- The base points `p (g φ)` and `p φ` agree, so the phase forms there do too.
  have hpgφ : p (g φ) = p φ := congrFun hpg φ
  linear_combination congrArg (fun x : B ↦
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun x ↦ (τ x).frame 1) x
    (mfderiv (IB.prod (𝓡 1)) IB p φ ξ)) hpgφ

/-- **The connection form of the frame bundle is invariant under the circle action**: its
pull-back by `ψ ↦ op z • ψ` is itself, for every `z : Circle`. -/
theorem mpullback_op_smul_sphereConnectionForm (hα : IsCircleConnectionForm α) (z : Circle) :
    SmoothForm.mpullback
        (fun ψ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
          op z • ψ)
        (contMDiff_const_smul (op z)) (sphereConnectionForm hα k) =
      sphereConnectionForm hα k :=
  Subtype.ext (funext fun φ ↦ ContinuousAlternatingMap.ext_fin_one fun w ↦ by
    rw [SmoothForm.mpullback_apply_one, sphereConnectionForm_val,
      sphereConnectionFormAt_op_smul_apply_mfderiv])

/-- **The connection form of the frame bundle of a power is a connection form.** For a connection
form `α` on `Q` and `k : ℤ`, `sphereConnectionForm hα k` is a connection form on the principal
`Circle`-bundle of unitary frames of `PowerBundle Q k`: it is invariant under the action of
`Circle` and takes the value `1` on the fundamental vector field of `circleLieGenerator`. -/
theorem isCircleConnectionForm_sphereConnectionForm (hα : IsCircleConnectionForm α) :
    IsCircleConnectionForm (sphereConnectionForm hα k) where
  mpullback_op_smul := mpullback_op_smul_sphereConnectionForm k hα
  apply_rightFundamentalVectorField φ := by
    rw [sphereConnectionForm_val]
    exact sphereConnectionFormAt_apply_rightFundamentalVectorField α k φ

/-- **The curvature of the connection form of the frame bundle of a power.** For a connection
form `α` on `Q` with curvature `F_α` and `k : ℤ`, the curvature of `sphereConnectionForm hα k`,
a two-form on the base `B`, is `k F_α`. -/
@[simp]
theorem curvature_sphereConnectionForm [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) :
    (isCircleConnectionForm_sphereConnectionForm k hα).curvature = (k : ℝ) • hα.curvature := by
  refine Subtype.ext (funext fun x ↦ ?_)
  -- Near `x`, compare both curvatures through a smooth local section `τ` of the frame bundle,
  -- along which the connection form pulls back to the phase form of `u = τ 1`.
  obtain ⟨U, hU, hx, τ, hτ⟩ := Bundle.exists_contMDiffOn_circleFiber (I := IB) (n := ∞)
    (F := PowerModel k) (V := PowerBundle Q k) x
  have hu := ((Bundle.contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ).contMDiffAt
    (hU.mem_nhds hx)
  rw [(isCircleConnectionForm_sphereConnectionForm k hα).curvature_apply_eq_mextDeriv_mpullback
      (hτ.contMDiffAt (hU.mem_nhds hx)), Submodule.coe_smul, Pi.smul_apply,
    ← mextDeriv_phaseForm_powerConnection_apply α k hα (hu.of_le (by simp))
      (.of_forall fun y ↦ by simp)]
  refine mextDeriv_congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  refine ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_
  rw [mpullback_sphereConnectionForm_apply k hα
      ((hτ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)),
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]

/-- The exterior derivative of the connection form `sphereConnectionForm hα k` of the frame
bundle of `PowerBundle Q k` is the pull-back of `k F_α` along the projection to `B`, for the
curvature `F_α` of the connection form `α`. -/
theorem mextDerivₗ_sphereConnectionForm [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) :
    mextDerivₗ (IB.prod (𝓡 1)) 1 (sphereConnectionForm hα k) =
      SmoothForm.mpullback
        (ManifoldTotalSpace.projContMDiffMap ∞ Circle
          (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1))
        (ManifoldTotalSpace.projContMDiffMap ∞ Circle
          (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)).contMDiff
        ((k : ℝ) • hα.curvature) := by
  rw [← curvature_sphereConnectionForm k hα,
    (isCircleConnectionForm_sphereConnectionForm k hα).mpullback_curvature]

/-! ### The unit frame map from `Q` to the frame bundle of a power -/

section UnitFrame

variable {b : B}

/-- The unitary frame `z ↦ [p, z]` of the fibre over `b` of `PowerBundle Q k` given by a point
`p` of the fibre of `Q` over `b`: the inverse of the coordinate `frameEquiv p` in the frame
`[p, 1]`. -/
def unitFrameAt (p : Q b) : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ b :=
  .ofFrame (frameEquiv p).symm

omit [∀ b, Nonempty (Q b)] in
theorem unitFrameAt_def (p : Q b) :
    unitFrameAt k p = .ofFrame (frameEquiv p).symm :=
  (rfl)

omit [∀ b, Nonempty (Q b)] in
/-- The frame `unitFrameAt k p` sends `z` to the class `[p, z]`. -/
@[simp]
theorem frame_unitFrameAt (p : Q b) (z : ℂ) :
    (unitFrameAt k p).frame z = AssociatedBundle.mk Circle p (PowerModel.toComplex.symm z) := by
  rw [unitFrameAt_def, Fiber.frame_ofFrame, frameEquiv_symm_apply]

omit [∀ b, Nonempty (Q b)] in
/-- The frame `unitFrameAt k p` is the library's `Bundle.normalizedFrame` of its unit vector
`[p, 1]`. -/
theorem unitFrameAt_eq_normalizedFrame (p : Q b) :
    unitFrameAt k p = Bundle.normalizedFrame (F := PowerModel k)
      (AssociatedBundle.mk Circle p (PowerModel.toComplex.symm 1) : PowerBundle Q k b) := by
  rw [← frame_unitFrameAt, Bundle.normalizedFrame_frame_one]

omit [∀ b, Nonempty (Q b)] in
/-- **`unitFrameAt` is equivariant with weight `k`**: the frame given by `p · g` is the frame
given by `p`, acted on by `g ^ k`. -/
theorem unitFrameAt_op_smul (p : Q b) (g : Circle) :
    unitFrameAt k (op g • p) = op (g ^ k) • unitFrameAt k p := by
  rw [unitFrameAt_eq_normalizedFrame, mk_op_smul, ← Circle.coe_zpow,
    Bundle.normalizedFrame_circle_smul _ (mk_one_ne_zero p), unitFrameAt_eq_normalizedFrame]

omit [∀ b, Nonempty (Q b)] in
/-- The real inner product of `c • [p₀, 1]` and `[p, 1]`, the unit vectors of the frames given by
two points `p₀`, `p` of one fibre of `Q`, is `Re (c̄ g ^ k)` for the division `g` of `p` by `p₀`,
so that `p = p₀ · g`. -/
theorem real_inner_smul_frame_unitFrameAt (c : ℂ) (p₀ p : Q b) :
    ⟪c • (unitFrameAt k p₀).frame 1, (unitFrameAt k p).frame 1⟫_ℝ =
      ((starRingEnd ℂ) c * (PrincipalBundle.division Circle p₀ p : ℂ) ^ k).re := by
  rw [frame_unitFrameAt, frame_unitFrameAt, mk_eq_smul_mk p₀ p,
    ← AssociatedBundle.mk_smul_scalar, ← AssociatedBundle.mk_smul_scalar,
    AssociatedBundle.inner_mk, PowerModel.real_inner_eq_re_inner, inner_smul_left,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp

/-- The **unit frame map** from the total space of `Q` to the bundle `S` of unitary frames of
`PowerBundle Q k`: a point `q` over `b` goes to the frame `z ↦ [q, z]` of the fibre over `b`
(`unitFrameAt`), whose unit vector is `[q, 1]`. -/
def unitFrame : ManifoldTotalSpace Circle Q →
    ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) :=
  Bundle.normalizedFrameMap (G := Circle) (Q := Q) id fun _ p ↦
    (AssociatedBundle.mk Circle p (PowerModel.toComplex.symm 1) : PowerBundle Q k _)

omit [∀ b, Nonempty (Q b)] in
theorem unitFrame_def :
    unitFrame (Q := Q) k = Bundle.normalizedFrameMap (G := Circle) (Q := Q) id fun _ p ↦
      (AssociatedBundle.mk Circle p (PowerModel.toComplex.symm 1) : PowerBundle Q k _) :=
  (rfl)

omit [∀ b, Nonempty (Q b)] in
/-- The unit frame map at a point `p` of the total space of `Q` is the frame `unitFrameAt k p`
over the base point of `p`. -/
@[simp]
theorem unitFrame_homeomorph (p : TotalSpace Circle Q) :
    unitFrame k (ManifoldTotalSpace.homeomorph Circle Q p) =
      ManifoldTotalSpace.homeomorph _ _ ⟨p.proj, unitFrameAt k p.snd⟩ := by
  rw [unitFrame_def, Bundle.normalizedFrameMap_homeomorph, unitFrameAt_eq_normalizedFrame, id_eq]

omit [∀ b, Nonempty (Q b)] in
/-- Read in the total space of the frame bundle, the unit frame map sends `q` to the frame
`unitFrameAt k q` over the base point of `q`. -/
@[simp]
theorem homeomorph_symm_unitFrame (q : ManifoldTotalSpace Circle Q) :
    (ManifoldTotalSpace.homeomorph _ _).symm (unitFrame k q) =
      ⟨((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj,
        unitFrameAt k ((ManifoldTotalSpace.homeomorph Circle Q).symm q).snd⟩ := by
  rw [unitFrame_def, Bundle.homeomorph_symm_normalizedFrameMap, unitFrameAt_eq_normalizedFrame,
    id_eq]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] in
/-- **The unit frame map lies over the base**: it commutes with the projections to `B`. -/
theorem projContMDiffMap_comp_unitFrame (n : ℕ∞ω) :
    ManifoldTotalSpace.projContMDiffMap n Circle
        (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1) ∘ unitFrame k =
      ManifoldTotalSpace.projContMDiffMap n Circle Q IB (𝓡 1) :=
  funext fun q ↦ by simp

omit [∀ b, Nonempty (Q b)] in
/-- **The unit frame map is equivariant with weight `k`**: `unitFrame k (q · g)` is
`unitFrame k q · g ^ k` for `g : Circle`. -/
theorem unitFrame_op_smul (g : Circle) (q : ManifoldTotalSpace Circle Q) :
    unitFrame k (op g • q) = op (g ^ k) • unitFrame k q := by
  rw [unitFrame_def]
  exact Bundle.normalizedFrameMap_op_smul (F := PowerModel k) (E := PowerBundle Q k)
    (· ^ k) (fun _ ↦ mk_one_ne_zero)
    (fun g _ p ↦ by rw [Circle.coe_zpow]; exact mk_op_smul p g _) g q

omit [∀ b, Nonempty (Q b)] in
/-- The scaling map `Bundle.sphereScale` sends the unit frame of `q` and `r : ℝ` to the class
`[q, r]` over the base point of `q`. -/
theorem sphereScale_unitFrame (q : ManifoldTotalSpace Circle Q) (r : ℝ) :
    Bundle.sphereScale (unitFrame k q, r) =
      ⟨((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj,
        AssociatedBundle.mk Circle ((ManifoldTotalSpace.homeomorph Circle Q).symm q).snd
          (PowerModel.toComplex.symm r)⟩ := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph Circle Q).surjective q
  rw [unitFrame_homeomorph, Bundle.sphereScale_homeomorph, Homeomorph.symm_apply_apply,
    ← frame_unitFrameAt, ← mul_one (r : ℂ), ← smul_eq_mul, LinearIsometryEquiv.map_smul,
    ← Complex.coe_algebraMap, algebraMap_smul]

omit [∀ b, Nonempty (Q b)] in
/-- Read in the charted total space of `PowerBundle Q k`, the scaling map at the unit frame of
`q` and `r : ℝ` is the quotient map `AssociatedBundle.chartedMk` at `(q, r)`. -/
theorem homeomorph_sphereScale_unitFrame (q : ManifoldTotalSpace Circle Q) (r : ℝ) :
    ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale (unitFrame k q, r)) =
      AssociatedBundle.chartedMk Circle _ Q (q, PowerModel.toComplex.symm r) := by
  rw [sphereScale_unitFrame, AssociatedBundle.chartedMk_apply]

omit [∀ b, Nonempty (Q b)] in
/-- **The unit frame map is smooth**, as a map from the total space of `Q` to the bundle of
unitary frames of `PowerBundle Q k`. -/
theorem contMDiff_unitFrame :
    ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞ (unitFrame (Q := Q) k) := by
  rw [unitFrame_def]
  refine Bundle.contMDiff_normalizedFrameMap ?_ fun _ ↦ mk_one_ne_zero
  exact ((ManifoldTotalSpace.contMDiff_homeomorph_symm _ _ _ _).comp
    (AssociatedBundle.contMDiff_chartedMk_left ∞ IB 𝓘(ℝ, PowerModel k) (IG := 𝓡 1) (P := Q)
      (PowerModel.toComplex.symm 1))).congr fun q ↦
        (AssociatedBundle.homeomorph_symm_chartedMk (q, _)).symm

omit [∀ b, Nonempty (Q b)] in
/-- Along the unit frame map, the real inner product of `c • [σ, 1]` with the unit vector of the
frame, for a section `σ` of `Q` continuous on an open set `U`, is `Re (c̄ θ ^ k)`, where `θ` is the
fibre coordinate of the trivialization of `Q` over `U` that `σ` determines. -/
theorem real_inner_smul_frame_unitFrameAt_comp_unitFrame (c : ℂ) {σ : ∀ b, Q b} {U : Set B}
    (hU : IsOpen U) (hσ : ContinuousOn (fun b ↦ TotalSpace.mk' Circle b (σ b)) U) :
    (fun φ ↦ ⟪c • (unitFrameAt k (σ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)).frame 1,
        ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ) ∘ unitFrame k =
      fun q ↦ ((starRingEnd ℂ) c *
        ((PrincipalBundle.trivializationOfSection σ hU hσ).manifoldSnd q : ℂ) ^ k).re :=
  funext fun q ↦ by
    rw [Function.comp_apply, homeomorph_symm_unitFrame, real_inner_smul_frame_unitFrameAt,
      Trivialization.manifoldSnd_apply, PrincipalBundle.trivializationOfSection_apply]

/-- The value of `sphereConnectionFormAt α k` along the unit frame map, computed in the local
section `unitFrameAt k ∘ σ` of the frame bundle for a section `σ` of `Q` smooth on an open set
`U` containing the base point of `q`. -/
private theorem sphereConnectionFormAt_unitFrame_apply_mfderiv_of_contMDiffOn
    (hα : IsCircleConnectionForm α) {σ : ∀ b, Q b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle Q ⟨b, σ b⟩) U)
    {q : ManifoldTotalSpace Circle Q}
    (hqU : ((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj ∈ U)
    (ξ : TangentSpace (IB.prod (𝓡 1)) q) :
    sphereConnectionFormAt α k (unitFrame k q)
        ![mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q ξ] =
      k * α.val q ![ξ] := by
  set p := ⇑(ManifoldTotalSpace.projContMDiffMap ∞ Circle Q IB (𝓡 1))
  set pS := fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
  have hσc : ContinuousOn (fun b ↦ TotalSpace.mk' Circle b (σ b)) U :=
    ManifoldTotalSpace.continuousOn_of_contMDiffOn_homeomorph hσ
  -- The local section `τ = unitFrameAt k ∘ σ` of the frame bundle, with unit vector `[σ, 1]`.
  have hτ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph _ _ ⟨b, unitFrameAt k (σ b)⟩) U :=
    ((contMDiff_unitFrame (Q := Q) k).comp_contMDiffOn hσ).congr fun b _ ↦
      (unitFrame_homeomorph k ⟨b, σ b⟩).symm
  -- The fibre coordinate `θ = σ⁻¹ q` of the trivialization that `σ` determines, and `W = θ ^ k`.
  set θ := (PrincipalBundle.trivializationOfSection σ hU hσc).manifoldSnd
  have hθd : MDifferentiableAt (IB.prod (𝓡 1)) (𝓡 1) θ q :=
    (PrincipalBundle.contMDiffAt_snd_trivializationOfSection hσ hqU).mdifferentiableAt (by simp)
  set W := fun y ↦ θ y ^ k with hW_def
  have hWd : MDifferentiableAt (IB.prod (𝓡 1)) (𝓡 1) W q :=
    ((TauCeti.contMDiff_zpow (I := 𝓡 1) (n := 1) k).mdifferentiableAt one_ne_zero).comp q hθd
  have hφ : ((ManifoldTotalSpace.homeomorph _ _).symm (unitFrame k q)).proj ∈ U := by
    rwa [homeomorph_symm_unitFrame]
  have hf : MDifferentiableAt (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q :=
    (contMDiff_unitFrame k q).mdifferentiableAt (by simp)
  have hpSU : pS ⁻¹' U ∈ 𝓝 (unitFrame k q) :=
    (hU.preimage (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB (𝓡 1)).continuous).mem_nhds hφ
  have hcd (c : ℂ) := ((Bundle.contMDiffOn_real_inner_smul_frame_one hU hτ c).contMDiffAt
    hpSU).mdifferentiableAt (n := ∞) (by simp)
  have hcd1 := hcd 1
  simp only [one_smul] at hcd1
  -- Along the unit frame map, the coefficients of the local formula in `τ` are the real and
  -- imaginary parts of `W`, since `[q, 1] = W(q) • [σ, 1]`.
  have hre : (fun φ ↦ ⟪(unitFrameAt k
      (σ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)).frame 1,
        ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ) ∘ unitFrame k =
      fun y ↦ (W y : ℂ).re := by
    simpa [hW_def] using real_inner_smul_frame_unitFrameAt_comp_unitFrame k 1 hU hσc
  have him : (fun φ ↦ ⟪Complex.I • (unitFrameAt k
      (σ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)).frame 1,
        ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ) ∘ unitFrame k =
      fun y ↦ (W y : ℂ).im := by
    simpa [hW_def] using real_inner_smul_frame_unitFrameAt_comp_unitFrame k Complex.I hU hσc
  have ha := congrFun hre q
  have hb := congrFun him q
  simp only [Function.comp_apply] at ha hb
  -- The unit vector of `τ` is `[σ, 1]`, so its phase form is `k σ^* α`.
  have hconn := phaseForm_powerConnection_apply_eq_frame α k hα hU hσ hφ
    (f := fun _ ↦ PowerModel.toComplex.symm 1) mdifferentiableAt_const
    (s := fun x ↦ (unitFrameAt k (σ x)).frame 1) (fun y _ ↦ frame_unitFrameAt k (σ y) 1) (by simp)
    (mfderiv (IB.prod (𝓡 1)) IB pS (unitFrame k q)
      (mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q ξ))
  rw [mvfderiv_const, zero_apply, inner_zero_right, zero_add] at hconn
  rw [sphereConnectionFormAt_apply_eq_of_contMDiffOn α k hU hτ hφ,
    ← mvfderiv_comp_apply q (hcd Complex.I) hf, ← mvfderiv_comp_apply q hcd1 hf, hre, him, ha, hb,
    ← TauCeti.mpullback_circleAngularForm_apply_eq_re_mul_sub hWd ξ, hconn]
  -- The base point of `unitFrame k y` is that of `y`, so `τ^* (k σ^* α)` is `π^* σ^* α`.
  have hpSd : MDifferentiableAt (IB.prod (𝓡 1)) IB pS (unitFrame k q) :=
    ((ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB (𝓡 1)) _).mdifferentiableAt (by simp)
  rw [← mpullback_apply_one pS, ← mpullback_apply_one (unitFrame k), ← mpullback_comp_at hf hpSd,
    show pS ∘ unitFrame k = p from projContMDiffMap_comp_unitFrame k ∞]
  -- The local form of `α` in `σ` is `θ^* dθ + π^* σ^* α`, and `(θ ^ k)^* dθ = k θ^* dθ`.
  rw [hW_def, mpullback_fun_zpow_circleAngularForm_apply hθd k,
    hα.apply_eq_mpullback_add_mpullback hU hσc hσ hqU, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- **The connection form of the frame bundle along the unit frame map**, at a point. For a
connection form `α`, a point `q` of the total space of `Q` and a tangent vector `ξ` at `q`, the
value of `sphereConnectionFormAt α k` at the frame `unitFrame k q` on the image of `ξ` under the
differential of the unit frame map is `k α_q(ξ)`. -/
theorem sphereConnectionFormAt_unitFrame_apply_mfderiv (hα : IsCircleConnectionForm α)
    (q : ManifoldTotalSpace Circle Q) (ξ : TangentSpace (IB.prod (𝓡 1)) q) :
    sphereConnectionFormAt α k (unitFrame k q)
        ![mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q ξ] =
      k * α.val q ![ξ] := by
  -- The preferred local section of `Q` at the base point `b` of `q`.
  set b := ((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj
  refine sphereConnectionFormAt_unitFrame_apply_mfderiv_of_contMDiffOn k hα
    (σ := PrincipalBundle.localSection Circle Q b)
    (trivializationAt Circle Q b).open_baseSet ?_ (mem_baseSet_trivializationAt Circle Q b) ξ
  rw [← funext (PrincipalBundle.manifoldLocalSection_def Circle Q b)]
  exact PrincipalBundle.contMDiffOn_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞) b

/-- **The connection form of the frame bundle pulls back to `k α` along the unit frame map.** For
a connection form `α` on `Q` and `k : ℤ`, the pull-back of `sphereConnectionForm hα k` along
`unitFrame k : Q → S` is `k α`. -/
theorem mpullback_unitFrame_sphereConnectionForm (hα : IsCircleConnectionForm α) :
    SmoothForm.mpullback (unitFrame k) (contMDiff_unitFrame k) (sphereConnectionForm hα k) =
      (k : ℝ) • α :=
  Subtype.ext (funext fun q ↦ ContinuousAlternatingMap.ext_fin_one fun ξ ↦ by
    rw [SmoothForm.mpullback_apply_one, sphereConnectionForm_val,
      sphereConnectionFormAt_unitFrame_apply_mfderiv k hα, Submodule.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul])

omit [∀ b, Nonempty (Q b)] in
/-- **The unit frame map scales the fundamental vector fields by `k`**: its differential sends
the fundamental vector field of `ξ` at `q` to `k` times the fundamental vector field of `ξ` at
`unitFrame k q`. -/
theorem mfderiv_unitFrame_rightFundamentalVectorField (q : ManifoldTotalSpace Circle Q)
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q
        (rightFundamentalVectorField (IB.prod (𝓡 1)) ξ q) =
      (k : ℝ) • rightFundamentalVectorField (IB.prod (𝓡 1)) ξ (unitFrame k q) :=
  mfderiv_rightFundamentalVectorField_of_map_op_smul_zpow
    ((contMDiff_unitFrame k).mdifferentiableAt (by simp))
    (PrincipalBundle.mdifferentiableAt_orbit (n := ∞) (by simp) q 1)
    (PrincipalBundle.mdifferentiableAt_orbit (n := ∞) (by simp) _ 1)
    (fun g ↦ unitFrame_op_smul k g q) ξ

variable {k}

/-- **The unit frame map is surjective for `k ≠ 0`.** A unitary frame over `b` is `g • φ` for the
frame `φ` of any point `p` over `b` and some `g : Circle`; since `k ≠ 0`, `g = h ^ k` for some
`h : Circle`, and then it is the frame of `p · h`. -/
theorem surjective_unitFrame (hk : k ≠ 0) : Function.Surjective (unitFrame (Q := Q) k) := by
  intro φ
  obtain ⟨⟨b, ψ⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective φ
  obtain ⟨p⟩ := ‹∀ b, Nonempty (Q b)› b
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Circleᵐᵒᵖ (unitFrameAt k p) ψ
  obtain ⟨t, ht⟩ := Circle.exp_surjective g.unop
  refine ⟨ManifoldTotalSpace.homeomorph Circle Q ⟨b, op (Circle.exp (t / k)) • p⟩, ?_⟩
  rw [unitFrame_homeomorph, unitFrameAt_op_smul, ← Circle.exp_intCast_mul,
    mul_div_cancel₀ t (Int.cast_ne_zero.2 hk), ht, op_unop]

omit [∀ b, Nonempty (Q b)] in
/-- **The unit frame map is a submersion for `k ≠ 0`**: its differential is surjective at every
point. It lies over the identity of `B`, so its image maps onto the tangent space of `B`, and it
contains the vertical vectors, since it sends the fundamental vector field of `circleLieGenerator`
to `k` times that of the frame bundle. -/
theorem surjective_mfderiv_unitFrame (hk : k ≠ 0) (q : ManifoldTotalSpace Circle Q) :
    Function.Surjective (mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q) := by
  intro ξ
  set pS := ManifoldTotalSpace.projContMDiffMap ∞ Circle
    (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)
  obtain ⟨v, hv⟩ := (ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle Q IB
    (𝓡 1)).surjective_mfderiv (by simp) q (mfderiv (IB.prod (𝓡 1)) IB pS (unitFrame k q) ξ)
  have hdf := (contMDiff_unitFrame (Q := Q) (IB := IB) k).mdifferentiableAt (x := q) (by simp)
  rw [← projContMDiffMap_comp_unitFrame k ∞,
    mfderiv_comp_apply q (ManifoldTotalSpace.mdifferentiable_projContMDiffMap _) hdf] at hv
  -- `ξ - df v` is vertical, so it is a multiple of the fundamental vector field.
  obtain ⟨c, hc⟩ := exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero (n := ∞)
    circleLieGenerator_ne_zero (v := ξ - mfderiv (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) (unitFrame k) q v)
    (by rw [map_sub, hv, sub_self])
  refine ⟨v + (c / k) • rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator q, ?_⟩
  rw [map_add, _root_.map_smul, mfderiv_unitFrame_rightFundamentalVectorField, smul_smul,
    div_mul_cancel₀ c (Int.cast_ne_zero.2 hk), ← hc, add_sub_cancel]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- **Pulling forms back along the unit frame map is injective for `k ≠ 0`**, since the map is a
surjective submersion. -/
theorem mpullback_unitFrame_injective (hk : k ≠ 0) :
    Function.Injective (SmoothForm.mpullback (F := F) (k := m) (unitFrame (Q := Q) k)
      (contMDiff_unitFrame (IB := IB) k)) :=
  SmoothForm.mpullback_injective_of_surjective _ (surjective_unitFrame hk)
    (surjective_mfderiv_unitFrame hk)

/-- **Pulling forms back along `(q, r) ↦ (unitFrame k q, r)` is injective for `k ≠ 0`**, from
the frame bundle times `ℝ` to the total space of `Q` times `ℝ`. -/
theorem mpullback_prodMap_unitFrame_id_injective (hk : k ≠ 0) :
    Function.Injective (SmoothForm.mpullback (F := F) (k := m)
      (I := (IB.prod (𝓡 1)).prod 𝓘(ℝ)) (I' := (IB.prod (𝓡 1)).prod 𝓘(ℝ))
      (Prod.map (unitFrame (Q := Q) k) (id : ℝ → ℝ))
      ((contMDiff_unitFrame (IB := IB) k).prodMap contMDiff_id)) := by
  refine SmoothForm.mpullback_injective_of_surjective _
    ((surjective_unitFrame hk).prodMap Function.surjective_id) fun x ↦ ?_
  rw [mfderiv_prodMap ((contMDiff_unitFrame k).mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  exact (surjective_mfderiv_unitFrame hk x.1).prodMap Function.surjective_id

end UnitFrame

end PowerBundle

end SymplecticGeometry

end
