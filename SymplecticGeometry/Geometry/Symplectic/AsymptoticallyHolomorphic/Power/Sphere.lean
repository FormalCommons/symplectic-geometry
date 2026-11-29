/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.VectorBundle.ZeroSection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame

/-!
# Polar coordinates and the connection form on the powers of a principal circle bundle

Let `Q → B` be a smooth principal `Circle`-bundle and `k` an integer. The unit circle bundle of
the complex line bundle `PowerBundle Q k` is its bundle of unitary frames
`S = ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)`, the smooth
principal `Circle`-bundle of `Bundle.contMDiffFiberBundle_circleFiber`
(`Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`); a frame `φ` stands for its unit
vector `φ 1`, as in `Bundle.circleBundleDiffeomorph`.

This file defines the scaling map `PowerBundle.sphereScale : S × ℝ → TotalSpace`,
`(φ, r) ↦ r • φ 1`, and proves that it is smooth
(`PowerBundle.contMDiff_sphereScale`), that it lies over the base point of `φ`, has norm `|r|`,
and is equivariant for the right action of `Circle` on frames
(`PowerBundle.sphereScale_homeomorph_op_smul`). On `S × (0, ∞)` it is a diffeomorphism onto the
complement of the zero section, Tau Ceti's `TauCeti.zeroSectionCompl`
(`PowerBundle.sphereScalePartialDiffeomorph`): these are polar coordinates on the fibres. The
inverse sends a nonzero vector `v` to its normalized frame `Bundle.normalizedFrame v`, whose unit
vector is `v / ‖v‖`, and to its norm `‖v‖`; its smoothness is
`Bundle.contMDiffOn_normalizedFrame`.

For a real one-form `α` on the total space of `Q`, the file also defines the one-form
`PowerBundle.sphereConnectionFormAt α k` on `S`. Along the projection `p : S → B`, the frames
carry the tautological vector `V = (φ ↦ φ 1)`; differentiating it along `p` with the connection
`D_k = powerConnection α k`, by Tau Ceti's `CovariantDerivative.alongMap`, gives at each frame `φ`
a linear map from the tangent space at `φ` to the fibre of `φ`, and the form is
`ξ ↦ ⟪i φ 1, D_k V ξ⟫` for the real inner product. No separate notion of vertical part is needed.
Along a section `τ` of `S` over `B` with unit vectors `u = τ 1`, it pulls back to `⟪i u, D_k u⟫`
(`PowerBundle.sphereConnectionFormAt_mfderiv`), by Tau Ceti's `CovariantDerivative.alongMap_comp`
and `CovariantDerivative.alongMap_id`. Over the domain `U` of a smooth local section, `u` and
`i u` are a real orthonormal frame of the fibres, so `V = a • u + b • i u` along `p` with smooth
real functions `a`, `b` such that `a² + b² = 1`, and the form is `a db - b da + p^* ⟪i u, D_k u⟫`
there (`PowerBundle.sphereConnectionFormAt_apply_eq_of_contMDiffOn`). When `α` is a connection
form, the last term is smooth by `contMDiffAt_real_inner_I_smul_powerConnection`, so the form is
smooth (`PowerBundle.isSmoothForm_sphereConnectionFormAt`): this is
`PowerBundle.sphereConnectionForm hα k`.

## Main definitions

* `SymplecticGeometry.PowerBundle.sphereScale`: the map `(φ, r) ↦ r • φ 1`.
* `SymplecticGeometry.PowerBundle.sphereScalePartialDiffeomorph`: `sphereScale` as a partial
  diffeomorphism from `S × (0, ∞)` onto the nonzero vectors of `PowerBundle Q k`.
* `SymplecticGeometry.PowerBundle.sphereConnectionFormAt`: the one-form `ξ ↦ ⟪i φ 1, D_k V ξ⟫`
  on `S`.
* `SymplecticGeometry.PowerBundle.sphereConnectionForm`: the same form, as a smooth form, for a
  connection form `α`.

## Main results

* `SymplecticGeometry.PowerBundle.contMDiff_sphereScale`: `sphereScale` is smooth on `S × ℝ`.
* `SymplecticGeometry.PowerBundle.norm_sphereScale`: `‖sphereScale (φ, r)‖ = |r|`.
* `SymplecticGeometry.PowerBundle.sphereScale_homeomorph_op_smul`: acting by `z : Circle` on the
  frame multiplies `sphereScale` by `z`.
* `SymplecticGeometry.PowerBundle.isSmoothForm_sphereConnectionFormAt`: for a connection form
  `α`, the form `sphereConnectionFormAt α k` is smooth.
* `SymplecticGeometry.PowerBundle.mpullback_sphereConnectionForm_apply`: along a section `τ` of
  `S`, the connection form pulls back to `⟪i u, D_k u⟫`, for the unit section `u = τ 1`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Set Manifold MulOpposite TauCeti OrthonormalFrameBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace PowerBundle

variable {B : Type*} [TopologicalSpace B] {Q : B → Type*}
  [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q]
  [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q] {k : ℤ}

/-- The **scaling map** of the unit circle bundle of `PowerBundle Q k`: a unitary frame `φ` of a
fibre, read in the bundle of frames `ManifoldTotalSpace Circle (Fiber ℂ _ (PowerBundle Q k) ℂ)`,
and a real number `r` go to the vector `r • φ 1` of the same fibre. -/
def sphereScale (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    TotalSpace (PowerModel k) (PowerBundle Q k) :=
  ⟨((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj,
    p.2 • ((ManifoldTotalSpace.homeomorph _ _).symm p.1).snd.frame 1⟩

theorem sphereScale_def
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    sphereScale p = ⟨((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj,
      p.2 • ((ManifoldTotalSpace.homeomorph _ _).symm p.1).snd.frame 1⟩ :=
  (rfl)

/-- The scaling map sends a frame `φ` of the fibre over `x` and `r` to `r • φ 1` over `x`. -/
@[simp]
theorem sphereScale_homeomorph (x : B) (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x)
    (r : ℝ) :
    sphereScale (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, r) =
      (⟨x, r • φ.frame 1⟩ : TotalSpace (PowerModel k) (PowerBundle Q k)) := by
  rw [sphereScale_def, Homeomorph.symm_apply_apply]

/-- The scaling map lies over the base point of the frame. -/
@[simp]
theorem proj_sphereScale
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    (sphereScale p).proj = ((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj :=
  (rfl)

/-- The vector `sphereScale (φ, r)` has norm `|r|`. -/
@[simp]
theorem norm_sphereScale
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    ‖(sphereScale p).snd‖ = |p.2| := by
  rw [sphereScale_def, norm_smul, LinearIsometryEquiv.norm_map, norm_one, mul_one,
    Real.norm_eq_abs]

/-- **The scaling map is `Circle`-equivariant**: acting on the right on a frame `φ` by
`z : Circle` multiplies `sphereScale (φ, r)` by `z`. -/
theorem sphereScale_homeomorph_op_smul (z : Circle) (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) (r : ℝ) :
    sphereScale (ManifoldTotalSpace.homeomorph _ _ ⟨x, op z • φ⟩, r) =
      (⟨x, (z : ℂ) • r • φ.frame 1⟩ : TotalSpace (PowerModel k) (PowerBundle Q k)) := by
  rw [sphereScale_homeomorph, Fiber.frame_op_circle_smul_apply, mul_one, map_eq_smul_map_one,
    smul_comm]

/-- The vector `sphereScale (φ, r)` is zero exactly when `r` is. -/
theorem sphereScale_snd_eq_zero_iff
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    (sphereScale p).snd = 0 ↔ p.2 = 0 := by
  rw [← norm_eq_zero, norm_sphereScale, abs_eq_zero]

section Smooth

attribute [local instance] finrank_real_complex_fact'

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω} [ChartedSpace HB B]
  [IsManifold IB n B] [ContMDiffFiberBundle n Circle Q IB (𝓡 1)]

attribute [local instance] Bundle.contMDiffFiberBundle_circleFiber

variable (IB n) in
/-- **The scaling map is smooth** on `S × ℝ`. -/
theorem contMDiff_sphereScale :
    ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) n
      (sphereScale (Q := Q) (k := k)) :=
  (contMDiff_snd.smul_totalSpace
    ((Bundle.contMDiff_circleFiber_frame_one (I := IB) (n := n)).comp contMDiff_fst)).congr
    fun _ ↦ rfl

variable (Q k IB n) in
/-- **Polar coordinates.** The scaling map `(φ, r) ↦ r • φ 1` is a `C^n` diffeomorphism from
`S × (0, ∞)` onto the nonzero vectors of `PowerBundle Q k`, with inverse
`v ↦ (normalizedFrame v, ‖v‖)`. -/
def sphereScalePartialDiffeomorph :
    PartialDiffeomorph ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (TotalSpace (PowerModel k) (PowerBundle Q k)) n where
  toFun := sphereScale
  invFun v := (ManifoldTotalSpace.homeomorph _ _ ⟨v.proj, Bundle.normalizedFrame v.snd⟩,
    ‖v.snd‖)
  source := univ ×ˢ Ioi 0
  target := zeroSectionCompl (PowerModel k) (PowerBundle Q k)
  map_source' p hp := by
    rw [mem_zeroSectionCompl, Ne, sphereScale_snd_eq_zero_iff]
    exact (mem_Ioi.1 hp.2).ne'
  map_target' v hv := ⟨mem_univ _, norm_pos_iff.2 (mem_zeroSectionCompl.1 hv)⟩
  left_inv' := by
    rintro ⟨φ, r⟩ ⟨-, hr : 0 < r⟩
    obtain ⟨⟨x, φ⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective φ
    rw [sphereScale_homeomorph]
    refine Prod.ext (congrArg (ManifoldTotalSpace.homeomorph _ _)
      (TotalSpace.ext rfl (heq_of_eq ?_))) ?_
    · refine Fiber.ext (LinearIsometryEquiv.ext fun w ↦ ?_)
      have hφ : r • φ.frame 1 ≠ 0 :=
        smul_ne_zero hr.ne' (φ.frame.map_ne_zero_iff.2 one_ne_zero)
      rw [Bundle.frame_normalizedFrame_apply hφ, norm_smul, LinearIsometryEquiv.norm_map,
        norm_one, mul_one, Real.norm_of_nonneg hr.le, RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_smul, map_eq_smul_map_one φ.frame w]
      congr 1
      exact div_mul_cancel₀ w (Complex.ofReal_ne_zero.2 hr.ne')
    · simp [norm_smul, abs_of_pos hr]
  right_inv' v hv := by
    rw [sphereScale_homeomorph]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only
    rw [Bundle.frame_normalizedFrame_one (mem_zeroSectionCompl.1 hv),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    exact (congrArg (· • v.snd) (mul_inv_cancel₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (mem_zeroSectionCompl.1 hv))))).trans
      (one_smul _ _)
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_zeroSectionCompl _ _
  contMDiffOn_toFun := (contMDiff_sphereScale IB n).contMDiffOn
  contMDiffOn_invFun :=
    (Bundle.contMDiffOn_normalizedFrame (isOpen_zeroSectionCompl _ _) contMDiffOn_id
      fun _ hv ↦ mem_zeroSectionCompl.1 hv).prodMk
      (contMDiffOn_id.norm_bundle fun _ hv ↦ mem_zeroSectionCompl.1 hv)

variable (Q k IB n)

/-- The polar coordinates are the scaling map. -/
@[simp]
theorem coe_sphereScalePartialDiffeomorph :
    ⇑(sphereScalePartialDiffeomorph Q k IB n) = sphereScale :=
  (rfl)

/-- The polar coordinates are defined on the frames and the positive radii. -/
@[simp]
theorem sphereScalePartialDiffeomorph_source :
    (sphereScalePartialDiffeomorph Q k IB n).source = univ ×ˢ Ioi 0 :=
  (rfl)

/-- The image of the polar coordinates is the set of nonzero vectors. -/
@[simp]
theorem sphereScalePartialDiffeomorph_target :
    (sphereScalePartialDiffeomorph Q k IB n).target =
      zeroSectionCompl (PowerModel k) (PowerBundle Q k) :=
  (rfl)

/-- The inverse of the polar coordinates sends a vector `v` to its normalized frame and its norm.
-/
@[simp]
theorem sphereScalePartialDiffeomorph_symm_apply (v : TotalSpace (PowerModel k) (PowerBundle Q k)) :
    (sphereScalePartialDiffeomorph Q k IB n).toPartialEquiv.symm v =
      (ManifoldTotalSpace.homeomorph _ _ ⟨v.proj, Bundle.normalizedFrame v.snd⟩, ‖v.snd‖) :=
  (rfl)

end Smooth

/-! ### The connection form of the frame bundle -/

section ConnectionForm

open TauCeti.Manifold
open scoped InnerProductSpace Topology

attribute [local instance] finrank_real_complex_fact' Bundle.contMDiffFiberBundle_circleFiber

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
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

/-- Let `τ` be a section of the frame bundle `S` over `B`, differentiable at `y`, and
`u = (x ↦ (τ x) 1)` the unit section of `PowerBundle Q k` that it gives. On the image of `v`
under the differential of `τ`, `sphereConnectionFormAt` is `⟪i u y, D_k u y v⟫`. -/
theorem sphereConnectionFormAt_mfderiv
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x} {y : B}
    (hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y)
    (v : TangentSpace IB y) :
    sphereConnectionFormAt α k (ManifoldTotalSpace.homeomorph _ _ ⟨y, τ y⟩)
        ![mfderiv IB (IB.prod (𝓡 1))
          (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y v] =
      ⟪Complex.I • (τ y).frame 1, powerConnection α k (fun x ↦ (τ x).frame 1) y v⟫_ℝ := by
  set h := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
  -- The section `τ` read back in the total space is `x ↦ ⟨x, τ x⟩`.
  have hg : (fun x ↦ h.symm (h ⟨x, τ x⟩)) = fun x ↦ ⟨x, τ x⟩ :=
    funext fun x ↦ h.symm_apply_apply _
  have hV := Bundle.contMDiff_circleFiber_frame_one (I := IB) (n := 1) (F := PowerModel k)
    (V := PowerBundle Q k)
  have hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun x ↦ TotalSpace.mk' (PowerModel k) x ((τ x).frame 1)) y := by
    have key : ∀ g : B → TotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ),
        g = (fun x ↦ ⟨x, τ x⟩) → MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
          (fun x ↦ TotalSpace.mk' (PowerModel k) (g x).proj ((g x).snd.frame 1)) y →
        MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
          (fun x ↦ TotalSpace.mk' (PowerModel k) x ((τ x).frame 1)) y := by
      rintro g rfl hg
      exact hg
    exact key _ hg ((hV.mdifferentiableAt one_ne_zero).comp y hτ)
  -- Along `τ`, the projection is the identity and `V` is `u`.
  have hid : ∀ g : B → TotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ),
      g = (fun x ↦ ⟨x, τ x⟩) → (powerConnection α k).alongMap IB (fun x ↦ (g x).proj)
        (fun x ↦ (g x).snd.frame 1) y = powerConnection α k (fun x ↦ (τ x).frame 1) y := by
    rintro g rfl
    exact (powerConnection α k).alongMap_id hσ
  have hc := (powerConnection α k).alongMap_comp (J := IB.prod (𝓡 1))
    (fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
      (h.symm φ).proj) (fun φ ↦ (h.symm φ).snd.frame 1) (K := IB) hτ
    ((ManifoldTotalSpace.contMDiff_proj 1 _ _ IB (𝓡 1) _).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_sectionCoord _ _ (hV _ |>.mdifferentiableAt one_ne_zero)
      (mem_baseSet_trivializationAt _ _ _))
  rw [sphereConnectionFormAt_apply, ← ContinuousLinearMap.comp_apply, ← hc,
    Homeomorph.symm_apply_apply]
  exact congrArg (fun L : TangentSpace IB y →L[ℝ] PowerBundle Q k y ↦ ⟪_, L v⟫_ℝ) (hid _ hg)

/-- **The connection form of the frame bundle in a local frame.** Let `τ` be a smooth section of
the frame bundle `S` over an open set `U`, `u = (x ↦ (τ x) 1)` the unit section it gives, and
write `V = a • u + b • i u` along the projection `p`, with the real functions
`a = ⟪u ∘ p, V⟫` and `b = ⟪i u ∘ p, V⟫`. Over `U`, `sphereConnectionFormAt` is
`a db - b da + p^* ⟪i u, D_k u⟫`. -/
theorem sphereConnectionFormAt_apply_eq_of_contMDiffOn {U : Set B} (hU : IsOpen U)
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x}
    (hτ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) U)
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj ∈ U)
    (ξ : TangentSpace (IB.prod (𝓡 1)) φ) :
    let p := fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
      ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
    let a := fun φ ↦ ⟪(τ (p φ)).frame 1, ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ
    let b := fun φ ↦
      ⟪Complex.I • (τ (p φ)).frame 1, ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ
    sphereConnectionFormAt α k φ ![ξ] =
      a φ * mvfderiv (IB.prod (𝓡 1)) b φ ξ - b φ * mvfderiv (IB.prod (𝓡 1)) a φ ξ +
        ⟪Complex.I • (τ (p φ)).frame 1, powerConnection α k (fun x ↦ (τ x).frame 1) (p φ)
          (mfderiv (IB.prod (𝓡 1)) IB p φ ξ)⟫_ℝ := by
  intro p a b
  set V : ∀ φ, PowerBundle Q k (p φ) :=
    fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1 with hV_def
  set u : ∀ x, PowerBundle Q k x := fun x ↦ (τ x).frame 1 with hu_def
  have hp : ContMDiff (IB.prod (𝓡 1)) IB ∞ p := ManifoldTotalSpace.contMDiff_proj _ _ _ IB (𝓡 1)
  have hpU : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
  have hVs : ContMDiff (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (V φ)) :=
    Bundle.contMDiff_circleFiber_frame_one
  have hu : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (u x)) U :=
    (Bundle.contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ
  have hIu : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (Complex.I • u x)) U :=
    contMDiffOn_const.smul_totalSpace hu
  have hun (x : B) : ‖u x‖ = 1 := by simp [hu_def]
  have hup : ContMDiffOn (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (u (p φ))) (p ⁻¹' U) :=
    hu.comp hp.contMDiffOn fun _ h ↦ h
  have hIup : ContMDiffOn (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (Complex.I • u (p φ))) (p ⁻¹' U) :=
    hIu.comp hp.contMDiffOn fun _ h ↦ h
  have ha : ContMDiffOn (IB.prod (𝓡 1)) 𝓘(ℝ) ∞ a (p ⁻¹' U) := hup.inner_bundle hVs.contMDiffOn
  have hb : ContMDiffOn (IB.prod (𝓡 1)) 𝓘(ℝ) ∞ b (p ⁻¹' U) := hIup.inner_bundle hVs.contMDiffOn
  have huφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (u x)) (p φ) :=
    (hu.contMDiffAt (hU.mem_nhds hφ)).mdifferentiableAt (by simp)
  have hIuφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun x ↦ TotalSpace.mk' (PowerModel k) x ((Complex.I • u) x)) (p φ) :=
    (hIu.contMDiffAt (hU.mem_nhds hφ)).mdifferentiableAt (by simp)
  have hcoord {W : ∀ φ, PowerBundle Q k (p φ)}
      (hW : ContMDiffOn (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (W φ)) (p ⁻¹' U)) :
      MDifferentiableAt (IB.prod (𝓡 1)) 𝓘(ℝ, PowerModel k)
        (sectionCoord ℝ (F := PowerModel k) p W (p φ)) φ :=
    mdifferentiableAt_sectionCoord _ _
      ((hW.contMDiffAt (hpU.mem_nhds hφ)).mdifferentiableAt (by simp))
      (mem_baseSet_trivializationAt _ _ _)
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
    rw [hdec, CovariantDerivative.alongMap_fun_add _ _ _ _ (hcoord (ha.smul_totalSpace hup))
      (hcoord (hb.smul_totalSpace hIup)),
      CovariantDerivative.alongMap_fun_smul _ _ _ _
        ((ha.contMDiffAt (hpU.mem_nhds hφ)).mdifferentiableAt (by simp)) (hcoord hup),
      CovariantDerivative.alongMap_fun_smul _ _ _ _
        ((hb.contMDiffAt (hpU.mem_nhds hφ)).mdifferentiableAt (by simp)) (hcoord hIup),
      (powerConnection α k).alongMap_pullback p hpφ huφ,
      show (fun φ ↦ Complex.I • u (p φ)) = fun φ ↦ (Complex.I • u) (p φ) from rfl,
      (powerConnection α k).alongMap_pullback (X := Complex.I • u) p hpφ hIuφ,
      powerConnection_const_smul α k _ huφ]
  set D := powerConnection α k u (p φ) (mfderiv (IB.prod (𝓡 1)) IB p φ ξ) with hD_def
  set β := ⟪Complex.I • u (p φ), D⟫_ℝ
  -- `D_k u = (i β) • u` for the unit section `u`.
  have hD : D = (Complex.I * β) • u (p φ) :=
    powerConnection_eq_I_mul_real_inner_smul α k huφ (.of_forall hun) _
  have hVφ : V φ = a φ • u (p φ) + b φ • (Complex.I • u (p φ)) := congrFun hdec φ
  have hnV : ‖a φ • u (p φ) + b φ • Complex.I • u (p φ)‖ = 1 := by
    rw [← hVφ, hV_def]
    simp
  have hform : sphereConnectionFormAt α k φ ![ξ] =
      ⟪Complex.I • V φ, (powerConnection α k).alongMap (IB.prod (𝓡 1)) p V φ ξ⟫_ℝ :=
    sphereConnectionFormAt_apply α k φ ξ
  rw [hform, hA, hVφ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [← hD_def, hD]
  -- What is left is linear algebra in the real orthonormal basis `u, i u`.
  have hr (r : ℝ) (w : PowerBundle Q k (p φ)) : (r : ℂ) • w = r • w := by
    simpa using algebraMap_smul ℂ r w
  have hIβ : (Complex.I * β) • u (p φ) = β • Complex.I • u (p φ) := by
    rw [mul_comm, ← smul_smul, hr]
  have hII : Complex.I • Complex.I • u (p φ) = -u (p φ) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h1 : ⟪u (p φ), u (p φ)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hun, one_pow]
  have h2 : ⟪Complex.I • u (p φ), Complex.I • u (p φ)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul, hun, one_pow]
  have h3 : ⟪Complex.I • u (p φ), u (p φ)⟫_ℝ = 0 := real_inner_I_smul_self_eq_zero _
  have h4 : ⟪u (p φ), Complex.I • u (p φ)⟫_ℝ = 0 := by rw [real_inner_comm, h3]
  have hab : a φ ^ 2 + b φ ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq (a φ • u (p φ) + b φ • Complex.I • u (p φ))
    rw [hnV, one_pow] at this
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1,
      h2, h3, h4] at this
    linear_combination this
  rw [hIβ, smul_add, smul_smul, smul_comm Complex.I (a φ), smul_comm Complex.I (b φ),
    smul_comm Complex.I β, hII]
  simp only [smul_neg, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4]
  linear_combination β * hab


variable {α} in
/-- **The connection form of the frame bundle is smooth**, for a connection form `α`. Near a
frame, it is the smooth form `a db - b da + p^* ⟪i u, D_k u⟫` of
`sphereConnectionFormAt_apply_eq_of_contMDiffOn`, for a smooth local section `τ` of the frame
bundle (`Bundle.exists_contMDiffOn_circleFiber`), whose last term is smooth by
`contMDiffAt_real_inner_I_smul_powerConnection`. -/
theorem isSmoothForm_sphereConnectionFormAt (hα : IsCircleConnectionForm α) :
    IsSmoothForm (IB.prod (𝓡 1)) ∞ (sphereConnectionFormAt α k) := by
  rw [isSmoothForm_def]
  intro φ₀
  set p := fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
    ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
  set V : ∀ φ, PowerBundle Q k (p φ) :=
    fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1
  obtain ⟨U, hU, hx₀, τ, hτ⟩ := Bundle.exists_contMDiffOn_circleFiber (I := IB) (n := ∞)
    (F := PowerModel k) (V := PowerBundle Q k) (p φ₀)
  set u : ∀ x, PowerBundle Q k x := fun x ↦ (τ x).frame 1 with hu_def
  have hp : ContMDiff (IB.prod (𝓡 1)) IB ∞ p := ManifoldTotalSpace.contMDiff_proj _ _ _ IB (𝓡 1)
  have hpU : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
  have hVs : ContMDiff (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (V φ)) :=
    Bundle.contMDiff_circleFiber_frame_one
  have hu : ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (u x)) U :=
    (Bundle.contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ
  have hup : ContMDiffOn (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (u (p φ))) (p ⁻¹' U) :=
    hu.comp hp.contMDiffOn fun _ h ↦ h
  have hIup : ContMDiffOn (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun φ ↦ TotalSpace.mk' (PowerModel k) (p φ) (Complex.I • u (p φ))) (p ⁻¹' U) :=
    (contMDiffOn_const.smul_totalSpace hu).comp hp.contMDiffOn fun _ h ↦ h
  set a := fun φ ↦ ⟪u (p φ), V φ⟫_ℝ
  set b := fun φ ↦ ⟪Complex.I • u (p φ), V φ⟫_ℝ
  have hx₀' : p ⁻¹' U ∈ 𝓝 φ₀ := hpU.mem_nhds hx₀
  have ha : ContMDiffAt (IB.prod (𝓡 1)) 𝓘(ℝ) ∞ a φ₀ :=
    (hup.inner_bundle hVs.contMDiffOn).contMDiffAt hx₀'
  have hb : ContMDiffAt (IB.prod (𝓡 1)) 𝓘(ℝ) ∞ b φ₀ :=
    (hIup.inner_bundle hVs.contMDiffOn).contMDiffAt hx₀'
  -- `∞ + 1 = ∞`, so smooth functions have smooth differentials.
  have htop : (∞ : ℕ∞ω) + 1 = ∞ := rfl
  have hβ := contMDiffAt_real_inner_I_smul_powerConnection α k hα le_rfl
    (htop ▸ hu.contMDiffAt (hU.mem_nhds hx₀)) (.of_forall fun x ↦ by simp [hu_def])
  have hab := (ha.smul_section (htop ▸ hb).contMDiffAt_totalSpaceMk_mvfderiv).sub_section
    (hb.smul_section (htop ▸ ha).contMDiffAt_totalSpaceMk_mvfderiv)
  refine ((contMDiffAt_ofSubsingleton_iff.2 hab).add_section
    (hβ.mpullback_form (hp φ₀) (by rw [htop]))).congr_of_eventuallyEq ?_
  filter_upwards [hx₀'] with φ hφ
  simp only [TotalSpace.mk_inj]
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw : w = ![w 0] := funext fun i ↦ by rw [Matrix.cons_val_fin_one, Subsingleton.elim i 0]
  rw [hw, sphereConnectionFormAt_apply_eq_of_contMDiffOn α k hU hτ hφ]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.mpullback_apply, Pi.sub_apply,
    sub_apply, Pi.smul_apply', smul_apply, smul_eq_mul]
  -- The two sides differ only by the `let`s of the local formula.
  rfl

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
`⟪i u y, D_k u y v⟫` at `y`. -/
theorem mpullback_sphereConnectionForm_apply (hα : IsCircleConnectionForm α)
    {τ : ∀ x, Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x} {y : B}
    (hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _)) y)
    (v : TangentSpace IB y) :
    TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun x ↦ ManifoldTotalSpace.homeomorph _ _ (⟨x, τ x⟩ : TotalSpace Circle _))
        (sphereConnectionForm hα k).val y ![v] =
      ⟪Complex.I • (τ y).frame 1, powerConnection α k (fun x ↦ (τ x).frame 1) y v⟫_ℝ := by
  rw [TauCeti.mpullback_apply, sphereConnectionForm_val, ← sphereConnectionFormAt_mfderiv α k hτ]
  congr 1
  funext i
  rw [Subsingleton.elim i 0, Matrix.cons_val_zero, Matrix.cons_val_zero]

end ConnectionForm

end PowerBundle

end SymplecticGeometry

end
