/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.VectorBundle.ZeroSection
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import SymplecticGeometry.GroupTheory.GroupAction.Hom

/-!
# Polar coordinates on the powers of a principal circle bundle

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

## Main definitions

* `SymplecticGeometry.PowerBundle.sphereScale`: the map `(φ, r) ↦ r • φ 1`.
* `SymplecticGeometry.PowerBundle.sphereScalePartialDiffeomorph`: `sphereScale` as a partial
  diffeomorphism from `S × (0, ∞)` onto the nonzero vectors of `PowerBundle Q k`.

## Main results

* `SymplecticGeometry.PowerBundle.contMDiff_sphereScale`: `sphereScale` is smooth on `S × ℝ`.
* `SymplecticGeometry.PowerBundle.norm_sphereScale`: `‖sphereScale (φ, r)‖ = |r|`.
* `SymplecticGeometry.PowerBundle.sphereScale_homeomorph_op_smul`: acting by `z : Circle` on the
  frame multiplies `sphereScale` by `z`.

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

end PowerBundle

end SymplecticGeometry

end
