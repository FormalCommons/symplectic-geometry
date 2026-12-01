/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.VectorBundle.ZeroSection
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import SymplecticGeometry.GroupTheory.GroupAction.Hom

/-!
# Polar coordinates on a Hermitian line bundle

Let `V → B` be a smooth complex line bundle whose fibres carry a Hermitian product and a real
inner product for the same norm, as in the smooth section of
`Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`. Its unit circle bundle is the
bundle of unitary frames `S = ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)`, the smooth principal
`Circle`-bundle of `SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`; a frame `φ`
stands for its unit vector `φ 1`, as in `SymplecticGeometry.Bundle.circleBundleDiffeomorph`.

This file defines the scaling map
`SymplecticGeometry.Bundle.sphereScale : S × ℝ → TotalSpace F V`, `(φ, r) ↦ r • φ 1`, and proves
that it is smooth (`SymplecticGeometry.Bundle.contMDiff_sphereScale`), that it lies over the base
point of `φ`, has norm `|r|`, and is equivariant for the right action
of `Circle` on frames (`SymplecticGeometry.Bundle.sphereScale_homeomorph_op_smul`). On
`S × (0, ∞)` it is a diffeomorphism onto the complement of the zero section, Tau Ceti's
`TauCeti.zeroSectionCompl` (`SymplecticGeometry.Bundle.sphereScalePartialDiffeomorph`): these are
polar coordinates on the fibres. The inverse sends a nonzero vector `v` to its normalized frame
`SymplecticGeometry.Bundle.normalizedFrame v`, whose unit vector is `v / ‖v‖`, and to its norm
`‖v‖`; its smoothness is `SymplecticGeometry.Bundle.contMDiffOn_normalizedFrame`.

## Main definitions

* `SymplecticGeometry.Bundle.sphereScale`: the map `(φ, r) ↦ r • φ 1`.
* `SymplecticGeometry.Bundle.sphereScalePartialDiffeomorph`: `sphereScale` as a partial
  diffeomorphism from `S × (0, ∞)` onto the nonzero vectors of `V`.

## Main results

* `SymplecticGeometry.Bundle.contMDiff_sphereScale`: `sphereScale` is smooth on `S × ℝ`.
* `SymplecticGeometry.Bundle.norm_sphereScale`: `‖sphereScale (φ, r)‖ = |r|`.
* `SymplecticGeometry.Bundle.sphereScale_homeomorph_normalizedFrame`: every vector `v` is
  `sphereScale (normalizedFrame v, ‖v‖)`.
* `SymplecticGeometry.Bundle.sphereScale_homeomorph_op_smul`: acting by `z : Circle` on the frame
  multiplies `sphereScale` by `z`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Set Manifold MulOpposite Module TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry.Bundle

variable {B F : Type*} {V : B → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- The **scaling map** of the unit circle bundle of `V`: a unitary frame `φ` of a fibre, read in
the bundle of frames `ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)`, and a real number `r` go to the
vector `r • φ 1` of the same fibre. -/
def sphereScale (p : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) : TotalSpace F V :=
  ⟨((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj,
    p.2 • ((ManifoldTotalSpace.homeomorph _ _).symm p.1).snd.frame 1⟩

theorem sphereScale_def (p : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) :
    sphereScale p = ⟨((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj,
      p.2 • ((ManifoldTotalSpace.homeomorph _ _).symm p.1).snd.frame 1⟩ :=
  (rfl)

/-- The scaling map sends a frame `φ` of the fibre over `x` and `r` to `r • φ 1` over `x`. -/
@[simp]
theorem sphereScale_homeomorph (x : B) (φ : Fiber ℂ F V ℂ x) (r : ℝ) :
    sphereScale (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, r) =
      (⟨x, r • φ.frame 1⟩ : TotalSpace F V) := by
  rw [sphereScale_def, Homeomorph.symm_apply_apply]

/-- The scaling map lies over the base point of the frame. -/
@[simp]
theorem proj_sphereScale (p : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) :
    (sphereScale p).proj = ((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj :=
  (rfl)

/-- The vector `sphereScale (φ, r)` has norm `|r|`. -/
@[simp]
theorem norm_sphereScale (p : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) :
    ‖(sphereScale p).snd‖ = |p.2| := by
  rw [sphereScale_def, norm_smul, LinearIsometryEquiv.norm_map, norm_one, mul_one,
    Real.norm_eq_abs]

/-- **The scaling map is `Circle`-equivariant**: acting on the right on a frame `φ` by
`z : Circle` multiplies `sphereScale (φ, r)` by `z`. -/
theorem sphereScale_homeomorph_op_smul (z : Circle) (x : B) (φ : Fiber ℂ F V ℂ x) (r : ℝ) :
    sphereScale (ManifoldTotalSpace.homeomorph _ _ ⟨x, op z • φ⟩, r) =
      (⟨x, (z : ℂ) • r • φ.frame 1⟩ : TotalSpace F V) := by
  rw [sphereScale_homeomorph, Fiber.frame_one_op_circle_smul, smul_comm]

/-- The vector `sphereScale (φ, r)` is zero exactly when `r` is. -/
theorem sphereScale_snd_eq_zero_iff (p : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) :
    (sphereScale p).snd = 0 ↔ p.2 = 0 := by
  rw [← norm_eq_zero, norm_sphereScale, abs_eq_zero]

/-- The scaling map sends the normalized frame of a vector `v` and the norm of `v` back to `v`.
This holds for every `v`, the zero vector included. -/
theorem sphereScale_homeomorph_normalizedFrame [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace B] [FiberBundle F V] [VectorBundle ℂ F V] [Fact (finrank ℂ F = 1)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] (v : TotalSpace F V) :
    sphereScale (ManifoldTotalSpace.homeomorph _ _ ⟨v.proj, normalizedFrame (F := F) v.snd⟩,
      ‖v.snd‖) = v := by
  rw [sphereScale_homeomorph]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  obtain h | h := eq_or_ne v.snd 0
  · simp [h]
  · rw [frame_normalizedFrame_one h, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      RCLike.ofReal_eq_complex_ofReal, mul_inv_cancel₀ (by simpa using h), one_smul]

section Smooth

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContinuousFiberNorm F V] [Fact (finrank ℂ F = 1)]

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal Module.ComplexToReal

variable {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]
  [IsManifold I n B]

attribute [local instance] contMDiffFiberBundle_circleFiber

variable (I n) in
/-- **The scaling map is smooth** on `S × ℝ`. -/
theorem contMDiff_sphereScale :
    ContMDiff ((I.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F)) n (sphereScale (F := F) (V := V)) :=
  (contMDiff_snd.smul_totalSpace
    ((contMDiff_circleFiber_frame_one (I := I) (n := n)).comp contMDiff_fst)).congr
    fun _ ↦ rfl

variable (F V I n) in
/-- **Polar coordinates.** The scaling map `(φ, r) ↦ r • φ 1` is a `C^n` diffeomorphism from
`S × (0, ∞)` onto the nonzero vectors of `V`, with inverse `v ↦ (normalizedFrame v, ‖v‖)`. -/
def sphereScalePartialDiffeomorph :
    PartialDiffeomorph ((I.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F))
      (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) × ℝ) (TotalSpace F V) n where
  toFun := sphereScale
  invFun v := (ManifoldTotalSpace.homeomorph _ _ ⟨v.proj, normalizedFrame (F := F) v.snd⟩,
    ‖v.snd‖)
  source := univ ×ˢ Ioi 0
  target := zeroSectionCompl F V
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
    · rw [normalizedFrame_smul_of_pos hr, normalizedFrame_frame_one]
    · simp [norm_smul, abs_of_pos hr]
  right_inv' v _ := sphereScale_homeomorph_normalizedFrame v
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_zeroSectionCompl _ _
  contMDiffOn_toFun := (contMDiff_sphereScale I n).contMDiffOn
  contMDiffOn_invFun :=
    (contMDiffOn_normalizedFrame (isOpen_zeroSectionCompl _ _) contMDiffOn_id
      fun _ hv ↦ mem_zeroSectionCompl.1 hv).prodMk
      (contMDiffOn_id.norm_bundle fun _ hv ↦ mem_zeroSectionCompl.1 hv)

variable (F V I n)

/-- The polar coordinates are the scaling map. -/
@[simp]
theorem coe_sphereScalePartialDiffeomorph :
    ⇑(sphereScalePartialDiffeomorph F V I n) = sphereScale :=
  (rfl)

/-- The polar coordinates are defined on the frames and the positive radii. -/
@[simp]
theorem sphereScalePartialDiffeomorph_source :
    (sphereScalePartialDiffeomorph F V I n).source = univ ×ˢ Ioi 0 :=
  (rfl)

/-- The image of the polar coordinates is the set of nonzero vectors. -/
@[simp]
theorem sphereScalePartialDiffeomorph_target :
    (sphereScalePartialDiffeomorph F V I n).target = zeroSectionCompl F V :=
  (rfl)

/-- The inverse of the polar coordinates sends a vector `v` to its normalized frame and its norm.
-/
@[simp]
theorem sphereScalePartialDiffeomorph_symm_apply (v : TotalSpace F V) :
    (sphereScalePartialDiffeomorph F V I n).toPartialEquiv.symm v =
      (ManifoldTotalSpace.homeomorph _ _ ⟨v.proj, normalizedFrame (F := F) v.snd⟩, ‖v.snd‖) :=
  (rfl)

end Smooth

end SymplecticGeometry.Bundle

end
