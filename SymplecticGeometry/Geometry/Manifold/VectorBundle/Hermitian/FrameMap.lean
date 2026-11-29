/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Maps of unitary frame bundles from symplectic maps of Hermitian line bundles

Let `V` and `V'` be complex line bundles over the same base whose fibres carry Hermitian products
and real inner products for the same norm, and let `Ψ x : V x →ₗ[ℝ] V' x` be a family of real
linear maps that preserves the forms `ω(v, w) = ⟪i v, w⟫_ℝ`, as a symplectic isomorphism of the
underlying real bundles does. Such a map need not be complex linear, nor isometric, so it does not
act on unitary frames. Its complex-linear part `v ↦ Ψ x v - i • Ψ x (i • v)` (twice Tau Ceti's
`TauCeti.complexLinearPart` for multiplication by `i`) is complex linear, and it has no zero
besides `0`: if it vanished on `v ≠ 0`, then `Ψ x v = i • w` for `w = Ψ x (i • v)`, and
`ω(v, i v) = ‖i v‖² > 0` would equal `ω'(i w, w) = -‖w‖² ≤ 0`
(`SymplecticGeometry.Bundle.sub_I_smul_map_I_smul_ne_zero`). So normalizing the image of the unit
vector of a frame,
`φ ↦ normalizedFrame (Ψ x (φ 1) - i • Ψ x (i • φ 1))`, is a map of unitary frame bundles over the
identity (`SymplecticGeometry.Bundle.symplecticFrameMap`) that commutes with the right action of
`Circle` (`SymplecticGeometry.Bundle.symplecticFrameMap_op_circle_smul`), and it is smooth when
`Ψ` is (`SymplecticGeometry.Bundle.contMDiff_symplecticFrameMap`). Such a map is what Tau Ceti's
`TauCeti.AssociatedBundle.diffeomorphOfEquivariant` takes to compare associated bundles.

## Main definitions

* `SymplecticGeometry.Bundle.symplecticFrameMap Ψ x φ`: the unitary frame of `V' x` normalizing
  the complex-linear part of `Ψ x` applied to the unit vector of `φ`.

## Main results

* `SymplecticGeometry.Bundle.sub_I_smul_map_I_smul_ne_zero`: a real linear map preserving the
  forms `⟪i v, w⟫_ℝ` has a complex-linear part with no zero besides `0`.
* `SymplecticGeometry.Bundle.sub_I_smul_map_I_smul_complex_smul`: that part commutes with
  multiplication by complex numbers.
* `SymplecticGeometry.Bundle.symplecticFrameMap_op_circle_smul`: the frame map is
  `Circle`-equivariant.
* `SymplecticGeometry.Bundle.contMDiff_symplecticFrameMap`: it is smooth on the total spaces of
  the smooth principal `Circle`-bundles of
  `SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §2.6.
-/

public section

noncomputable section

open Bundle Module MulOpposite TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace SymplecticGeometry.Bundle

section Linear

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Module ℂ E']
  [IsScalarTower ℝ ℂ E']

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ E'] in
/-- **The complex-linear part of a symplectic map has no zero besides `0`.** If a real linear map
`L` between complex vector spaces with real inner products preserves the forms
`ω(v, w) = ⟪i v, w⟫_ℝ`, then `L v - i • L (i • v) ≠ 0` for every `v ≠ 0`. -/
theorem sub_I_smul_map_I_smul_ne_zero (L : E →ₗ[ℝ] E')
    (hL : ∀ v w, inner ℝ (Complex.I • L v) (L w) = inner ℝ (Complex.I • v) w) {v : E}
    (hv : v ≠ 0) :
    L v - Complex.I • L (Complex.I • v) ≠ 0 := by
  intro h
  have hIv : Complex.I • v ≠ 0 := smul_ne_zero Complex.I_ne_zero hv
  have h1 := hL v (Complex.I • v)
  rw [sub_eq_zero.1 h, smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := pow_pos (norm_pos_iff.2 hIv) 2
  nlinarith [sq_nonneg ‖L (Complex.I • v)‖]

/-- The complex-linear part `v ↦ L v - i • L (i • v)` of a real linear map `L` commutes with
multiplication by complex numbers. -/
theorem sub_I_smul_map_I_smul_complex_smul (L : E →ₗ[ℝ] E') (z : ℂ) (v : E) :
    L (z • v) - Complex.I • L (Complex.I • z • v) =
      z • (L v - Complex.I • L (Complex.I • v)) := by
  have hc : ∀ (r : ℝ) (u : E), Complex.I • r • u = r • Complex.I • u := fun r u ↦ by
    rw [← smul_one_smul ℂ r u, ← smul_one_smul ℂ r (Complex.I • u), smul_smul, smul_smul,
      mul_comm]
  have hc' : ∀ (r : ℝ) (u : E'), Complex.I • r • u = r • Complex.I • u := fun r u ↦ by
    rw [← smul_one_smul ℂ r u, ← smul_one_smul ℂ r (Complex.I • u), smul_smul, smul_smul,
      mul_comm]
  have hz : ∀ u : E, z • u = z.re • u + z.im • Complex.I • u := fun u ↦ by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]
  have hz' : ∀ u : E', z • u = z.re • u + z.im • Complex.I • u := fun u ↦ by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]
  have hII : ∀ u : E, Complex.I • Complex.I • u = -u := fun u ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hII' : ∀ u : E', Complex.I • Complex.I • u = -u := fun u ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [hz, hz', smul_add, smul_sub, hc, hc', hII, hII', map_add, map_neg, L.map_smul,
    smul_neg]
  abel

end Linear

section Frame

variable {B F F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℂ F'] [TopologicalSpace B]
  {V V' : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℂ (V' x)]
  [∀ x, InnerProductSpace ℝ (V' x)] [∀ x, IsScalarTower ℝ ℂ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [Fact (finrank ℂ F' = 1)]

variable (F') in
/-- The **map of unitary frames** of a family `Ψ x : V x →ₗ[ℝ] V' x` of real linear maps: a frame
`φ` of `V x` goes to the normalization of `Ψ x (φ 1) - i • Ψ x (i • φ 1)`, the complex-linear part
of `Ψ x` applied to the unit vector of `φ`. -/
def symplecticFrameMap (Ψ : ∀ x, V x →ₗ[ℝ] V' x) (x : B) (φ : Fiber ℂ F V ℂ x) :
    Fiber ℂ F' V' ℂ x :=
  normalizedFrame (F := F') (Ψ x (φ.frame 1) - Complex.I • Ψ x (Complex.I • φ.frame 1))

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V' x)] in
theorem symplecticFrameMap_def (Ψ : ∀ x, V x →ₗ[ℝ] V' x) (x : B) (φ : Fiber ℂ F V ℂ x) :
    symplecticFrameMap F' Ψ x φ =
      normalizedFrame (F := F') (Ψ x (φ.frame 1) - Complex.I • Ψ x (Complex.I • φ.frame 1)) :=
  (rfl)

/-- **The map of unitary frames of a symplectic map is `Circle`-equivariant**: for a family `Ψ`
preserving the forms `⟪i v, w⟫_ℝ`, it commutes with the right action of `Circle` on frames. -/
theorem symplecticFrameMap_op_circle_smul {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w) (x : B)
    (z : Circle)
    (φ : Fiber ℂ F V ℂ x) :
    symplecticFrameMap F' Ψ x (op z • φ) = op z • symplecticFrameMap F' Ψ x φ := by
  rw [symplecticFrameMap_def, symplecticFrameMap_def, Fiber.frame_one_op_circle_smul,
    sub_I_smul_map_I_smul_complex_smul]
  exact normalizedFrame_circle_smul z (sub_I_smul_map_I_smul_ne_zero (Ψ x) (hΨ x)
    (φ.frame.map_ne_zero_iff.2 one_ne_zero))

end Frame

section Smooth

open scoped VectorBundle.ComplexToReal Module.ComplexToReal

variable {EB HB B F F' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']
  {V V' : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℂ (V' x)]
  [∀ x, InnerProductSpace ℝ (V' x)] [∀ x, IsScalarTower ℝ ℂ (V' x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  {n : ℕ∞ω}
  [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]
  [ContMDiffVectorBundle n F' V' I] [IsContMDiffRiemannianBundle I n F' V']
  [ContinuousFiberNorm F V] [Fact (finrank ℂ F = 1)]
  [ContinuousFiberNorm F' V'] [Fact (finrank ℂ F' = 1)] [IsManifold I n B]

/-- **The map of unitary frames of a smooth symplectic map is smooth.** If a family `Ψ` of real
linear maps preserving the forms `⟪i v, w⟫_ℝ` is `C^n` on the total spaces, then its map of
unitary frames `symplecticFrameMap F' Ψ` is `C^n` from the smooth principal `Circle`-bundle of
`V` to that of `V'`. -/
theorem contMDiff_symplecticFrameMap {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w)
    (hs : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd))) :
    ContMDiff (I.prod (𝓡 1)) (I.prod (𝓡 1)) n
      (fun x : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ↦
        ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F' V' ℂ)
          ⟨((ManifoldTotalSpace.homeomorph _ _).symm x).proj,
            symplecticFrameMap F' Ψ _ ((ManifoldTotalSpace.homeomorph _ _).symm x).snd⟩) := by
  have h1 := contMDiff_circleFiber_frame_one (I := I) (n := n) (F := F) (V := V)
  have hI : ContMDiff (I.prod (𝓡 1)) (I.prod 𝓘(ℝ, F)) n
      fun x : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ↦
        (⟨((ManifoldTotalSpace.homeomorph _ _).symm x).proj,
          Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm x).snd.frame 1⟩ :
            TotalSpace F V) :=
    (contMDiff_const (c := Complex.I)).smul_totalSpace h1
  have hsub := (hs.comp h1).sub_sectionAlong
    ((contMDiff_const (c := Complex.I)).smul_totalSpace (hs.comp hI))
  rw [← contMDiffOn_univ]
  exact contMDiffOn_normalizedFrame isOpen_univ hsub.contMDiffOn fun x _ ↦
    sub_I_smul_map_I_smul_ne_zero _ (hΨ _) (Fiber.frame _ |>.map_ne_zero_iff.2 one_ne_zero)

end Smooth

end SymplecticGeometry.Bundle

end
