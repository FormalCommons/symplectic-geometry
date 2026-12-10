/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal

/-!
# Maps of unitary frame bundles from symplectic maps of Hermitian line bundles

Let `V` and `V'` be complex line bundles over the same base whose fibres carry Hermitian products
and real inner products for the same norm, and let `Ψ x : V x →ₗ[ℝ] V' x` be a family of real
linear maps that preserves the forms `ω(v, w) = ⟪i v, w⟫_ℝ`, as a symplectic isomorphism of the
underlying real bundles does. Such a map need not be complex linear, nor isometric, so it does not
act on unitary frames. Its complex-linear part for multiplication by `i`, Tau Ceti's
`TauCeti.complexLinearPart`, is complex linear (`TauCeti.isComplexLinear_complexLinearPart` and
`LinearMap.map_smul_of_map_I_smul`), and it vanishes only at `0`
(`TauCeti.complexLinearPart_apply_ne_zero`). So normalizing the image under this part of the unit
vector of a frame is a map of unitary frame bundles over the identity
(`SymplecticGeometry.Bundle.symplecticFrameMap`) that commutes with the right action of `Circle`
(`SymplecticGeometry.Bundle.symplecticFrameMap_op_circle_smul`), and it is smooth when `Ψ` is
(`SymplecticGeometry.Bundle.contMDiff_symplecticFrameMap`). Such a map is what Tau Ceti's
`TauCeti.AssociatedBundle.diffeomorphOfEquivariant` takes to compare associated bundles, which the
file does last
(`SymplecticGeometry.Bundle.diffeomorphicOver_associatedBundle_of_real_inner_I_smul`).

## Main definitions

* `SymplecticGeometry.Bundle.symplecticFrameMap Ψ x φ`: the unitary frame of `V' x` normalizing
  the complex-linear part of `Ψ x` applied to the unit vector of `φ`.

## Main results

* `SymplecticGeometry.Bundle.symplecticFrameMap_op_circle_smul`: the frame map is
  `Circle`-equivariant.
* `SymplecticGeometry.Bundle.contMDiff_symplecticFrameMap`: it is smooth on the total spaces of
  the smooth principal `Circle`-bundles of
  `SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`.
* `SymplecticGeometry.Bundle.diffeomorphicOver_associatedBundle_of_real_inner_I_smul`: a smooth
  family of real linear maps preserving the forms `⟪i v, w⟫_ℝ` gives a diffeomorphism over the
  base of the associated bundles with any fibre `X` of the unitary frames.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §2.6.
-/

public section

noncomputable section

open Bundle Module MulOpposite TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry.Bundle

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
`φ` of `V x` goes to the normalization of the complex-linear part of `Ψ x`, for multiplication by
`i` on both sides, applied to the unit vector `φ 1` of `φ`. -/
def symplecticFrameMap (Ψ : ∀ x, V x →ₗ[ℝ] V' x) (x : B) (φ : Fiber ℂ F V ℂ x) :
    Fiber ℂ F' V' ℂ x :=
  normalizedFrame (F := F') (complexLinearPart
    (AlmostComplexStructure.ofComplexModule (V x)).toLinearMap
    (AlmostComplexStructure.ofComplexModule (V' x)).toLinearMap (Ψ x) (φ.frame 1))

theorem symplecticFrameMap_def (Ψ : ∀ x, V x →ₗ[ℝ] V' x) (x : B) (φ : Fiber ℂ F V ℂ x) :
    symplecticFrameMap F' Ψ x φ =
      normalizedFrame (F := F') (complexLinearPart
        (AlmostComplexStructure.ofComplexModule (V x)).toLinearMap
        (AlmostComplexStructure.ofComplexModule (V' x)).toLinearMap (Ψ x) (φ.frame 1)) :=
  (rfl)

/-- **The map of unitary frames of a symplectic map is `Circle`-equivariant**: for a family `Ψ`
preserving the forms `⟪i v, w⟫_ℝ`, it commutes with the right action of `Circle` on frames. -/
theorem symplecticFrameMap_op_circle_smul {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w) (x : B)
    (z : Circle) (φ : Fiber ℂ F V ℂ x) :
    symplecticFrameMap F' Ψ x (op z • φ) = op z • symplecticFrameMap F' Ψ x φ := by
  -- The complex-linear part commutes with `i`, hence with every complex scalar.
  have hL := isComplexLinear_complexLinearPart
    (AlmostComplexStructure.ofComplexModule (V x)).square_neg
    (AlmostComplexStructure.ofComplexModule (V' x)).square_neg (Ψ x)
  rw [symplecticFrameMap_def, symplecticFrameMap_def, Fiber.frame_one_op_circle_smul,
    LinearMap.map_smul_of_map_I_smul _ fun w ↦ by
      simpa only [AlmostComplexStructure.ofComplexModule_apply] using hL.apply w]
  exact normalizedFrame_circle_smul z (complexLinearPart_apply_ne_zero (hΨ x)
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
linear maps preserving the forms `⟪i v, w⟫_ℝ` is `C^n` on the total spaces, then the
fibrewise map of its maps of unitary frames `symplecticFrameMap F' Ψ` is `C^n` from the smooth
principal `Circle`-bundle of `V` to that of `V'`. -/
theorem contMDiff_symplecticFrameMap {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w)
    (hs : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd))) :
    ContMDiff (I.prod (𝓡 1)) (I.prod (𝓡 1)) n
      (ManifoldTotalSpace.fiberwiseMap (F := Circle) (F' := Circle)
        (symplecticFrameMap (F := F) F' Ψ)) := by
  have h1 := contMDiff_circleFiber_frame_one (I := I) (n := n) (F := F) (V := V)
  have hI : ContMDiff (I.prod (𝓡 1)) (I.prod 𝓘(ℝ, F)) n
      fun x : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ↦
        (⟨ManifoldTotalSpace.proj _ _ x,
          Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm x).snd.frame 1⟩ :
            TotalSpace F V) :=
    (contMDiff_const (c := Complex.I)).smul_totalSpace h1
  have hsub := (contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace
    ((hs.comp h1).sub_sectionAlong
      ((contMDiff_const (c := Complex.I)).smul_totalSpace (hs.comp hI)))
  have hΦ : symplecticFrameMap (F := F) F' Ψ = fun x φ ↦
      normalizedFrame (F := F') (complexLinearPart
        (AlmostComplexStructure.ofComplexModule (V x)).toLinearMap
        (AlmostComplexStructure.ofComplexModule (V' x)).toLinearMap (Ψ x) (φ.frame 1)) :=
    funext₂ (symplecticFrameMap_def Ψ)
  rw [hΦ, ← normalizedFrameMap_id]
  refine contMDiff_normalizedFrameMap (hsub.congr fun x ↦ ?_)
    fun x φ ↦ complexLinearPart_apply_ne_zero (hΨ x) (φ.frame.map_ne_zero_iff.2 one_ne_zero)
  simp only [complexLinearPart_apply, AlmostComplexStructure.ofComplexModule_apply,
    Function.comp_apply, id_eq]

end Smooth

section Associated

open scoped VectorBundle.ComplexToReal

attribute [local instance] finrank_real_complex_fact' contMDiffFiberBundle_circleFiber

variable {EB HB B F F' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']
  {V V' : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℂ (V' x)]
  [∀ x, InnerProductSpace ℝ (V' x)] [∀ x, IsScalarTower ℝ ℂ (V' x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffVectorBundle ∞ F' V' I] [IsContMDiffRiemannianBundle I ∞ F' V']
  [ContinuousFiberNorm F V] [Fact (finrank ℂ F = 1)]
  [ContinuousFiberNorm F' V'] [Fact (finrank ℂ F' = 1)]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [MulAction Circle X]
  [ContinuousSMul Circle X] [ContMDiffSMul (𝓡 1) IX ∞ Circle X]

/-- **Symplectic maps of line bundles give diffeomorphic associated bundles.** Let `V` and `V'` be
smooth complex line bundles whose fibres carry Hermitian products and real inner products for the
same norm, the real ones smooth. A smooth family `Ψ` of real linear maps `V x → V' x` preserving
the forms `⟪i v, w⟫_ℝ` gives, for every manifold `X` with a smooth action of the circle, a
diffeomorphism over the base between the associated bundles with fibre `X` of the unitary frame
bundles of `V` and of `V'`, through the map of unitary frames `symplecticFrameMap F' Ψ`. -/
theorem diffeomorphicOver_associatedBundle_of_real_inner_I_smul {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w)
    (hs : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) ∞
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd))) :
    ManifoldTotalSpace.DiffeomorphicOver (I.prod IX) (I.prod IX) ∞
      X (AssociatedBundle Circle (Fiber ℂ F V ℂ) X)
      X (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) X) := by
  refine ManifoldTotalSpace.diffeomorphicOver_iff.2
    ⟨AssociatedBundle.diffeomorphOfEquivariant (IF := IX) (MonoidHom.id Circle)
      (symplecticFrameMap F' Ψ) (fun b p g ↦ symplecticFrameMap_op_circle_smul hΨ b g p)
      (by
        rw [← ManifoldTotalSpace.fiberwiseMap_eq]
        exact contMDiff_symplecticFrameMap hΨ hs)
      (fun _ _ ↦ rfl), ManifoldTotalSpace.isOverBase_iff.2 fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
  rw [AssociatedBundle.diffeomorphOfEquivariant_apply, ManifoldTotalSpace.proj_homeomorph_apply,
    ManifoldTotalSpace.proj_homeomorph_apply]

end Associated

end SymplecticGeometry.Bundle

end
