/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.TensorProduct.External
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
import SymplecticGeometry.Analysis.Normed.Module.TensorProduct.ProjectiveSeminorm
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tensor

/-!
# The Euler class of a tensor product of complex line bundles

Let `T` and `T'` be the tautological lines of the complex projective spaces `ℙ ℂ V` and `ℙ ℂ W`
(`Projectivization.Tautological`), and let `T ⊠ T'` be their external tensor product over
`ℙ ℂ V × ℙ ℂ W` (`TauCeti.ExternalTensor`): Tau Ceti's tensor product bundle of the pull-backs of
`T` and `T'` along the two projections, with model fibre `TauCeti.ProjectiveTensor ℂ ℂ ℂ`, a
complex line (`TauCeti.ProjectiveTensor.finrank_eq_mul`). This file computes its Euler class: it is
`pr₁^* e(T) + pr₂^* e(T')` (`Projectivization.complexEulerClass_tensorProduct_tautological`), and
so `-(pr₁^* h + pr₂^* h')` in integral cohomology, `h` and `h'` being the hyperplane classes
(`Projectivization.uliftIntegralCohomologyIso_complexEulerClass_tensorProduct_tautological`).

A consequence follows: `Projectivization.complexEulerClass_twistCore_one`, on
`ℙ ℂ (Fin (n + 1) → ℂ)` the Euler class of Tau Ceti's `twistCore 1`, the bundle `𝒪(1)`, read in
integral cohomology, is the hyperplane class.

`TauCeti.complexEulerClass` asks for a real structure on the model fibre and on the fibres,
compatible with the complex one. Here it is the restriction of scalars from `ℂ` to `ℝ`, which
Mathlib provides as instances on every complex vector space (`Module.complexToReal`,
`NormedSpace.complexToReal`, with `IsScalarTower.complexToReal`); on the fibres
`T x ⊗[ℂ] T' y` instance search finds the action of `ℝ` on the left factor
(`TensorProduct.leftModule`), which agrees with the restriction of scalars. No choice is made in
this file: any statement about complex line bundles whose model fibre or fibres are such tensor
products gets the same structure from the same instances.

## Proof

Both computations rest on Tau Ceti's additivity of the first Chern class of a tensor product of
complex lines over any base (`TauCeti.firstChernClass_tensorProduct_eq_add`), read for lines as
Euler classes (`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`). For `T ⊠ T'`,
Tau Ceti's naturality of the first Chern class under pull-back (`TauCeti.firstChernClass_pullback`)
then gives the two terms `pr₁^* e(T)` and `pr₂^* e(T')`.

For `𝒪(1)`: the Euler class of Tau Ceti's `twistCore 0` is zero
(`Projectivization.complexEulerClass_twistCore_zero`). Through
Tau Ceti's `Projectivization.twistTensorEquiv 1 (-1)`, `twistCore 1 ⊗ twistCore (-1)` is isomorphic
to it, and the additivity gives `e(𝒪(1)) = -e(𝒪(-1))`, which is the hyperplane class by
`Projectivization.complexEulerClass_twistCore_neg_one`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14 (the orientation that the complex structure gives the
  underlying real bundle, and the top Chern class as its Euler class).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §20 (the
  tautological line of a projective space and the class `x = -e(S)`).
* [P. Griffiths, J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978], Chapter 1,
  §1 (the line bundles `𝒪(k)` on projective space and their tensor products).
-/

public section

noncomputable section

open Bundle Module TauCeti CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped LinearAlgebra.Projectivization TensorProduct TauCeti.ModuleTopology

namespace Projectivization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- **The Euler class of the external tensor product of two tautological lines.** Let `T` and
`T'` be the tautological lines of the complex projective spaces `ℙ ℂ V` and `ℙ ℂ W`. The Euler
class of the tensor product of their pull-backs to `ℙ ℂ V × ℙ ℂ W` along the two projections is
`pr₁^* e(T) + pr₂^* e(T')`. -/
theorem complexEulerClass_tensorProduct_tautological :
    complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
        (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
        (by simp) =
      TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2
          (complexEulerClass (r := 0) ℂ (Tautological ℂ V) (finrank_self ℂ)) +
        TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2
          (complexEulerClass (r := 0) ℂ (Tautological ℂ W) (finrank_self ℂ)) := by
  have h := firstChernClass_tensorProduct_eq_add
    (E₁ := (ContinuousMap.fst : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ V)) *ᵖ (Tautological ℂ V))
    (E₂ := (ContinuousMap.snd : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ W)) *ᵖ (Tautological ℂ W))
    (finrank_self ℂ) (finrank_self ℂ)
  rw [firstChernClass_pullback, firstChernClass_pullback] at h
  rwa [SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (by simp),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ)] at h

/-- **The Euler class of the external tensor product of two tautological lines, in integral
cohomology.** Read in `H²(ℙ ℂ V × ℙ ℂ W; ℤ)` through `TopCat.uliftIntegralCohomologyIso`, the Euler
class of `complexEulerClass_tensorProduct_tautological` is `-(pr₁^* h + pr₂^* h')`, where `h` and
`h'` are the hyperplane classes of `ℙ ℂ V` and `ℙ ℂ W`. -/
theorem uliftIntegralCohomologyIso_complexEulerClass_tensorProduct_tautological :
    ((TopCat.of (ℙ ℂ V × ℙ ℂ W)).uliftIntegralCohomologyIso 2).hom
        (complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
          (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
          (by simp)) =
      -(TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2 (integralHyperplaneClass V)
        +
        TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2 (integralHyperplaneClass
          W)) := by
  rw [complexEulerClass_tensorProduct_tautological, map_add, integralHyperplaneClass_def,
    integralHyperplaneClass_def, map_neg, map_neg, neg_add, neg_neg, neg_neg]
  rw [TopCat.uliftIntegralCohomologyIso_naturality_apply,
    TopCat.uliftIntegralCohomologyIso_naturality_apply]

end Projectivization

/-! ### The Euler class of `𝒪(1)` -/

namespace Projectivization

variable {n : ℕ}

/-- **The Euler class of `𝒪(1)`.** On `ℙ ℂ (Fin (n + 1) → ℂ)`, the Euler class of Tau Ceti's
`twistCore 1`, read in integral cohomology through `TopCat.uliftIntegralCohomologyIso`, is the
hyperplane class. -/
theorem complexEulerClass_twistCore_one :
    ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyIso 2).hom
        (complexEulerClass (r := 0) ℂ (twistCore (𝕜 := ℂ) (n := n) 1).Fiber
          (finrank_self ℂ)) =
      integralHyperplaneClass (Fin (n + 1) → ℂ) := by
  -- `𝒪(1 + (-1))` is `𝒪(0)`, whose Euler class vanishes.
  have h₀ : complexEulerClass (r := 0) ℂ (twistCore (𝕜 := ℂ) (n := n) (1 + -1)).Fiber
      (finrank_self ℂ) = 0 := by
    rw [show (1 : ℤ) + -1 = 0 by norm_num]
    exact complexEulerClass_twistCore_zero
  have h := complexEulerClass_eq_of_fiberwise (by simp) (finrank_self ℂ)
    (φ := fun x ↦ (twistTensorEquiv (𝕜 := ℂ) (n := n) 1 (-1) x).symm)
    ((twistTensorDiffeomorph (𝕜 := ℂ) (n := n) 1 (-1)).symm.continuous.congr
      (twistTensorDiffeomorph_symm_apply 1 (-1)))
  rw [h₀, ← SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (by simp),
    firstChernClass_tensorProduct_eq_add (finrank_self ℂ) (finrank_self ℂ),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ), eq_comm,
    add_eq_zero_iff_eq_neg] at h
  rw [h, map_neg, complexEulerClass_twistCore_neg_one, neg_neg]

end Projectivization

end
