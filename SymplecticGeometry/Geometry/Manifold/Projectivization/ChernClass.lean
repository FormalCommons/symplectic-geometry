/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
public import SymplecticGeometry.Geometry.Manifold.Projectivization.TwistCore
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tensor
import SymplecticGeometry.Geometry.Manifold.Complex.HolomorphicTangent
import SymplecticGeometry.Geometry.Manifold.Projectivization.EulerSequence
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Tensor
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Whitney
import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Naturality

/-!
# Chern classes on complex projective space

On `ℂℙᵐ = ℙ ℂ (Fin (m + 1) → ℂ)`, with `h = hyperplaneClass (Fin (m + 1) → ℂ)` the hyperplane
class, this file computes the Chern classes of the line bundles `𝒪(k)` (Tau Ceti's
`Projectivization.twistCore k`), of their direct sums, and of the tangent bundle.

## Main results

* `Projectivization.chernClass_one_twistCore_add`: `c₁(𝒪(k + l)) = c₁(𝒪(k)) + c₁(𝒪(l))`, from
  Tau Ceti's isomorphism `Projectivization.twistTensorEquiv : 𝒪(k) ⊗ 𝒪(l) ≃ 𝒪(k + l)` and
  `SymplecticGeometry.Bundle.chernClass_one_tensorProduct`.
* `Projectivization.chernClass_one_twistCore`: `c₁(𝒪(k)) = k h` for every `k : ℤ`, and
  `Projectivization.totalChernClass_twistCore`: `c(𝒪(k)) = 1 + k h`.
* `Projectivization.totalChernClass_twistSumCore`: `c(⨁ᵢ 𝒪(k i)) = ∏ᵢ (1 + k i h)` for a family
  `k : Fin r → ℤ`, by the Whitney sum formula.
* `Projectivization.totalChernClass_tangentSpace`: `c(TℂPᵐ) = (1 + h) ^ (m + 1)`, from the
  splitting `TℂPᵐ ⊕ ℂ ≅ 𝒪(1)^{⊕ (m + 1)}` of the Euler sequence.
* `Projectivization.firstChernClass_tangentSpace`: `c₁(TℂPᵐ) = (m + 1) h`, the degree-two part
  of `totalChernClass_tangentSpace`, through `chernClass_one_eq_firstChernClass`.
* `Projectivization.firstChernClass_ofComplexManifold`: the same class for the real tangent bundle
  made complex by multiplication by `i`, through
  `TauCeti.SmoothAlmostComplexStructure.firstChernClass_ofComplexManifold`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Example 4.4.3 (the total Chern class of complex projective space).
* J. Milnor, J. Stasheff, *Characteristic Classes*, Theorem 14.10 (the same computation, from
  the splitting of the tangent bundle plus a trivial line into copies of the hyperplane bundle).
-/

public section

noncomputable section

open Bundle Module SymplecticGeometry.Bundle
open scoped LinearAlgebra.Projectivization Manifold TensorProduct TauCeti.ModuleTopology

namespace Projectivization

variable {m : ℕ}

/-- **The first Chern class of `𝒪(k)` is additive in `k`.** On `ℂℙᵐ`,
`c₁(𝒪(k + l)) = c₁(𝒪(k)) + c₁(𝒪(l))`. It holds since `𝒪(k + l) ≅ 𝒪(k) ⊗ 𝒪(l)`. -/
theorem chernClass_one_twistCore_add (k l : ℤ) :
    chernClass ℂ (twistCore (𝕜 := ℂ) (n := m) (k + l)).Fiber 1 =
      chernClass ℂ (twistCore (𝕜 := ℂ) (n := m) k).Fiber 1 +
        chernClass ℂ (twistCore (𝕜 := ℂ) (n := m) l).Fiber 1 := by
  rw [← chernClass_one_tensorProduct (finrank_self ℂ) (finrank_self ℂ)]
  exact chernClass_congr (fun x ↦ (twistTensorEquiv k l x).symm)
    ((twistTensorDiffeomorph (𝕜 := ℂ) (n := m) k l).symm.continuous.congr
      (twistTensorDiffeomorph_symm_apply k l)) 1

/-- **The first Chern class of `𝒪(k)`.** On `ℂℙᵐ`, `c₁(𝒪(k)) = k h`, where `h` is the hyperplane
class. -/
theorem chernClass_one_twistCore (k : ℤ) :
    chernClass ℂ (twistCore (𝕜 := ℂ) (n := m) k).Fiber 1 =
      k • hyperplaneClass (Fin (m + 1) → ℂ) := by
  have h₁ : chernClass ℂ (twistCore (𝕜 := ℂ) (n := m) 1).Fiber 1 =
      hyperplaneClass (Fin (m + 1) → ℂ) := by
    rw [chernClass_one_eq_complexEulerClass _ _ (finrank_self ℂ)]
    exact complexEulerClass_twistCore_one
  induction k using Int.induction_on with
  | zero =>
    rw [chernClass_one_eq_complexEulerClass _ _ (finrank_self ℂ), complexEulerClass_twistCore_zero,
      map_zero, zero_smul]
  | succ k hk => rw [chernClass_one_twistCore_add, hk, h₁, add_zsmul, one_zsmul]
  | pred k hk =>
    rw [← sub_add_cancel (-(k : ℤ)) 1, chernClass_one_twistCore_add, h₁, sub_add_cancel] at hk
    rw [eq_sub_of_add_eq hk, sub_zsmul, one_zsmul, sub_eq_add_neg]

/-- **The total Chern class of `𝒪(k)`.** On `ℂℙᵐ`, `c(𝒪(k)) = 1 + k h`, where `h` is the
hyperplane class. -/
theorem totalChernClass_twistCore (k : ℤ) :
    totalChernClass ℂ (twistCore (𝕜 := ℂ) (n := m) k).Fiber =
      1 + k • (TopCat.of (ℙ ℂ (Fin (m + 1) → ℂ))).evenIntegralCohomologyOf 1
        (hyperplaneClass (Fin (m + 1) → ℂ)) := by
  rw [totalChernClass_eq_one_add_of_finrank_eq_one _ _ (finrank_self ℂ),
    chernClass_one_twistCore, map_zsmul]

/-- **The Whitney formula for a sum of the line bundles `𝒪(k i)`.** On `ℂℙᵐ`, the direct sum
`⨁ᵢ 𝒪(k i)` of a family `k : Fin r → ℤ` has total Chern class `∏ᵢ (1 + k i h)`, where `h` is the
hyperplane class. -/
theorem totalChernClass_twistSumCore {r : ℕ} (k : Fin r → ℤ) :
    totalChernClass (Fin r → ℂ) (twistSumCore (𝕜 := ℂ) (n := m) k).Fiber =
      ∏ i, (1 + k i • (TopCat.of (ℙ ℂ (Fin (m + 1) → ℂ))).evenIntegralCohomologyOf 1
        (hyperplaneClass (Fin (m + 1) → ℂ))) := by
  induction r with
  | zero => rw [totalChernClass_eq_one_of_finrank_eq_zero _ _ (by simp), Fin.prod_univ_zero]
  | succ r hr =>
    obtain ⟨k, rfl⟩ : ∃ k' : Option (Fin r) → ℤ, k = fun a ↦ k' (finSuccEquiv r a) :=
      ⟨fun a ↦ k ((finSuccEquiv r).symm a), by simp⟩
    -- Reindexing along `finSuccEquiv r` is the map of `contMDiff_twistSumCore_comp` along its
    -- inverse.
    have hc := (contMDiff_twistSumCore_comp (𝕜 := ℂ) (n := m) (fun a ↦ k (finSuccEquiv r a))
      (finSuccEquiv r).symm (k' := k) (funext fun _ ↦ by simp) (r := 0)).continuous.congr
        (g := fun v ↦ TotalSpace.mk' (Option (Fin r) → ℂ) (E := (twistSumCore k).Fiber) v.proj
          (twistSumCoreCongr k (finSuccEquiv r) v.proj v.snd))
        fun v ↦ congrArg (TotalSpace.mk' _ v.proj) <| funext fun b ↦ by
          obtain ⟨a, rfl⟩ := (finSuccEquiv r).surjective b
          rw [twistSumCoreCongr_apply, Equiv.symm_apply_apply]
    rw [totalChernClass_congr _ hc,
      totalChernClass_congr _ (continuous_twistSumCoreOptionEquiv (𝕜 := ℂ) (n := m) k),
      totalChernClass_prod, totalChernClass_twistCore, hr, Fin.prod_univ_succ]
    simp only [finSuccEquiv_zero, finSuccEquiv_succ]

/-- **The total Chern class of complex projective space.** The tangent bundle of `ℂℙᵐ` has total
Chern class `(1 + h) ^ (m + 1)`, where `h` is the hyperplane class: by the Euler sequence,
`TℂPᵐ ⊕ ℂ ≅ 𝒪(1)^{⊕ (m + 1)}` (`eulerSequenceEquiv`).

Milestone: *Chern classes of projective hypersurfaces*. -/
theorem totalChernClass_tangentSpace :
    totalChernClass (Fin m → ℂ)
        (TangentSpace 𝓘(ℂ, Fin m → ℂ) : ℙ ℂ (Fin (m + 1) → ℂ) → Type) =
      (1 + (TopCat.of (ℙ ℂ (Fin (m + 1) → ℂ))).evenIntegralCohomologyOf 1
        (hyperplaneClass (Fin (m + 1) → ℂ))) ^ (m + 1) := by
  have h := totalChernClass_congr _ (continuous_eulerSequenceEquiv (m := m))
  rw [totalChernClass_prod, totalChernClass_trivial, mul_one, totalChernClass_twistSumCore,
    Fin.prod_const, one_smul] at h
  exact h

/-- **The first Chern class of complex projective space.** The tangent bundle of `ℂℙᵐ` has first
Chern class `(m + 1) h`, read in integral cohomology, where `h` is the hyperplane class. This
holds for every `m`, `m = 0` included.

Milestone: *First Chern class of a complex vector bundle*. -/
theorem firstChernClass_tangentSpace :
    ((TopCat.of (ℙ ℂ (Fin (m + 1) → ℂ))).uliftIntegralCohomologyIso 2).hom
        (TauCeti.firstChernClass (Fin m → ℂ)
          (TangentSpace 𝓘(ℂ, Fin m → ℂ) : ℙ ℂ (Fin (m + 1) → ℂ) → Type)) =
      ((m + 1 : ℕ) : ℤ) • hyperplaneClass (Fin (m + 1) → ℂ) := by
  rw [← chernClass_one_eq_firstChernClass, ← totalChernClass_apply, totalChernClass_tangentSpace,
    TopCat.one_add_evenIntegralCohomologyOf_pow_apply_one]

/-- **The first Chern class of complex projective space, with multiplication by `i`.** The real
tangent bundle of `ℂℙᵐ` made complex by its complex structure `ofComplexManifold`, with any
complex model fibre `G`, has first Chern class `(m + 1) h`, read in integral cohomology, where `h`
is the hyperplane class. -/
theorem firstChernClass_ofComplexManifold
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin m → ℂ) = 2 * finrank ℂ G)] :
    ((TopCat.of (ℙ ℂ (Fin (m + 1) → ℂ))).uliftIntegralCohomologyIso 2).hom
        (TauCeti.firstChernClass G
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ)
            (ℙ ℂ (Fin (m + 1) → ℂ))).toContMDiff ⊤).toContinuousComplexStructure.Fiber) =
      ((m + 1 : ℕ) : ℤ) • hyperplaneClass (Fin (m + 1) → ℂ) := by
  rw [TauCeti.SmoothAlmostComplexStructure.firstChernClass_ofComplexManifold,
    firstChernClass_tangentSpace]

end Projectivization
