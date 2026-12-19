/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic

/-!
# Higher-order Sobolev realizations of real Cauchy–Riemann operators on smooth sections

Let `D` be a smooth real Cauchy–Riemann operator on a complex vector bundle `V` over a Riemann
surface, and `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL` its realization from Sobolev
sections of order `k + 1` to Sobolev one-forms of order `k`. This file shows that on smooth
sections the realization is `D` itself.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection`: if `D s` is the
  `Cᵏ` one-form `η` for a `C^{k+1}` section `s`, then the realization of order `k + 1` sends the
  Sobolev section of `s` to the Sobolev one-form of `η`.

## Implementation notes

The proof is that of Tau Ceti's
`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevL_ofContMDiffSection` (the case of order one),
carried to order `k + 1`: it rewrites the realization by
`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevSuccL` and concludes with Tau Ceti's
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_ofContMDiffSection`, whose hypothesis on the
chart form of `D` is given by
`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`.

The real vector bundle structure of `V` is the restriction of scalars of its complex one, the
library's scoped instance `VectorBundle.ComplexToReal.vectorBundle`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendices B and C.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace TauCeti.IsRealCauchyRiemannOperator

open SmoothAlmostComplexStructure _root_.MeasureTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **The realization at order `k + 1` on smooth sections.** If `D s` is a `Cᵏ` one-form `η` for a
`C^{k+1}` section `s`, then the realization of `D` at order `k + 1` sends the Sobolev section of
`s` to the Sobolev section of `η`. -/
theorem coe_sobolevSuccL_ofContMDiffSection {s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯}
    {η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    (hD.sobolevSuccL A hDs μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
        SobolevSection A.tangentHom μ p k) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p k η := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  rw [coe_sobolevSuccL]
  exact FiniteBundleAtlas.firstOrderSobolevSuccL_ofContMDiffSection (A := A) (μ := μ) (p := p)
    (k := k) (hD := fun s _ _ hz ↦
      A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
        ((s.contMDiff _).mdifferentiableAt one_ne_zero)) (h := h)

end TauCeti.IsRealCauchyRiemannOperator
