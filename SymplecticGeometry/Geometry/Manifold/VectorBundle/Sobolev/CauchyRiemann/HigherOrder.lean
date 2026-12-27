/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.LowerOrder
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange

/-!
# Higher-order Sobolev realizations of real Cauchy–Riemann operators on smooth sections

Let `D` be a smooth real Cauchy–Riemann operator on a complex vector bundle `V` over a Riemann
surface, and `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL` its realization from Sobolev
sections of order `k + 1` to Sobolev one-forms of order `k`. This file shows that on smooth
sections the realization is `D` itself, and that a Sobolev section that it sends to the Sobolev
one-form of a smooth form is the Sobolev section of a smooth preimage.

## Main results

In the namespace `TauCeti.IsRealCauchyRiemannOperator`:

* `coe_sobolevSuccL_ofContMDiffSection`: if `D s` is the `Cᵏ` one-form `η` for a `C^{k+1}`
  section `s`, then the realization of order `k + 1` sends the Sobolev section of `s` to the
  Sobolev one-form of `η`.
* `coe_sobolevSuccL_ofContMDiffSection_add`: if `D s + κ = η` for a `C^{k+1}` section `s` and
  `Cᵏ` one-forms `κ` and `η`, the realization of `s` plus the Sobolev one-form of `κ` is the
  Sobolev one-form of `η`.
* `exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection` (smooth range regularity): for
  `1 < p`, a Sobolev section of order `k + 1` that the realization sends to the Sobolev one-form
  of a smooth form `η` is the Sobolev section of a smooth section `s` with `D s = η`.
* `exists_contMDiffSection_of_sobolevSuccL_add_eq_ofContMDiffSection`: the same when the
  realization plus the Sobolev one-form of a smooth form `κ` is that of `η`, now with
  `D s = η - κ`; the converse of `coe_sobolevSuccL_ofContMDiffSection_add`.
* `sobolevSuccL_congr_of_eq`: equal operators have equal realizations at order `k + 1`, whatever
  the proofs that they are smooth real Cauchy–Riemann operators.

## Implementation notes

The proof is that of Tau Ceti's
`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevL_ofContMDiffSection` (the case of order one),
carried to order `k + 1`: it rewrites the realization by
`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevSuccL` and concludes with Tau Ceti's
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_ofContMDiffSection`, whose hypothesis on the
chart form of `D` is given by
`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`.

The smooth range regularity at order `k + 1` reduces to Tau Ceti's case of order one,
`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection`.
Let `w` be a Sobolev section of order `k + 1` that the realization sends to the Sobolev one-form
of a smooth form `η`. Regarded as a section of order one (`TauCeti.SectionChartData.toOrderOne`),
`w` keeps its chart data, so by
`TauCeti.IsRealCauchyRiemannOperator.chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq` the
order-one realization also sends it to the Sobolev one-form of `η`. The case of order one gives a
smooth preimage `s` whose Sobolev section of order one is `w` regarded as a section of order one;
by `TauCeti.SobolevSection.toOrderOne_ofContMDiffSection` that is also the Sobolev section of
order `k + 1` of `s` regarded as a section of order one, and
`TauCeti.SectionChartData.toOrderOne_injective` concludes.

The real vector bundle structure of `V` is the restriction of scalars of its complex one, the
library's scoped instance `VectorBundle.ComplexToReal.vectorBundle`.

`sobolevSuccL_congr_of_eq` is Tau Ceti's `TauCeti.IsRealCauchyRiemannOperator.sobolevL_congr_of_eq`
at order `k + 1`, with the same proof.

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

/-- **The realization at order `k + 1` on smooth sections, plus a smooth form.** If `D s + κ` is
the `Cᵏ` one-form `η` for a `C^{k+1}` section `s` and a `Cᵏ` one-form `κ`, then the realization of
`D` at order `k + 1` of the Sobolev section of `s`, plus the Sobolev section of `κ`, is the Sobolev
section of `η`. -/
theorem coe_sobolevSuccL_ofContMDiffSection_add
    {s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯}
    {κ η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x + κ x = η x) :
    (hD.sobolevSuccL A hDs μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
        SobolevSection A.tangentHom μ p k) +
      SobolevSection.ofContMDiffSection A.tangentHom μ p k κ =
      SobolevSection.ofContMDiffSection A.tangentHom μ p k η := by
  rw [coe_sobolevSuccL_ofContMDiffSection A hD hDs μ p k (η := η - κ)
    fun x ↦ eq_sub_of_add_eq (h x), ← map_add, sub_add_cancel]

include hD hDs in
/-- **Smooth range regularity at order `k + 1`.** For `1 < p`, if the realization of `D` at order
`k + 1` sends a Sobolev section `w` to the Sobolev one-form of a smooth form `η`, then `w` is the
Sobolev section of a smooth section `s` with `D s = η`. -/
theorem exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection (hp : 1 < p)
    {η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    {w : SobolevSection A volume p (k + 1)}
    (hw : (hD.sobolevSuccL A hDs volume p k w : SobolevSection A.tangentHom volume p k) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p k ⟨η, η.contMDiff.of_le (by simp)⟩) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      w = SobolevSection.ofContMDiffSection A volume p (k + 1)
          ⟨s, s.contMDiff.of_le (by simp)⟩ ∧
        D s = η := by
  -- regarded as a section of order one, `w` has the same chart data
  have hval (i : Fin A.n) := A.sectionChartData.chartValueL_toOrderOne volume p k w i
  have hD₁ := chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq A hD hDs volume p k
    (SectionChartData.chartValuesL_eq_iff.2 fun i ↦ (hval i).symm)
  rw [hw] at hD₁
  have hw₁ : (hD.sobolevL A hDs volume p (A.sectionChartData.toOrderOne volume p k w) :
      SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0
        ⟨η, η.contMDiff.of_le (by simp)⟩ := by
    refine SobolevSection.eq_of_ae_eq_coord (s := η) (fun i ↦ ?_) fun i ↦
      SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom volume p 0 _ i
    rw [← SectionChartData.chartValuesL_eq_iff.1 hD₁ i]
    exact SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom volume p k _ i
  obtain ⟨s, hs, hsη⟩ :=
    exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection A hD hDs hp hw₁
  refine ⟨s, A.sectionChartData.toOrderOne_injective volume p k ?_, hsη⟩
  rw [hs, SobolevSection.toOrderOne_ofContMDiffSection]
  simp only [ContMDiffSection.coeFn_mk]

include hD hDs in
/-- **Smooth range regularity at order `k + 1`, with a smooth form added.** For `1 < p`, if the
realization of `D` at order `k + 1` of a Sobolev section `w`, plus the Sobolev one-form of a smooth
form `κ`, is the Sobolev one-form of a smooth form `η`, then `w` is the Sobolev section of a smooth
section `s` with `D s = η - κ`. For smooth sections and forms this is the converse of
`coe_sobolevSuccL_ofContMDiffSection_add`. -/
theorem exists_contMDiffSection_of_sobolevSuccL_add_eq_ofContMDiffSection (hp : 1 < p)
    {κ η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    {w : SobolevSection A volume p (k + 1)}
    (hw : (hD.sobolevSuccL A hDs volume p k w : SobolevSection A.tangentHom volume p k) +
        SobolevSection.ofContMDiffSection A.tangentHom volume p k
          (ContMDiffSection.ofLE (by simp) κ) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p k
        (ContMDiffSection.ofLE (by simp) η)) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      w = SobolevSection.ofContMDiffSection A volume p (k + 1)
          (ContMDiffSection.ofLE (by simp) s) ∧
        D s = ⇑(η - κ) := by
  rw [← eq_sub_iff_add_eq, ← map_sub, ← map_sub, ContMDiffSection.ofLE_eq_mk] at hw
  obtain ⟨s, hs, hsD⟩ :=
    exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection A hD hDs (p := p) (k := k) hp hw
  exact ⟨s, hs.trans (congrArg _ (ContMDiffSection.ofLE_eq_mk _ _).symm), hsD⟩

/-- Equal operators have equal realizations at order `k + 1`; the proofs that they are smooth real
Cauchy–Riemann operators do not matter. -/
theorem sobolevSuccL_congr_of_eq
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (h : D' = D) :
    hD'.sobolevSuccL A hD's μ p k = hD.sobolevSuccL A hDs μ p k := by
  subst h
  rfl

end TauCeti.IsRealCauchyRiemannOperator
