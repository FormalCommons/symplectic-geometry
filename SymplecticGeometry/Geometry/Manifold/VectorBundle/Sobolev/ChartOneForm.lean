/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import SymplecticGeometry.MeasureTheory.Function.LpSpace.CompFDeriv

/-!
# `Lᵖ` one-forms of a finite bundle atlas read through a chart along a `C¹` map

Let `A` be a finite bundle atlas of a vector bundle `V` over a manifold with model space
`E`, a real inner product space of finite dimension, and let `θ` be an element of order `k` of the
Sobolev space of `V`-valued one-forms, `TauCeti.SobolevSection A.tangentHom μ p k`. Its chart
value in chart `i` is an `Lᵖ` function on the chart image `A.image i` with values in `E →L[ℝ] F`.
Let `φ : E → E` be `C¹` on an open set `Ω`, injective with invertible derivative on a compact set
`K ⊆ Ω` (such as a closed ball), with `φ K ⊆ A.image i`. Then the pulled-back form
`x ↦ c (φ x) ∘ Dφ(x)`, `c` the chart value of `θ`, is in `Lᵖ(K)`, and it depends continuously
and linearly on `θ`; so its `Lᵖ(K)` norm is at most a constant, which depends only on `A`, `μ`,
`p`, `k`, `i`, `K` and `φ`, times the norm of `θ`. The same holds for `(0,1)`-forms,
through the inclusion of `TauCeti.zeroOneSobolevSections`.

This is the analytic input for measuring, as in Pardon's gluing estimates, one component of a
nodal curve at its own scale through a coordinate centred at a node.

## Main declarations

* `TauCeti.SobolevSection.chartValueCompFDerivL`: the pull-back, a continuous linear map from the
  order-`k` Sobolev one-forms to `Lᵖ(K)`, with `chartValueCompFDerivL_def`.
* `TauCeti.SobolevSection.coeFn_chartValueCompFDerivL`: it is `x ↦ c (φ x) ∘ Dφ(x)` almost
  everywhere on `K`.
* `TauCeti.SobolevSection.aestronglyMeasurable_chartValue_comp_fderiv`,
  `TauCeti.SobolevSection.eLpNorm_chartValue_comp_fderiv_le`: the pulled-back form is almost
  everywhere strongly measurable on `K`, and its `Lᵖ(K)` seminorm is at most `C ‖θ‖`.
* `TauCeti.SobolevSection.eLpNorm_chartValueCompFDerivL_le_norm_zeroOne`: the same bound for a
  `(0,1)`-form over a complex curve, by its norm in `TauCeti.zeroOneSobolevSections`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ) (i : Fin A.n) {φ : E → E} {Ω K : Set E}

/-- **Order-`k` Sobolev one-forms read through a chart and pulled back.** For a map `φ` that is
`C¹` on an open set `Ω`, injective with invertible derivative on a compact set `K ⊆ Ω`, and maps
`K` into the image of chart `i`, the continuous linear map sending `θ` to the class in `Lᵖ(K)` of
`x ↦ c (φ x) ∘ Dφ(x)`, where `c` is the chart value of `θ` in chart `i`. -/
def chartValueCompFDerivL (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn φ K) (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0)
    (hφK : φ '' K ⊆ A.image i) :
    SobolevSection A.tangentHom μ p k →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict K) :=
  (Lp.compFDerivL μ p hΩ hφ hK hKΩ hinj hdet
      (hφK.trans (FiniteBundleAtlas.image_tangentHom A i).ge)).comp
    ((A.tangentHom.sectionChartData.chartValueL μ p k i).comp
      (A.tangentHom.sectionChartData.sobolevSections μ p k).subtypeL)

theorem chartValueCompFDerivL_def (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn φ K) (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0)
    (hφK : φ '' K ⊆ A.image i) :
    chartValueCompFDerivL A μ p k i hΩ hφ hK hKΩ hinj hdet hφK =
      (Lp.compFDerivL μ p hΩ hφ hK hKΩ hinj hdet
          (hφK.trans (FiniteBundleAtlas.image_tangentHom A i).ge)).comp
        ((A.tangentHom.sectionChartData.chartValueL μ p k i).comp
          (A.tangentHom.sectionChartData.sobolevSections μ p k).subtypeL) :=
  (rfl)

variable {A μ p k i}

/-- The pull-back of `θ` is `x ↦ c (φ x) ∘ Dφ(x)` almost everywhere on `K`, where `c` is the chart
value of `θ` in chart `i`. -/
theorem coeFn_chartValueCompFDerivL (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn φ K) (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0)
    (hφK : φ '' K ⊆ A.image i) (θ : SobolevSection A.tangentHom μ p k) :
    chartValueCompFDerivL A μ p k i hΩ hφ hK hKΩ hinj hdet hφK θ =ᵐ[μ.restrict K]
      fun x ↦ (A.tangentHom.sectionChartData.chartValueL μ p k i θ (φ x)).comp
        (fderiv ℝ φ x) := by
  rw [chartValueCompFDerivL_def]
  exact Lp.coeFn_compFDerivL hΩ hφ hK hKΩ hinj hdet
    (hφK.trans (FiniteBundleAtlas.image_tangentHom A i).ge) _

/-- The pulled-back form `x ↦ c (φ x) ∘ Dφ(x)` of `θ`, `c` its chart value in chart `i`, is almost
everywhere strongly measurable on `K`. -/
theorem aestronglyMeasurable_chartValue_comp_fderiv (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn φ K)
    (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0) (hφK : φ '' K ⊆ A.image i)
    (θ : SobolevSection A.tangentHom μ p k) :
    AEStronglyMeasurable (fun x ↦
      (A.tangentHom.sectionChartData.chartValueL μ p k i θ (φ x)).comp (fderiv ℝ φ x))
      (μ.restrict K) :=
  (Lp.aestronglyMeasurable _).congr (coeFn_chartValueCompFDerivL hΩ hφ hK hKΩ hinj hdet hφK θ)

/-- **The `Lᵖ` bound.** The `Lᵖ(K)` seminorm of the pulled-back form `x ↦ c (φ x) ∘ Dφ(x)` of
`θ`, `c` its chart value in chart `i`, is at most `C ‖θ‖`, where the constant `C`, the operator
norm of `chartValueCompFDerivL`, depends only on `A`, `μ`, `p`, `k`, `i`, `K` and `φ`. -/
theorem eLpNorm_chartValue_comp_fderiv_le (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn φ K)
    (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0) (hφK : φ '' K ⊆ A.image i)
    (θ : SobolevSection A.tangentHom μ p k) :
    eLpNorm (fun x ↦
        (A.tangentHom.sectionChartData.chartValueL μ p k i θ (φ x)).comp (fderiv ℝ φ x))
        p (μ.restrict K) ≤
      ENNReal.ofReal (‖chartValueCompFDerivL A μ p k i hΩ hφ hK hKΩ hinj hdet hφK‖ * ‖θ‖) := by
  rw [← eLpNorm_congr_ae (coeFn_chartValueCompFDerivL hΩ hφ hK hKΩ hinj hdet hφK θ),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ θ)

section ZeroOne

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) M]
  [IsManifold 𝓘(ℝ, ℂ) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {A : FiniteBundleAtlas ℂ M F V} {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {i : Fin A.n} {φ : ℂ → ℂ} {Ω K : Set ℂ}

/-- **The `Lᵖ` bound for `(0,1)`-forms.** For a `(0,1)`-form `θ` of order `k` of a finite bundle
atlas over a complex curve, the `Lᵖ(K)` seminorm of the pull-back `chartValueCompFDerivL` of `θ`
through chart `i` is at most `C ‖θ‖`, measured with the norm of `zeroOneSobolevSections`, where
`C` is the operator norm of `chartValueCompFDerivL`. -/
theorem eLpNorm_chartValueCompFDerivL_le_norm_zeroOne (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn φ K)
    (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0) (hφK : φ '' K ⊆ A.image i)
    (θ : zeroOneSobolevSections A μ p k) :
    eLpNorm (chartValueCompFDerivL A μ p k i hΩ hφ hK hKΩ hinj hdet hφK θ) p (μ.restrict K) ≤
      ENNReal.ofReal (‖chartValueCompFDerivL A μ p k i hΩ hφ hK hKΩ hinj hdet hφK‖ * ‖θ‖) := by
  rw [← Submodule.norm_coe, eLpNorm_congr_ae (coeFn_chartValueCompFDerivL hΩ hφ hK hKΩ hinj hdet
    hφK (θ : SobolevSection A.tangentHom μ p k))]
  exact eLpNorm_chartValue_comp_fderiv_le hΩ hφ hK hKΩ hinj hdet hφK _

end ZeroOne

end SobolevSection

end TauCeti
