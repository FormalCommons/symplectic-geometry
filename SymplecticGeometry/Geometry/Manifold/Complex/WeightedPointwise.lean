/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import SymplecticGeometry.Analysis.Complex.SingularWeight
import SymplecticGeometry.Analysis.Complex.WeightedMeanValue
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Pointwise bounds from a weighted `L²` bound on a complex manifold

Let `M` be a complex manifold modelled on a finite-dimensional complex space `E` of complex
dimension `n`, with a continuous Riemannian metric and its volume `μ`. Let `P` be a subset
of `M`, `F₀` and `ρ ≥ 0` be `C²` near `P`, with `∂̄ F₀ = 0` and `ρ = 0` on `P`, and let `γ` be
a `C¹` map from a real normed space with `γ '' K ⊆ P` for a compact `K`. For `t` large, if `H`
is holomorphic on an open `Ω ⊇ P`, `a ≥ 0` and `∫_Ω |F₀ - H|² e^{-tρ} dμ ≤ a`, then at every
point of `K` the squares of `|H - F₀|` at `γ x` and of the norm of the derivative of
`(H - F₀) ∘ γ` at `x` are at most `A (t ^ n a + t⁻²)` and `A (t ^ (n + 1) a + t⁻¹)`, for a
constant `A` that depends neither on `t`, nor on `H`, nor on the point
(`IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_comp_sub_sq_le_of_setLIntegral_le`).

Bounding the derivative along `γ` rather than on `M` avoids measuring tangent vectors of `M` in
charts that change from point to point.

The file also has the plain mean value bound on `M`: for `Ω ⊆ M` open, `K ⊆ Ω` compact and `ψ`
continuous on `Ω`, there is `A` such that every `f` holomorphic on `Ω` with
`∫_Ω |f|² e^{-ψ} dμ ≤ a` has `|f|² ≤ A a` on `K`
(`IsCompact.exists_norm_sq_le_mul_of_setLIntegral_mul_exp_le`, and without weight
`IsCompact.exists_norm_sq_le_mul_of_setLIntegral_le`). Near each point of `K`, it is the `L²`
mean value inequality on a ball of fixed radius in the preferred chart, the one-ball step
`DiffContOnCl.norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le` with `F₀ = 0`,
combined with the same chart comparison as below; finitely many such neighbourhoods cover `K`.

Last, the vanishing to first order of a holomorphic function `f` near `p` whose square is
integrable against `‖φ - φ p‖ ^ (-2 (n + 1))`, for the preferred chart `φ` at `p`
(`MDifferentiableOn.eq_zero_and_mfderiv_eq_zero_of_setLIntegral_div_ne_top`): the same chart
comparison reduces it to the statement in a normed space,
`DifferentiableOn.eq_zero_and_fderiv_eq_zero_of_setLIntegral_div_ne_top`.

## The argument

Near each point of `K`, read everything in the preferred chart `e` at its image under `γ`. On a
compact neighbourhood of the image of a piece of `K` in the chart, the chart density is
bounded below, so the integral there of the chart reading of
`|F₀ - H|² e^{-tρ}` is at most a constant, independent of `t`, times the integral on `Ω`
(`exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`).
In the chart, `∂̄ F₀ = 0` on `P` makes the real derivative of `F₀ ∘ e.symm` complex linear
(`conjWirtingerDeriv_comp_extChartAt_symm_eq_zero`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`),
and the one-chart estimate
`IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le` applies. The chain
rule through `e ∘ γ`, whose derivative is bounded on the piece, gives the bound along `γ`, and
finitely many pieces cover `K`.

## References

* R. Harvey, R. O. Wells, *Holomorphic approximation and hyperfunction theory on a `C¹` totally
  real submanifold of a complex manifold*, Math. Ann. 197 (1972).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open Bundle MeasureTheory Metric Module Set TauCeti TauCeti.SmoothAlmostComplexStructure
  SymplecticGeometry Filter
open scoped ENNReal Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The arithmetic that absorbs the constant `c` of the chart comparison and a bound `b' ≥ 1` on
`b`, the square of a chart derivative, into the constant of the estimate. -/
private theorem mul_add_le_max_mul {A c b b' a u v : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hbb : b ≤ b')
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A * (u * (c * a) + v) * b ≤ max A 0 * max 1 c * b' * (u * a + v) := by
  have hX : 0 ≤ u * (c * a) + v := by positivity
  have h1 : u * (c * a) + v ≤ max 1 c * (u * a + v) := by
    nlinarith [le_max_left 1 c, le_max_right 1 c, mul_nonneg hu ha]
  calc A * (u * (c * a) + v) * b ≤ max A 0 * (u * (c * a) + v) * b' := by
        have h0 : 0 ≤ max A 0 * (u * (c * a) + v) := mul_nonneg (le_max_right _ _) hX
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hbb hb h0
    _ ≤ max A 0 * (max 1 c * (u * a + v)) * b' := by
        have : 0 ≤ max A 0 := le_max_right _ _
        have : 0 ≤ b' := hb.trans hbb
        gcongr
    _ = max A 0 * max 1 c * b' * (u * a + v) := by ring
/-- The estimate near one point `x₀` of `K`: it holds on `K ∩ closedBall x₀ r` for some `r > 0`,
read in the preferred chart at `γ x₀`. -/
private theorem exists_bounds_near {P W Ω : Set M} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hPW : P ⊆ W) (hPΩ : P ⊆ Ω) {F₀ : M → ℂ} (hF₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 F₀ W)
    (hF₀P : ∀ p ∈ P, (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction F₀ p = 0)
    {ρ : M → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ W) (hρ0 : ∀ x ∈ W, 0 ≤ ρ x)
    (hρP : ∀ p ∈ P, ρ p = 0) {U : Set X} (hU : IsOpen U) {γ : X → M}
    (hγ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E) 1 γ U) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKP : γ '' K ⊆ P) {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ r > 0, ∃ A t₀ : ℝ, ∀ t ≥ t₀, ∀ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω →
      ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ K ∩ closedBall x₀ r,
        ‖H (γ x) - F₀ (γ x)‖ ^ 2 ≤ A * (t ^ finrank ℂ E * a + t⁻¹ ^ 2) ∧
        ‖fderiv ℝ (H ∘ γ) x - fderiv ℝ (F₀ ∘ γ) x‖ ^ 2 ≤
          A * (t ^ (finrank ℂ E + 1) * a + t⁻¹) := by
  have heC : extChartAt 𝓘(ℂ, E) (γ x₀) = extChartAt 𝓘(ℝ, E) (γ x₀) := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  set e := extChartAt 𝓘(ℝ, E) (γ x₀)
  -- The open set of `X` where `γ` is `C¹` and lands in the source of `e`.
  set U' := U ∩ γ ⁻¹' (chartAt E (γ x₀)).source
  have hU' : IsOpen U' :=
    hγ.continuousOn.isOpen_inter_preimage hU (chartAt E (γ x₀)).open_source
  obtain ⟨r, hr, hrU'⟩ := nhds_basis_closedBall.mem_iff.1
    (hU'.mem_nhds ⟨hKU hx₀, mem_chart_source E (γ x₀)⟩)
  set K₁ := K ∩ closedBall x₀ r
  have hK₁ : IsCompact K₁ := hK.inter_right isClosed_closedBall
  have hK₁U' : K₁ ⊆ U' := inter_subset_right.trans hrU'
  set g := e ∘ γ
  have hsrc {x : X} (hx : x ∈ U') : γ x ∈ e.source := by
    rw [extChartAt_source]; exact hx.2
  have hg : ContDiffOn ℝ 1 g U' :=
    (hγ.mono inter_subset_left).contDiffOn_extChartAt_comp fun _ ↦ hsrc
  have hgsymm {x : X} (hx : x ∈ U') : e.symm (g x) = γ x := e.left_inv (hsrc hx)
  -- The image `Q` of the piece in the chart, and an open `s ⊇ Q` with compact closure in `D`.
  set Q := g '' K₁
  have hQ : IsCompact Q := hK₁.image_of_continuousOn (hg.continuousOn.mono hK₁U')
  set D := e.target ∩ e.symm ⁻¹' (Ω ∩ W)
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage (hΩ.inter hW) (γ x₀)
  have hQD : Q ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    have hP : γ x ∈ P := hKP ⟨x, hx.1, rfl⟩
    refine ⟨e.map_source (hsrc (hK₁U' hx)), ?_⟩
    rw [mem_preimage, hgsymm (hK₁U' hx)]
    exact ⟨hPΩ hP, hPW hP⟩
  obtain ⟨L, hL, hQL, hLD⟩ := exists_compact_between hQ hD hQD
  set s := interior L
  have hs : IsOpen s := isOpen_interior
  have hsD : s ⊆ D := interior_subset.trans hLD
  have hsW : s ⊆ e.target ∩ e.symm ⁻¹' W := fun y hy ↦ ⟨(hsD hy).1, (hsD hy).2.2⟩
  -- The chart comparison on `L`, for the weight `0`.
  obtain ⟨C, hC, hCle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
      (I := 𝓘(ℝ, E)) hΩ (continuousOn_const (c := (0 : ℝ))) (γ x₀) Measure.addHaar hL
      fun y hy ↦ ⟨(hLD hy).1, (hLD hy).2.1⟩
  -- The one-chart estimate.
  set F₀' := F₀ ∘ e.symm
  have hF₀' : ContDiffOn ℝ 2 F₀' s := (hF₀.contDiffOn_comp_extChartAt_symm (γ x₀)).mono hsW
  have hρ' : ContDiffOn ℝ 2 (ρ ∘ e.symm) s := (hρ.contDiffOn_comp_extChartAt_symm (γ x₀)).mono hsW
  have hF₀Q : ∀ z ∈ Q, ∃ L : E →L[ℂ] ℂ, fderiv ℝ F₀' z = L.restrictScalars ℝ := by
    rintro _ ⟨x, hx, rfl⟩
    have hzs : g x ∈ s := hQL ⟨x, hx, rfl⟩
    have hdiff : DifferentiableAt ℝ F₀' (g x) :=
      (hF₀'.contDiffAt (hs.mem_nhds hzs)).differentiableAt (by norm_num)
    have hcw : conjWirtingerDeriv F₀' (g x) = 0 :=
      conjWirtingerDeriv_comp_extChartAt_symm_eq_zero (γ x₀) (hsD hzs).1
        (by rw [hgsymm (hK₁U' hx)]; exact hF₀P _ (hKP ⟨x, hx.1, rfl⟩))
    exact ⟨fderiv ℂ F₀' (g x),
      ((differentiableAt_iff_conjWirtingerDeriv_eq_zero hdiff).2 hcw).fderiv_restrictScalars ℝ⟩
  obtain ⟨A, t₀, hAt⟩ := hQ.exists_norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le
    (μ := Measure.addHaar) hs hQL hF₀' hF₀Q hρ' (fun y hy ↦ hρ0 _ (hsW hy).2)
    (by rintro _ ⟨x, hx, rfl⟩; simpa [hgsymm (hK₁U' hx)] using hρP _ (hKP ⟨x, hx.1, rfl⟩))
  -- A bound on the derivative of `g` on the piece.
  obtain ⟨B, hB⟩ := hK₁.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU' le_rfl).mono hK₁U')
  set c := C.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨r, hr, max A 0 * max 1 c * max 1 (max B 0 ^ 2), max t₀ 0,
    fun t ht H hH a ha hint x hx ↦ ?_⟩
  have ht₀ : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  set H' := H ∘ e.symm
  have hH' : DifferentiableOn ℂ H' s := by
    have h := mdifferentiableOn_iff_differentiableOn.1 (hH.comp
      ((mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ, E)) (x := γ x₀)).mono inter_subset_left)
      fun z hz ↦ hz.2)
    rw [heC] at h
    exact h.mono fun y hy ↦ ⟨(hsD hy).1, (hsD hy).2.1⟩
  have hint' : ∫⁻ y in s, ‖H' y - F₀' y‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(t * (ρ ∘ e.symm) y))) ∂Measure.addHaar ≤
      ENNReal.ofReal (c * a) := by
    calc _ ≤ ∫⁻ y in L, ‖H' y - F₀' y‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(t * (ρ ∘ e.symm) y))) ∂Measure.addHaar :=
          lintegral_mono_set interior_subset
      _ ≤ C * ∫⁻ p in Ω, ‖F₀ p - H p‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ p)))
          ∂riemannianVolume 𝓘(ℝ, E) M := by
          refine (hCle fun p ↦ ‖F₀ p - H p‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(t * ρ p)))).trans_eq' ?_ |>.trans_eq ?_
          · simp [H', F₀', e, eNorm_sub_rev]
          · simp [Measure.weightedRestrict_def]
      _ ≤ C * ENNReal.ofReal a := by gcongr
      _ = ENNReal.ofReal (c * a) := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hC]
  have hxU' : x ∈ U' := hK₁U' hx
  have hzs : g x ∈ s := hQL ⟨x, hx, rfl⟩
  obtain ⟨hval, hder⟩ := hAt t ht₀ H' hH' (c * a) (mul_nonneg hc ha) hint' (g x) ⟨x, hx, rfl⟩
  have hgx : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU'.mem_nhds hxU')).differentiableAt one_ne_zero
  -- Read along `γ` through the chart.
  have hcomp (f : M → ℂ) (hf : DifferentiableAt ℝ (f ∘ e.symm) (g x)) :
      fderiv ℝ (f ∘ γ) x = (fderiv ℝ (f ∘ e.symm) (g x)).comp (fderiv ℝ g x) := by
    have heq : f ∘ γ =ᶠ[𝓝 x] (f ∘ e.symm) ∘ g :=
      Filter.eventuallyEq_of_mem (hU'.mem_nhds hxU') fun y hy ↦ by
        simp only [Function.comp_apply]; rw [hgsymm hy]
    rw [heq.fderiv_eq, fderiv_comp x hf hgx]
  have hB' : ‖fderiv ℝ g x‖ ^ 2 ≤ max B 0 ^ 2 := by
    gcongr; exact (hB x hx).trans (le_max_left _ _)
  have hu : 0 ≤ t ^ finrank ℂ E := pow_nonneg ht0 _
  have hu' : 0 ≤ t ^ (finrank ℂ E + 1) := pow_nonneg ht0 _
  refine ⟨?_, ?_⟩
  · rw [← hgsymm hxU']
    calc _ ≤ A * (t ^ finrank ℂ E * (c * a) + t⁻¹ ^ 2) * 1 := by rw [mul_one]; exact hval
      _ ≤ _ := mul_add_le_max_mul hc zero_le_one (le_max_left _ _) ha hu (by positivity)
  · rw [hcomp H ((hH'.differentiableAt (hs.mem_nhds hzs)).restrictScalars ℝ),
      hcomp F₀ ((hF₀'.contDiffAt (hs.mem_nhds hzs)).differentiableAt (by norm_num)),
      ← ContinuousLinearMap.sub_comp]
    calc _ ≤ (‖fderiv ℝ H' (g x) - fderiv ℝ F₀' (g x)‖ * ‖fderiv ℝ g x‖) ^ 2 := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ H' (g x) - fderiv ℝ F₀' (g x)‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 := by ring
      _ ≤ A * (t ^ (finrank ℂ E + 1) * (c * a) + t⁻¹) * max B 0 ^ 2 :=
          mul_le_mul hder hB' (sq_nonneg _) ((sq_nonneg _).trans hder)
      _ ≤ _ := mul_add_le_max_mul hc (sq_nonneg _) (le_max_right _ _) ha hu' (by positivity)

/-- **Pointwise bounds along a `C¹` map from a weighted `L²` bound on a complex manifold.** Let
`M` be a complex manifold modelled on a finite-dimensional complex space `E`, with a continuous
Riemannian metric and its volume `μ`, and `n = finrank ℂ E`. Let `P ⊆ M`, `W ⊇ P` and `Ω ⊇ P`
open, `F₀ : M → ℂ` `C²` on `W` with `∂̄ F₀ = 0` at the points of `P`, and `ρ : M → ℝ`
`C²` on `W`, nonnegative on `W` and zero on `P`. Let `γ` be a `C¹` map on an open set `U` of a
real normed space, and `K ⊆ U` compact with `γ '' K ⊆ P`. Then there are `A`
and `t₀` such that for every `t ≥ t₀`, every `H` holomorphic on `Ω` and every `a ≥ 0` with
`∫_Ω ‖F₀ - H‖² e^{-tρ} dμ ≤ a`, at every `x ∈ K`, `‖H (γ x) - F₀ (γ x)‖ ^ 2` is at most
`A * (t ^ n * a + t⁻¹ ^ 2)` and the squared norm of the difference of the real derivatives of
`H ∘ γ` and `F₀ ∘ γ` at `x` is at most `A * (t ^ (n + 1) * a + t⁻¹)`. -/
theorem IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_comp_sub_sq_le_of_setLIntegral_le
    {P W Ω : Set M} (hW : IsOpen W) (hΩ : IsOpen Ω) (hPW : P ⊆ W) (hPΩ : P ⊆ Ω)
    {F₀ : M → ℂ} (hF₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 F₀ W)
    (hF₀P : ∀ p ∈ P, (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction F₀ p = 0)
    {ρ : M → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ W) (hρ0 : ∀ x ∈ W, 0 ≤ ρ x)
    (hρP : ∀ p ∈ P, ρ p = 0) {U : Set X} (hU : IsOpen U) {γ : X → M}
    (hγ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E) 1 γ U) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKP : γ '' K ⊆ P) :
    ∃ A t₀ : ℝ, ∀ t ≥ t₀, ∀ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω →
      ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ K,
        ‖H (γ x) - F₀ (γ x)‖ ^ 2 ≤ A * (t ^ finrank ℂ E * a + t⁻¹ ^ 2) ∧
        ‖fderiv ℝ (H ∘ γ) x - fderiv ℝ (F₀ ∘ γ) x‖ ^ 2 ≤
          A * (t ^ (finrank ℂ E + 1) * a + t⁻¹) := by
  refine hK.induction_on (p := fun S ↦ ∃ A t₀ : ℝ, ∀ t ≥ t₀, ∀ H : M → ℂ,
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ S,
        ‖H (γ x) - F₀ (γ x)‖ ^ 2 ≤ A * (t ^ finrank ℂ E * a + t⁻¹ ^ 2) ∧
        ‖fderiv ℝ (H ∘ γ) x - fderiv ℝ (F₀ ∘ γ) x‖ ^ 2 ≤
          A * (t ^ (finrank ℂ E + 1) * a + t⁻¹))
    ⟨0, 0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨A, t₀, h⟩
    exact ⟨A, t₀, fun t ht H hH a ha hint x hx ↦ h t ht H hH a ha hint x (hST hx)⟩
  · rintro S T ⟨A₁, t₁, h₁⟩ ⟨A₂, t₂, h₂⟩
    refine ⟨max A₁ A₂, max (max t₁ t₂) 0, fun t ht H hH a ha hint x hx ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have htt : max t₁ t₂ ≤ t := (le_max_left _ _).trans ht
    rcases hx with hx | hx
    · obtain ⟨h₁v, h₁d⟩ := h₁ t ((le_max_left _ _).trans htt) H hH a ha hint x hx
      exact ⟨h₁v.trans (by gcongr; exact le_max_left _ _),
        h₁d.trans (by gcongr; exact le_max_left _ _)⟩
    · obtain ⟨h₂v, h₂d⟩ := h₂ t ((le_max_right _ _).trans htt) H hH a ha hint x hx
      exact ⟨h₂v.trans (by gcongr; exact le_max_right _ _),
        h₂d.trans (by gcongr; exact le_max_right _ _)⟩
  · intro x₀ hx₀
    obtain ⟨r, hr, hbd⟩ := exists_bounds_near hW hΩ hPW hPΩ hF₀ hF₀P hρ hρ0 hρP hU hγ hK hKU
      hKP hx₀
    exact ⟨K ∩ closedBall x₀ r, inter_mem_nhdsWithin K (closedBall_mem_nhds x₀ hr), hbd⟩

/-- The mean value bound near one point `x₀` of `Ω`: it holds on a neighbourhood of `x₀`, read in
the preferred chart at `x₀`. -/
private theorem exists_norm_sq_le_mul_near {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContinuousOn ψ Ω) {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ N ∈ 𝓝 x₀, ∃ A : ℝ, ∀ f : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f Ω → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ N, ‖f x‖ ^ 2 ≤ A * a := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have heC : extChartAt 𝓘(ℂ, E) x₀ = extChartAt 𝓘(ℝ, E) x₀ := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  set e := extChartAt 𝓘(ℝ, E) x₀
  set D := e.target ∩ e.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x₀
  have hx₀D : e x₀ ∈ D := ⟨mem_extChartAt_target x₀, by simpa [e] using hx₀⟩
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hx₀D)
  -- The chart comparison on `closedBall (e x₀) r`, for the weight `ψ`.
  obtain ⟨C, hC, hCle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
      (I := 𝓘(ℝ, E)) hΩ hψ x₀ Measure.addHaar (isCompact_closedBall _ _) hrD
  set c := C.toReal
  set v := (Measure.addHaar : Measure E).real (ball (0 : E) (r / 2))
  refine ⟨e.source ∩ e ⁻¹' ball (e x₀) (r / 2),
    inter_mem (extChartAt_source_mem_nhds x₀)
      (continuousAt_extChartAt x₀ (ball_mem_nhds _ (half_pos hr))),
    2 * c / v, fun f hf a ha hint x hx ↦ ?_⟩
  set f' := f ∘ e.symm
  have hf' : DifferentiableOn ℂ f' D := by
    have h := mdifferentiableOn_iff_differentiableOn.1 (hf.comp
      ((mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ, E)) (x := x₀)).mono inter_subset_left)
      fun z hz ↦ hz.2)
    rwa [heC] at h
  -- The ball of radius `r / 2` about the chart image of `x` lies in `closedBall (e x₀) r`.
  set z := e x
  have hzr : dist z (e x₀) < r / 2 := hx.2
  have hcl : closedBall z (r / 2) ⊆ closedBall (e x₀) r :=
    closedBall_subset_closedBall' (by linarith)
  have hint' : ∫⁻ y in ball z (r / 2), ‖f' y - 0‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(0 : ℝ)))
      ∂Measure.addHaar ≤ ENNReal.ofReal (c * a) := by
    simp only [sub_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    calc _ ≤ ∫⁻ y in closedBall (e x₀) r, ‖f' y‖ₑ ^ 2 ∂Measure.addHaar :=
          lintegral_mono_set (ball_subset_closedBall.trans hcl)
      _ ≤ C * ∫⁻ p in Ω, ‖f p‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ p))
          ∂riemannianVolume 𝓘(ℝ, E) M := by
          refine (hCle fun p ↦ ‖f p‖ₑ ^ 2).trans_eq ?_
          rw [MeasureTheory.lintegral_weightedRestrict (hψ.aemeasurable hΩ.measurableSet)]
          simp_rw [mul_comm (ENNReal.ofReal _)]
      _ ≤ C * ENNReal.ofReal a := by gcongr
      _ = ENNReal.ofReal (c * a) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
  -- The `L²` mean value bound on `ball z (r / 2)`, with `F₀ = 0` and the weight `1`.
  obtain ⟨hmv, -⟩ :=
    ((hf'.mono (hcl.trans hrD)).diffContOnCl_ball
      le_rfl).norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le (μ := Measure.addHaar)
      (half_pos hr) continuousOn_const (L := 0) (B := 0) (by simp)
      (mul_nonneg ENNReal.toReal_nonneg ha) (fun _ _ ↦ le_rfl) hint'
  rw [Measure.addHaar_real_ball_center, sub_zero,
    show f' z = f x from congrArg f (e.left_inv hx.1)] at hmv
  calc ‖f x‖ ^ 2 ≤ 2 * (Real.exp 0 * (c * a) / v) + 2 * 0 ^ 2 * (r / 2) ^ 4 := hmv
    _ = 2 * c / v * a := by rw [Real.exp_zero]; ring

/-- **A uniform bound on a compact set from a weighted `L²` bound, for holomorphic functions on a
complex manifold.** Let `M` be a complex manifold modelled on a finite-dimensional complex space
`E`, with a continuous Riemannian metric and its volume `μ`, let `Ω ⊆ M` be open, `K ⊆ Ω` compact
and `ψ : M → ℝ` continuous on `Ω`. There is `A` such that for every `f : M → ℂ` holomorphic on `Ω`
and every `a ≥ 0` with `∫_Ω ‖f‖² e^{-ψ} dμ ≤ a`, `‖f x‖ ^ 2 ≤ A * a` at every `x ∈ K`. -/
theorem IsCompact.exists_norm_sq_le_mul_of_setLIntegral_mul_exp_le {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {ψ : M → ℝ} (hψ : ContinuousOn ψ Ω) :
    ∃ A : ℝ, ∀ f : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f Ω → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ K, ‖f x‖ ^ 2 ≤ A * a := by
  refine hK.induction_on (p := fun S ↦ ∃ A : ℝ, ∀ f : M → ℂ,
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f Ω → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ S, ‖f x‖ ^ 2 ≤ A * a)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨A, h⟩
    exact ⟨A, fun f hf a ha hint x hx ↦ h f hf a ha hint x (hST hx)⟩
  · rintro S T ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
    refine ⟨max A₁ A₂, fun f hf a ha hint x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact (h₁ f hf a ha hint x hx).trans (by gcongr; exact le_max_left _ _)
    · exact (h₂ f hf a ha hint x hx).trans (by gcongr; exact le_max_right _ _)
  · intro x₀ hx₀
    obtain ⟨N, hN, A, hA⟩ := exists_norm_sq_le_mul_near (E := E) hΩ hψ (hKΩ hx₀)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, A, hA⟩

/-- **A uniform bound on a compact set from an `L²` bound, for holomorphic functions on a complex
manifold.** Let `M` be a complex manifold modelled on a finite-dimensional complex space `E`, with
a continuous Riemannian metric and its volume `μ`, let `Ω ⊆ M` be open and `K ⊆ Ω` compact. There
is `A` such that for every `f : M → ℂ` holomorphic on `Ω` and every `a ≥ 0` with
`∫_Ω ‖f‖² dμ ≤ a`, `‖f x‖ ^ 2 ≤ A * a` at every `x ∈ K`. -/
theorem IsCompact.exists_norm_sq_le_mul_of_setLIntegral_le {K Ω : Set M} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ A : ℝ, ∀ f : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f Ω → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal a →
      ∀ x ∈ K, ‖f x‖ ^ 2 ≤ A * a := by
  obtain ⟨A, hA⟩ := hK.exists_norm_sq_le_mul_of_setLIntegral_mul_exp_le (E := E) hΩ hKΩ
    (continuousOn_const (c := (0 : ℝ)))
  exact ⟨A, fun f hf a ha hint ↦ hA f hf a ha (by simpa using hint)⟩

/-- **A holomorphic function square-integrable against `‖φ - φ p‖ ^ (-2 (n + 1))` in a chart
vanishes to first order at `p`.** Let `M` be a complex manifold modelled on a finite-dimensional
complex space `E`, with a continuous Riemannian metric and its volume `μ`, `n = finrank ℂ E`, and
`φ` the preferred chart at `p`. Let `f : M → F` be holomorphic on a neighbourhood `U` of `p`. If
the integral of `‖f‖ ^ 2 / ‖φ - φ p‖ ^ (2 * (n + 1))` over the part of `U` in the source of `φ`
is finite, then `f p = 0` and the differential of `f` at `p` is zero. -/
theorem MDifferentiableOn.eq_zero_and_mfderiv_eq_zero_of_setLIntegral_div_ne_top
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : M → F} {p : M}
    {U : Set M} (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U) (hU : U ∈ 𝓝 p)
    (hI : ∫⁻ y in U ∩ (extChartAt 𝓘(ℂ, E) p).source, ‖f y‖ₑ ^ 2 /
        ‖extChartAt 𝓘(ℂ, E) p y - extChartAt 𝓘(ℂ, E) p p‖ₑ ^ (2 * (finrank ℂ E + 1))
        ∂riemannianVolume 𝓘(ℝ, E) M ≠ (⊤ : ℝ≥0∞)) :
    f p = 0 ∧ mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f p = 0 := by
  have heC : extChartAt 𝓘(ℂ, E) p = extChartAt 𝓘(ℝ, E) p := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  rw [heC] at hI
  set e := extChartAt 𝓘(ℝ, E) p
  set Ω := interior (U ∩ e.source)
  have hΩ : IsOpen Ω := isOpen_interior
  have hpΩ : p ∈ Ω := mem_interior_iff_mem_nhds.2 (inter_mem hU (extChartAt_source_mem_nhds p))
  set D := e.target ∩ e.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ p
  have hpD : e p ∈ D := ⟨mem_extChartAt_target p, by simpa [e] using hpΩ⟩
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hpD)
  -- The chart comparison on `closedBall (e p) r`, for the weight `0`.
  obtain ⟨C, hC, hCle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
      (I := 𝓘(ℝ, E)) hΩ (continuousOn_const (c := (0 : ℝ))) p Measure.addHaar
      (isCompact_closedBall _ _) hrD
  set f' := f ∘ e.symm
  have hf' : DifferentiableOn ℂ f' D := by
    have h := mdifferentiableOn_iff_differentiableOn.1 (hf.comp
      ((mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ, E)) (x := p)).mono
        (inter_subset_left (t := (extChartAt 𝓘(ℂ, E) p).symm ⁻¹' Ω)))
      fun z hz ↦ by rw [heC] at hz ⊢; exact (interior_subset (s := U ∩ e.source) hz.2).1)
    rwa [heC] at h
  set g : M → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ ^ 2 / ‖e y - e p‖ₑ ^ (2 * (finrank ℂ E + 1))
  have hint : ∫⁻ y in ball (e p) r, ‖f' y‖ₑ ^ 2 / ‖y - e p‖ₑ ^ (2 * (finrank ℂ E + 1))
      ∂Measure.addHaar ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hI) ?_
    calc _ ≤ ∫⁻ y in closedBall (e p) r, g (e.symm y) ∂Measure.addHaar := by
          refine (lintegral_mono_set ball_subset_closedBall).trans_eq
            (setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_)
          simp only [g, f', Function.comp_apply, e.right_inv (hrD hy).1]
      _ ≤ C * ∫⁻ q, g q ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω fun _ ↦ 0 :=
          hCle g
      _ ≤ _ := by
          rw [MeasureTheory.lintegral_weightedRestrict aemeasurable_const]
          simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
          gcongr
          exact interior_subset
  obtain ⟨h0, hd⟩ := DifferentiableOn.eq_zero_and_fderiv_eq_zero_of_setLIntegral_div_ne_top
    (hf'.mono (ball_subset_closedBall.trans hrD)) hr hint
  have hp : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  refine ⟨by simpa [f', hp] using h0, ?_⟩
  have hdiff : DifferentiableAt ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) := by
    rw [heC]; exact hf'.differentiableAt (hD.mem_nhds hpD)
  have hd' : fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) = 0 := by
    rw [heC]; exact hd
  exact (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (mem_extChartAt_source p) hdiff).2 hd'
