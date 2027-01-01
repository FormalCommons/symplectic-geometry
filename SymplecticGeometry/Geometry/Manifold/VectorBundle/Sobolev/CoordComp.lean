/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Chart readings of `W^{1,p}` sections along a `C¹` map

Let `M` be a manifold modelled on a finite-dimensional real inner product space `E` of dimension
`n`, `V → M` a vector bundle with finite-dimensional fibre `F`, `A` a finite bundle atlas and `μ`
an additive Haar measure on `E`. For `n < p`, every element `w` of `W^{1,p}(V)`, the space
`TauCeti.SobolevSection A μ p 1`, has a continuous representative
`TauCeti.SobolevSection.toSection w`. This file reads it through chart `i` of `A` along a map
`φ : E → E` with values in the chart image `A.image i`, such as another coordinate of the base:
`x ↦ A.coord i (toSection w) (φ x)`.

When `φ` is `C¹` with invertible derivative on an open set `U`, this reading has on `U` the weak
derivative `x ↦ D(φ x) ∘ Dφ(x)`, where `D` is the weak derivative
`TauCeti.SectionChartData.chartDerivL` of the chart data of `w` in chart `i`
(`TauCeti.SobolevSection.hasWeakFDerivOn_coord_toSection_comp`). When moreover `U` lies in a
compact set `K` near which `φ` is `C¹` with invertible derivative, and `φ` is injective on `U`, the
`Lᵖ` norm of this weak derivative over `U` is at most `C ‖w‖`, with `C` independent of `w`
(`TauCeti.SobolevSection.exists_eLpNorm_chartDerivL_comp_le`). On a closed ball, this gives
continuity of the reading, its weak derivative in `Lᵖ` on the open ball with the bound, and the
bound `C ‖w‖` on the values
(`TauCeti.SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball`). The reading is
linear in `w` on the set of points that `φ` sends into the chart image
(`TauCeti.SobolevSection.coordCompₗ`).

The weak derivative comes from Tau Ceti's chain rule for a `C¹` change of variables,
`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`, applied to the weak derivative of the chart data
(`TauCeti.SectionChartData.hasWeakFDerivOn_chartValueL`), which agree almost everywhere with the
chart reading of the continuous representative
(`TauCeti.SobolevSection.chartValueL_ae_eq_coord_toSection`). The `Lᵖ` bound bounds `Dφ` above and
its Jacobian below on `K`, by compactness, so that precomposition with `φ` is bounded on `Lᵖ`
(`MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn`,
`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`), as in the proof of Tau Ceti's
`TauCeti.W1p.norm_compL_le`. The bound on the values is Tau Ceti's
`TauCeti.SobolevSection.exists_norm_coord_toSection_le` on the compact image of the ball.

## Main definitions

* `TauCeti.SobolevSection.coordCompₗ`: the reading through chart `i` along `φ`, as a linear map.

## Main results

* `TauCeti.SobolevSection.hasWeakFDerivOn_coord_toSection_comp`: the weak derivative of the
  reading.
* `TauCeti.SobolevSection.exists_eLpNorm_chartDerivL_comp_le`: its `Lᵖ` bound.
* `TauCeti.SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball`: the reading on
  a closed ball, with its bounds.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, where
  such readings measure the components of a nodal curve near a node.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- The reading through chart `i` of the continuous representative of an element of `W^{k,p}(V)`,
along a map `φ` that sends a set `s` into the chart image, as a linear map to the functions on
`s`: it sends `w` to `x ↦ A.coord i (toSection w) (φ x)`. -/
def coordCompₗ (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n) {s : Set E} {φ : E → E}
    (hmaps : MapsTo φ s (A.image i)) : SobolevSection A μ p k →ₗ[ℝ] s → F where
  toFun w x := A.coord i (toSection w) (φ x)
  map_add' w v := by
    ext x
    simp [toSection_add h, A.coord_add i _ _ (hmaps x.property)]
  map_smul' c w := by
    ext x
    simp [toSection_smul h, A.coord_smul i c _ (hmaps x.property)]

@[simp]
theorem coordCompₗ_apply (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n) {s : Set E}
    {φ : E → E} (hmaps : MapsTo φ s (A.image i)) (w : SobolevSection A μ p k) (x : s) :
    coordCompₗ h i hmaps w x = A.coord i (toSection w) (φ x) :=
  (rfl)

/-- **The weak derivative of a chart reading along a `C¹` map.** Let `φ` be `C¹` with invertible
derivative on an open set `U`, mapping `U` into the image of chart `i`. For `w ∈ W^{1,p}(V)` with
a continuous representative, the reading `x ↦ A.coord i (toSection w) (φ x)` has on `U` the weak
derivative `x ↦ D(φ x) ∘ Dφ(x)`, where `D` is the weak derivative of the chart data of `w` in
chart `i`. -/
theorem hasWeakFDerivOn_coord_toSection_comp (h : HasContinuousRepresentatives A μ p 1)
    (w : SobolevSection A μ p 1) (i : Fin A.n) {U : Opens E} {φ : E → E}
    (hφ : ContDiffOn ℝ 1 φ U) (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ φ x).det ≠ 0)
    (hmaps : MapsTo φ U (A.image i)) :
    HasWeakFDerivOn μ U (fun x ↦ A.coord i (toSection w) (φ x))
      (fun x ↦ (A.sectionChartData.chartDerivL μ p i w (φ x)).comp (fderiv ℝ φ x)) :=
  ((A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w).congr_ae
    (chartValueL_ae_eq_coord_toSection h w i)).comp_contDiffOn_diffeo hφ hdet hmaps

/-- **The `Lᵖ` bound on the weak derivative of a chart reading along a `C¹` map.** Let `U` be an
open subset of a compact set `K`, and let `φ` be `C¹` on an open neighbourhood of `K`, with
invertible derivative on `K`, injective on `U` and mapping `U` into the image of chart `i`. Then
the `Lᵖ` norm over `U` of `x ↦ D(φ x) ∘ Dφ(x)`, where `D` is the weak derivative of the chart data
of `w ∈ W^{1,p}(V)` in chart `i`, is at most `C ‖w‖`, with `C` independent of `w`. -/
theorem exists_eLpNorm_chartDerivL_comp_le (i : Fin A.n) {K : Set E} (hK : IsCompact K)
    {U : Opens E} (hUK : (U : Set E) ⊆ K) {W : Set E} (hW : IsOpen W) (hKW : K ⊆ W)
    {φ : E → E} (hφ : ContDiffOn ℝ 1 φ W) (hdet : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0)
    (hinj : InjOn φ U) (hmaps : MapsTo φ U (A.image i)) :
    ∃ C : ℝ≥0, ∀ w : SobolevSection A μ p 1,
      eLpNorm (fun x ↦ (A.sectionChartData.chartDerivL μ p i w (φ x)).comp (fderiv ℝ φ x)) p
        (μ.restrict U) ≤ C * ‖w‖ₑ := by
  have hcont : ContinuousOn (fderiv ℝ φ) K :=
    (hφ.continuousOn_fderiv_of_isOpen hW le_rfl).mono hKW
  -- `Dφ` is bounded above and its Jacobian is bounded below on `K`.
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hcont
  obtain ⟨c, hc, hdetc⟩ := hK.exists_forall_le'
    (ContinuousLinearMap.continuous_det.comp_continuousOn hcont).abs
    fun x hx ↦ abs_pos.2 (hdet x hx)
  have hdiff : DifferentiableOn ℝ φ U := (hφ.differentiableOn one_ne_zero).mono (hUK.trans hKW)
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn μ U.isOpen hdiff hinj hmaps hc
    fun x hx ↦ hdetc x (hUK hx)
  rw [← A.sectionChartData_image] at hmap
  set κ : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal
  have hκ : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  refine ⟨L.toNNReal * κ.toNNReal * ‖A.sectionChartData.chartDerivL μ p i‖₊, fun w ↦ ?_⟩
  set D := A.sectionChartData.chartDerivL μ p i w
  have hφm : AEMeasurable φ (μ.restrict U) :=
    hdiff.continuousOn.aemeasurable U.isOpen.measurableSet
  have hmeas : AEStronglyMeasurable (fun x ↦ (D (φ x)).comp (fderiv ℝ φ x)) (μ.restrict U) :=
    (ContinuousLinearMap.compL ℝ E E F).aestronglyMeasurable_comp₂
      ((Lp.aestronglyMeasurable D).comp_aemeasurable_of_map_absolutelyContinuous hφm
        (Measure.absolutelyContinuous_of_le_smul hmap))
      ((hcont.mono hUK).aestronglyMeasurable U.isOpen.measurableSet)
  have hpt : ∀ᵐ x ∂μ.restrict U,
      ‖(D (φ x)).comp (fderiv ℝ φ x)‖₊ ≤ L.toNNReal * ‖(D ∘ φ) x‖₊ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [← NNReal.coe_le_coe]
    push_cast
    calc ‖(D (φ x)).comp (fderiv ℝ φ x)‖ ≤ ‖D (φ x)‖ * ‖fderiv ℝ φ x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖D (φ x)‖ * max L 0 :=
          mul_le_mul_of_nonneg_left ((hL x (hUK hx)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max L 0 * ‖(D ∘ φ) x‖ := mul_comm _ _
  calc eLpNorm (fun x ↦ (D (φ x)).comp (fderiv ℝ φ x)) p (μ.restrict U)
      ≤ L.toNNReal • eLpNorm (D ∘ φ) p (μ.restrict U) :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas hpt p
    _ ≤ L.toNNReal * (κ * eLpNorm D p (μ.restrict (A.sectionChartData.image i))) := by
        rw [ENNReal.smul_def, smul_eq_mul]
        gcongr
        exact eLpNorm_comp_le_of_map_le_smul hφm hmap p
    _ = L.toNNReal * (κ * ‖D‖ₑ) := by rw [Lp.eNorm_def]
    _ ≤ L.toNNReal * (κ * (‖A.sectionChartData.chartDerivL μ p i‖ₑ * ‖w‖ₑ)) := by
        gcongr
        exact (A.sectionChartData.chartDerivL μ p i).le_opENorm _
    _ = (L.toNNReal * κ.toNNReal * ‖A.sectionChartData.chartDerivL μ p i‖₊ : ℝ≥0) * ‖w‖ₑ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal hκ, eNorm_eq_nnNorm]
        ring

/-- **Chart readings of `W^{1,p}` sections on a closed ball.** Let `n < p`, where `n` is the
dimension of `E`. Let `φ` be `C¹` with invertible derivative and injective on an open set
containing the closed ball `closedBall x₀ ρ`, and map that ball into the image of chart `i`. There
is a constant `C` such that for every `w ∈ W^{1,p}(V)` the reading
`v = fun x ↦ A.coord i (toSection w) (φ x)` of its continuous representative is continuous on the
closed ball, has on the open ball the weak derivative `x ↦ D(φ x) ∘ Dφ(x)`, where `D` is the weak
derivative of the chart data of `w` in chart `i`, which lies in `Lᵖ` there with norm at most
`C ‖w‖`, and satisfies `‖v x‖ ≤ C ‖w‖` on the closed ball. -/
theorem exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball [IsManifold 𝓘(ℝ, E) 1 M]
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (i : Fin A.n) {x₀ : E} {ρ : ℝ} {W : Set E} (hW : IsOpen W)
    (hBW : closedBall x₀ ρ ⊆ W) {φ : E → E} (hφ : ContDiffOn ℝ 1 φ W)
    (hdet : ∀ x ∈ W, (fderiv ℝ φ x).det ≠ 0) (hinj : InjOn φ W)
    (hmaps : MapsTo φ (closedBall x₀ ρ) (A.image i)) :
    ∃ C : ℝ≥0, ∀ w : SobolevSection A μ p 1,
      ContinuousOn (fun x ↦ A.coord i (toSection w) (φ x)) (closedBall x₀ ρ) ∧
      HasWeakFDerivOn μ ⟨ball x₀ ρ, isOpen_ball⟩ (fun x ↦ A.coord i (toSection w) (φ x))
        (fun x ↦ (A.sectionChartData.chartDerivL μ p i w (φ x)).comp (fderiv ℝ φ x)) ∧
      MemLp (fun x ↦ (A.sectionChartData.chartDerivL μ p i w (φ x)).comp (fderiv ℝ φ x)) p
        (μ.restrict (ball x₀ ρ)) ∧
      eLpNorm (fun x ↦ (A.sectionChartData.chartDerivL μ p i w (φ x)).comp (fderiv ℝ φ x)) p
        (μ.restrict (ball x₀ ρ)) ≤ C * ‖w‖ₑ ∧
      ∀ x ∈ closedBall x₀ ρ, ‖A.coord i (toSection w) (φ x)‖ ≤ C * ‖w‖ := by
  have h : HasContinuousRepresentatives A μ p 1 := .of_finrank_lt hp
  let B : Opens E := ⟨ball x₀ ρ, isOpen_ball⟩
  have hBB : (B : Set E) ⊆ closedBall x₀ ρ := ball_subset_closedBall
  have hφB : ContinuousOn φ (closedBall x₀ ρ) := hφ.continuousOn.mono hBW
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartDerivL_comp_le (μ := μ) (p := p) i
    (isCompact_closedBall x₀ ρ) hBB hW hBW hφ (fun x hx ↦ hdet x (hBW hx))
    (hinj.mono (hBB.trans hBW)) (hmaps.mono_left hBB)
  obtain ⟨C₂, hC₂⟩ := exists_norm_coord_toSection_le h i
    ((isCompact_closedBall x₀ ρ).image_of_continuousOn hφB) hmaps.image_subset
  refine ⟨max C₁ C₂, fun w ↦ ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩⟩
  · exact (A.continuousOn_coord (continuous_toSection h w) i).comp hφB hmaps
  · exact hasWeakFDerivOn_coord_toSection_comp h w i (hφ.mono (hBB.trans hBW))
      (fun x hx ↦ hdet x (hBW (hBB hx))) (hmaps.mono_left hBB)
  · exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
      ((hC₁ w).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))
  · exact (hC₁ w).trans (by gcongr; exact le_max_left _ _)
  · exact (hC₂ w _ (mem_image_of_mem φ hx)).trans
      (by gcongr; exact_mod_cast le_max_right C₁ C₂)

end SobolevSection

end TauCeti

end
