/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The weak `∂̄` operators are closed

On a complex manifold with a continuous Riemannian metric, for an open set `Ω` and weights
continuous on `Ω`, the weak `∂̄` operators `SymplecticGeometry.weakDbar` and
`SymplecticGeometry.weakDbarOne` of `Geometry/Manifold/Complex/Dbar/Weak.lean` are closed
operators (`LinearPMap.IsClosed`).

A pair lies in the graph of either operator when its chart readings are locally integrable on the
chart images of `Ω` and satisfy the weak equations against test functions
(`SymplecticGeometry.mem_graph_weakDbar_iff`, `SymplecticGeometry.mem_graph_weakDbarOne_iff`).
The local integrability holds for every class. Paired with a continuous function of compact
support in the chart image of `Ω`, the readings of weighted functions and forms integrate to
Lipschitz functions of the class
(`SymplecticGeometry.exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul`,
`ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul`),
by `MeasureTheory.lipschitzWith_setIntegral_smul`. Their inputs are bounds on compact sets of the
coordinate `L¹` distance between the readings of two classes by a constant multiple of the
distance of the classes
(`SymplecticGeometry.exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub`,
`ComplexL2Form.exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub`),
which follow from the comparison of measures and the `L¹` norm bounds of `Weak.lean`. So each
weak equation defines a closed subset of the product, and the closure of the graph stays
in the graph.

The readings `TauCeti.RoughForm.coordFrameReading` and `TauCeti.RoughForm.coordFrameReading₂` of
a class of square-integrable `1`- or `2`-forms, on a finite family of vectors of the model, are
locally integrable on the chart image of `Ω` for any Haar measure
(`ComplexL2Form.locallyIntegrableOn_coordFrameReading`,
`ComplexL2Form.locallyIntegrableOn_coordFrameReading₂`), since each entry is a value of the
pullback that `ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm` of `Weak.lean`
controls.

## Main results

* `SymplecticGeometry.exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub`,
  `ComplexL2Form.exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub`:
  `L¹` distances of chart readings on compact sets are bounded by the weighted distance.
* `SymplecticGeometry.exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul`,
  `ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul`:
  pairings of chart readings with test functions are Lipschitz in the class.
* `ComplexL2Form.locallyIntegrableOn_coordFrameReading`,
  `ComplexL2Form.locallyIntegrableOn_coordFrameReading₂`: the readings of square-integrable
  forms on a family of vectors are locally integrable on the chart image of `Ω`.
* `SymplecticGeometry.isClosed_weakDbar`, `SymplecticGeometry.isClosed_weakDbarOne`: the weak
  operators are closed.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

section ChartReadings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {k : ℕ}

/-- On a compact subset `K` of the chart image of an open set `Ω`, the coordinate integral of
`‖u - u'‖` read in the preferred chart at `x` is at most a constant multiple, independent of `u`
and `u'`, of the distance between `u` and `u'` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`. -/
theorem exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub {F : Type*}
    [NormedAddCommGroup F] [LindelofSpace M] {K : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ u u' : Lp F p (weightedRestrict (riemannianVolume I M) Ω ψ),
      ∫ y in K, ‖u ((extChartAt I x).symm y) - u' ((extChartAt I x).symm y)‖
          ∂(Module.finBasis ℝ E).addHaar ≤ C * ‖u - u'‖ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (F := F) (p := p)
    Fact.out hΩ hψ x hK hKD
  refine ⟨C.toReal, fun u u' ↦ ?_⟩
  have hi := integrableOn_comp_extChartAt_symm_of_memLp Fact.out
    ((Lp.memLp u).sub (Lp.memLp u')) hΩ hψ x hK hKD
  rw [← dist_eq_norm, Lp.dist_def, ← ENNReal.toReal_mul]
  calc _ = (eLpNorm (fun y ↦ (⇑u - ⇑u') ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K)).toReal :=
        (integral_norm_eq_lintegral_eNorm hi.1).trans
          (congrArg _ (eLpNorm_one_eq_lintegral_eNorm hi.1).symm)
    _ ≤ _ := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hC (by rw [← Lp.edist_def]; exact edist_ne_top u u'))
          (hle _ ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable u')))

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, the integral over `D` of the reading of `u` times `g` is
Lipschitz in `u` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`. -/
theorem exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul [LindelofSpace M] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) {g : E → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K fun u : Lp ℂ p (weightedRestrict (riemannianVolume I M) Ω ψ) ↦
      ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
        u ((extChartAt I x).symm y) * g y ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub (F := ℂ)
    (p := p) hΩ hψ x hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * C).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun u y ↦ u ((extChartAt I x).symm y))
    (fun u ↦ locallyIntegrableOn_comp_extChartAt_symm_of_memLp Fact.out (Lp.memLp u) hΩ hψ x)
    hg.continuousOn hgc hgD hB hC

namespace ComplexL2Form

variable [SecondCountableTopology M]

/-- For a weight `ψ` continuous on an open set `Ω` and a compact subset `K` of the chart image of
`Ω` in the preferred chart at `x`, the coordinate integral over `K` of the distance between the
readings of two classes `f` and `g` of square-integrable forms for the weighted measure, evaluated
on `v`, is at most `C ∏ ‖vᵢ‖ ‖f - g‖`, for a constant `C` independent of `f`, `g` and `v`. -/
theorem exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ (f g : ComplexL2Form I M k (weightedRestrict (riemannianVolume I M) Ω ψ))
      (v : Fin k → E),
      ∫ y in K, ‖mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v -
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (g p)) y v‖
          ∂(Module.finBasis ℝ E).addHaar ≤ C * (∏ i, ‖v i‖) * ‖f - g‖ := by
  set ν := weightedRestrict (riemannianVolume I M) Ω ψ
  obtain ⟨C₁, hC₁⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  obtain ⟨C₂, hC₂, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (F := ℝ)
    (p := 2) one_le_two hΩ hψ x hK hKD
  refine ⟨C₁ * C₂.toReal, fun f g v ↦ ?_⟩
  -- The pointwise distance of the representatives, a real function in `L²(ν)`.
  set h : M → ℝ := fun p ↦ ‖f p - g p‖
  have hh : MemLp h 2 ν := memLp_norm_sub f.aestronglyMeasurableSection f.memLp_norm
    g.aestronglyMeasurableSection g.memLp_norm
  have hhn : eLpNorm h 2 ν = eLpNorm (fun p ↦ ‖(f - g) p‖) 2 ν :=
    eLpNorm_congr_ae (by filter_upwards [LpSection.coeFn_sub f g] with p hp; rw [hp])
  have hi := integrableOn_comp_extChartAt_symm_of_memLp one_le_two hh hΩ hψ x hK hKD
  calc _ ≤ ∫ y in K, C₁ * (∏ i, ‖v i‖) * ‖h ((extChartAt I x).symm y)‖
          ∂(Module.finBasis ℝ E).addHaar := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hi.norm.const_mul _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        refine (congrArg norm ((congrArg₂ (· - ·) (mpullbackWithin_apply _ _ _ y v)
          (mpullbackWithin_apply _ _ _ y v)).trans ?_)).trans_le
            ((hC₁ y hy (f _ - g _) v).trans_eq ?_)
        · rw [map_sub, ContinuousAlternatingMap.sub_apply]
        · rw [norm_norm]
          ring
    _ = C₁ * (∏ i, ‖v i‖) * (eLpNorm (fun y ↦ h ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K)).toReal := by
        rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hi.1,
          eLpNorm_one_eq_lintegral_eNorm hi.1]
    _ ≤ C₁ * (∏ i, ‖v i‖) * (C₂ * eLpNorm h 2 ν).toReal := by
        gcongr
        · exact ENNReal.mul_ne_top hC₂ hh.eLpNorm_ne_top
        · exact hle h hh.aestronglyMeasurable
    _ = _ := by
        rw [ENNReal.toReal_mul, hhn, ← LpSection.norm_def]
        ring

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, and vectors `v`, the integral over `D` of the reading of
`f` on `v` times `g` is Lipschitz in the class `f` of square-integrable forms for the weighted
measure on `Ω`. -/
theorem exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (v : Fin k → E) {g : E → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K
      fun f : ComplexL2Form I M k (weightedRestrict (riemannianVolume I M) Ω ψ) ↦
        ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v * g y
          ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC⟩ := exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub
    (k := k) hΩ hψ x hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * (C * ∏ i, ‖v i‖)).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun f y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
      (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
    (fun f ↦ f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x v)
    hg.continuousOn hgc hgD hB fun f f' ↦ hC f f' v

/-- For a weight `ψ` continuous on an open set `Ω`, the readings
`RoughForm.coordFrameReading b x` in the chart at `x` of (a representative of) a class `f` of
square-integrable `1`-forms for the weighted measure are locally integrable, for any Haar measure,
on the chart image of `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M 1 (weightedRestrict (riemannianVolume I M) Ω ψ)) {ι : Type*}
    [Fintype ι] (b : ι → E) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading b x
        fun p ↦ (WithHermitianGram.toWithHermitianGram I M 1 p).symm (f p))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun k ↦ ?_
  simp only [RoughForm.coordFrameReading_apply_eq_mpullbackWithin]
  exact (f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x
    ![b k]).integrableOn_compact_subset hKS hK

/-- For a weight `ψ` continuous on an open set `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` in the chart at `x` of (a representative of) a class `h` of
square-integrable `2`-forms for the weighted measure are locally integrable, for any Haar measure,
on the chart image of `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading₂ (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (h : ComplexL2Form I M 2 (weightedRestrict (riemannianVolume I M) Ω ψ)) {ι : Type*}
    [Fintype ι] (b : ι → E) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading₂ b x
        fun p ↦ (WithHermitianGram.toWithHermitianGram I M 2 p).symm (h p))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun i ↦ Integrable.of_eval fun l ↦ ?_
  simp only [RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin]
  exact (h.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x
    ![b i, b l]).integrableOn_compact_subset hKS hK

end ComplexL2Form

end ChartReadings

section WeakDbar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- For `Ω` open and weights continuous on `Ω`, the weak `∂̄` on functions is a closed
operator. -/
theorem isClosed_weakDbar (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω) :
    (weakDbar E Ω ψ₁ ψ₂).IsClosed := by
  have hm₁ := hψ₁.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hm₂ := hψ₂.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  rw [SetLike.mem_coe, mem_graph_weakDbar_iff hΩ hm₁ hm₂, hasWeakDbarOn_def]
  intro x v
  refine ⟨locallyIntegrableOn_comp_extChartAt_symm_of_memLp one_le_two (Lp.memLp p.1) hΩ hψ₁ x,
    p.2.val.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₂ x ![v],
    fun θ hθ hθc hθD ↦ ?_⟩
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  -- Both sides of the weak equation are Lipschitz, hence continuous, in the class.
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul (p := 2) hΩ hψ₁ x
    (hθ₁.continuous_conjWirtingerDeriv_apply v) (hθc.conjWirtingerDeriv_apply v)
    ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans hθD)
  obtain ⟨K₂, hK₂⟩ :=
    ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₂ x
      ![v] hθ.continuous hθc hθD
  have hc := (hK₁.continuous.comp continuous_fst).add
    ((hK₂.continuous.comp (continuous_subtypeVal (p := (· ∈ ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂))))).comp continuous_snd)
  refine eq_neg_of_add_eq_zero_left (closure_minimal (fun q hq ↦ ?_)
    (isClosed_eq hc continuous_const) hp)
  rw [SetLike.mem_coe, mem_graph_weakDbar_iff hΩ hm₁ hm₂, hasWeakDbarOn_def] at hq
  simp only [mem_ofPred_eq, Pi.add_apply, Function.comp_apply]
  exact add_eq_zero_iff_eq_neg.2 ((hq x v).2.2 θ hθ hθc hθD)

/-- For `Ω` open and weights continuous on `Ω`, the weak `∂̄` on `(0,1)`-forms is a closed
operator. -/
theorem isClosed_weakDbarOne (hΩ : IsOpen Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω) : (weakDbarOne E Ω ψ₂ ψ₃).IsClosed := by
  have hm₂ := hψ₂.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hm₃ := hψ₃.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  rw [SetLike.mem_coe, mem_graph_weakDbarOne_iff hΩ hm₂ hm₃, hasWeakDbarOneOn_def]
  intro x v w
  have hA (f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)) (v : E) :=
    f.val.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₂ x ![v]
  refine ⟨hA p.1 v, p.2.val.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₃ x ![v, w],
    fun θ hθ hθc hθD ↦ ?_⟩
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  -- Each integral in the weak equation is Lipschitz, hence continuous, in the class.
  have hL (v w : E) :=
    ((ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₂ x
      ![w] (hθ₁.continuous_conjWirtingerDeriv_apply v) (hθc.conjWirtingerDeriv_apply v)
      ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans hθD)).choose_spec.continuous.comp
      (continuous_subtypeVal (p := (· ∈ ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂))))).comp
      (continuous_fst (Y := ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)))
  obtain ⟨K, hK⟩ :=
    ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₃ x
      ![v, w] hθ.continuous hθc hθD
  have hc := ((hL v w).sub (hL w v)).add
    ((hK.continuous.comp (continuous_subtypeVal (p := (· ∈ ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃))))).comp continuous_snd)
  refine (integral_sub ((hA p.1 w).integrable_mul_conjWirtingerDeriv hθ₁ hθc hθD v)
    ((hA p.1 v).integrable_mul_conjWirtingerDeriv hθ₁ hθc hθD w)).trans
      (eq_neg_of_add_eq_zero_left (closure_minimal (fun q hq ↦ ?_)
        (isClosed_eq hc continuous_const) hp))
  rw [SetLike.mem_coe, mem_graph_weakDbarOne_iff hΩ hm₂ hm₃, hasWeakDbarOneOn_def] at hq
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  exact add_eq_zero_iff_eq_neg.2 <|
    (integral_sub ((hA q.1 w).integrable_mul_conjWirtingerDeriv hθ₁ hθc hθD v)
      ((hA q.1 v).integrable_mul_conjWirtingerDeriv hθ₁ hθc hθD w)).symm.trans
      ((hq x v w).2.2 θ hθ hθc hθD)

end WeakDbar

end SymplecticGeometry

end
