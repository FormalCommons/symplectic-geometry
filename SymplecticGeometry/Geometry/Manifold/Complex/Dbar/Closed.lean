/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartReading
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# The weak `∂̄` operators are closed

On a complex manifold with a continuous Riemannian metric, for an open set `Ω` and weights
continuous on `Ω`, the weak `∂̄` operators `SymplecticGeometry.weakDbar` and
`SymplecticGeometry.weakDbarOne` of `Geometry/Manifold/Complex/Dbar/Weak.lean` are closed
operators (`LinearPMap.IsClosed`).

A pair lies in the graph of either operator when its chart readings are locally integrable on the
chart images of `Ω` and satisfy the weak equations against test functions
(`SymplecticGeometry.mem_graph_weakDbar_iff`, `SymplecticGeometry.mem_graph_weakDbarOne_iff`).
The local integrability holds for every class, and each integral in a weak equation is a
Lipschitz function of the class
(`SymplecticGeometry.exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul`,
`ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul`), both from
`Geometry/Manifold/WeightedL2/ChartReading.lean`. So each weak equation defines a closed subset
of the product, and the closure of the graph stays in the graph.

## Main results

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
  refine ⟨locallyIntegrableOn_comp_extChartAt_symm_of_memLp one_le_two (Lp.memLp p.1) hΩ hψ₁ x
    (Module.finBasis ℝ E).addHaar,
    p.2.val.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₂ x ![v]
      (Module.finBasis ℝ E).addHaar,
    fun θ hθ hθc hθD ↦ ?_⟩
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  -- Both sides of the weak equation are Lipschitz, hence continuous, in the class.
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul (p := 2) hΩ hψ₁ x
    (Module.finBasis ℝ E).addHaar (hθ₁.continuous_conjWirtingerDeriv_apply v)
    (hθc.conjWirtingerDeriv_apply v) ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans hθD)
  obtain ⟨K₂, hK₂⟩ :=
    ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₂ x
      (Module.finBasis ℝ E).addHaar ![v] hθ.continuous hθc hθD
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
      (Module.finBasis ℝ E).addHaar
  refine ⟨hA p.1 v, p.2.val.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₃ x ![v, w]
    (Module.finBasis ℝ E).addHaar, fun θ hθ hθc hθD ↦ ?_⟩
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  -- Each integral in the weak equation is Lipschitz, hence continuous, in the class.
  have hL (v w : E) :=
    ((ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₂ x
      (Module.finBasis ℝ E).addHaar ![w] (hθ₁.continuous_conjWirtingerDeriv_apply v)
      (hθc.conjWirtingerDeriv_apply v)
      ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans hθD)).choose_spec.continuous.comp
      (continuous_subtypeVal (p := (· ∈ ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂))))).comp
      (continuous_fst (Y := ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)))
  obtain ⟨K, hK⟩ :=
    ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₃ x
      (Module.finBasis ℝ E).addHaar ![v, w] hθ.continuous hθc hθD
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
