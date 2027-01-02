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
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.Convex
import SymplecticGeometry.MeasureTheory.Measure.WeightedRestrict
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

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
of the product, and the closure of the graph stays in the graph. The same argument, for a fixed
right-hand side `f` and test functions supported in the chart images of a subset of `Ω`, shows
that the solutions of `∂̄u = f` form a closed subset of the weighted `L²` space; they form a
convex set by the linearity of the weak equation. Hence, for open sets `Ω_0 ⊆ Ω_1 ⊆ ⋯` in `Ω`,
the classes of norm at most `R` that solve `∂̄u = f` on `Ω_m` form a decreasing sequence of
closed bounded convex sets; when each is nonempty they have a common point
(`TauCeti.nonempty_iInter_of_antitone_isClosed_convex`), a solution on the union
(`SymplecticGeometry.hasWeakDbarOn_iUnion`). This takes the place of the weak limit of a
subsequence in Hörmander's existence argument.

The same intersection argument, with a fixed set and varying weights, passes to the limit of a
decreasing sequence of weights `φ 0 ≥ φ 1 ≥ ⋯`. In the weighted `L²` space of weight `φ 0`, the
classes that solve `∂̄u = f` with `∫_Ω |u|² e^{-φ m} ≤ K` form, for each `m`, a closed bounded
convex set: the integral, taken against the weighted measure of weight `φ m`, which has the same
null sets, has closed convex sublevel sets by Tau Ceti's
`TauCeti.lowerSemicontinuous_lintegral_ofReal_comp_Lp` and
`TauCeti.convex_setOf_lintegral_ofReal_comp_Lp_le`. These sets decrease, so they have a common
point, and monotone convergence gives the bound for the supremum of the `e^{-φ m}`. The proof
adapts that of `SymplecticGeometry.exists_norm_le_hasWeakDbarOn_iUnion`. It takes the place of
Hörmander's passage to the limit of the weights by a weakly convergent subsequence (§5.2).

## Main results

* `SymplecticGeometry.isClosed_weakDbar`, `SymplecticGeometry.isClosed_weakDbarOne`: the weak
  operators are closed.
* `SymplecticGeometry.isClosed_setOfPred_hasWeakDbarOn`,
  `SymplecticGeometry.convex_setOfPred_hasWeakDbarOn`: the classes in the weighted `L²` space on
  `Ω` that solve `∂̄u = f` weakly on a subset `Ω'` of `Ω` form a closed set, which is convex
  when `Ω'` is open.
* `SymplecticGeometry.exists_norm_le_hasWeakDbarOn_iUnion`: bounded solutions on increasing open
  subsets of `Ω` give one, with the same bound, on their union.
* `SymplecticGeometry.exists_hasWeakDbarOn_lintegral_iSup_le`: solutions with a common bound
  for a decreasing sequence of weights give one with that bound for the limit weight.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV and §5.2.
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
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂))))).comp continuous_snd)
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
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)) (v : E) :=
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
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂))))).comp
      (continuous_fst (Y := ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃)))
  obtain ⟨K, hK⟩ :=
    ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul hΩ hψ₃ x
      (Module.finBasis ℝ E).addHaar ![v, w] hθ.continuous hθc hθD
  have hc := ((hL v w).sub (hL w v)).add
    ((hK.continuous.comp (continuous_subtypeVal (p := (· ∈ ComplexL2Form.ofType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃))))).comp continuous_snd)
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

/-- For `Ω` open, `ψ` continuous on `Ω` and `Ω' ⊆ Ω`, the classes in the weighted `L²` space on
`Ω` that solve the weak equation `∂̄u = f` on `Ω'` form a closed set. -/
theorem isClosed_setOfPred_hasWeakDbarOn (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContinuousOn ψ Ω)
    {Ω' : Set M} (hΩ' : Ω' ⊆ Ω) (f : RoughForm 𝓘(ℝ, E) M ℂ 1) :
    IsClosed {u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) |
      HasWeakDbarOn Ω' u f} := by
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨u, hu⟩
  rw [mem_ofPred_eq, hasWeakDbarOn_def] at hq ⊢
  intro x v
  have hD := inter_subset_inter_right (extChartAt 𝓘(ℝ, E) x).target
    (preimage_mono (f := (extChartAt 𝓘(ℝ, E) x).symm) hΩ')
  refine ⟨(locallyIntegrableOn_comp_extChartAt_symm_of_memLp one_le_two (Lp.memLp u) hΩ hψ x
    (Module.finBasis ℝ E).addHaar).mono_set hD, (hq x v).2.1, fun θ hθ hθc hθD ↦ ?_⟩
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  -- The left side of the weak equation, read on the chart image of `Ω`, is Lipschitz, hence
  -- continuous, in the class.
  obtain ⟨K, hK⟩ := exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul (p := 2) hΩ hψ x
    (Module.finBasis ℝ E).addHaar (hθ₁.continuous_conjWirtingerDeriv_apply v)
    (hθc.conjWirtingerDeriv_apply v)
    ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans (hθD.trans hD))
  refine (setIntegral_mul_conjWirtingerDeriv_eq_neg_iff hθD v).2
    ((setIntegral_mul_conjWirtingerDeriv_eq_neg_iff (hθD.trans hD) v).1
      (closure_minimal (fun w hw ↦ ?_) (isClosed_eq hK.continuous continuous_const) hu))
  exact (setIntegral_mul_conjWirtingerDeriv_eq_neg_iff (hθD.trans hD) v).2
    ((setIntegral_mul_conjWirtingerDeriv_eq_neg_iff hθD v).1
      ((hasWeakDbarOn_def.1 hw x v).2.2 θ hθ hθc hθD))

/-- For an open set `Ω' ⊆ Ω` and `ψ` almost everywhere measurable on `Ω`, the classes in the
weighted `L²` space on `Ω` that solve the weak equation `∂̄u = f` on `Ω'` form a convex set. -/
theorem convex_setOfPred_hasWeakDbarOn {ψ : M → ℝ}
    (hψ : AEMeasurable ψ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {Ω' : Set M}
    (hΩ'o : IsOpen Ω') (hΩ' : Ω' ⊆ Ω) (f : RoughForm 𝓘(ℝ, E) M ℂ 1) :
    Convex ℝ {u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) |
      HasWeakDbarOn Ω' u f} := by
  intro u hu w hw a b _ _ hab
  rw [mem_ofPred_eq] at hu hw ⊢
  refine ((hu.const_smul (a : ℂ)).add (hw.const_smul (b : ℂ))).congr_ae hΩ'o ?_
    (ae_of_all _ fun p ↦ ?_)
  · refine ae_restrict_of_ae_restrict_of_subset hΩ' ((ae_weightedRestrict_iff hψ).1 ?_)
    filter_upwards [Lp.coeFn_add (a • u) (b • w), Lp.coeFn_smul a u, Lp.coeFn_smul b w]
      with p h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    simp [Complex.real_smul]
  · ext v
    simp only [Pi.add_apply, Pi.smul_apply, add_apply,
      smul_apply, smul_eq_mul, ← add_mul, ← Complex.ofReal_add, hab,
      Complex.ofReal_one, one_mul]

/-- **Solutions on increasing open sets with a common bound.** Let `Ω` be open, `ψ` continuous
on `Ω`, and `Ω' 0 ⊆ Ω' 1 ⊆ ⋯` open subsets of `Ω`. If for every `m` some class of norm at most
`R` in the weighted `L²` space of weight `ψ` on `Ω` solves `∂̄u = f` weakly on `Ω' m`, then some
class of norm at most `R` solves it on `⋃ m, Ω' m`. -/
theorem exists_norm_le_hasWeakDbarOn_iUnion (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContinuousOn ψ Ω) {Ω' : ℕ → Set M} (hmono : Monotone Ω') (ho : ∀ m, IsOpen (Ω' m))
    (hsub : ∀ m, Ω' m ⊆ Ω) (f : RoughForm 𝓘(ℝ, E) M ℂ 1) {R : ℝ}
    (h : ∀ m, ∃ v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ),
      ‖v‖ ≤ R ∧ HasWeakDbarOn (Ω' m) v f) :
    ∃ v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ),
      ‖v‖ ≤ R ∧ HasWeakDbarOn (⋃ m, Ω' m) v f := by
  -- The bounded solution sets on the `Ω' m` are nested, closed and convex, so they meet.
  let : InnerProductSpace ℝ (Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)) :=
    InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨v, hv⟩ := nonempty_iInter_of_antitone_isClosed_convex
    (K := fun m ↦ Metric.closedBall 0 R ∩
      {v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) | HasWeakDbarOn (Ω' m) v f})
    (fun m m' hm ↦ inter_subset_inter_right _ fun v hv ↦ HasWeakDbarOn.mono hv (hmono hm))
    (fun m ↦ (h m).imp fun v hv ↦ ⟨mem_closedBall_zero_iff.2 hv.1, hv.2⟩)
    (fun m ↦ Metric.isClosed_closedBall.inter
      (isClosed_setOfPred_hasWeakDbarOn hΩ hψ (hsub m) f))
    (fun m ↦ (convex_closedBall _ _).inter
      (convex_setOfPred_hasWeakDbarOn (hψ.aemeasurable hΩ.measurableSet) (ho m) (hsub m) f))
    (Metric.isBounded_closedBall.subset inter_subset_left)
  have hvm (m : ℕ) := mem_iInter.1 hv m
  exact ⟨v, mem_closedBall_zero_iff.1 (hvm 0).1,
    hasWeakDbarOn_iUnion hmono.directed_le ho fun m ↦ (hvm m).2⟩

/-- **Solutions for a decreasing sequence of weights.** Let `Ω` be open and `φ m` weights
continuous on `Ω` with `φ 0 ≥ φ 1 ≥ ⋯` on `Ω`. If for every `m` some function `u`, almost
everywhere strongly measurable on `Ω`, solves `∂̄u = f` weakly on `Ω` with
`∫_Ω |u|² e^{-φ m} ≤ K`, then some `u`, almost everywhere strongly measurable on `Ω`, solves it
with `∫_Ω |u|² sup_m e^{-φ m} ≤ K`, hence with
`∫_Ω |u|² e^{-φ m} ≤ K` for every `m`. The integrals are lower Lebesgue integrals, and `K` may
be `∞`. -/
theorem exists_hasWeakDbarOn_lintegral_iSup_le (hΩ : IsOpen Ω) {φ : ℕ → M → ℝ}
    (hφ : ∀ m, ContinuousOn (φ m) Ω) (hanti : ∀ x ∈ Ω, Antitone fun m ↦ φ m x)
    (f : RoughForm 𝓘(ℝ, E) M ℂ 1) {K : ℝ≥0∞}
    (h : ∀ m, ∃ u : M → ℂ, AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) ∧
      HasWeakDbarOn Ω u f ∧ ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m x))
        ∂riemannianVolume 𝓘(ℝ, E) M ≤ K) :
    ∃ u : M → ℂ, AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) ∧
      HasWeakDbarOn Ω u f ∧ ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ⨆ m, ENNReal.ofReal (Real.exp (-φ m x))
        ∂riemannianVolume 𝓘(ℝ, E) M ≤ K := by
  set μ := riemannianVolume 𝓘(ℝ, E) M
  have hφm (m : ℕ) : AEMeasurable (φ m) (μ.restrict Ω) := (hφ m).aemeasurable hΩ.measurableSet
  -- The weighted integral for the weight `φ m`, as an integral against the weighted measure.
  have hI (m : ℕ) (g : M → ℂ) : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ.weightedRestrict Ω (φ m) =
      ∫⁻ x in Ω, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m x)) ∂μ := by
    rw [lintegral_weightedRestrict (hφm m)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
  -- The factors `e^{-φ m}` increase with `m` on `Ω`.
  have hexp (x : M) (hx : x ∈ Ω) : Monotone fun m ↦ ENNReal.ofReal (Real.exp (-φ m x)) :=
    fun _ _ hm ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hanti x hx hm)))
  have hle {m m' : ℕ} (hm : m ≤ m') (g : M → ℂ) :
      ∫⁻ x in Ω, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m x)) ∂μ ≤
        ∫⁻ x in Ω, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m' x)) ∂μ :=
    setLIntegral_mono' hΩ.measurableSet fun x hx ↦ mul_le_mul_right (hexp x hx hm) _
  -- If `K = ∞`, a solution for the weight `φ 0` does.
  by_cases hK : K = (∞ : ℝ≥0∞)
  · obtain ⟨u, hum, hu, -⟩ := h 0
    exact ⟨u, hum, hu, hK ▸ le_top⟩
  -- Otherwise the solutions with the bound for `φ m`, in the weighted `L²` space of weight
  -- `φ 0`, are nested, closed, convex and bounded, so they meet.
  let : InnerProductSpace ℝ (Lp ℂ 2 (μ.weightedRestrict Ω (φ 0))) :=
    InnerProductSpace.rclikeToReal ℂ _
  have hac (m : ℕ) : μ.weightedRestrict Ω (φ m) ≪ μ.weightedRestrict Ω (φ 0) :=
    weightedRestrict_absolutelyContinuous.trans (absolutelyContinuous_weightedRestrict (hφm 0))
  have hsq : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
  set S : ℕ → Set (Lp ℂ 2 (μ.weightedRestrict Ω (φ 0))) := fun m ↦
    {v | ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) ∂μ.weightedRestrict Ω (φ m) ≤ K} ∩
      {v | HasWeakDbarOn Ω v f}
  have hS (m : ℕ) (v : Lp ℂ 2 (μ.weightedRestrict Ω (φ 0))) : v ∈ S m ↔
      ∫⁻ x in Ω, ‖v x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m x)) ∂μ ≤ K ∧
        HasWeakDbarOn Ω v f := by
    simp only [S, mem_inter_iff, mem_ofPred_eq, hI]
  -- For each `m`, the class of a solution for the weight `φ m`.
  have hne (m : ℕ) : (S m).Nonempty := by
    obtain ⟨u, hum, hu, hub⟩ := h m
    have hu0 := (hle (Nat.zero_le m) u).trans hub
    have hmem : MemLp u 2 (μ.weightedRestrict Ω (φ 0)) :=
      (memLp_two_and_eLpNorm_le_of_lintegral_sq_le
        (hum.mono_ac weightedRestrict_absolutelyContinuous) (Real.sqrt_nonneg K.toReal)
        (by rwa [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK, hI])).1
    have hv := (ae_weightedRestrict_iff (hφm 0)).1 hmem.coeFn_toLp
    refine ⟨hmem.toLp, (hS m _).2 ⟨?_, hu.congr_ae hΩ hv (ae_of_all _ fun _ ↦ rfl)⟩⟩
    exact (lintegral_congr_ae (hv.mono fun x hx ↦ by rw [hx])).trans_le hub
  -- Every class with the bound for `φ 0` has norm at most `√K`.
  have hbdd : S 0 ⊆ Metric.closedBall 0 (Real.sqrt K.toReal) := fun v hv ↦ by
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_le_iff_le_toReal hK, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      Lp.eNorm_sq_weightedRestrict (hφm 0)]
    exact ((hS 0 v).1 hv).1
  obtain ⟨v, hv⟩ := nonempty_iInter_of_antitone_isClosed_convex (K := S)
    (fun m m' hm v hv ↦ (hS m v).2 ⟨(hle hm v).trans ((hS m' v).1 hv).1, ((hS m' v).1 hv).2⟩)
    hne
    (fun m ↦ ((lowerSemicontinuous_lintegral_ofReal_comp_Lp (hac m) hsq).isClosed_preimage
      K).inter (isClosed_setOfPred_hasWeakDbarOn hΩ (hφ 0) subset_rfl f))
    (fun m ↦ (convex_setOf_lintegral_ofReal_comp_Lp_le (hac m) hsq
      ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2) K).inter
      (convex_setOfPred_hasWeakDbarOn (hφm 0) hΩ subset_rfl f))
    (Metric.isBounded_closedBall.subset hbdd)
  -- The common class `v` has the bound for every `φ m`, hence, by monotone convergence, for
  -- their supremum.
  have hvm (m : ℕ) := (hS m v).1 (mem_iInter.1 hv m)
  have hvae : AEStronglyMeasurable (v : M → ℂ) (μ.restrict Ω) :=
    (Lp.aestronglyMeasurable v).mono_ac (absolutelyContinuous_weightedRestrict (hφm 0))
  refine ⟨v, hvae, (hvm 0).2, ?_⟩
  have hmeas (m : ℕ) : AEMeasurable
      (fun x ↦ ‖v x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ m x))) (μ.restrict Ω) :=
    (hvae.eNorm.pow_const 2).mul (hφm m).neg.exp.ennreal_ofReal
  simp_rw [ENNReal.mul_iSup]
  rw [lintegral_iSup' hmeas ((ae_restrict_mem hΩ.measurableSet).mono fun x hx m m' hm ↦
    mul_le_mul_right (hexp x hx hm) _)]
  exact iSup_le fun m ↦ (hvm m).1

end WeakDbar

end SymplecticGeometry

end
