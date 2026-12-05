/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.AlmostComplexType
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The weak `∂̄` of smooth `(0,1)`-forms

On a complex manifold `M` modelled on `E`, with its own almost complex structure `J`, this file
shows that the weak `∂̄` on `1`-forms of `Geometry/Manifold/Complex/Dbar/Weak.lean` extends the
classical one, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`.

* `SymplecticGeometry.hasWeakDbarOneOn_delBar`: a smooth `1`-form `α` satisfies the weak equation
  `∂̄α = J.delBar α` on every open set. In the extended chart at a point, the reading of
  `J.delBar α` on `v, w` is `∂̄_v (α(w)) - ∂̄_w (α(v))` in the conjugate Wirtinger derivatives of
  the reading of `α`
  (`TauCeti.SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair`), and each of the two
  terms is integrated by parts against the test function
  (`TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`). This follows the proof
  of `SymplecticGeometry.hasWeakDbarOn_dbarFunction` for functions, which integrates by parts
  once.
* `SymplecticGeometry.mem_graph_weakDbarOne_ofSmoothForm_delBar`: for `Ω` open, a smooth form of
  type `(0,1)` with compact support of finite measure for the second weight, paired with the
  class of its `J.delBar`, lies in the graph of `weakDbarOne`. This is
  `SymplecticGeometry.mem_graph_weakDbar_ofSmoothForm_delBar` one degree up.
* `SymplecticGeometry.mem_domain_weakDbarOne_of_isOfType`: such a form with compact support
  inside `Ω` lies in the domain of `weakDbarOne`, as
  `SymplecticGeometry.mem_domain_weakDbar_of_contMDiff` does for functions.
* `SymplecticGeometry.weakDbarOne_apply_of_isOfType`: for `Ω` open with compact closure and
  weights continuous and bounded below on `Ω`, the class of a smooth form `α` of type `(0,1)` lies
  in the domain of `weakDbarOne`, which sends it to the class of `J.delBar α`. The form is
  multiplied by a smooth cut-off equal to `1` near `closure Ω`
  (`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`), which gives it a class
  (`SymplecticGeometry.ComplexL2Form.ofSmoothForm`) and does not change its `∂̄` on `Ω`
  (`TauCeti.SmoothAlmostComplexStructure.delBar_congr_of_eventuallyEq`). This is the proof of
  `SymplecticGeometry.weakDbar_apply_of_contMDiffOn` for functions, one degree up.
* `SymplecticGeometry.norm_weakDbarOne_sq_of_isOfType`: for a smooth form `β` of type `(0,1)` with
  compact support inside `Ω`, the squared norm of its image under `weakDbarOne` is
  `∫_Ω |∂bar β|² e^{-ψ₃} dμ`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {Ω : Set M}

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

/-- **The weak `∂̄` of a smooth `1`-form is its classical `∂̄`.** On a complex manifold, a smooth
`1`-form `α` satisfies the weak equation `∂̄α = h` on every open set `Ω`, where `h` is Tau Ceti's
`∂bar α` (`TauCeti.SmoothAlmostComplexStructure.delBar`) for the complex structure of `M`. -/
theorem hasWeakDbarOneOn_delBar (hΩ : IsOpen Ω) (α : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    HasWeakDbarOneOn Ω α.val
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar α).val := by
  rw [hasWeakDbarOneOn_def]
  intro x v w
  set φ := extChartAt 𝓘(ℝ, E) x
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x
  -- The readings of `α` and of `∂bar α`, evaluated on fixed vectors, are smooth on `D`.
  have ha (u : E) : ContDiffOn ℝ ∞ (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) y ![u]) D :=
    ((ContinuousAlternatingMap.apply ℝ E ℂ ![u]).contDiff.comp_contDiffOn
      (SmoothForm.contDiffOn_mpullbackWithin_extChartAt_symm α x)).mono inter_subset_left
  have hb : ContDiffOn ℝ ∞ (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar α).val
        (F := ℂ) (k := 2) y ![v, w]) D :=
    ((ContinuousAlternatingMap.apply ℝ E ℂ ![v, w]).contDiff.comp_contDiffOn
      (SmoothForm.contDiffOn_mpullbackWithin_extChartAt_symm _ x)).mono inter_subset_left
  have hda (u u' : E) : ContinuousOn (fun y ↦ conjWirtingerDeriv (fun z ↦
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) z ![u])
        y u') D :=
    ((ha u).conjWirtingerDeriv_apply_of_isOpen (m := 0) hD (by simp) u').continuousOn
  refine ⟨(ha v).continuousOn.locallyIntegrableOn hD.measurableSet,
    hb.continuousOn.locallyIntegrableOn hD.measurableSet, fun θ hθ hθc hθD ↦ ?_⟩
  have hdθ0 (u : E) (y : E) (hy : y ∉ tsupport θ) : conjWirtingerDeriv θ y u = 0 := by
    rw [conjWirtingerDeriv_of_notMem_tsupport hy, zero_apply]
  have hθ0 (y : E) (hy : y ∉ tsupport θ) : θ y = 0 := image_eq_zero_of_notMem_tsupport hy
  -- On `D`, the reading of `∂bar α` is that of the conjugate Wirtinger derivatives.
  have hpull : ∀ y ∈ D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar α).val (F := ℂ) (k := 2) y
        ![v, w] * θ y =
      conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val
          (F := ℂ) (k := 1) z ![w]) y v * θ y -
        conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
          α.val (F := ℂ) (k := 1) z ![v]) y w * θ y := fun y hy ↦ by
    rw [SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair α x hy.1, sub_mul]
  -- Every integrand vanishes off the support of `θ`, which lies in `D`.
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [hdθ0 v y fun h ↦ hy (hθD h), hdθ0 w y fun h ↦ hy (hθD h), mul_zero, mul_zero,
        sub_zero],
    setIntegral_congr_fun hD.measurableSet hpull,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [hθ0 y fun h ↦ hy (hθD h), mul_zero, mul_zero, sub_zero]]
  have hrD (u : E) : ∀ y ∈ tsupport θ, ContDiffAt ℝ 1 (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      φ.symm (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) z ![u]) y := fun y hy ↦
    ((ha u).contDiffAt (hD.mem_nhds (hθD hy))).of_le (by simp)
  have hi₁ (u u' : E) : Integrable (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) y ![u] * conjWirtingerDeriv θ y u')
      (Module.finBasis ℝ E).addHaar :=
    LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport
      ((ha u).continuousOn.locallyIntegrableOn hD.measurableSet)
      ((hθ.of_le (by simp)).continuous_conjWirtingerDeriv_apply u').continuousOn
      (hθc.conjWirtingerDeriv_apply u')
      ((tsupport_conjWirtingerDeriv_apply_subset θ u').trans hθD)
  have hi₂ (u u' : E) : Integrable (fun y ↦ conjWirtingerDeriv (fun z ↦
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) z ![u])
        y u' * θ y) (Module.finBasis ℝ E).addHaar :=
    LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport
      ((hda u u').locallyIntegrableOn hD.measurableSet)
      hθ.continuous.continuousOn hθc hθD
  rw [integral_sub (hi₁ w v) (hi₁ v w), integral_sub (hi₂ w v) (hi₂ v w),
    integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (hrD w) (hθ.of_le (by simp)) hθc v,
    integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (hrD v) (hθ.of_le (by simp)) hθc w]
  simp_rw [mul_comm (θ _)]
  ring

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {ψ₂ ψ₃ : M → ℝ}

/-- For `Ω` open and weights `ψ₂`, `ψ₃` almost everywhere measurable on `Ω`, let `β` be a smooth
`1`-form of type `(0,1)` with compact support of finite measure for the weighted measure of
weight `ψ₃`, and let `f` be a class of `(0,1)`-forms of weight `ψ₂` represented by `β`.
Then the pair of `f` and the class `ofSmoothForm` of the classical `∂bar β` lies in the graph of
`weakDbarOne E Ω ψ₂ ψ₃`. -/
theorem mem_graph_weakDbarOne_ofSmoothForm_delBar (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    {β : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      f.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (β.val x))
    (hβJ : β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hβ : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) β.val)
    (hβμ : weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃
      (tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) β.val) ≠ ⊤) :
    (f, ⟨ComplexL2Form.ofSmoothForm (k := 0 + 2) _ hβ hβμ fun _ ↦
        SmoothAlmostComplexStructure.delBar_eq_zero_of_notMem_of_isClosed _ (isClosed_tsupport _)
          fun _ ↦ image_eq_zero_of_notMem_tsupport,
      ComplexL2Form.ofSmoothForm_mem_ofType _ _ _ hβJ.delBar⟩) ∈
      (weakDbarOne E Ω ψ₂ ψ₃).graph := by
  refine (mem_graph_weakDbarOne_iff hΩ hψ₂ hψ₃).2 <| (hasWeakDbarOneOn_delBar hΩ β).congr_ae hΩ
    ((ae_weightedRestrict_iff hψ₂).1 (hf.mono fun x hx ↦ by
      rw [hx, ContinuousLinearEquiv.symm_apply_apply])) ((ae_weightedRestrict_iff hψ₃).1 ?_)
  exact ComplexL2Form.coeFn_symm_ofSmoothForm (k := 0 + 2) (μ := weightedRestrict _ Ω ψ₃) hβ hβμ
    fun _ ↦ SmoothAlmostComplexStructure.delBar_eq_zero_of_notMem_of_isClosed _
      (isClosed_tsupport _) fun _ ↦ image_eq_zero_of_notMem_tsupport

/-- For `Ω` open, a weight `ψ₂` almost everywhere measurable on `Ω` and a weight `ψ₃` continuous
on `Ω`, a class `f` of `(0,1)`-forms of weight `ψ₂` represented by a smooth `1`-form of type
`(0,1)` with compact support inside `Ω` lies in the domain of `weakDbarOne E Ω ψ₂ ψ₃`. -/
theorem mem_domain_weakDbarOne_of_isOfType (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) (hψ₃ : ContinuousOn ψ₃ Ω)
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    {β : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      f.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (β.val x))
    (hβJ : β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hβ : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) β.val)
    (hβΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) β.val ⊆ Ω) :
    f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain :=
  LinearPMap.mem_domain_of_mem_graph <|
    mem_graph_weakDbarOne_ofSmoothForm_delBar hΩ hψ₂ (hψ₃.aemeasurable hΩ.measurableSet) hf hβJ
      hβ (weightedRestrict_lt_top_of_isCompact hΩ hψ₃ hβ hβΩ).ne

/-- **The weak `∂̄` of a smooth `(0,1)`-form.** Let `Ω` be an open set with compact closure in a
complex manifold with a continuous Riemannian metric, let the weights `ψ₂`, `ψ₃` be continuous
and bounded below on `Ω`, and let `α` be a smooth `1`-form of type `(0,1)`. Then the class `f` of
`α` among the weighted `(0,1)`-forms of weight `ψ₂` lies in the domain of
`weakDbarOne E Ω ψ₂ ψ₃`, and `weakDbarOne` sends it to the class of the classical `∂bar α` (Tau
Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`): at almost every point, the value of the
image is that of `∂bar α`. -/
theorem weakDbarOne_apply_of_isOfType [T2Space M] (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hψ₂ : ContinuousOn ψ₂ Ω) (hψ₂b : BddBelow (ψ₂ '' Ω)) (hψ₃ : ContinuousOn ψ₃ Ω)
    (hψ₃b : BddBelow (ψ₃ '' Ω)) {α : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hα : α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) :
    ∃ (f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂))
      (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain),
      (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
        f.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (α.val x)) ∧
      ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃,
        (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x =
          WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x
            (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar α).val x) := by
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  -- A smooth cut-off `σ`, equal to `1` near `closure Ω`, with compact support, and the form
  -- `β = σ α`, equal to `α` near `closure Ω`.
  obtain ⟨σ, hσs, hσ1, hσc, -, -⟩ :=
    hΩc.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) isOpen_univ (subset_univ _)
  let g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨σ, hσs⟩
  set β := SmoothForm.funSMulₗ g α
  have hβ (x : M) : β.val x = σ x • α.val x :=
    (congrFun (SmoothForm.coe_funSMulₗ g α) x).trans (by rw [ContMDiffMap.coeFn_mk])
  have hβα {x : M} (hx : x ∈ Ω) : ∀ᶠ y in 𝓝 x, β.val y = α.val y :=
    (hσ1.filter_mono (nhds_le_nhdsSet (subset_closure hx))).mono fun y hy ↦ by
      rw [hβ, hy, one_smul]
  have hβ0 : ∀ x ∉ tsupport σ, β.val x = 0 := fun x hx ↦ by
    rw [hβ, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hβc : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) β.val :=
    hσc.mono' fun x hx ↦ not_not.1 fun h ↦ hx (hβ0 x h)
  -- The weighted measures are finite.
  have hμΩ : μ Ω ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₂b
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₃b
  have hψ₂m : AEMeasurable ψ₂ (μ.restrict Ω) := hψ₂.aemeasurable hΩ.measurableSet
  have hψ₃m : AEMeasurable ψ₃ (μ.restrict Ω) := hψ₃.aemeasurable hΩ.measurableSet
  have hΩae (ψ : M → ℝ) : ∀ᵐ x ∂weightedRestrict μ Ω ψ, x ∈ Ω :=
    weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ.measurableSet)
  -- The class of `β`, and the pair of it and the class of `∂bar β` in the graph.
  let f : ComplexL2Form.ofType J 0 1 (weightedRestrict μ Ω ψ₂) :=
    ⟨ComplexL2Form.ofSmoothForm _ hβc (measure_ne_top _ _)
        fun _ ↦ image_eq_zero_of_notMem_tsupport,
      ComplexL2Form.ofSmoothForm_mem_ofType (p := 0) (q := 1) _ _ _ (hα.funSMulₗ _)⟩
  have hf : ∀ᵐ x ∂weightedRestrict μ Ω ψ₂,
      f.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (β.val x) :=
    ComplexL2Form.coeFn_ofSmoothForm (μ := weightedRestrict μ Ω ψ₂) hβc
      (measure_ne_top _ _) fun _ ↦ image_eq_zero_of_notMem_tsupport
  have hgraph := mem_graph_weakDbarOne_ofSmoothForm_delBar hΩ hψ₂m hψ₃m hf (hα.funSMulₗ _) hβc
    (measure_ne_top _ _)
  have hu := LinearPMap.mem_domain_of_mem_graph hgraph
  refine ⟨f, hu, ?_, ?_⟩
  · filter_upwards [hf, hΩae ψ₂] with x hx hxΩ
    rw [hx, (hβα hxΩ).self_of_nhds]
  rw [← (LinearPMap.image_iff hu).2 hgraph]
  filter_upwards [ComplexL2Form.coeFn_ofSmoothForm (k := 0 + 2)
      (μ := weightedRestrict μ Ω ψ₃) hβc (measure_ne_top _ _)
        fun _ ↦ J.delBar_eq_zero_of_notMem_of_isClosed (isClosed_tsupport _)
          fun _ ↦ image_eq_zero_of_notMem_tsupport,
    hΩae ψ₃] with x hx hxΩ
  rw [hx, J.delBar_congr_of_eventuallyEq (hβα hxΩ)]

/-- For `Ω` open, a weight `ψ₂` almost everywhere measurable on `Ω` and a weight `ψ₃` continuous
on `Ω`, let `f` be a class of `(0,1)`-forms of weight `ψ₂` represented by a smooth `1`-form `β` of
type `(0,1)` with compact support inside `Ω`. Then the squared norm of
`weakDbarOne E Ω ψ₂ ψ₃ f` is `∫_Ω |∂bar β|² e^{-ψ₃} dμ`, for the Hermitian Gram norm of forms. -/
theorem norm_weakDbarOne_sq_of_isOfType (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) (hψ₃ : ContinuousOn ψ₃ Ω)
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    {β : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      f.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (β.val x))
    (hβJ : β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hβ : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) β.val)
    (hβΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) β.val ⊆ Ω)
    (hfS : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ‖weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hfS⟩‖ ^ 2 =
      ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
        (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar β).val x)‖ ^ 2 *
          Real.exp (-ψ₃ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  have hKμ := (weightedRestrict_lt_top_of_isCompact (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ hψ₃ hβ
    hβΩ).ne
  have hψ₃m := hψ₃.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  rw [← (LinearPMap.image_iff hfS).2
      (mem_graph_weakDbarOne_ofSmoothForm_delBar hΩ hψ₂ hψ₃m hf hβJ hβ hKμ),
    ← Submodule.norm_coe, TauCeti.LpSection.norm_sq_eq_integral,
    integral_congr_ae (g := fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x
      (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar β).val x)‖ ^ 2)
      ((ComplexL2Form.coeFn_ofSmoothForm hβ hKμ _).mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx),
    integral_weightedRestrict hψ₃m]
  exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [smul_eq_mul, mul_comm]

end SymplecticGeometry

end
