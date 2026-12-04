/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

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
* `SymplecticGeometry.weakDbarOne_apply_of_isOfType`: for `Ω` open with compact closure and
  weights continuous and bounded below on `Ω`, the class of a smooth form `α` of type `(0,1)` lies
  in the domain of `weakDbarOne`, which sends it to the class of `J.delBar α`. The form is
  multiplied by a smooth cut-off equal to `1` near `closure Ω`
  (`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`), which gives it a class
  (`SymplecticGeometry.ComplexL2Form.ofSmoothForm`) and does not change its `∂̄` on `Ω`
  (`TauCeti.SmoothAlmostComplexStructure.delBar_congr_of_eventuallyEq`). This is the proof of
  `SymplecticGeometry.weakDbar_apply_of_contMDiffOn` for functions, one degree up.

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

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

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
  have hdθ (u : E) : ContinuousOn (fun y ↦ conjWirtingerDeriv θ y u) (tsupport θ) :=
    (hθ.contDiffOn.conjWirtingerDeriv_apply_of_isOpen (m := 0) isOpen_univ (by simp)
      u).continuousOn.mono (subset_univ _)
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
  have hK := hθc.isCompact
  have hrD (u : E) : ∀ y ∈ tsupport θ, ContDiffAt ℝ 1 (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      φ.symm (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) z ![u]) y := fun y hy ↦
    ((ha u).contDiffAt (hD.mem_nhds (hθD hy))).of_le (by simp)
  have hi₁ (u u' : E) : Integrable (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) y ![u] * conjWirtingerDeriv θ y u')
      (Module.finBasis ℝ E).addHaar :=
    ((((ha u).continuousOn.mono hθD).mul (hdθ u')).integrableOn_compact
      hK).integrable_of_forall_notMem_eq_zero fun y hy ↦ by
        rw [Pi.mul_apply, hdθ0 u' y hy, mul_zero]
  have hi₂ (u u' : E) : Integrable (fun y ↦ conjWirtingerDeriv (fun z ↦
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val (F := ℂ) (k := 1) z ![u])
        y u' * θ y) (Module.finBasis ℝ E).addHaar :=
    ((((hda u u').mono hθD).mul hθ.continuous.continuousOn).integrableOn_compact
      hK).integrable_of_forall_notMem_eq_zero fun y hy ↦ by rw [Pi.mul_apply, hθ0 y hy, mul_zero]
  rw [integral_sub (hi₁ w v) (hi₁ v w), integral_sub (hi₂ w v) (hi₂ v w),
    integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (hrD w) (hθ.of_le (by simp)) hθc v,
    integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (hrD v) (hθ.of_le (by simp)) hθc w]
  simp_rw [mul_comm (θ _)]
  ring

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {ψ₂ ψ₃ : M → ℝ}

/-- **The weak `∂̄` of a smooth `(0,1)`-form.** Let `Ω` be an open set with compact closure in a
complex manifold with a continuous Riemannian metric, let the weights `ψ₂`, `ψ₃` be continuous
and bounded below on `Ω`, and let `α` be a smooth `1`-form of type `(0,1)`. Then the class `f` of
`α` among the weighted `(0,1)`-forms of weight `ψ₂` lies in the domain of
`weakDbarOne E Ω ψ₂ ψ₃`, and `weakDbarOne` sends it to the class of the classical `∂bar α` (Tau
Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`): at almost every point, the value of the
image is that of `∂bar α`. -/
theorem weakDbarOne_apply_of_isOfType (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hψ₂ : ContinuousOn ψ₂ Ω) (hψ₂b : BddBelow (ψ₂ '' Ω)) (hψ₃ : ContinuousOn ψ₃ Ω)
    (hψ₃b : BddBelow (ψ₃ '' Ω)) {α : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hα : α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) :
    ∃ (f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂))
      (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain),
      (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x) =
          α.val x) ∧
      ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x) =
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar α).val x := by
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  -- A smooth cut-off `σ`, equal to `1` near `closure Ω`, with compact support, and the form
  -- `β = σ α`, equal to `α` near `closure Ω`.
  obtain ⟨σ, hσs, hσ1, hσc, -, -⟩ :=
    hΩc.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) isOpen_univ (subset_univ _)
  let g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨σ, hσs⟩
  obtain ⟨β, hβ⟩ : ∃ β : SmoothForm 𝓘(ℝ, E) M ℂ 1, ∀ x, β.val x = σ x • α.val x :=
    -- `g` is `σ` as a smooth map.
    ⟨SmoothForm.funSMulₗ g α, fun x ↦ by rw [SmoothForm.coe_funSMulₗ]; rfl⟩
  have hβα {x : M} (hx : x ∈ Ω) : ∀ᶠ y in 𝓝 x, β.val y = α.val y :=
    (hσ1.filter_mono (nhds_le_nhdsSet (subset_closure hx))).mono fun y hy ↦ by
      rw [hβ, hy, one_smul]
  have hβ0 : ∀ x ∉ tsupport σ, β.val x = 0 := fun x hx ↦ by
    rw [hβ, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hβJ : β.IsOfType J 0 1 := SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x ↦ by
    rw [hβ, ← Complex.coe_smul]
    exact (hα.apply x).smul _⟩
  have hdβ0 : ∀ x ∉ tsupport σ, (J.delBar β).val x = 0 := fun x hx ↦ by
    refine (J.delBar_congr_of_eventuallyEq (η := 0)
      ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy ↦ ?_)).trans ?_
    -- The values of the zero form are the zero alternating maps, up to the bundle synonym.
    · rw [hβ, hy, Pi.zero_apply, zero_smul]
      rfl
    · rw [map_zero]
      rfl
  -- The weighted measures are finite.
  have hμΩ : μ Ω ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₂b
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₃b
  have hψ₂m : AEMeasurable ψ₂ (μ.restrict Ω) := hψ₂.aemeasurable hΩ.measurableSet
  have hψ₃m : AEMeasurable ψ₃ (μ.restrict Ω) := hψ₃.aemeasurable hΩ.measurableSet
  have hΩae (ψ : M → ℝ) : ∀ᵐ x ∂weightedRestrict μ Ω ψ, x ∈ Ω :=
    weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ.measurableSet)
  -- The classes of `β` and of `∂bar β`, and the pair of them in the graph.
  let f : ComplexL2Form.ofType J 0 1 (weightedRestrict μ Ω ψ₂) :=
    ⟨ComplexL2Form.ofSmoothForm _ hσc (measure_ne_top _ _) hβ0,
      ComplexL2Form.ofSmoothForm_mem_ofType (p := 0) (q := 1) _ _ _ hβJ⟩
  let h : ComplexL2Form.ofType J 0 2 (weightedRestrict μ Ω ψ₃) :=
    ⟨ComplexL2Form.ofSmoothForm _ hσc (measure_ne_top _ _) hdβ0,
      ComplexL2Form.ofSmoothForm_mem_ofType (p := 0) (q := 2) _ _ _ hβJ.delBar⟩
  have hf : ∀ᵐ x ∂weightedRestrict μ Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x) = β.val x := by
    filter_upwards [ComplexL2Form.coeFn_ofSmoothForm (μ := weightedRestrict μ Ω ψ₂) hσc
      (measure_ne_top _ _) hβ0] with x hx
    exact (congrArg _ hx).trans (ContinuousLinearEquiv.symm_apply_apply _ _)
  have hh : ∀ᵐ x ∂weightedRestrict μ Ω ψ₃,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm (h.val x) =
        (J.delBar β).val x := by
    filter_upwards [ComplexL2Form.coeFn_ofSmoothForm (μ := weightedRestrict μ Ω ψ₃) hσc
      (measure_ne_top _ _) hdβ0] with x hx
    exact (congrArg _ hx).trans (ContinuousLinearEquiv.symm_apply_apply _ _)
  have hgraph : (f, h) ∈ (weakDbarOne E Ω ψ₂ ψ₃).graph :=
    (mem_graph_weakDbarOne_iff hΩ hψ₂m hψ₃m).2 <| (hasWeakDbarOneOn_delBar hΩ β).congr_ae hΩ
      ((ae_weightedRestrict_iff hψ₂m).1 hf) ((ae_weightedRestrict_iff hψ₃m).1 hh)
  have hu := LinearPMap.mem_domain_of_mem_graph hgraph
  refine ⟨f, hu, ?_, ?_⟩
  · filter_upwards [hf, hΩae ψ₂] with x hx hxΩ
    exact hx.trans (hβα hxΩ).self_of_nhds
  rw [← (LinearPMap.image_iff hu).2 hgraph]
  filter_upwards [hh, hΩae ψ₃] with x hx hxΩ
  exact hx.trans (J.delBar_congr_of_eventuallyEq (hβα hxΩ))

end SymplecticGeometry

end
