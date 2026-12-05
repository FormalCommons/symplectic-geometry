/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import Mathlib.MeasureTheory.Function.L2Space
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.WeakLeibniz
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import SymplecticGeometry.MeasureTheory.Function.LpSection.Measurable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The domain of the weak `∂̄` is stable under smooth cut-offs

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₁`, `ψ₂` weights almost everywhere measurable on `Ω`, and
`T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` the weak `∂̄` from functions square integrable for
`e^{-ψ₁} μ` on `Ω` to `(0,1)`-forms square integrable for `e^{-ψ₂} μ`. Let `η : M → ℂ` be smooth
on `Ω`, with `|η| ≤ B` on `Ω` and

`|∂̄η|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω`,

for the Hermitian Gram norm of the metric. This holds when `|∂̄η|` is bounded on `Ω` and
`ψ₁ ≤ ψ₂ + c`, and also in Hörmander's choice of weights `ψ₁ = φ - 2ψ`, `ψ₂ = φ - ψ` with
`|∂̄η|² ≤ e^{ψ}`, where `|∂̄η|` need not be bounded. Then for `u` in the domain of `T`, the class
of `η u` is in the domain of `T`, and `T (η u) = η T u + u ∂̄η`.

The weak equation is the chart-level Leibniz rule
`SymplecticGeometry.HasWeakDbarOn.contMDiffOn_mul` of `Dbar/WeakLeibniz.lean`, read through
`SymplecticGeometry.mem_graph_weakDbar_iff`. What remains is that both terms on the right are
square-integrable `(0,1)`-forms for the weight `ψ₂`. The first is, since `η` is bounded. The
second is, since `|u ∂̄η| = |u| |∂̄η|` pointwise, so that `|u ∂̄η|² e^{-ψ₂} ≤ C |u|² e^{-ψ₁}`,
and since the section `∂̄η` is continuous on `Ω`, hence measurable there.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarFunction`:
  for `η` smooth on an open set `Ω`, the `1`-form `∂̄η` is a section continuous on `Ω`.
* `SymplecticGeometry.exists_ofType_ae_eq_smul_dbarFunction`: under the bound above, `u ∂̄η` is a
  square-integrable `(0,1)`-form for the weight `ψ₂` whenever `u` is square integrable for `ψ₁`.
* `SymplecticGeometry.mem_domain_weakDbar_of_ae_eq_mul`: the class of `η u` is in the domain of
  `T` when `u` is.
* `SymplecticGeometry.weakDbar_apply_of_ae_eq_mul`: the Leibniz rule `T (η u) = η T u + u ∂̄η`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

open SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (J : SmoothAlmostComplexStructure I M)

/-- For `η : M → ℂ` smooth on an open set `Ω`, the `1`-form `∂̄η`, read in the fibres carrying the
Hermitian Gram product, is a section continuous on `Ω`. -/
theorem continuousOn_toWithHermitianGram_dbarFunction {Ω : Set M}
    (hΩ : IsOpen Ω) {η : M → ℂ} (hη : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ η Ω) :
    ContinuousOn (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) (E := WithHermitianGram I M 1) x
      (WithHermitianGram.toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction η x)))) Ω := by
  intro x hx
  -- Near `x`, `η` agrees with a global smooth function `G`, whose `∂̄` is a smooth form.
  obtain ⟨G, hG, -, -, hGη⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiff_hasCompactSupport_eventuallyEq I hΩ
      (singleton_subset_iff.2 hx) hη
  rw [nhdsSet_singleton] at hGη
  let G' : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨G, hG⟩
  refine ((SmoothForm.continuous_toWithHermitianGram
    (J.delBar (SmoothForm.ofFunction G'))).continuousAt.congr ?_).continuousWithinAt
  filter_upwards [hGη.eventuallyEq_nhds] with y hy
  rw [← ofSubsingleton_dbarFunction_eq_delBar, SmoothForm.ofFunction_apply_zero G',
    J.dbarFunction_congr_of_eventuallyEq (f := ⇑G') hy]

end TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The error term of the Leibniz rule is square integrable.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights almost everywhere measurable on `Ω`, and `η : M → ℂ` smooth on `Ω`, such that
`|∂̄η|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm. Then for every `u` square
integrable for the weight `ψ₁`, the `1`-form `u ∂̄η` is the representative of a square-integrable
`(0,1)`-form for the weight `ψ₂`. -/
theorem exists_ofType_ae_eq_smul_dbarFunction (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x))‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) :
    ∃ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂),
      ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x) =
          u x • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set d : ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1) x := fun x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
        (J.dbarFunction η x))
  set ν := (riemannianVolume 𝓘(ℝ, E) M).restrict Ω
  -- The section `u ∂̄η` is measurable on `Ω`.
  have hum : AEStronglyMeasurable (⇑u) ν :=
    (Lp.aestronglyMeasurable u).mono_ac (absolutelyContinuous_weightedRestrict hψ₁)
  have hs₀ : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1)]→L[ℝ] ℂ) ν
      fun x ↦ u x • d x :=
    (TauCeti.AEStronglyMeasurableSection.of_continuousOn hΩ
      (J.continuousOn_toWithHermitianGram_dbarFunction hΩ hη)).smul hum
  have hs := hs₀.mono_ac (weightedRestrict_absolutelyContinuous (ψ := ψ₂))
  -- Its norm is square integrable for the weight `ψ₂`, by the bound on `∂̄η`.
  have hint {ψ : M → ℝ} (hψ : AEMeasurable ψ ν) {g : M → ℝ} :
      Integrable g (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) ↔
        Integrable (fun x ↦ Real.exp (-ψ x) • g x) ν := by
    rw [weightedRestrict_def]
    exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hu2 : Integrable (fun x ↦ Real.exp (-ψ₁ x) • ‖u x‖ ^ 2) ν :=
    (hint hψ₁).1 ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u))
  have hmem : MemLp (fun x ↦ ‖u x • d x‖) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) := by
    rw [memLp_two_iff_integrable_sq hs.aestronglyMeasurable_norm, hint hψ₂]
    refine (hu2.const_mul C).mono' ((hψ₂.neg.exp).aestronglyMeasurable.smul
      (hs₀.aestronglyMeasurable_norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have h := mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg ‖u x‖)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_norm, norm_smul]
    simp only [smul_eq_mul]
    calc Real.exp (-ψ₂ x) * (‖u x‖ * ‖d x‖) ^ 2
        = ‖u x‖ ^ 2 * (‖d x‖ ^ 2 * Real.exp (-ψ₂ x)) := by ring
      _ ≤ ‖u x‖ ^ 2 * (C * Real.exp (-ψ₁ x)) := h
      _ = C * (Real.exp (-ψ₁ x) * ‖u x‖ ^ 2) := by ring
  have hF := TauCeti.LpSection.coeFn_mk (𝕜 := ℂ) (p := 2) hs hmem
  refine ⟨⟨TauCeti.LpSection.mk _ hs hmem, ?_⟩, ?_⟩
  · rw [ComplexL2Form.mem_ofType_iff]
    filter_upwards [hF] with x hx
    rw [hx, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    exact (SmoothAlmostComplexStructure.isOfType_ofSubsingleton_dbarFunction J η x).smul (u x)
  · filter_upwards [hF] with x hx
    rw [hx, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- The pair of the class `v` of `η u` and the class with representative `η ∂̄u + u ∂̄η` lies in
the graph of the weak `∂̄`: the common step of `mem_domain_weakDbar_of_ae_eq_mul` and
`weakDbar_apply_of_ae_eq_mul`. -/
private theorem exists_mem_graph_weakDbar_of_ae_eq_mul (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x))‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hv : v =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] fun x ↦ η x * u x) :
    ∃ G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂),
      (v, G) ∈ (weakDbar E Ω ψ₁ ψ₂).graph ∧
      ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (G.val x) =
          η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              ((weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩).val x) +
            u x • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ
              (0 : Fin 1)
                ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set f := weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩
  -- The weak equation for `η u`, from the one for `u`.
  have hL := ((mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).1
    ((weakDbar E Ω ψ₁ ψ₂).mem_graph ⟨u, hu⟩)).contMDiffOn_mul hΩ hη
  -- The class of `η f`.
  have hΩae : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, x ∈ Ω :=
    weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ.measurableSet)
  have hηm : AEStronglyMeasurable η (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) :=
    (hη.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous
  have hs := f.val.aestronglyMeasurableSection.smul hηm
  have hmem : MemLp (fun x ↦ ‖η x • f.val x‖) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) := by
    refine f.val.memLp_norm.of_le_mul (c := B) hs.aestronglyMeasurable_norm ?_
    filter_upwards [hΩae] with x hx
    rw [norm_norm, norm_norm, norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
  have h₁ := TauCeti.LpSection.coeFn_mk (𝕜 := ℂ) (p := 2) hs hmem
  have hmem₁ : TauCeti.LpSection.mk _ hs hmem ∈ ComplexL2Form.ofType J 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) := by
    rw [ComplexL2Form.mem_ofType_iff]
    filter_upwards [h₁, (ComplexL2Form.mem_ofType_iff).1 f.property] with x hx hfx
    rw [hx, map_smul]
    exact hfx.smul (η x)
  -- The class of the error term `u ∂̄η`, and the sum.
  obtain ⟨F, hF⟩ := exists_ofType_ae_eq_smul_dbarFunction hΩ hψ₁ hψ₂ hη hC u
  have hG : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
          ((⟨_, hmem₁⟩ + F : ComplexL2Form.ofType J 0 1 _).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x) +
          u x • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ
            (0 : Fin 1) (J.dbarFunction η x) := by
    filter_upwards [TauCeti.LpSection.coeFn_add (TauCeti.LpSection.mk _ hs hmem) F.val, h₁, hF]
      with x hadd hx hFx
    rw [Submodule.coe_add, hadd, map_add, hx, hFx, map_smul]
  refine ⟨⟨_, hmem₁⟩ + F, (mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).2 (hL.congr_ae hΩ ?_ ?_), hG⟩
  · exact (ae_weightedRestrict_iff hψ₁).1 hv
  · exact (ae_weightedRestrict_iff hψ₂).1 hG

/-- **The domain of the weak `∂̄` is stable under smooth cut-offs.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights almost everywhere measurable on `Ω`, and `η : M → ℂ` smooth on `Ω`, with `|η| ≤ B` and
`|∂̄η|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm. If `u` is in the domain of the
weak `∂̄` from the weight `ψ₁` to the weight `ψ₂`, then so is the class `v` of `η u`. -/
theorem mem_domain_weakDbar_of_ae_eq_mul (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x))‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hv : v =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] fun x ↦ η x * u x) :
    v ∈ (weakDbar E Ω ψ₁ ψ₂).domain :=
  have ⟨_, hG, _⟩ := exists_mem_graph_weakDbar_of_ae_eq_mul hΩ hψ₁ hψ₂ hη hB hC hu hv
  LinearPMap.mem_domain_of_mem_graph hG

/-- **The Leibniz rule for the weak `∂̄` operator.** Under the hypotheses of
`mem_domain_weakDbar_of_ae_eq_mul`, the weak `∂̄` of the class `v` of `η u` is
`η ∂̄u + u ∂̄η`: at almost every point, its value is `η` times that of `∂̄u`, plus `u` times the
classical `∂̄η`. -/
theorem weakDbar_apply_of_ae_eq_mul (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x))‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    (hv : v =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] fun x ↦ η x * u x)
    (hv' : v ∈ (weakDbar E Ω ψ₁ ψ₂).domain) :
    ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
          ((weakDbar E Ω ψ₁ ψ₂ ⟨v, hv'⟩).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            ((weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩).val x) +
          u x • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ
            (0 : Fin 1)
              ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η x) := by
  obtain ⟨G, hG, hGae⟩ := exists_mem_graph_weakDbar_of_ae_eq_mul hΩ hψ₁ hψ₂ hη hB hC hu hv
  rw [← (LinearPMap.image_iff hv').2 hG]
  exact hGae

end Operators

end SymplecticGeometry

end
