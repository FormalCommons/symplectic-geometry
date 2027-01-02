/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Analysis.Normed.Module.Alternating.Wedge.Complex
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.WeakLeibniz
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne
import SymplecticGeometry.MeasureTheory.Function.LpSection.Measurable
import SymplecticGeometry.MeasureTheory.Function.LpSection.DominatedConvergence

/-!
# The domains of the weak `∂̄` operators are stable under smooth cut-offs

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

The same holds one degree up, for the weak `∂̄` `S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃`
from `(0,1)`-forms of weight `ψ₂` to `(0,2)`-forms of weight `ψ₃`: if `|∂̄η|² e^{-ψ₃} ≤ C e^{-ψ₂}`
on `Ω`, then for `f` in the domain of `S` the class of `η f` is in the domain of `S`, and
`S (η f) = η S f + ∂̄η ∧ f`, the wedge being taken for the multiplication of `ℂ`. The weak
equation is `SymplecticGeometry.HasWeakDbarOneOn.contMDiffOn_smul`, read through
`SymplecticGeometry.mem_graph_weakDbarOne_iff`. The error term is controlled pointwise by the
bound `|∂̄η ∧ f| ≤ |∂̄η| |f|` of the Gram determinant
(`SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le`), and is measurable
as the wedge of two measurable sections
(`SymplecticGeometry.WithHermitianGram.aestronglyMeasurableSection_wedgeMul`).

The same pointwise bound gives `|S (η f) - η S f| ≤ |∂̄η| |f|`. For cut-offs `η ν` bounded by one
`B`, satisfying the bound above with one `C`, with `η ν → 1` and `|∂̄(η ν)| → 0` pointwise on
`Ω`, it follows that `S (η ν f) → S f`. The fibre distance is at most
`(B + 1) |S f| + e^{(ψ₃ - ψ₂)/2} √(max C 0) |f|`, a function square integrable for the weight
`ψ₃` by `MeasureTheory.memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul`, so that dominated
convergence (`TauCeti.LpSection.tendsto_of_ae_tendsto`) applies.

## Main results

* `SymplecticGeometry.exists_norm_dbarRoughForm_sq_mul_exp_le`: for weights continuous on `Ω`,
  the bound above holds whenever `η` is smooth on `Ω` and its support is a compact subset of `Ω`.
* `SymplecticGeometry.setLIntegral_enorm_dbarRoughForm_sq_mul_exp_lt_top`: for `Ω` with compact
  closure, `F₀` smooth near `closure Ω` and `φ` bounded below on `Ω`, the integral
  `∫_Ω |∂̄F₀|² e^{-φ} dμ` is finite, since `|∂̄F₀|²` is bounded on the compact `closure Ω`.
* `SymplecticGeometry.exists_ofType_ae_eq_smul_dbarRoughForm`: under the bound above, `u ∂̄η` is a
  square-integrable `(0,1)`-form for the weight `ψ₂` whenever `u` is square integrable for `ψ₁`.
* `SymplecticGeometry.mem_domain_weakDbar_of_ae_eq_mul`: the class of `η u` is in the domain of
  `T` when `u` is.
* `SymplecticGeometry.weakDbar_apply_of_ae_eq_mul`: the Leibniz rule `T (η u) = η T u + u ∂̄η`.
* `SymplecticGeometry.exists_ofType_ae_eq_wedgeWith_dbarRoughForm`: under the bound one degree
  up, `∂̄η ∧ f` is a square-integrable `(0,2)`-form for the weight `ψ₃` whenever `f` is a
  square-integrable `(0,1)`-form for `ψ₂`.
* `SymplecticGeometry.mem_domain_weakDbarOne_of_ae_eq_smul`: the class of `η f` is in the domain
  of `S` when `f` is.
* `SymplecticGeometry.weakDbarOne_apply_of_ae_eq_smul`: the Leibniz rule
  `S (η f) = η S f + ∂̄η ∧ f`.
* `SymplecticGeometry.norm_weakDbarOne_sub_smul_le`: the pointwise bound
  `|S (η f) - η S f| ≤ |∂̄η| |f|`.
* `SymplecticGeometry.tendsto_weakDbarOne_of_ae_eq_smul`: `S (η ν f) → S f` in `L²` for cut-offs
  `η ν` as above.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1, Lemma 4.1.3 and §5.2.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ ψ₃ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- **Compactly supported functions satisfy the bound of the cut-off lemmas.** Let `Ω` be open,
`ψ`, `ψ'` continuous on `Ω`, and `ζ : M → ℂ` smooth on `Ω`, with `tsupport ζ` a compact subset
of `Ω`. Then there is `C` with `|∂̄ζ|² e^{-ψ'} ≤ C e^{-ψ}` on `Ω`, for the Hermitian Gram norm. -/
theorem exists_norm_dbarRoughForm_sq_mul_exp_le (hΩ : IsOpen Ω) {ψ ψ' : M → ℝ}
    (hψ : ContinuousOn ψ Ω) (hψ' : ContinuousOn ψ' Ω) {ζ : M → ℂ}
    (hζ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ζ Ω) (hζc : IsCompact (tsupport ζ))
    (hζΩ : tsupport ζ ⊆ Ω) :
    ∃ C, ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ ^ 2 *
        Real.exp (-ψ' x) ≤ C * Real.exp (-ψ x) := by
  set g : M → ℝ := fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ ^ 2 *
    Real.exp (ψ x - ψ' x)
  have hg : ContinuousOn g (tsupport ζ) :=
    ((((SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarRoughForm _ hΩ
      hζ).norm_bundle_of_continuousFiberNorm).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (hψ.sub hψ'))).mono hζΩ
  obtain ⟨C, hC⟩ := hζc.bddAbove_image hg
  refine ⟨max C 0, fun x _ ↦ ?_⟩
  by_cases hxs : x ∈ tsupport ζ
  · calc _ = g x * Real.exp (-ψ x) := by
          simp only [g]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ _ := by
          gcongr
          exact (mem_upperBounds.1 hC _ (mem_image_of_mem g hxs)).trans (le_max_left _ _)
  · rw [SmoothAlmostComplexStructure.dbarRoughForm_of_notMem_tsupport _ hxs, map_zero,
      norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The weighted `L²` norm of `∂̄F₀` over a relatively compact set is finite.** Let `Ω` have
compact closure, `F₀ : M → ℂ` be smooth on an open set `U ⊇ closure Ω`, and `φ` be bounded below on
`Ω`. Then `∫_Ω |∂̄F₀|² e^{-φ} dμ < ∞`, for the Hermitian Gram norm and the Riemannian
volume `μ`. -/
theorem setLIntegral_enorm_dbarRoughForm_sq_mul_exp_lt_top (hΩc : IsCompact (closure Ω))
    {U : Set M} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {F₀ : M → ℂ}
    (hF₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U) {φ : M → ℝ} (hφ : BddBelow (φ '' Ω)) :
    ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ x)) ∂riemannianVolume 𝓘(ℝ, E) M < ⊤ := by
  set g : M → ℝ := fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x)‖ ^ 2
  have hg : ContinuousOn g (closure Ω) :=
    (((SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarRoughForm _ hU
      hF₀).norm_bundle_of_continuousFiberNorm).pow 2).mono hΩU
  obtain ⟨C, hC⟩ := hΩc.bddAbove_image hg
  obtain ⟨m, hm⟩ := hφ
  refine setLIntegral_lt_top_of_le_nnreal
    ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
    ⟨(max C 0 * Real.exp (-m)).toNNReal, fun x hx ↦ ?_⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [ENNReal.coe_toReal, Real.coe_toNNReal']
  refine le_max_of_le_left (mul_le_mul ?_ ?_ (by positivity) (le_max_right _ _))
  · exact (mem_upperBounds.1 hC _ (mem_image_of_mem g (subset_closure hx))).trans
      (le_max_left _ _)
  · exact Real.exp_le_exp.2 (neg_le_neg (hm (mem_image_of_mem φ hx)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The error term of the Leibniz rule is square integrable.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights almost everywhere measurable on `Ω`, and `η : M → ℂ` smooth on `Ω`, such that
`|∂̄η|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm. Then for every `u` square
integrable for the weight `ψ₁`, the `1`-form `u ∂̄η` is the representative of a square-integrable
`(0,1)`-form for the weight `ψ₂`. -/
theorem exists_ofType_ae_eq_smul_dbarRoughForm (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    (u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)) :
    ∃ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂),
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x) =
          u x • (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set d : ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1) x := fun x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm η x)
  set ν := (riemannianVolume 𝓘(ℝ, E) M).restrict Ω
  -- The section `u ∂̄η` is measurable on `Ω`.
  have hum : AEStronglyMeasurable (⇑u) ν :=
    (Lp.aestronglyMeasurable u).mono_ac (absolutelyContinuous_weightedRestrict hψ₁)
  have hs₀ : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1)]→L[ℝ] ℂ) ν
      fun x ↦ u x • d x := by
    exact (TauCeti.AEStronglyMeasurableSection.of_continuousOn hΩ.measurableSet
      (J.continuousOn_toWithHermitianGram_dbarRoughForm hΩ hη)).smul hum
  have hs := hs₀.mono_ac (weightedRestrict_absolutelyContinuous (ψ := ψ₂))
  -- Its norm is square integrable for the weight `ψ₂`, by the bound on `∂̄η`.
  have hmem : MemLp (fun x ↦ ‖u x • d x‖) 2
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂) :=
    memLp_two_weightedRestrict_of_norm_le_mul (a := fun x ↦ ‖d x‖) hψ₁ hψ₂
      hs₀.aestronglyMeasurable_norm (Lp.memLp u)
      (ae_of_all _ fun x ↦ by rw [norm_norm, norm_smul, mul_comm])
      ((ae_restrict_mem hΩ.measurableSet).mono hC)
  have hF := TauCeti.LpSection.coeFn_mk (𝕜 := ℂ) (p := 2) hs hmem
  refine ⟨⟨TauCeti.LpSection.mk _ hs hmem, ?_⟩, ?_⟩
  · rw [ComplexL2Form.mem_ofType_iff]
    filter_upwards [hF] with x hx
    rw [hx, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    exact (SmoothAlmostComplexStructure.isOfType_dbarRoughForm J η x).smul (u x)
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
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hv : v =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁] fun x ↦ η x * u x) :
    ∃ G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂),
      (v, G) ∈ (weakDbar E Ω ψ₁ ψ₂).graph ∧
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (G.val x) =
          η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              ((weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩).val x) +
            u x • (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set f := weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩
  -- The weak equation for `η u`, from the one for `u`.
  have hL := ((mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).1
    ((weakDbar E Ω ψ₁ ψ₂).mem_graph ⟨u, hu⟩)).contMDiffOn_mul hΩ hη
  -- The class of `η f`.
  have hηm : AEStronglyMeasurable η ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂) :=
    (hη.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous
  obtain ⟨G₁, h₁⟩ := ComplexL2Form.exists_ofType_ae_eq_smul f hηm
    ((ae_weightedRestrict_mem hΩ.measurableSet).mono fun x hx ↦ hB x hx)
  -- The class of the error term `u ∂̄η`, and the sum.
  obtain ⟨F, hF⟩ := exists_ofType_ae_eq_smul_dbarRoughForm hΩ hψ₁ hψ₂ hη hC u
  have hG : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm ((G₁ + F).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x) +
          u x • J.dbarRoughForm η x := by
    filter_upwards [TauCeti.LpSection.coeFn_add G₁.val F.val, h₁, hF] with x hadd hx hFx
    rw [Submodule.coe_add, hadd, map_add, hx, hFx, map_smul]
  refine ⟨G₁ + F, (mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).2 (hL.congr_ae hΩ ?_ ?_), hG⟩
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
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hv : v =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁] fun x ↦ η x * u x) :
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
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain)
    {v : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)}
    (hv : v =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁] fun x ↦ η x * u x)
    (hv' : v ∈ (weakDbar E Ω ψ₁ ψ₂).domain) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
          ((weakDbar E Ω ψ₁ ψ₂ ⟨v, hv'⟩).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            ((weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩).val x) +
          u x • (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x := by
  obtain ⟨G, hG, hGae⟩ := exists_mem_graph_weakDbar_of_ae_eq_mul hΩ hψ₁ hψ₂ hη hB hC hu hv
  rw [← (LinearPMap.image_iff hv').2 hG]
  exact hGae

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The error term of the Leibniz rule for `(0,1)`-forms is square integrable.** Let `Ω` be
open, `ψ₂`, `ψ₃` weights almost everywhere measurable on `Ω`, and `η : M → ℂ` smooth on `Ω`,
such that `|∂̄η|² e^{-ψ₃} ≤ C e^{-ψ₂}` on `Ω` for the Hermitian Gram norm. Then for every
square-integrable `(0,1)`-form `f` for the weight `ψ₂`, the `2`-form `∂̄η ∧ f` is the
representative of a square-integrable `(0,2)`-form for the weight `ψ₃`. -/
theorem exists_ofType_ae_eq_wedgeWith_dbarRoughForm (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    (f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)) :
    ∃ G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃),
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm (G.val x) =
          RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) p).symm
              (f.val p)) x := by
  set d : ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1) x := fun x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)
  set ν := (riemannianVolume 𝓘(ℝ, E) M).restrict Ω
  -- The section `∂̄η ∧ f` is measurable on `Ω`.
  have hd : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1)]→L[ℝ] ℂ) ν d :=
    TauCeti.AEStronglyMeasurableSection.of_continuousOn hΩ.measurableSet
      (SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarRoughForm _ hΩ hη)
  set w : ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1 + (0 + 1)) x := fun x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1 + (0 + 1)) x
      (((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (d x)).wedgeMul
        ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x)))
  have hs₀ : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1 + (0 + 1))]→L[ℝ] ℂ) ν w :=
    WithHermitianGram.aestronglyMeasurableSection_wedgeMul hd
      (f.val.aestronglyMeasurableSection.mono_ac (absolutelyContinuous_weightedRestrict hψ₂))
  have hs := hs₀.mono_ac (weightedRestrict_absolutelyContinuous (ψ := ψ₃))
  -- Its norm is square integrable for the weight `ψ₃`, by the bound on `∂̄η` and the bound
  -- `|∂̄η ∧ f| ≤ |∂̄η| |f|`.
  have hmem : MemLp (fun x ↦ ‖w x‖) 2
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃) :=
    memLp_two_weightedRestrict_of_norm_le_mul (a := fun x ↦ ‖d x‖) hψ₂ hψ₃
      hs₀.aestronglyMeasurable_norm f.val.memLp_norm
      (ae_of_all _ fun x ↦ by
        rw [norm_norm, norm_norm]
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le x
            ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (d x))
            ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x)))
      ((ae_restrict_mem hΩ.measurableSet).mono hC)
  have hG := TauCeti.LpSection.coeFn_mk (𝕜 := ℂ) (p := 2) hs hmem
  refine ⟨⟨TauCeti.LpSection.mk _ hs hmem, ?_⟩, ?_⟩
  · rw [ComplexL2Form.mem_ofType_iff]
    filter_upwards [hG, weightedRestrict_absolutelyContinuous.ae_le
      ((ae_weightedRestrict_iff hψ₂).1 (ComplexL2Form.mem_ofType_iff.1 f.property))] with x hx hfx
    rw [hx, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact (SmoothAlmostComplexStructure.isOfType_dbarRoughForm
      (SmoothAlmostComplexStructure.ofComplexManifold E M) η x).wedgeMul hfx
  · filter_upwards [hG] with x hx
    rw [hx, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      RoughForm.wedgeWith_apply', ContinuousAlternatingMap.wedgeMul_def]

/-- The pair of the class `g` of `η f` and the class with representative `η ∂̄f + ∂̄η ∧ f` lies
in the graph of the weak `∂̄` on `(0,1)`-forms: the common step of
`mem_domain_weakDbarOne_of_ae_eq_smul` and `weakDbarOne_apply_of_ae_eq_smul`. -/
private theorem exists_mem_graph_weakDbarOne_of_ae_eq_smul (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hg : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      g.val x = η x • f.val x) :
    ∃ G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃),
      (g, G) ∈ (weakDbarOne E Ω ψ₂ ψ₃).graph ∧
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm (G.val x) =
          η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
              ((weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x) +
            RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
              ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η)
              (fun p ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) p).symm
                (f.val p)) x := by
  set h := weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩
  -- The weak equation for `η f`, from the one for `f`.
  have hL := ((mem_graph_weakDbarOne_iff hΩ hψ₂ hψ₃).1
    ((weakDbarOne E Ω ψ₂ ψ₃).mem_graph ⟨f, hf⟩)).contMDiffOn_smul hΩ hη
  -- The class of `η h`.
  have hηm : AEStronglyMeasurable η ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃) :=
    (hη.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous
  obtain ⟨G₁, h₁⟩ := ComplexL2Form.exists_ofType_ae_eq_smul h hηm
    ((ae_weightedRestrict_mem hΩ.measurableSet).mono fun x hx ↦ hB x hx)
  -- The class of the error term `∂̄η ∧ f`, and the sum.
  obtain ⟨F, hF⟩ := exists_ofType_ae_eq_wedgeWith_dbarRoughForm hΩ hψ₂ hψ₃ hη hC f
  have hG : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm ((G₁ + F).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm (h.val x) +
          RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) p).symm
              (f.val p)) x := by
    filter_upwards [TauCeti.LpSection.coeFn_add G₁.val F.val, h₁, hF] with x hadd hx hFx
    rw [Submodule.coe_add, hadd, map_add, hx, hFx, map_smul]
  have hH : HasWeakDbarOneOn Ω
      (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (g.val x))
      (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
        ((G₁ + F).val x)) := by
    refine hL.congr_ae hΩ ?_ ?_
    · filter_upwards [(ae_weightedRestrict_iff hψ₂).1 hg] with x hx
      rw [hx, map_smul]
    · filter_upwards [(ae_weightedRestrict_iff hψ₃).1 hG] with x hx
      rw [hx, Pi.add_apply]
  exact ⟨_, (mem_graph_weakDbarOne_iff hΩ hψ₂ hψ₃).2 hH, hG⟩

/-- **The domain of the weak `∂̄` on `(0,1)`-forms is stable under smooth cut-offs.** Let `Ω`
be open, `ψ₂`, `ψ₃` weights almost everywhere measurable on `Ω`, and `η : M → ℂ` smooth on
`Ω`, with `|η| ≤ B` and `|∂̄η|² e^{-ψ₃} ≤ C e^{-ψ₂}` on `Ω` for the Hermitian Gram norm. If `f`
is in the domain of the weak `∂̄` from `(0,1)`-forms of weight `ψ₂` to `(0,2)`-forms of weight
`ψ₃`, then so is the class `g` of `η f`. -/
theorem mem_domain_weakDbarOne_of_ae_eq_smul (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hg : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      g.val x = η x • f.val x) :
    g ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain :=
  have ⟨_, hG, _⟩ := exists_mem_graph_weakDbarOne_of_ae_eq_smul hΩ hψ₂ hψ₃ hη hB hC hf hg
  LinearPMap.mem_domain_of_mem_graph hG

/-- **The Leibniz rule for the weak `∂̄` operator on `(0,1)`-forms.** Under the hypotheses of
`mem_domain_weakDbarOne_of_ae_eq_smul`, the weak `∂̄` of the class `g` of `η f` is
`η ∂̄f + ∂̄η ∧ f`: at almost every point, its value is `η` times that of `∂̄f`, plus the wedge,
for the multiplication of `ℂ`, of the classical `∂̄η` with the value of `f`. -/
theorem weakDbarOne_apply_of_ae_eq_smul (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hg : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      g.val x = η x • f.val x)
    (hg' : g ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
          ((weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x) =
        η x • (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x) +
          RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) p).symm
              (f.val p)) x := by
  obtain ⟨G, hG, hGae⟩ := exists_mem_graph_weakDbarOne_of_ae_eq_smul hΩ hψ₂ hψ₃ hη hB hC hf hg
  rw [← (LinearPMap.image_iff hg').2 hG]
  exact hGae

/-- **The error term of the Leibniz rule on `(0,1)`-forms is pointwise small.** Under the
hypotheses of `mem_domain_weakDbarOne_of_ae_eq_smul`, at almost every point the weak `∂̄` of the
class `g` of `η f` differs from `η ∂̄f` by at most `|∂̄η| |f|`, for the Hermitian Gram norms. -/
theorem norm_weakDbarOne_sub_smul_le (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hg : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      g.val x = η x • f.val x)
    (hg' : g ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
      ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x - η x • (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x‖ ≤
        ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ *
          ‖f.val x‖ := by
  filter_upwards [weakDbarOne_apply_of_ae_eq_smul hΩ hψ₂ hψ₃ hη hB hC hf hg hg'] with x hx
  set T₁ := WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
  set T₂ := WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x
  set α := (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x
  have hgx : (weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x -
      η x • (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x = T₂ (α.wedgeMul (T₁.symm (f.val x))) := by
    rw [← T₂.apply_symm_apply ((weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x), hx, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedgeMul_def, add_sub_cancel_left]
  have h := WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le x α (T₁.symm (f.val x))
  rwa [ContinuousLinearEquiv.apply_symm_apply, ← hgx] at h

/-- **The weak `∂̄` on `(0,1)`-forms passes to the limit under cut-offs.** Let `Ω` be open,
`ψ₂`, `ψ₃` weights almost everywhere measurable on `Ω`, and `η ν : M → ℂ` smooth on `Ω` with
`|η ν| ≤ B` and `|∂̄(η ν)|² e^{-ψ₃} ≤ C e^{-ψ₂}` on `Ω` for every `ν`, and with
`η ν x → 1` and `|∂̄(η ν) x| → 0` at every point `x` of `Ω`, the norms being Hermitian Gram norms.
Let `f` be in the domain of the weak `∂̄` from `(0,1)`-forms of weight `ψ₂` to `(0,2)`-forms of
weight `ψ₃`, and `g ν` in that domain be the class of `η ν f`.
Then `∂̄ (g ν) → ∂̄ f` in `L²` for the weight `ψ₃`. -/
theorem tendsto_weakDbarOne_of_ae_eq_smul (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : ℕ → M → ℂ}
    (hη : ∀ ν, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (η ν) Ω) {B : ℝ}
    (hB : ∀ ν, ∀ x ∈ Ω, ‖η ν x‖ ≤ B) (hη₁ : ∀ x ∈ Ω, Tendsto (fun ν ↦ η ν x) atTop (𝓝 1))
    (hdη : ∀ x ∈ Ω, Tendsto (fun ν ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm (η ν) x)‖)
      atTop (𝓝 0)) {C : ℝ}
    (hC : ∀ ν, ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm (η ν) x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ℕ → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hg : ∀ ν, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      (g ν).val x = η ν x • f.val x)
    (hg' : ∀ ν, g ν ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    Tendsto (fun ν ↦ weakDbarOne E Ω ψ₂ ψ₃ ⟨g ν, hg' ν⟩) atTop
      (𝓝 (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩)) := by
  set u := weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩
  set d := fun ν x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm (η ν) x)‖
  set a := fun x ↦ √(max C 0 * Real.exp (ψ₃ x - ψ₂ x))
  have hpt := fun ν ↦ norm_weakDbarOne_sub_smul_le hΩ hψ₂ hψ₃ (hη ν) (hB ν) (hC ν) hf (hg ν)
    (hg' ν)
  have hΩ₃ : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃, x ∈ Ω :=
    ae_weightedRestrict_mem hΩ.measurableSet
  -- The term `|∂̄(η ν)| |f|` is at most `a |f|`, which is square integrable for the weight `ψ₃`.
  have ha : MemLp (fun x ↦ a x * ‖f.val x‖) 2
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃) :=
    memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul hψ₂ hψ₃ f.val.memLp_norm (le_max_right C 0)
  -- Pointwise, `|S (g ν) - S f| ≤ |η ν - 1| |S f| + |∂̄(η ν)| |f|`.
  have hle (ν : ℕ) (x : M)
      (hx : ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨g ν, hg' ν⟩).val x - η ν x • u.val x‖ ≤
        d ν x * ‖f.val x‖) :
      ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨g ν, hg' ν⟩).val x - u.val x‖ ≤
        ‖η ν x - 1‖ * ‖u.val x‖ + d ν x * ‖f.val x‖ := by
    calc _ = ‖(η ν x - 1) • u.val x +
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨g ν, hg' ν⟩).val x - η ν x • u.val x)‖ := by
          rw [sub_smul, one_smul, sub_add_sub_cancel']
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le hx)
  refine tendsto_subtype_rng.2 (LpSection.tendsto_of_ae_tendsto ENNReal.ofNat_ne_top
    (b := fun x ↦ (B + 1) * ‖u.val x‖ + a x * ‖f.val x‖)
    ((u.val.memLp_norm.const_mul (B + 1)).add ha) (.of_forall fun ν ↦ ?_) ?_)
  · filter_upwards [hpt ν, hΩ₃] with x hx hxΩ
    refine (hle ν x hx).trans ?_
    have h₁ : ‖η ν x - 1‖ ≤ B + 1 := (norm_sub_le _ _).trans (by simpa using hB ν x hxΩ)
    have h₂ : d ν x ≤ a x :=
      Real.le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le (hC ν x hxΩ)
    gcongr
  · filter_upwards [ae_all_iff.2 hpt, hΩ₃] with x hx hxΩ
    have hlim : Tendsto (fun ν ↦ ‖η ν x - 1‖ * ‖u.val x‖ + d ν x * ‖f.val x‖) atTop (𝓝 0) := by
      simpa using (((hη₁ x hxΩ).sub_const 1).norm.mul_const _).add
        ((hdη x hxΩ).mul_const ‖f.val x‖)
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ hle ν x (hx ν)) hlim)

end Operators

end SymplecticGeometry

end
