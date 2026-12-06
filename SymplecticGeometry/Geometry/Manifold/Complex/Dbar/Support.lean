/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCutoff
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import SymplecticGeometry.MeasureTheory.OuterMeasure.AE
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms do not enlarge supports

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₁`, `ψ₂`, `ψ₃` weights continuous on `Ω`, `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂`
the weak `∂̄` on functions, with Hilbert adjoint `T†`, and
`S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃` the weak `∂̄` on `(0,1)`-forms. Let `K ⊆ Ω` be
compact and `F` a square-integrable `(0,1)`-form of weight `ψ₂` that vanishes almost everywhere
outside `K`. Then `T† F`, if `F` is in the domain of `T†`, and `S F`, if `F` is in the domain of
`S`, vanish almost everywhere outside `K`: both operators are local.

The proof follows Hörmander's use of cut-offs in §4.1. Given `x ∉ K`, take a smooth real cut-off
`η` equal to `1` on a neighbourhood of `K`, whose support is a compact subset of `Ω` that misses
`x`. Then `η F = F` almost everywhere, and `∂̄η` vanishes on `K`, where `F` lives. The cut-off
formulas `SymplecticGeometry.adjoint_weakDbar_apply_of_ae_eq_smul` (`Dbar/AdjointCutoff.lean`)
and `SymplecticGeometry.weakDbarOne_apply_of_ae_eq_smul` (`Dbar/DomainCutoff.lean`) then give
`T† F = η T† F` and `S F = η S F` almost everywhere, since their error terms pair `∂̄η` with `F`.
Both vanish near `x`, where `η` does. As `M` is second countable, the local statements give the
global one (`MeasureTheory.ae_imp_of_forall_mem_nhds`).

## Main results

* `SymplecticGeometry.exists_norm_dbarRoughForm_sq_mul_exp_le`: for `ζ` smooth on `Ω` whose
  support is a compact subset of `Ω`, the bound `|∂̄ζ|² e^{-ψ'} ≤ C e^{-ψ}` of the cut-off
  lemmas holds on `Ω` for some `C`.
* `SymplecticGeometry.adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero`: `T† F` vanishes almost
  everywhere outside `K`.
* `SymplecticGeometry.weakDbarOne_ae_eq_zero_of_ae_eq_zero`: `S F` vanishes almost everywhere
  outside `K`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1.
-/

public section

noncomputable section

open Bundle ComplexConjugate MeasureTheory Set Filter TauCeti
open scoped ContDiff Manifold InnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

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

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- A cut-off for a point off `K`: for `K ⊆ Ω` compact and `x ∉ K`, a function `η : M → ℂ`, smooth
on `Ω`, with `|η| ≤ 1` on `Ω` and `η̄ = η`, equal to `1` near `K`, vanishing near `x` (the
complement of its closed support is a neighbourhood of `x`), and with the bound of the cut-off
lemmas for the weights `ψ`, `ψ'`.
The common step of `adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero` and
`weakDbarOne_ae_eq_zero_of_ae_eq_zero`. -/
private theorem exists_cutoff_of_notMem (hΩ : IsOpen Ω) {ψ ψ' : M → ℝ}
    (hψ : ContinuousOn ψ Ω) (hψ' : ContinuousOn ψ' Ω) {K : Set M} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {x : M} (hx : x ∉ K) :
    ∃ η : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω ∧ (∀ y ∈ Ω, ‖η y‖ ≤ 1) ∧
      (fun y ↦ conj (η y)) = η ∧ (∀ᶠ y in 𝓝ˢ K, η y = 1) ∧ (tsupport η)ᶜ ∈ 𝓝 x ∧
      ∃ C, ∀ y ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) y
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η y)‖ ^ 2 *
        Real.exp (-ψ' y) ≤ C * Real.exp (-ψ y) := by
  have : FiniteDimensional ℝ E := .complexToReal E
  obtain ⟨σ, hσ, hσ1, hσc, hσΩ, hσI⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E)
    (hΩ.inter isOpen_compl_singleton)
    (subset_inter hKΩ fun y hy h ↦ hx (by rwa [mem_singleton_iff.1 h] at hy))
  set η : M → ℂ := fun y ↦ (σ y : ℂ)
  have hts : tsupport η = tsupport σ := by
    simp only [tsupport, Function.support, η, ne_eq, Complex.ofReal_eq_zero]
  have hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω :=
    (Complex.ofRealCLM.contMDiff.comp hσ).contMDiffOn
  have hηΩ : tsupport η ⊆ Ω := hts ▸ hσΩ.trans inter_subset_left
  refine ⟨η, hη, fun y _ ↦ ?_, funext fun y ↦ Complex.conj_ofReal _, ?_,
    (isClosed_tsupport η).isOpen_compl.mem_nhds fun h ↦ (hσΩ (hts ▸ h)).2 rfl,
    exists_norm_dbarRoughForm_sq_mul_exp_le hΩ hψ hψ' hη (hts ▸ hσc) hηΩ⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (hσI y).1]
    exact (hσI y).2
  · filter_upwards [hσ1] with y hy
    simp [η, hy]

/-- **The adjoint of the weak `∂̄` does not enlarge supports.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights continuous on `Ω`, and `K ⊆ Ω` compact. If `F` is in the domain of the Hilbert adjoint
`T†` of `T = weakDbar E Ω ψ₁ ψ₂` and vanishes almost everywhere outside `K`, then so does
`T† F`. -/
theorem adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFK : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, x ∉ K → F.val x = 0) :
    ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁, x ∉ K →
      (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
        Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x = 0 := by
  refine ae_imp_of_forall_mem_nhds (s := Kᶜ)
    (μ := weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) fun x hx ↦ ?_
  obtain ⟨η, hη, hηB, hηc, hη1, hηx, C, hC⟩ := exists_cutoff_of_notMem (E := E) hΩ hψ₁ hψ₂ hK hKΩ hx
  refine ⟨_, hηx, ?_⟩
  have hv : ∀ᵐ y ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      F.val y = η y • F.val y := by
    filter_upwards [hFK] with y hy
    by_cases hyK : y ∈ K
    · rw [hη1.self_of_nhdsSet y hyK, one_smul]
    · rw [hy hyK, smul_zero]
  have hFK' := (ae_weightedRestrict_iff (hψ₁.aemeasurable hΩ.measurableSet)).2
    ((ae_weightedRestrict_iff (hψ₂.aemeasurable hΩ.measurableSet)).1 hFK)
  have key := adjoint_weakDbar_apply_of_ae_eq_smul hΩ hψ₁ hψ₂ hη hηB (C := C)
    (by rw [hηc]; exact hC) hF hv hF
  filter_upwards [key, hFK'] with y hy hyF hyη
  rw [hy, image_eq_zero_of_notMem_tsupport hyη, zero_mul, zero_sub, neg_eq_zero, hηc]
  by_cases hyK : y ∈ K
  · rw [SmoothAlmostComplexStructure.dbarRoughForm_of_eventuallyEq_const _
      (hη1.filter_mono (nhds_le_nhdsSet hyK)), map_zero, inner_zero_left, mul_zero]
  · rw [hyF hyK, inner_zero_right, mul_zero]

/-- **The weak `∂̄` on `(0,1)`-forms does not enlarge supports.** Let `Ω` be open, `ψ₂`, `ψ₃`
weights continuous on `Ω`, and `K ⊆ Ω` compact. If `f` is in the domain of
`S = weakDbarOne E Ω ψ₂ ψ₃` and vanishes almost everywhere outside `K`, then so does `S f`. -/
theorem weakDbarOne_ae_eq_zero_of_ae_eq_zero (hΩ : IsOpen Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω) {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    (hfK : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, x ∉ K → f.val x = 0) :
    ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃, x ∉ K →
      (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x = 0 := by
  refine ae_imp_of_forall_mem_nhds (s := Kᶜ)
    (μ := weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃) fun x hx ↦ ?_
  obtain ⟨η, hη, hηB, -, hη1, hηx, C, hC⟩ := exists_cutoff_of_notMem (E := E) hΩ hψ₂ hψ₃ hK hKΩ hx
  refine ⟨_, hηx, ?_⟩
  have hv : ∀ᵐ y ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      f.val y = η y • f.val y := by
    filter_upwards [hfK] with y hy
    by_cases hyK : y ∈ K
    · rw [hη1.self_of_nhdsSet y hyK, one_smul]
    · rw [hy hyK, smul_zero]
  have hfK' := (ae_weightedRestrict_iff (hψ₃.aemeasurable hΩ.measurableSet)).2
    ((ae_weightedRestrict_iff (hψ₂.aemeasurable hΩ.measurableSet)).1 hfK)
  have key := weakDbarOne_apply_of_ae_eq_smul hΩ (hψ₂.aemeasurable hΩ.measurableSet)
    (hψ₃.aemeasurable hΩ.measurableSet) hη hηB hC hf hv hf
  filter_upwards [key, hfK'] with y hy hyf hyη
  rw [← (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) y).symm.map_eq_zero_iff, hy,
    image_eq_zero_of_notMem_tsupport hyη, RoughForm.wedgeWith_apply']
  by_cases hyK : y ∈ K
  · rw [SmoothAlmostComplexStructure.dbarRoughForm_of_eventuallyEq_const _
      (hη1.filter_mono (nhds_le_nhdsSet hyK)), ContinuousAlternatingMap.pairedWedge_zero_left,
      add_zero, ← map_smul, zero_smul, map_zero]
  · rw [hyf hyK, map_zero, ContinuousAlternatingMap.pairedWedge_zero_right, add_zero,
      ← map_smul, zero_smul, map_zero]

end SymplecticGeometry

end
