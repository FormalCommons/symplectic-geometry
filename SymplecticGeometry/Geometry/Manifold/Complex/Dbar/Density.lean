/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameApprox
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCutoff
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Joint graph-norm density of smooth `(0,1)`-forms with compact support

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`,
`T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` and `S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃`.

For a class `F` of square-integrable `(0,1)`-forms in the domains of the Hilbert adjoint `T†`
and of `S`, vanishing almost everywhere off a compact `K ⊆ Ω`, this file builds smooth
`(0,1)`-forms `fₙ` with compact support in `Ω` whose classes `Fₙ` lie in both domains, with
`Fₙ → F`, `T† Fₙ → T† F` and `S Fₙ → S F` at the same time. This is the density step in
Hörmander's proof that the weighted `L²` estimate for smooth forms with compact support extends
to the domains of `T†` and `S`.

The proof glues the one-chart statement
`SymplecticGeometry.exists_smoothForm_tendsto_of_ae_eq_zero_off_extChartAt_symm_image` of
`Dbar/CoordFrameApprox.lean`. Tau Ceti's `IsCompact.exists_finset_contMDiff_sum_eq_one` gives
finitely many points `pᵢ ∈ K` and smooth functions `ρᵢ ≥ 0`, each with compact support in the
chart piece `unitaryCoframeDomain E pᵢ ∩ Ω`, with `∑ ᵢ ρᵢ ≤ 1` everywhere and `∑ ᵢ ρᵢ = 1` on
`K`. The classes `vᵢ` of `ρᵢ F` lie in both domains by the cut-off lemmas
`SymplecticGeometry.mem_domain_adjoint_weakDbar_of_ae_eq_smul` and
`SymplecticGeometry.mem_domain_weakDbarOne_of_ae_eq_smul`, whose bounds hold by
`SymplecticGeometry.exists_norm_dbarRoughForm_sq_mul_exp_le`. Each `vᵢ` vanishes off the support
of `ρᵢ`, so the one-chart statement approximates it. Since `∑ ᵢ ρᵢ = 1` on `K` and `F` vanishes
off `K`, `∑ ᵢ vᵢ = F`, and the sums of the approximations converge, by linearity of `T†` and
`S`.

## Main results

* `SymplecticGeometry.exists_smoothForm_tendsto_of_ae_eq_zero_off_isCompact`: the joint
  approximation by smooth `(0,1)`-forms with compact support in `Ω`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle ComplexConjugate Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable {Ω : Set M}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
  [BorelSpace E] {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- **Joint graph-norm density of smooth `(0,1)`-forms with compact support.** Let `Ω` be open,
`ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`. Let `F` be a class of
square-integrable `(0,1)`-forms of weight `ψ₂`, in the domains of the Hilbert adjoint `T†` of
`T = weakDbar E Ω ψ₁ ψ₂` and of `S = weakDbarOne E Ω ψ₂ ψ₃`, vanishing almost everywhere off a
compact `K ⊆ Ω`. Then there are smooth `(0,1)`-forms `fₙ` with compact support in `Ω`, and
classes `Fₙ` in the domains of `T†` and of `S` represented by them, such that `Fₙ → F`,
`T† Fₙ → T† F` and `S Fₙ → S F`. -/
theorem exists_smoothForm_tendsto_of_ae_eq_zero_off_isCompact (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω) (hψ₃ : ContinuousOn ψ₃ Ω)
    {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hFT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    (hF0 : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂, x ∉ K → F.val x = 0) :
    ∃ (f : ℕ → SmoothForm 𝓘(ℝ, E) M ℂ 1)
      (Fₙ : ℕ → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂))
      (hFₙT : ∀ n, Fₙ n ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
      (hFₙS : ∀ n, Fₙ n ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain),
      (∀ n, (f n).IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) ∧
      (∀ n, HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) (f n).val) ∧
      (∀ n, tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (f n).val ⊆ Ω) ∧
      (∀ n, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (Fₙ n).val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x ((f n).val x)) ∧
      Tendsto Fₙ atTop (𝓝 F) ∧
      Tendsto (fun n ↦ LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨Fₙ n, hFₙT n⟩) atTop
        (𝓝 (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩)) ∧
      Tendsto (fun n ↦ weakDbarOne E Ω ψ₂ ψ₃ ⟨Fₙ n, hFₙS n⟩) atTop
        (𝓝 (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩)) := by
  classical
  -- A finite partition of unity on `K` by functions with compact support in chart pieces.
  obtain ⟨s, ρ, hρU, hρc, hρ0, hρ1, hρK⟩ := hK.exists_finset_contMDiff_sum_eq_one 𝓘(ℝ, E)
    (n := (∞ : ℕ∞ω)) le_rfl (U := fun p : K ↦ unitaryCoframeDomain E (p : M) ∩ Ω)
    (fun p ↦ (isOpen_unitaryCoframeDomain _).inter hΩ)
    fun x hx ↦ ⟨⟨x, hx⟩, mem_unitaryCoframeDomain_self _, hKΩ hx⟩
  set η : s → M → ℂ := fun i x ↦ (ρ i x : ℂ)
  have hη (i : s) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (η i) Ω :=
    (Complex.ofRealCLM.contMDiff.comp (ρ i).contMDiff).contMDiffOn
  have hηB (i : s) (x : M) : ‖η i x‖ ≤ 1 := by
    simp only [η, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ0 i x)]
    exact (Finset.single_le_sum (fun j _ ↦ hρ0 j x) i.property).trans (hρ1 x)
  have hηc (i : s) : (fun y ↦ conj (η i y)) = η i := funext fun y ↦ Complex.conj_ofReal _
  have hηs (i : s) : tsupport (η i) ⊆ tsupport (ρ i) :=
    tsupport_comp_subset Complex.ofReal_zero _
  have hηsc (i : s) : IsCompact (tsupport (η i)) :=
    IsCompact.of_isClosed_subset (hρc i) (isClosed_tsupport _) (hηs i)
  have hηsΩ (i : s) : tsupport (η i) ⊆ Ω := (hηs i).trans ((hρU i).trans inter_subset_right)
  -- The pieces `vᵢ` of `F`, in both domains.
  choose v hv using fun i : s ↦ ComplexL2Form.exists_ofType_ae_eq_smul F
    ((Complex.continuous_ofReal.comp (ρ i).contMDiff.continuous).aestronglyMeasurable (μ :=
      (riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)) (ae_of_all _ (hηB i))
  have hvT (i : s) : v i ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain := by
    obtain ⟨C, hC⟩ := exists_norm_dbarRoughForm_sq_mul_exp_le hΩ hψ₁ hψ₂.continuousOn (hη i)
      (hηsc i) (hηsΩ i)
    exact mem_domain_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂.continuousOn (hη i)
      (fun x _ ↦ hηB i x) (C := C) (by rwa [hηc i]) hFT (hv i)
  have hvS (i : s) : v i ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain := by
    obtain ⟨C, hC⟩ := exists_norm_dbarRoughForm_sq_mul_exp_le hΩ hψ₂.continuousOn hψ₃ (hη i)
      (hηsc i) (hηsΩ i)
    exact mem_domain_weakDbarOne_of_ae_eq_smul hΩ
      (hψ₂.continuousOn.aemeasurable hΩ.measurableSet) (hψ₃.aemeasurable hΩ.measurableSet)
      (hη i) (fun x _ ↦ hηB i x) hC hFS (hv i)
  -- Each piece vanishes off the chart preimage of the compact set `φᵢ '' tsupport ρᵢ`.
  have hsrc (i : s) : tsupport (ρ i) ⊆ (extChartAt 𝓘(ℝ, E) ((i : K) : M)).source :=
    fun y hy ↦ unitaryCoframeDomain_subset_extChartAt_source _ (hρU i hy).1
  have hKi (i : s) : IsCompact (extChartAt 𝓘(ℝ, E) ((i : K) : M) '' tsupport (ρ i)) :=
    IsCompact.image_of_continuousOn (hρc i) ((continuousOn_extChartAt _).mono (hsrc i))
  have hv0 (i : s) : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      x ∉ (extChartAt 𝓘(ℝ, E) ((i : K) : M)).symm ''
        (extChartAt 𝓘(ℝ, E) ((i : K) : M) '' tsupport (ρ i)) → (v i).val x = 0 := by
    filter_upwards [hv i] with x hx hxK
    have hxρ : x ∉ tsupport (ρ i) := fun h ↦
      hxK ⟨_, mem_image_of_mem _ h, (extChartAt 𝓘(ℝ, E) _).left_inv (hsrc i h)⟩
    rw [hx]
    simp [image_eq_zero_of_notMem_tsupport hxρ]
  choose g G hGT hGS hgJ hgc hgs hGg hG hGT' hGS' using fun i : s ↦
    exists_smoothForm_tendsto_of_ae_eq_zero_off_extChartAt_symm_image ((i : K) : M) hΩ hψ₁ hψ₂
      hψ₃ (hKi i) (image_mono (hρU i)) (hvT i) (hvS i) (hv0 i)
  -- The pieces add up to `F`.
  have hsum : ∑ i, v i = F := by
    refine Subtype.ext ((TauCeti.LpSection.ext_iff _ _).2 ?_)
    filter_upwards [TauCeti.LpSection.coeFn_sum Finset.univ fun i ↦ (v i).val,
      ae_all_iff.2 hv, hF0] with x h₁ h₂ h₃
    rw [Submodule.coe_sum, h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i, ← Finset.sum_smul]
    by_cases hxK : x ∈ K
    · have h1 : ∑ i : s, ρ i x = 1 := (Finset.sum_coe_sort s fun j ↦ ρ j x).trans (hρK x hxK)
      rw [show (∑ i : s, (Complex.ofReal ∘ ⇑(ρ i)) x) = 1 by
        simp only [Function.comp_apply]; exact_mod_cast h1, one_smul]
    · rw [h₃ hxK, smul_zero]
  -- `T†` and `S` of a finite sum.
  have hTsum {x : s → _} (hx : ∀ i, x i ∈ (LinearPMap.adjoint (𝕜 := ℂ)
      (weakDbar E Ω ψ₁ ψ₂)).domain) :
      LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)
          ⟨∑ i, x i, Submodule.sum_mem _ fun i _ ↦ hx i⟩ =
        ∑ i, LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨x i, hx i⟩ := by
    simp_rw [← LinearPMap.toFun_eq_coe]
    rw [← map_sum]
    exact congrArg _ (Subtype.ext (by simp))
  have hSsum {x : s → _} (hx : ∀ i, x i ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
      weakDbarOne E Ω ψ₂ ψ₃ ⟨∑ i, x i, Submodule.sum_mem _ fun i _ ↦ hx i⟩ =
        ∑ i, weakDbarOne E Ω ψ₂ ψ₃ ⟨x i, hx i⟩ := by
    simp_rw [← LinearPMap.toFun_eq_coe]
    rw [← map_sum]
    exact congrArg _ (Subtype.ext (by simp))
  have hFT' : LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩ =
      ∑ i, LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨v i, hvT i⟩ := by
    rw [← hTsum hvT]
    exact congrArg _ (Subtype.ext hsum.symm)
  have hFS' : weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩ = ∑ i, weakDbarOne E Ω ψ₂ ψ₃ ⟨v i, hvS i⟩ := by
    rw [← hSsum hvS]
    exact congrArg _ (Subtype.ext hsum.symm)
  -- The sums of the approximations.
  have hval (n : ℕ) : (∑ i, g i n).val = ∑ i, (g i n).val := Submodule.coe_sum _ _ _
  have hts (n : ℕ) : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (∑ i, g i n).val ⊆
      ⋃ i ∈ Finset.univ, tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (g i n).val := by
    rw [hval, Finset.sum_fn]
    refine closure_minimal ((Finset.support_sum _ _).trans ?_)
      (isClosed_biUnion_finset fun i _ ↦ isClosed_tsupport _)
    exact iUnion₂_mono fun i _ ↦ subset_tsupport _
  refine ⟨fun n ↦ ∑ i, g i n, fun n ↦ ∑ i, G i n,
    fun n ↦ Submodule.sum_mem _ fun i _ ↦ hGT i n, fun n ↦ Submodule.sum_mem _ fun i _ ↦ hGS i n,
    fun n ↦ Finset.sum_induction _
      (fun φ : SmoothForm 𝓘(ℝ, E) M ℂ 1 ↦
        φ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
      (fun _ _ ha hb ↦ ha.add hb) (SmoothForm.isOfType_zero_iff.2 rfl) fun i _ ↦ hgJ i n,
    fun n ↦ (Finset.isCompact_biUnion _ fun i _ ↦ hgc i n).of_isClosed_subset
      (isClosed_tsupport _) (hts n),
    fun n ↦ (hts n).trans (iUnion₂_subset fun i _ ↦ (hgs i n).trans inter_subset_right),
    fun n ↦ ?_, ?_, ?_, ?_⟩
  · filter_upwards [TauCeti.LpSection.coeFn_sum Finset.univ fun i ↦ (G i n).val,
      ae_all_iff.2 fun i ↦ hGg i n] with x h₁ h₂
    rw [Submodule.coe_sum, h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i, ← map_sum, hval,
      Finset.sum_apply]
  · rw [← hsum]
    exact tendsto_finsetSum _ fun i _ ↦ hG i
  · simp_rw [hTsum fun i ↦ hGT i _, hFT']
    exact tendsto_finsetSum _ fun i _ ↦ hGT' i
  · simp_rw [hSsum fun i ↦ hGS i _, hFS']
    exact tendsto_finsetSum _ fun i _ ↦ hGS' i

end SymplecticGeometry

end
