/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.BasicEstimate
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCutoff.Tendsto
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Density
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.MeasureTheory.Function.LocallyIntegrable
import SymplecticGeometry.MeasureTheory.Function.LpSection.Fatou
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# The basic estimate on the domains of `T†` and `S`

Let `M` be a complex manifold with a smooth Riemannian metric and its volume `μ`, `L ⊆ M` compact
and `ρ` smooth near `L` and strictly plurisubharmonic at every point of `L`. For an open `Ω ⊆ L`,
`t ≥ 0`, and `χ`, `σ` smooth on `Ω`, consider the weights `φ₁ = t ρ + χ - 2 σ`,
`φ₂ = t ρ + χ - σ`, `φ₃ = t ρ + χ` and the weak operators `T = weakDbar E Ω φ₁ φ₂` and
`S = weakDbarOne E Ω φ₂ φ₃`. The estimate
`SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add` of
`Dbar/BasicEstimate.lean` holds for smooth `(0,1)`-forms with compact support. This file extends
it to every class `F` in the domains of the Hilbert adjoint `T†` and of `S`, provided that the
term in `‖dσ‖²` is absorbed by the Levi form of `χ`, `C ‖dσ‖² ⟪v, v⟫ ≤ a Re L_χ(v, v)`, and that
`Ω` has cut-offs `η ν` whose differentials are bounded by `e^{σ / 2}`:
`(a t - A) ∫_Ω |F|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)`.

The proof is Hörmander's density argument, in three steps.

* For smooth forms `f` with support in `L ∩ Ω`, apply the estimate of `Dbar/BasicEstimate.lean`
  with `l` equal to `C / a ‖dσ'‖²` on the support of `f` and to `0` off it, where `σ'` is a global
  smooth function equal to `σ` near the support of `f`. Then `l` is measurable, and the term in
  `‖dσ‖²` cancels on the support of `f`
  (`SymplecticGeometry.exists_mul_setIntegral_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add`).
* For classes vanishing off a compact subset of `Ω`, approximate jointly in the graph norms of
  `T†` and `S` by smooth forms
  (`SymplecticGeometry.exists_smoothForm_tendsto_of_ae_eq_zero_off_isCompact`).
* For general `F`, the classes of `η ν F` vanish off compact subsets of `Ω` and converge to `F`
  jointly in both graph norms, since `|∂̄η_ν|² ≤ K² e^{σ}`
  (`SymplecticGeometry.exists_tendsto_adjoint_weakDbar_weakDbarOne_of_ae_eq_smul`, which puts
  together `SymplecticGeometry.tendsto_adjoint_weakDbar_of_ae_eq_smul` and
  `SymplecticGeometry.tendsto_weakDbarOne_of_ae_eq_smul`).

In the last two steps the weight `e^{-σ}` relating the norms for `φ₂` and `φ₃` need not be
bounded, so the left side passes to the limit by Fatou's lemma
(`TauCeti.LpSection.lintegral_enorm_pow_mul_le_liminf_of_tendsto`), and is stated as a lower
Lebesgue integral.

## Main results

* `SymplecticGeometry.exists_tendsto_adjoint_weakDbar_weakDbarOne_of_ae_eq_smul`: cut-offs by
  real functions converge in the graph norms of `T†` and `S` at once.
* `SymplecticGeometry.exists_mul_setIntegral_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add`: the
  basic estimate for smooth forms with support in `L ∩ Ω`, with the term in `‖dσ‖²` absorbed.
* `SymplecticGeometry.exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add`: the basic estimate
  on the domains of `T†` and `S`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, Lemma 4.1.3, §4.2 and §5.2.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII,
  §6.
-/

public section

noncomputable section

open Bundle ComplexConjugate Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **Real cut-offs converge in the graph norms of `T†` and `S` at once.** Let `Ω` be open,
`ψ₁`, `ψ₂`, `ψ₃` weights continuous on `Ω`, `T = weakDbar E Ω ψ₁ ψ₂` and
`S = weakDbarOne E Ω ψ₂ ψ₃`. Let `η ν : M → ℝ` be smooth on `Ω` with values in `[0, 1]`, with
`|∂̄η_ν|² e^{-ψ₂} ≤ C e^{-ψ₁}` and `|∂̄η_ν|² e^{-ψ₃} ≤ C e^{-ψ₂}` on `Ω` for the Hermitian Gram
norm, and with `η ν x → 1` and `|∂̄η_ν x| → 0` at every `x ∈ Ω`. Then for every `F` in the
domains of the Hilbert adjoint `T†` and of `S` there are classes `v ν` of `η ν F` in both domains
with `v ν → F`, `T† (v ν) → T† F` and `S (v ν) → S F`. -/
theorem exists_tendsto_adjoint_weakDbar_weakDbarOne_of_ae_eq_smul {Ω : Set M} (hΩ : IsOpen Ω)
    {ψ₁ ψ₂ ψ₃ : M → ℝ} (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω) {η : ℕ → M → ℝ} (hη : ∀ ν, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (η ν) Ω)
    (hη01 : ∀ ν x, η ν x ∈ Icc 0 1) {C : ℝ}
    (hCT : ∀ ν, ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ (η ν y : ℂ)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    (hCS : ∀ ν, ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ (η ν y : ℂ)) x)‖ ^ 2 * Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    (hη1 : ∀ x ∈ Ω, Tendsto (fun ν ↦ η ν x) atTop (𝓝 1))
    (hdη : ∀ x ∈ Ω, Tendsto (fun ν ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ (η ν y : ℂ)) x)‖) atTop (𝓝 0))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ∃ (v : ℕ → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂))
      (hvT : ∀ ν, v ν ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
      (hvS : ∀ ν, v ν ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain),
      (∀ ν, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (v ν).val x = (η ν x : ℂ) • F.val x) ∧
      Tendsto v atTop (𝓝 F) ∧
      Tendsto (fun ν ↦ LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨v ν, hvT ν⟩) atTop
        (𝓝 (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hT⟩)) ∧
      Tendsto (fun ν ↦ weakDbarOne E Ω ψ₂ ψ₃ ⟨v ν, hvS ν⟩) atTop
        (𝓝 (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hS⟩)) := by
  set ηc : ℕ → M → ℂ := fun ν x ↦ (η ν x : ℂ)
  have hηcs (ν : ℕ) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (ηc ν) Ω :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hη ν)
  have hηB (ν : ℕ) (x : M) : ‖ηc ν x‖ ≤ 1 := by
    simpa [ηc, abs_of_nonneg (hη01 ν x).1] using (hη01 ν x).2
  -- The conjugate of a real function is itself.
  have hconj (ν : ℕ) : (fun y ↦ conj (ηc ν y)) = ηc ν := funext fun y ↦ Complex.conj_ofReal _
  have hη1' (x : M) (hx : x ∈ Ω) : Tendsto (fun ν ↦ ηc ν x) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp (hη1 x hx)
    rw [Complex.ofReal_one] at h
    exact h
  have hψ₂m := hψ₂.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hψ₃m := hψ₃.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  choose v hv using fun ν ↦ ComplexL2Form.exists_ofType_ae_eq_smul F
    (((hηcs ν).continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous) (ae_of_all _ (hηB ν))
  have hCT' (ν : ℕ) : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
        (fun y ↦ conj (ηc ν y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x) := by
    rw [hconj]
    exact hCT ν
  have hvT (ν : ℕ) := mem_domain_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ (hηcs ν)
    (fun x _ ↦ hηB ν x) (hCT' ν) hT (hv ν)
  have hvS (ν : ℕ) := mem_domain_weakDbarOne_of_ae_eq_smul hΩ hψ₂m hψ₃m (hηcs ν)
    (fun x _ ↦ hηB ν x) (hCS ν) hS (hv ν)
  refine ⟨v, hvT, hvS, hv, ComplexL2Form.tendsto_ofType_of_ae_eq_smul (K := 1)
    (.of_forall fun ν ↦ ae_of_all _ (hηB ν))
      ((ae_weightedRestrict_mem hΩ.measurableSet).mono hη1') F hv,
    tendsto_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ hηcs (fun ν x _ ↦ hηB ν x) hCT' hη1'
      (fun x hx ↦ by simp_rw [hconj]; exact hdη x hx) hT hv,
    tendsto_weakDbarOne_of_ae_eq_smul hΩ hψ₂m hψ₃m hηcs (fun ν x _ ↦ hηB ν x) hη1' hdη hCS hS hv
      hvS⟩

/-- **The basic estimate for smooth forms, with the gradient term absorbed.** Let `M` be a complex
manifold with a smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `L ⊆ M` compact, and `ρ`
smooth on an open set `W ⊇ L` and strictly plurisubharmonic at every point of `L`. Then there are
constants `a > 0`, `A ≥ 0` and `C ≥ 0` with the following property. Let `Ω` be open with `ρ`
smooth on `Ω`, `t ≥ 0`, and `χ` and `σ` smooth on `Ω` with
`C ‖dσ‖² ⟪v, v⟫ ≤ a Re L_χ(x)(v, v)` for every tangent vector `v` at `x ∈ Ω` (`L_χ` being the
Levi form). Consider the weights `φ₁ = t ρ + χ - 2 σ`, `φ₂ = t ρ + χ - σ` and `φ₃ = t ρ + χ`, and
the weak operators `T = weakDbar E Ω φ₁ φ₂` and `S = weakDbarOne E Ω φ₂ φ₃`. Then for every smooth
`(0,1)`-form `f` with support in `L ∩ Ω`, whose class `F` lies in the domains of the Hilbert
adjoint `T†` and of `S`, `(a t - A) ∫_Ω |f|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)`, `|f|` being the
Hermitian Gram norm. -/
theorem exists_mul_setIntegral_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add {L W : Set M}
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) {ρ : M → ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0,
      ∀ Ω : Set M, IsOpen Ω → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ Ω → ∀ t : ℝ, 0 ≤ t →
      ∀ χ σ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫ ≤ a * (manifoldLeviForm E χ x v v).re) →
      ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 1,
      f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 →
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ L ∩ Ω →
      ∀ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + χ - σ)),
      (∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + χ - σ),
        F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x)) →
      ∀ (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ)
          (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ))).domain)
        (hS : F ∈ (weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ)).domain),
      (a * t - A) * ∫ x in Ω,
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        C * (‖LinearPMap.adjoint (𝕜 := ℂ)
              (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ)) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ) ⟨F, hS⟩‖ ^ 2) := by
  obtain ⟨a, ha, A, hA, C, hC, hest⟩ :=
    exists_setIntegral_mul_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add hL hW hLW hρ hsp
  refine ⟨a, ha, A, hA, C, hC,
    fun Ω hΩ hρΩ t ht χ σ hχ hσ hσL f hf hfL F hF hT hS ↦ ?_⟩
  set Kf := tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hKfΩ : Kf ⊆ Ω := fun x hx ↦ (hfL hx).2
  have hKf : IsCompact Kf := hL.of_isClosed_subset (isClosed_tsupport _) fun x hx ↦ (hfL hx).1
  have hf0 (x : M) (hx : x ∉ Kf) : f.val x = 0 := image_eq_zero_of_notMem_tsupport hx
  -- A global smooth function equal to `σ` near the support of `f`.
  obtain ⟨σ', hσ', -, -, hσσ'⟩ := hKf.exists_contMDiff_hasCompactSupport_eventuallyEq
    𝓘(ℝ, E) hΩ hKfΩ hσ
  have hdσ (x : M) (hx : x ∈ Kf) : mvfderiv 𝓘(ℝ, E) σ' x = mvfderiv 𝓘(ℝ, E) σ x :=
    (hσσ'.filter_mono (nhds_le_nhdsSet hx)).mvfderiv_eq
  have hσc : Continuous fun x ↦ ‖mvfderiv 𝓘(ℝ, E) σ' x‖ := by
    simpa only [TauCeti.Manifold.norm_mgradient_eq_norm_mvfderiv] using
      TauCeti.Manifold.continuous_norm_mgradient (I := 𝓘(ℝ, E)) (hσ'.of_le (by simp))
  -- The estimate of `Dbar/BasicEstimate.lean` with `l = C / a ‖dσ‖²` on the support of `f` and
  -- `l = 0` off it, for which the coefficient `a l - C ‖dσ‖²` vanishes on the support of `f`.
  set l : M → ℝ := Kf.indicator fun x ↦ C / a * ‖mvfderiv 𝓘(ℝ, E) σ' x‖ ^ 2
  have hlm : AEMeasurable l ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    (((hσc.pow 2).const_mul _).measurable.indicator
      (isClosed_tsupport _).measurableSet).aemeasurable
  have hl0 (x : M) (_ : x ∈ Ω) : 0 ≤ l x := indicator_nonneg (fun _ _ ↦ by positivity) x
  have hlL (x : M) (hx : x ∈ Ω) (v : TangentSpace 𝓘(ℝ, E) x) :
      l x * ⟪v, v⟫ ≤ (manifoldLeviForm E χ x v v).re := by
    have h := hσL x hx v
    by_cases hxK : x ∈ Kf
    · simp only [l, indicator_of_mem hxK, hdσ x hxK]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ ha]
      linarith
    · simp only [l, indicator_of_notMem hxK, zero_mul]
      have h0 : 0 ≤ C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫ :=
        mul_nonneg (by positivity) real_inner_self_nonneg
      exact (mul_nonneg_iff_of_pos_left ha).1 (h0.trans h)
  rw [← integral_const_mul]
  refine (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_).trans_le
    (hest Ω hΩ hρΩ t ht χ σ hχ hσ l hlm hl0 hlL f hf hfL F hF hT hS)
  by_cases hxK : x ∈ Kf
  · have : a * l x = C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 := by
      simp only [l, indicator_of_mem hxK, hdσ x hxK]
      field_simp
    rw [this]
    ring
  · simp [hf0 x hxK]

/-- **The basic estimate on the domains of `T†` and `S`.** Let `M` be a complex manifold with a
smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `L ⊆ M` compact, and `ρ` smooth on an open
set `W ⊇ L` and strictly plurisubharmonic at every point of `L`. Then there are constants `a > 0`,
`A ≥ 0` and `C ≥ 0` with the following property. Let `Ω ⊆ L` be open, `t ≥ 0`, and `χ` and `σ`
smooth on `Ω` with `C ‖dσ‖² ⟪v, v⟫ ≤ a Re L_χ(x)(v, v)` for every tangent vector `v` at `x ∈ Ω`
(`L_χ` being the Levi form). Let `η ν` be functions smooth on `Ω`, with support in `Ω` and values
in `[0, 1]`, with `‖dη ν‖² ≤ e^σ` on `Ω`, and with `η ν x → 1` and `dη ν x → 0` at every
`x ∈ Ω`. Consider the weights `φ₁ = t ρ + χ - 2 σ`, `φ₂ = t ρ + χ - σ` and `φ₃ = t ρ + χ`, and
the weak operators `T = weakDbar E Ω φ₁ φ₂` and `S = weakDbarOne E Ω φ₂ φ₃`. Then every
square-integrable `(0,1)`-form `F` of weight `φ₂` in the domains of the Hilbert adjoint `T†` and of
`S` satisfies `(a t - A) ∫_Ω |F|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)`, the integral being a lower
Lebesgue integral and `|F|` the Hermitian Gram norm. -/
theorem exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add {L W : Set M}
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) {ρ : M → ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0,
      ∀ Ω : Set M, IsOpen Ω → Ω ⊆ L → ∀ t : ℝ, 0 ≤ t →
      ∀ χ σ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫ ≤ a * (manifoldLeviForm E χ x v v).re) →
      ∀ η : ℕ → M → ℝ, (∀ ν, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (η ν) Ω) →
      (∀ ν, tsupport (η ν) ⊆ Ω) → (∀ ν x, η ν x ∈ Icc 0 1) →
      (∀ ν, ∀ x ∈ Ω, ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖ ^ 2 ≤ Real.exp (σ x)) →
      (∀ x ∈ Ω, Tendsto (fun ν ↦ η ν x) atTop (𝓝 1)) →
      (∀ x ∈ Ω, Tendsto (fun ν ↦ ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖) atTop (𝓝 0)) →
      ∀ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + χ - σ)),
      ∀ (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ)
          (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ))).domain)
        (hS : F ∈ (weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ)).domain),
      ENNReal.ofReal (a * t - A) *
          ∫⁻ x in Ω, ‖F.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t • ρ + χ) x))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal (C * (‖LinearPMap.adjoint (𝕜 := ℂ)
              (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ)) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ) ⟨F, hS⟩‖ ^ 2)) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨a, ha, A, hA, C, hC, hest⟩ :=
    exists_mul_setIntegral_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add hL hW hLW hρ hsp
  obtain ⟨K, -, hK⟩ := J.exists_norm_toWithHermitianGram_dbarRoughForm_ofReal_le_of_isCompact hL
  refine ⟨a, ha, A, hA, C, hC, fun Ω hΩ hΩL t ht χ σ hχ hσ hσL η hη hηΩ hη01 hdη hη1 hdη0 F hT
    hS ↦ ?_⟩
  have hρΩ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ Ω := hρ.mono (hΩL.trans hLW)
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (t • ρ + χ) Ω :=
    (((contMDiffOn_const : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M ↦ t) Ω).mul hρΩ).congr
      fun x _ ↦ by simp).add hχ
  have hest' := hest Ω hΩ hρΩ t ht χ σ hχ hσ hσL
  clear hest
  -- If `a t - A ≤ 0` there is nothing to prove.
  rcases le_or_gt (a * t - A) 0 with hκ | hκ
  · rw [ENNReal.ofReal_of_nonpos hκ, zero_mul]
    exact zero_le
  set κ := a * t - A
  generalize t • ρ + χ = ψ at F hT hS hψ hest' ⊢
  have hφ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ - σ) Ω := hψ.sub hσ
  have hφ₁ : ContinuousOn (ψ - 2 • σ) Ω := hψ.continuousOn.sub (hσ.continuousOn.const_smul 2)
  have hφ₂m : AEMeasurable (ψ - σ) (μ.restrict Ω) :=
    hφ₂.continuousOn.aemeasurable hΩ.measurableSet
  set T := LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω (ψ - 2 • σ) (ψ - σ))
  set S := weakDbarOne E Ω (ψ - σ) ψ
  -- The left side, as an integral for the weighted measure of `F`.
  set w : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-σ x))
  have hw : AEMeasurable w (μ.weightedRestrict Ω (ψ - σ)) :=
    ((Real.continuous_exp.comp_continuousOn hσ.continuousOn.neg).aemeasurable
      hΩ.measurableSet).ennreal_ofReal.mono_ac weightedRestrict_absolutelyContinuous
  have hlhs (G : ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ))) :
      ∫⁻ x in Ω, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ∂μ =
        ∫⁻ x, ‖G.val x‖ₑ ^ 2 * w x ∂μ.weightedRestrict Ω (ψ - σ) := by
    rw [lintegral_weightedRestrict hφ₂m]
    refine setLIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    simp only [Pi.sub_apply]
    ring
  -- The claim for a class `G`, with the constant divided by `κ`.
  set P : ∀ G : ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ)), G ∈ T.domain →
      G ∈ S.domain → Prop := fun G hGT hGS ↦
    ∫⁻ x, ‖G.val x‖ₑ ^ 2 * w x ∂μ.weightedRestrict Ω (ψ - σ) ≤
      ENNReal.ofReal (C / κ * (‖T ⟨G, hGT⟩‖ ^ 2 + ‖S ⟨G, hGS⟩‖ ^ 2))
  -- The claim passes to limits in both graph norms, by Fatou's lemma.
  have hlim (G : ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ))) (hGT : G ∈ T.domain)
      (hGS : G ∈ S.domain) (Gₙ : ℕ → ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ)))
      (hGₙT : ∀ n, Gₙ n ∈ T.domain) (hGₙS : ∀ n, Gₙ n ∈ S.domain)
      (hP : ∀ n, P (Gₙ n) (hGₙT n) (hGₙS n)) (h₁ : Tendsto Gₙ atTop (𝓝 G))
      (h₂ : Tendsto (fun n ↦ T ⟨Gₙ n, hGₙT n⟩) atTop (𝓝 (T ⟨G, hGT⟩)))
      (h₃ : Tendsto (fun n ↦ S ⟨Gₙ n, hGₙS n⟩) atTop (𝓝 (S ⟨G, hGS⟩))) :
      P G hGT hGS :=
    (LpSection.lintegral_enorm_pow_mul_le_liminf_of_tendsto (tendsto_subtype_rng.1 h₁) 2
      hw).trans ((liminf_le_liminf (.of_forall hP)).trans_eq (ENNReal.tendsto_ofReal
        (((h₂.norm.pow 2).add (h₃.norm.pow 2)).const_mul _)).liminf_eq)
  -- Step 1: smooth forms with compact support in `Ω`.
  have hsmooth (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) (hfJ : f.IsOfType J 0 1)
      (hfc : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
      (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
      (G : ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ))) (hGT : G ∈ T.domain)
      (hGS : G ∈ S.domain)
      (hGf : ∀ᵐ x ∂μ.weightedRestrict Ω (ψ - σ),
        G.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x)) :
      P G hGT hGS := by
    have hf0 (x : M) (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : f.val x = 0 :=
      image_eq_zero_of_notMem_tsupport hx
    set q : M → ℝ := fun x ↦
      ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2
    have h1 : κ * ∫ x in Ω, q x * Real.exp (-ψ x) ∂μ ≤
        C * (‖T ⟨G, hGT⟩‖ ^ 2 + ‖S ⟨G, hGS⟩‖ ^ 2) :=
      hest' f hfJ (fun x hx ↦ ⟨hΩL (hfΩ hx), hfΩ hx⟩) G hGf hGT hGS
    have he : ContinuousOn (fun x ↦ Real.exp (-ψ x)) Ω :=
      Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg
    have iq : IntegrableOn (fun x ↦ q x * Real.exp (-ψ x)) Ω μ :=
      (((f.continuous_toWithHermitianGram.norm_bundle_of_continuousFiberNorm.pow
        2).continuousOn.mul he).integrable_of_forall_notMem_eq_zero hΩ hfc.isCompact hfΩ
          fun x hx ↦ by simp [hf0 x hx]).integrableOn
    simp only [P]
    rw [← hlhs G]
    calc ∫⁻ x in Ω, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ∂μ
        = ∫⁻ x in Ω, ENNReal.ofReal (q x * Real.exp (-ψ x)) ∂μ := by
          refine lintegral_congr_ae (((ae_weightedRestrict_iff hφ₂m).1 hGf).mono fun x hx ↦ ?_)
          dsimp only
          rw [hx, ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow
            (norm_nonneg _)]
      _ = ENNReal.ofReal (∫ x in Ω, q x * Real.exp (-ψ x) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal iq (ae_of_all _ fun x ↦ by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith)
  -- Step 2: classes vanishing off a compact subset of `Ω`.
  have hcpt (G : ComplexL2Form.ofType J 0 1 (μ.weightedRestrict Ω (ψ - σ))) (hGT : G ∈ T.domain)
      (hGS : G ∈ S.domain) {K' : Set M} (hK' : IsCompact K') (hK'Ω : K' ⊆ Ω)
      (hG0 : ∀ᵐ x ∂μ.weightedRestrict Ω (ψ - σ), x ∉ K' → G.val x = 0) : P G hGT hGS := by
    obtain ⟨f, Gₙ, hGₙT, hGₙS, hfJ, hfc, hfs, hGf, h₁, h₂, h₃⟩ :=
      exists_smoothForm_tendsto_of_ae_eq_zero_off_isCompact hΩ hφ₁ hφ₂ hψ.continuousOn hK' hK'Ω
        hGT hGS hG0
    exact hlim G hGT hGS Gₙ hGₙT hGₙS
      (fun n ↦ hsmooth (f n) (hfJ n) (hfc n) (hfs n) (Gₙ n) _ _ (hGf n)) h₁ h₂ h₃
  -- Step 3: the classes of `η ν F`, which vanish off compact subsets of `Ω`.
  have hd (ν : ℕ) (x : M) (hx : x ∈ Ω) :
      ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (J.dbarRoughForm (fun y ↦ (η ν y : ℂ)) x)‖ ≤ K * ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖ :=
    hK x (hΩL hx) (η ν)
  have hd2 (ν : ℕ) (x : M) (hx : x ∈ Ω) :
      ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (J.dbarRoughForm (fun y ↦ (η ν y : ℂ)) x)‖ ^ 2 ≤ K ^ 2 * Real.exp (σ x) :=
    calc _ ≤ (K * ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hd ν x hx) 2
      _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact hdη ν x hx
  have hCT (ν : ℕ) : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm (fun y ↦ (η ν y : ℂ)) x)‖ ^ 2 * Real.exp (-(ψ - σ) x) ≤
        K ^ 2 * Real.exp (-(ψ - 2 • σ) x) := fun x hx ↦
    calc _ ≤ K ^ 2 * Real.exp (σ x) * Real.exp (-(ψ - σ) x) := by gcongr; exact hd2 ν x hx
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [Pi.sub_apply, Pi.smul_apply]
          ring
  have hCS (ν : ℕ) : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm (fun y ↦ (η ν y : ℂ)) x)‖ ^ 2 * Real.exp (-ψ x) ≤
        K ^ 2 * Real.exp (-(ψ - σ) x) := fun x hx ↦
    calc _ ≤ K ^ 2 * Real.exp (σ x) * Real.exp (-ψ x) := by gcongr; exact hd2 ν x hx
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [Pi.sub_apply]
          ring
  obtain ⟨v, hvT, hvS, hv, h₁, h₂, h₃⟩ :=
    exists_tendsto_adjoint_weakDbar_weakDbarOne_of_ae_eq_smul hΩ hφ₁ hφ₂.continuousOn
      hψ.continuousOn hη hη01 hCT hCS hη1 (fun x hx ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun ν ↦ hd ν x hx) (by simpa using (hdη0 x hx).const_mul K)) hT hS
  have hP (ν : ℕ) : P (v ν) (hvT ν) (hvS ν) := by
    refine hcpt _ _ _ (hL.of_isClosed_subset (isClosed_tsupport _) ((hηΩ ν).trans hΩL)) (hηΩ ν)
      ((hv ν).mono fun x hx hxK ↦ ?_)
    rw [hx]
    simp [image_eq_zero_of_notMem_tsupport hxK]
  have hPF : P F hT hS := hlim F hT hS v hvT hvS hP h₁ h₂ h₃
  rw [hlhs F]
  calc ENNReal.ofReal κ * ∫⁻ x, ‖F.val x‖ₑ ^ 2 * w x ∂μ.weightedRestrict Ω (ψ - σ)
      ≤ ENNReal.ofReal κ * ENNReal.ofReal (C / κ * (‖T ⟨F, hT⟩‖ ^ 2 + ‖S ⟨F, hS⟩‖ ^ 2)) :=
        by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hκ.le]
        congr 1
        field_simp
        -- The two sides differ only in the proofs of membership in the domains.
        rfl

end SymplecticGeometry

end
