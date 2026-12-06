/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import SymplecticGeometry.MeasureTheory.Function.LpSection.Measurable

/-!
# The domain of the adjoint of the weak `∂̄` is stable under smooth cut-offs

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₁`, `ψ₂` weights continuous on `Ω`, and `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` the
weak `∂̄` from functions of weight `ψ₁` to `(0,1)`-forms of weight `ψ₂`, with Hilbert adjoint
`T†`. Let `η : M → ℂ` be smooth on `Ω`, with `|η| ≤ B` on `Ω`, and write `η̄ = conj ∘ η`.
Assume, for the Hermitian Gram norm of the metric,

`|∂̄η̄|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω`,

the hypothesis of `Dbar/DomainCutoff.lean` for the factor `η̄`; for a real `η` it is a bound
on `∂̄η` itself. Then for `F` in the domain of `T†`, the class of `η F` is in the domain of `T†`,
and

`T† (η F) = η T† F - e^{ψ₁ - ψ₂} ⟪∂̄η̄, F⟫`,

where `⟪·, ·⟫` is the pointwise Hermitian product of `1`-forms, conjugate linear in the first
slot. The error term is bounded pointwise by `e^{ψ₁ - ψ₂} |∂̄η̄| |F|` (Cauchy–Schwarz), and the
bound above makes it square integrable for the weight `ψ₁`.

This is a step of the proof of Hörmander's Lemma 4.1.3. For `u` in the domain of `T`,
the Leibniz rule of `Dbar/DomainCutoff.lean`
(`SymplecticGeometry.mem_domain_weakDbar_of_ae_eq_mul`,
`SymplecticGeometry.weakDbar_apply_of_ae_eq_mul`) puts `η̄ u` in the domain of `T`, with
`T (η̄ u) = η̄ T u + u ∂̄η̄`. Hence
`⟪η F, T u⟫ = ⟪F, η̄ T u⟫ = ⟪F, T (η̄ u)⟫ - ⟪F, u ∂̄η̄⟫ = ⟪η T† F, u⟫ - ⟪e^{ψ₁ - ψ₂} ⟪∂̄η̄, F⟫, u⟫`,
the last pairing being turned from the weight `ψ₂` to the weight `ψ₁` by the factor
`e^{ψ₁ - ψ₂}`. Mathlib's `LinearPMap.mem_adjoint_domain_of_exists` and
`LinearPMap.adjoint_apply_eq` conclude, as in `SymplecticGeometry.mem_domain_adjoint_weakDbar`
and `SymplecticGeometry.adjoint_weakDbar_apply` of `Dbar/WeakFormalAdjoint.lean`.

## Main results

* `SymplecticGeometry.exp_sub_mul_norm_dbarRoughForm_le_sqrt`: the pointwise bound
  `e^{ψ₁ - ψ₂} |∂̄ζ| ≤ √(max C 0 · e^{ψ₁ - ψ₂})` that `|∂̄ζ|² e^{-ψ₂} ≤ C e^{-ψ₁}` gives; it
  does not depend on `ζ`, which makes it a dominating function along cut-offs.
* `SymplecticGeometry.memLp_exp_sub_mul_inner_dbarRoughForm`: for `ζ` smooth on `Ω` with
  `|∂̄ζ|² e^{-ψ₂} ≤ C e^{-ψ₁}`, the error term `e^{ψ₁ - ψ₂} ⟪∂̄ζ, F⟫` is square integrable for
  the weight `ψ₁`, for every square-integrable `(0,1)`-form `F` of weight `ψ₂`.
* `SymplecticGeometry.mem_domain_adjoint_weakDbar_of_ae_eq_smul`: the class of `η F` is in the
  domain of `T†` when `F` is.
* `SymplecticGeometry.adjoint_weakDbar_apply_of_ae_eq_smul`: the formula for `T† (η F)`.
* `SymplecticGeometry.norm_adjoint_weakDbar_sub_mul_le`: the pointwise bound
  `|T† (η F) - η T† F| ≤ e^{ψ₁ - ψ₂} |∂̄η̄| |F|`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, Lemma 4.1.3.
-/

public section

noncomputable section

open Bundle ComplexConjugate MeasureTheory Set TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- **The pointwise bound behind the error term.** If `ζ : M → ℂ` satisfies
`|∂̄ζ|² e^{-ψ₂} ≤ C e^{-ψ₁}` at `x` for the Hermitian Gram norm, then
`e^{ψ₁ - ψ₂} |∂̄ζ| ≤ √(max C 0 · e^{ψ₁ - ψ₂})` at `x`. The right side does not depend on `ζ`. -/
theorem exp_sub_mul_norm_dbarRoughForm_le_sqrt {ζ : M → ℂ} {C : ℝ} {x : M}
    (hC : ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x)) :
    Real.exp (ψ₁ x - ψ₂ x) *
        ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ ≤
      √(max C 0 * Real.exp (ψ₁ x - ψ₂ x)) := by
  set c := ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖
  refine Real.le_sqrt_of_sq_le ?_
  calc (Real.exp (ψ₁ x - ψ₂ x) * c) ^ 2
      = c ^ 2 * Real.exp (-ψ₂ x) * Real.exp (2 * ψ₁ x - ψ₂ x) := by
        rw [mul_pow, mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]
        ring_nf
    _ ≤ max C 0 * Real.exp (-ψ₁ x) * Real.exp (2 * ψ₁ x - ψ₂ x) :=
        mul_le_mul_of_nonneg_right (hC.trans (mul_le_mul_of_nonneg_right
          (le_max_left C 0) (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = max C 0 * Real.exp (ψ₁ x - ψ₂ x) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The error term of the adjoint under a cut-off is square integrable.** Let `Ω` be open,
`ψ₁`, `ψ₂` weights almost everywhere measurable on `Ω`, and `ζ : M → ℂ` smooth on `Ω`, such that
`|∂̄ζ|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm. Then for every square-integrable
`(0,1)`-form `F` of weight `ψ₂`, the function `e^{ψ₁ - ψ₂} ⟪∂̄ζ, F⟫` is square integrable for the
weight `ψ₁`. -/
theorem memLp_exp_sub_mul_inner_dbarRoughForm (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {ζ : M → ℂ}
    (hζ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ζ Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ ^ 2 *
        Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    (F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)) :
    MemLp (fun x ↦ (Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
        ⟪WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x),
          F.val x⟫_ℂ) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) := by
  have hd : AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1)]→L[ℝ] ℂ)
      ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) fun x ↦
        WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x) :=
    AEStronglyMeasurableSection.of_continuousOn hΩ.measurableSet
      (SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarRoughForm _ hΩ hζ)
  have hFm : AEStronglyMeasurableSection ℂ (E [⋀^Fin (0 + 1)]→L[ℝ] ℂ)
      ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) F.val :=
    F.val.aestronglyMeasurableSection.mono_ac (absolutelyContinuous_weightedRestrict hψ₂)
  have hexp : AEStronglyMeasurable (fun x ↦ (Real.exp (ψ₁ x - ψ₂ x) : ℂ))
      ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    (Complex.measurable_ofReal.comp_aemeasurable (hψ₁.sub hψ₂).exp).aestronglyMeasurable
  refine (memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul hψ₂ hψ₁ F.val.memLp_norm
    (le_max_right C 0)).of_le ((hexp.mul (hd.aestronglyMeasurable_inner hFm)).mono_ac
      weightedRestrict_absolutelyContinuous)
    ((ae_weightedRestrict_mem hΩ.measurableSet).mono fun x hx ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (ψ₁ x - ψ₂ x) *
        (‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)‖ *
          ‖F.val x‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (exp_sub_mul_norm_dbarRoughForm_le_sqrt (hC x hx))
        (norm_nonneg _)

/-- The pairing that characterizes `T† (η F)`: for `F` in the domain of the adjoint `T†` of the
weak `∂̄` and `v` the class of `η F`, there is a class `W` with representative
`η T† F - e^{ψ₁ - ψ₂} ⟪∂̄η̄, F⟫` such that `⟪W, u⟫ = ⟪v, ∂̄u⟫` for every `u` in the domain of the
weak `∂̄`. The common step of
`mem_domain_adjoint_weakDbar_of_ae_eq_smul` and `adjoint_weakDbar_apply_of_ae_eq_smul`. -/
private theorem exists_inner_eq_inner_weakDbar_of_ae_eq_smul (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {v : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hv : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, v.val x = η x • F.val x) :
    ∃ W : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁),
      (W =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] fun x ↦
        η x * (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
          Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x -
        (Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
          ⟪WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
              (fun y ↦ conj (η y)) x), F.val x⟫_ℂ) ∧
      ∀ u : (weakDbar E Ω ψ₁ ψ₂).domain,
        ⟪W, (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))⟫_ℂ =
          ⟪v, weakDbar E Ω ψ₁ ψ₂ u⟫_ℂ := by
  set ζ : M → ℂ := fun y ↦ conj (η y)
  set G := (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
    Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
  set d : ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1) x := fun x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm ζ x)
  have hψ₁m : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₁.aemeasurable hΩ.measurableSet
  have hψ₂m : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₂.aemeasurable hΩ.measurableSet
  have hζ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ζ Ω :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn hη
  have hζB : ∀ x ∈ Ω, ‖ζ x‖ ≤ B := fun x hx ↦ by simpa [ζ] using hB x hx
  have hΩ' (ψ : M → ℝ) : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ, x ∈ Ω :=
    weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ.measurableSet)
  have hζm (ψ : M → ℝ) :
      AEStronglyMeasurable ζ (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) :=
    (hζ.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous
  -- The two terms of `W`.
  have hW₁m : MemLp (fun x ↦ η x * G x) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) :=
    (Lp.memLp G).of_le_mul (((hη.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_ac
      weightedRestrict_absolutelyContinuous).mul (Lp.aestronglyMeasurable G))
      ((hΩ' ψ₁).mono fun x hx ↦ by rw [norm_mul]; gcongr; exact hB x hx)
  have hwm := memLp_exp_sub_mul_inner_dbarRoughForm hΩ hψ₁m hψ₂m hζ hC F
  refine ⟨hW₁m.toLp _ - hwm.toLp _, ?_, fun u ↦ ?_⟩
  · filter_upwards [Lp.coeFn_sub (hW₁m.toLp _) (hwm.toLp _), hW₁m.coeFn_toLp,
      hwm.coeFn_toLp] with x h₂ h₃ h₄
    rw [h₂, Pi.sub_apply, h₃, h₄]
  -- The class `u'` of `η̄ u`, and the Leibniz rule `∂̄u' = η̄ ∂̄u + u ∂̄η̄`, split as `A + R`.
  have hu'm : MemLp (fun x ↦ ζ x *
      (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) :=
    (Lp.memLp _).of_le_mul ((hζm ψ₁).mul (Lp.aestronglyMeasurable _))
      ((hΩ' ψ₁).mono fun x hx ↦ by rw [norm_mul]; gcongr; exact hζB x hx)
  have hu' := mem_domain_weakDbar_of_ae_eq_mul hΩ hψ₁m hψ₂m hζ hζB hC u.property hu'm.coeFn_toLp
  have hTu' := weakDbar_apply_of_ae_eq_mul hΩ hψ₁m hψ₂m hζ hζB hC u.property hu'm.coeFn_toLp hu'
  obtain ⟨A, hA⟩ := ComplexL2Form.exists_ofType_ae_eq_smul (weakDbar E Ω ψ₁ ψ₂ u) (hζm ψ₂)
    ((hΩ' ψ₂).mono fun x hx ↦ hζB x hx)
  obtain ⟨R, hR⟩ := exists_ofType_ae_eq_smul_dbarRoughForm hΩ hψ₁m hψ₂m hζ hC u
  have hsplit : weakDbar E Ω ψ₁ ψ₂ ⟨_, hu'⟩ = A + R := by
    refine Subtype.ext (LpSection.ext _ _ ?_)
    filter_upwards [hTu', hA, hR, LpSection.coeFn_add A.val R.val] with x h₁ h₂ h₃ h₄
    rw [Submodule.coe_add, h₄, ← (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1)
      x).symm.injective.eq_iff, map_add, h₁, h₂, h₃, map_smul]
  have hformal := LinearPMap.adjoint_isFormalAdjoint (T := weakDbar E Ω ψ₁ ψ₂)
    (dense_domain_weakDbar hΩ hψ₁ hψ₂) ⟨F, hF⟩ ⟨_, hu'⟩
  -- The three pairings.
  have h₁ : ⟪hW₁m.toLp _,
      (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))⟫_ℂ =
      ⟪G, hu'm.toLp _⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hW₁m.coeFn_toLp, hu'm.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, RCLike.inner_apply, map_mul]
    simp only [ζ]
    ring
  have h₂ : ⟪hwm.toLp _,
      (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))⟫_ℂ = ⟪F, R⟫_ℂ := by
    rw [L2.inner_def, integral_weightedRestrict hψ₁m, Submodule.coe_inner, LpSection.inner_def,
      integral_weightedRestrict hψ₂m]
    refine integral_congr_ae ?_
    filter_upwards [(ae_weightedRestrict_iff hψ₁m).1 hwm.coeFn_toLp,
      (ae_weightedRestrict_iff hψ₂m).1 hR] with x hx hRx
    have hRx' : R.val x =
        (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x • d x := by
      rw [← ContinuousLinearEquiv.apply_symm_apply
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x) (R.val x), hRx, map_smul]
    have he : (Real.exp (-ψ₁ x) : ℂ) * Real.exp (ψ₁ x - ψ₂ x) = Real.exp (-ψ₂ x) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    rw [hx, hRx', RCLike.inner_apply, inner_smul_right, map_mul, Complex.conj_ofReal,
      inner_conj_symm, Complex.real_smul, Complex.real_smul, ← he]
    ring
  have h₃ : ⟪F, A⟫_ℂ = ⟪v, weakDbar E Ω ψ₁ ψ₂ u⟫_ℂ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, LpSection.inner_def, LpSection.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA, hv] with x hx hvx
    rw [hx, hvx, inner_smul_right, inner_smul_left]
  rw [inner_sub_left, h₁, h₂, ← h₃]
  rw [show ⟪G, hu'm.toLp _⟫_ℂ = ⟪F, weakDbar E Ω ψ₁ ψ₂ ⟨_, hu'⟩⟫_ℂ from hformal, hsplit,
    inner_add_right]
  ring

/-- **The domain of the adjoint of the weak `∂̄` is stable under smooth cut-offs.** Let `Ω` be
open, `ψ₁`, `ψ₂` weights continuous on `Ω`, and `η : M → ℂ` smooth on `Ω`, with `|η| ≤ B` and
`|∂̄η̄|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm, where `η̄ = conj ∘ η`. If `F` is
in the domain of the Hilbert adjoint of `weakDbar E Ω ψ₁ ψ₂`, then so is the class `v` of
`η F`. -/
theorem mem_domain_adjoint_weakDbar_of_ae_eq_smul (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {η : M → ℂ} (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {v : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hv : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, v.val x = η x • F.val x) :
    v ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain :=
  have ⟨W, _, hW⟩ :=
    exists_inner_eq_inner_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ hη hB hC hF hv
  LinearPMap.mem_adjoint_domain_of_exists _ ⟨W, hW⟩

/-- **The adjoint of the weak `∂̄` on a product with a smooth cut-off.** Under the hypotheses of
`mem_domain_adjoint_weakDbar_of_ae_eq_smul`, the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂`
sends the class `v` of `η F` to `η T† F - e^{ψ₁ - ψ₂} ⟪∂̄η̄, F⟫`, where `η̄ = conj ∘ η` and
`⟪·, ·⟫` is the pointwise Hermitian product of `1`-forms, conjugate linear in the first slot. -/
theorem adjoint_weakDbar_apply_of_ae_eq_smul (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {η : M → ℂ} (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {v : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hv : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, v.val x = η x • F.val x)
    (hv' : v ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) :
    (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨v, hv'⟩ :
        Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) =ᵐ[
        weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] fun x ↦
      η x * (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
        Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x -
      (Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
        ⟪WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
            (fun y ↦ conj (η y)) x), F.val x⟫_ℂ := by
  obtain ⟨W, hWae, hW⟩ :=
    exists_inner_eq_inner_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ hη hB hC hF hv
  rw [LinearPMap.adjoint_apply_eq (T := weakDbar E Ω ψ₁ ψ₂) (dense_domain_weakDbar hΩ hψ₁ hψ₂)
    ⟨v, hv'⟩ hW]
  exact hWae

/-- **The pointwise bound of the error term.** Under the hypotheses of
`adjoint_weakDbar_apply_of_ae_eq_smul`, at almost every point,
`|T† (η F) - η T† F| ≤ e^{ψ₁ - ψ₂} |∂̄η̄| |F|`, the norms of `1`-forms being the Hermitian Gram
norms of the metric. -/
theorem norm_adjoint_weakDbar_sub_mul_le (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {η : M → ℂ} (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {v : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hv : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, v.val x = η x • F.val x)
    (hv' : v ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) :
    ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁,
      ‖(LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨v, hv'⟩ :
          Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x -
        η x * (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
          Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x‖ ≤
        Real.exp (ψ₁ x - ψ₂ x) *
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
              (fun y ↦ conj (η y)) x)‖ * ‖F.val x‖ := by
  filter_upwards [adjoint_weakDbar_apply_of_ae_eq_smul hΩ hψ₁ hψ₂ hη hB hC hF hv hv'] with x hx
  rw [hx, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  gcongr
  exact norm_inner_le_norm _ _

end SymplecticGeometry

end
