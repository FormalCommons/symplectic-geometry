/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import Mathlib.MeasureTheory.Function.L2Space
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import SymplecticGeometry.MeasureTheory.Function.LpSection.DominatedConvergence

/-!
# The weak `∂̄` on `(0,1)`-forms commutes with cut-offs in the limit

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₂`, `ψ₃` weights almost everywhere measurable on `Ω`, and
`S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃` the weak `∂̄` from `(0,1)`-forms square integrable
for `e^{-ψ₂} μ` on `Ω` to `(0,2)`-forms square integrable for `e^{-ψ₃} μ`. Let `η ν : M → ℂ` be
functions smooth on `Ω` with `|η ν| ≤ B` on `Ω`, such that `η ν x → 1` and `|∂̄(η ν) x| → 0` at
every point `x` of `Ω`, and with the bound `|∂̄(η ν)|² e^{-ψ₃} ≤ C e^{-ψ₂}` on `Ω` for one `C`
and every `ν`, the norms being the Hermitian Gram norms of the metric. For `f` in the domain of
`S`, the classes `g ν` of `η ν f` lie in the domain of `S`
(`SymplecticGeometry.mem_domain_weakDbarOne_of_ae_eq_smul`), and `S (g ν) → S f`
(`SymplecticGeometry.tendsto_weakDbarOne_of_ae_eq_smul`).

By the Leibniz rule `SymplecticGeometry.weakDbarOne_apply_of_ae_eq_smul`,
`S (g ν) - S f = (η ν - 1) S f + ∂̄(η ν) ∧ f` almost everywhere, so that, by the bound
`|α ∧ β| ≤ |α| |β|` (`SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le`),
its fibre norm is at most `|η ν - 1| |S f| + |∂̄(η ν)| |f|`. This tends to `0` at every point of
`Ω`, and its square is at most `2 (B + 1)² |S f|² + 2 C e^{ψ₃ - ψ₂} |f|²`, which is integrable
for `e^{-ψ₃} μ` on `Ω` since `|f|²` is for `e^{-ψ₂} μ`. Dominated convergence
(`TauCeti.LpSection.tendsto_of_dominated_convergence`) concludes.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Lemma 4.1.3 and §5.2.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₂ ψ₃ : M → ℝ}

/-- The pointwise bound `|S (η f) - S f| ≤ |η - 1| |S f| + |∂̄η| |f|` behind
`tendsto_weakDbarOne_of_ae_eq_smul`. -/
private theorem ae_norm_weakDbarOne_sub_le (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) {B : ℝ} (hB : ∀ x ∈ Ω, ‖η x‖ ≤ B) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ ^ 2 *
        Real.exp (-ψ₃ x) ≤ C * Real.exp (-ψ₂ x))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hg : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      g.val x = η x • f.val x)
    (hg' : g ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃,
      ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x - (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x‖ ≤
        ‖η x - 1‖ * ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x‖ +
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x)‖ *
            ‖f.val x‖ := by
  filter_upwards [weakDbarOne_apply_of_ae_eq_smul hΩ hψ₂ hψ₃ hη hB hC hf hg hg'] with x hx
  set T₁ := WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
  set T₂ := WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x
  set a := (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x
  set α := (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm η x
  have hw : ‖T₂ (α.wedgeMul (T₁.symm (f.val x)))‖ ≤ ‖T₁ α‖ * ‖f.val x‖ := by
    have h := WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le x α (T₁.symm (f.val x))
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  have hgx : (weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x =
      (η x - 1) • a + T₂ (α.wedgeMul (T₁.symm (f.val x))) + a := by
    rw [← T₂.apply_symm_apply ((weakDbarOne E Ω ψ₂ ψ₃ ⟨g, hg'⟩).val x), hx, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedgeMul_def, sub_smul, one_smul]
    abel
  rw [hgx, add_sub_cancel_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ hw)
  rw [norm_smul]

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
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    {g : ℕ → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hg : ∀ ν, ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (g ν).val x = η ν x • f.val x)
    (hg' : ∀ ν, g ν ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    Tendsto (fun ν ↦ weakDbarOne E Ω ψ₂ ψ₃ ⟨g ν, hg' ν⟩) atTop
      (𝓝 (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩)) := by
  set a := fun x ↦ ‖(weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x‖
  set d := fun ν x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm (η ν) x)‖
  have hpt := fun ν ↦ ae_norm_weakDbarOne_sub_le hΩ hψ₂ hψ₃ (hη ν) (hB ν) (hC ν) hf (hg ν)
    (hg' ν)
  have hpt' := ae_all_iff.2 hpt
  have hΩ₃ : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃, x ∈ Ω :=
    ae_weightedRestrict_mem hΩ.measurableSet
  -- The dominating function is integrable for the weight `ψ₃`.
  have ha : Integrable (fun x ↦ a x ^ 2) (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃) := by
    have h := (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val.memLp_norm
    simpa [a] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hf₂ : Integrable (fun x ↦ Real.exp (ψ₃ x - ψ₂ x) * ‖f.val x‖ ^ 2)
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃) := by
    have h := f.val.memLp_norm
    have h₂ := (integrable_weightedRestrict_iff hψ₂).1
      ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)
    refine (integrable_weightedRestrict_iff hψ₃).2 (h₂.congr (ae_of_all _ fun x ↦ ?_))
    simp only [norm_norm, smul_eq_mul, Real.exp_sub, Real.exp_neg]
    field_simp
  refine tendsto_subtype_rng.2 (LpSection.tendsto_of_dominated_convergence
    (fun x ↦ 2 * ((B + 1) ^ 2 * a x ^ 2) + 2 * (C * (Real.exp (ψ₃ x - ψ₂ x) * ‖f.val x‖ ^ 2)))
    (((ha.const_mul _).const_mul 2).add ((hf₂.const_mul C).const_mul 2)) (fun ν ↦ ?_) ?_)
  · filter_upwards [hpt ν, hΩ₃] with x hx hxΩ
    have h₁ : ‖η ν x - 1‖ ≤ B + 1 := (norm_sub_le _ _).trans (by simpa using hB ν x hxΩ)
    have h₂ : d ν x ^ 2 ≤ C * Real.exp (ψ₃ x - ψ₂ x) := by
      have h := mul_le_mul_of_nonneg_right (hC ν x hxΩ) (Real.exp_pos (ψ₃ x)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_assoc,
        ← Real.exp_add, neg_add_eq_sub] at h
    have h₃ : (‖η ν x - 1‖ * a x) ^ 2 ≤ (B + 1) ^ 2 * a x ^ 2 := by
      rw [mul_pow]; gcongr
    have h₄ : (d ν x * ‖f.val x‖) ^ 2 ≤ C * (Real.exp (ψ₃ x - ψ₂ x) * ‖f.val x‖ ^ 2) := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith [sq_nonneg (‖η ν x - 1‖ * a x - d ν x * ‖f.val x‖)]
  · filter_upwards [hpt', hΩ₃] with x hx hxΩ
    have hlim : Tendsto (fun ν ↦ ‖η ν x - 1‖ * a x + d ν x * ‖f.val x‖) atTop (𝓝 0) := by
      simpa using (((hη₁ x hxΩ).sub_const 1).norm.mul_const (a x)).add
        ((hdη x hxΩ).mul_const ‖f.val x‖)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hx hlim

end SymplecticGeometry
