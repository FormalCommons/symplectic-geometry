/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCutoff
import SymplecticGeometry.MeasureTheory.Function.LpSection.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Cut-offs converge in the domain of the adjoint of the weak `∂̄`

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₁`, `ψ₂` weights continuous on `Ω`, and `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` the
weak `∂̄` with Hilbert adjoint `T†`. Let `η ν : M → ℂ` be smooth on `Ω` with `|η ν| ≤ B` on `Ω`,
`η ν x → 1` and `|∂̄η̄_ν x| → 0` at every `x ∈ Ω`, where `η̄_ν = conj ∘ η ν`, and with one constant
`C` such that `|∂̄η̄_ν|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for every `ν`. For `F` in the domain of `T†`
let `v ν` be the class of `η ν F`. Then

* `v ν → F` in the weighted `L²` space of `(0,1)`-forms;
* `T† (v ν) → T† F` in the weighted `L²` space of functions.

The first statement holds for any class of forms
(`SymplecticGeometry.ComplexL2Form.tendsto_ofType_of_ae_eq_smul`), by dominated convergence with
the bound `(B + 1) |F|`. For the second, `SymplecticGeometry.adjoint_weakDbar_apply_of_ae_eq_smul`
gives `T† (v ν) - T† F = (η ν - 1) T† F - e^{ψ₁ - ψ₂} ⟪∂̄η̄_ν, F⟫`. Both terms tend to `0` at every
point of `Ω`, and their norms are bounded by
`(|B| + 1) |T† F| + √C e^{(ψ₁ - ψ₂) / 2} |F|`, which is square integrable for the weight `ψ₁` and
does not depend on `ν`. Dominated convergence (Tau Ceti's
`TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto`) concludes.

The pointwise convergence `∂̄η̄_ν → 0` cannot be dropped: a uniform bound on `∂̄η̄_ν` with
`η ν → 1` does not make the error term tend to `0` in `L²`, for cut-offs whose gradients
oscillate.

This is the cut-off step of the proof of Hörmander's Lemma 4.1.3, for the adjoint `T†`.

## Main results

* `SymplecticGeometry.ComplexL2Form.tendsto_ofType_of_ae_eq_smul`: products of a square-integrable
  form of type `(p,q)` with bounded functions tending to `1` almost everywhere converge to it.
* `SymplecticGeometry.tendsto_adjoint_weakDbar_of_ae_eq_smul`: `T† (η ν F) → T† F`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, Lemma 4.1.3, and Chapter V, §5.2.
-/

public section

noncomputable section

open Bundle ComplexConjugate Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold InnerProductSpace Topology

namespace SymplecticGeometry

section OfType

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {J : TauCeti.SmoothAlmostComplexStructure I M} {p q : ℕ} {μ : Measure M}

/-- **Cut-offs of a square-integrable form converge to it.** Let `η n` be complex functions with
`|η n| ≤ K` almost everywhere eventually along a countably generated filter `l`, and `η n x → 1`
for almost every `x`. If `v n` is a square-integrable form of type `(p,q)` equal almost everywhere
to `η n • f`, then `v n → f`. -/
theorem ComplexL2Form.tendsto_ofType_of_ae_eq_smul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {η : ι → M → ℂ} {K : ℝ} (hK : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖η n x‖ ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ η n x) l (𝓝 1)) (f : ComplexL2Form.ofType J p q μ)
    {v : ι → ComplexL2Form.ofType J p q μ} (hv : ∀ n, ∀ᵐ x ∂μ, (v n).val x = η n x • f.val x) :
    Tendsto v l (𝓝 f) :=
  tendsto_subtype_rng.2 (LpSection.tendsto_of_ae_eq_smul ENNReal.ofNat_ne_top hK hlim f.val hv)

end OfType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ : M → ℝ}

/-- **The adjoint of the weak `∂̄` is continuous along cut-offs.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights continuous on `Ω`, and `η n : M → ℂ` smooth on `Ω` with `|η n| ≤ B` and
`|∂̄η̄_n|² e^{-ψ₂} ≤ C e^{-ψ₁}` on `Ω` for the Hermitian Gram norm, where `η̄_n = conj ∘ η n`, and
such that `η n x → 1` and `|∂̄η̄_n x| → 0` along a countably generated filter, at every `x ∈ Ω`.
If `F` is in the domain of the Hilbert adjoint `T†` of `weakDbar E Ω ψ₁ ψ₂` and `v n` is the
class of `η n F`, which is in that domain by `mem_domain_adjoint_weakDbar_of_ae_eq_smul`, then
`T† (v n) → T† F`. -/
theorem tendsto_adjoint_weakDbar_of_ae_eq_smul (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {η : ι → M → ℂ} (hη : ∀ n, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (η n) Ω) {B : ℝ}
    (hB : ∀ n, ∀ x ∈ Ω, ‖η n x‖ ≤ B) {C : ℝ}
    (hC : ∀ n, ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η n y)) x)‖ ^ 2 * Real.exp (-ψ₂ x) ≤ C * Real.exp (-ψ₁ x))
    (hη₁ : ∀ x ∈ Ω, Tendsto (fun n ↦ η n x) l (𝓝 1))
    (hdη : ∀ x ∈ Ω, Tendsto (fun n ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
          (fun y ↦ conj (η n y)) x)‖) l (𝓝 0))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {v : ι → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hv : ∀ n, ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (v n).val x = η n x • F.val x) :
    Tendsto (fun n ↦ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)
        ⟨v n, mem_domain_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ (hη n) (hB n) (hC n) hF
          (hv n)⟩ : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))) l
      (𝓝 (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
        Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))) := by
  set G := (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
    Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
  set d : ι → ∀ x : M, WithHermitianGram 𝓘(ℝ, E) M (0 + 1) x := fun n x ↦
    WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm
        (fun y ↦ conj (η n y)) x)
  -- The weight of the error term, bounded independently of `n`.
  set a : M → ℝ := fun x ↦ √(max C 0 * Real.exp (ψ₁ x - ψ₂ x))
  have hda (n : ι) {x : M} (hx : x ∈ Ω) : Real.exp (ψ₁ x - ψ₂ x) * ‖d n x‖ ≤ a x := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Real.exp (ψ₁ x - ψ₂ x) * ‖d n x‖) ^ 2
        = ‖d n x‖ ^ 2 * Real.exp (-ψ₂ x) * Real.exp (2 * ψ₁ x - ψ₂ x) := by
          rw [mul_pow, mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]
          ring_nf
      _ ≤ max C 0 * Real.exp (-ψ₁ x) * Real.exp (2 * ψ₁ x - ψ₂ x) :=
          mul_le_mul_of_nonneg_right ((hC n x hx).trans (mul_le_mul_of_nonneg_right
            (le_max_left C 0) (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (ψ₁ x - ψ₂ x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  set b : M → ℝ := fun x ↦ (|B| + 1) * ‖G x‖ + a x * ‖F.val x‖
  have hb : MemLp b 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) :=
    ((Lp.memLp G).norm.const_mul _).add (memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul
      (hψ₂.aemeasurable hΩ.measurableSet) (hψ₁.aemeasurable hΩ.measurableSet)
      F.val.memLp_norm (le_max_right C 0))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- Along a sequence `u`, the a.e. identities for all `u n` hold together.
  refine tendsto_of_seq_tendsto fun u hu ↦ tendsto_eLpNorm_sub_of_ae_tendsto (C := 1)
    ENNReal.ofNat_ne_top (.of_forall fun n ↦ Lp.aestronglyMeasurable _) hb
    (.of_forall fun n ↦ ?_) ?_
  · filter_upwards [norm_adjoint_weakDbar_sub_mul_le hΩ hψ₁ hψ₂ (hη (u n)) (hB (u n)) (hC (u n))
      hF (hv (u n)) (mem_domain_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ (hη (u n)) (hB (u n))
        (hC (u n)) hF (hv (u n))), ae_weightedRestrict_mem hΩ.measurableSet] with x hx hxΩ
    rw [ENNReal.coe_one, one_mul]
    refine eNorm_le_iff_norm_le.2 (le_trans ?_ (Real.le_norm_self _))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (η (u n) x * G x) _).trans ?_
    rw [← sub_one_mul, norm_mul, add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
      (hx.le.trans (mul_le_mul_of_nonneg_right (hda (u n) hxΩ) (norm_nonneg _)))
    rw [norm_one]
    gcongr
    exact (hB (u n) x hxΩ).trans (le_abs_self B)
  · have hT (n : ℕ) := adjoint_weakDbar_apply_of_ae_eq_smul hΩ hψ₁ hψ₂ (hη (u n)) (hB (u n))
      (hC (u n)) hF (hv (u n)) (mem_domain_adjoint_weakDbar_of_ae_eq_smul hΩ hψ₁ hψ₂ (hη (u n))
        (hB (u n)) (hC (u n)) hF (hv (u n)))
    filter_upwards [ae_all_iff.2 hT, ae_weightedRestrict_mem hΩ.measurableSet] with x hx hxΩ
    have hinner : Tendsto (fun n ↦ ⟪d (u n) x, F.val x⟫_ℂ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ norm_inner_le_norm _ _)
        (by simpa using ((hdη x hxΩ).comp hu).mul_const ‖F.val x‖)
    simpa [hx] using (((hη₁ x hxΩ).comp hu).mul_const (G x)).sub (hinner.const_mul _)

end SymplecticGeometry

end
