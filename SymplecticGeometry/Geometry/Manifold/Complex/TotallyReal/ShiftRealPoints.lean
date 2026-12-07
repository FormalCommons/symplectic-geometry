/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Analysis.Complex.Pi
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Moving the real points of `ι → ℂ` onto a `C^1`-close parametrization

For `ρ : (ι → ℝ) → (ι → ℂ)`, write `re x = Complex.piOfRealCLM ι x` for the real points and
`x + I y` for the point with real part `x` and imaginary part `y`. With a function `μ` of the
imaginary part, `shiftRealPoints ρ μ` is the map
`x + I y ↦ x + I y + μ y • (ρ x - re x)`.

Where `μ 0 = 1` it carries `re x` to `ρ x`, and it is the identity at every point whose real
part lies outside the support of `ρ - re` or whose imaginary part lies outside the support of
`μ`; so, when both are compactly supported, it is the identity off a compact set. When
`ρ - re` and `μ` are `C^k`, `1 ≤ k`, and `ρ - re` is `C^1`-small with respect to the size
of `μ` and its derivative, the perturbation of the identity is Lipschitz with a constant less
than one, and the map is a `C^k` diffeomorphism of `ι → ℂ`
(`exists_diffeomorph_coe_eq_shiftRealPoints`), by Tau Ceti's
`LipschitzWith.idAddDiffeomorph`, which rests on Mathlib's `ApproximatesLinearOn.toHomeomorph`.
For a fixed compactly supported `μ` this holds once `ρ - re` is `C^1`-small enough
(`exists_pos_forall_exists_diffeomorph_coe_eq_shiftRealPoints`).

In the construction of an integrable structure along a totally real disc, this diffeomorphism
pulls a structure for which `ρ` is totally real back to one for which the real points are.

## Main declarations

* `SymplecticGeometry.shiftRealPoints`: the map `x + I y ↦ x + I y + μ y • (ρ x - re x)`.
* `SymplecticGeometry.shiftRealPoints_ofReal`: it carries `re x` to `ρ x` when `μ 0 = 1`.
* `SymplecticGeometry.isCompact_shiftRealPoints_support`,
  `SymplecticGeometry.shiftRealPoints_eq_self_of_notMem`: it is the identity off a compact set.
* `SymplecticGeometry.hasFDerivAt_shiftRealPoints`: its derivative.
* `SymplecticGeometry.norm_fderiv_shiftRealPoints_sub_id_le`: its derivative is within
  `M * b + M' * a` of the identity.
* `SymplecticGeometry.exists_diffeomorph_coe_eq_shiftRealPoints`: it is a diffeomorphism when
  `ρ - re` is `C^1`-small.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 8.12.
-/

public noncomputable section

open Set Complex
open scoped Manifold ContDiff NNReal

namespace SymplecticGeometry

variable {ι : Type*}

/-- The map `x + I y ↦ x + I y + μ y • (ρ x - re x)` of `ι → ℂ`, where `x` and `y` are the real
and imaginary parts of a point and `re x = Complex.piOfRealCLM ι x`. -/
def shiftRealPoints (ρ : (ι → ℝ) → ι → ℂ) (μ : (ι → ℝ) → ℝ) (z : ι → ℂ) : ι → ℂ :=
  z + μ (fun i ↦ (z i).im) • (ρ (fun i ↦ (z i).re) - piOfRealCLM ι (fun i ↦ (z i).re))

theorem shiftRealPoints_def (ρ : (ι → ℝ) → ι → ℂ) (μ : (ι → ℝ) → ℝ) :
    shiftRealPoints ρ μ = fun z ↦
      z + μ (fun i ↦ (z i).im) • (ρ (fun i ↦ (z i).re) - piOfRealCLM ι (fun i ↦ (z i).re)) :=
  (rfl)

variable {ρ : (ι → ℝ) → ι → ℂ} {μ : (ι → ℝ) → ℝ}

/-- Where `μ 0 = 1`, the map carries the real point `re x` to `ρ x`. -/
theorem shiftRealPoints_ofReal (hμ : μ 0 = 1) (x : ι → ℝ) :
    shiftRealPoints ρ μ (piOfRealCLM ι x) = ρ x := by
  simp [shiftRealPoints_def, ← Pi.zero_def, hμ]

/-- The map is the identity at a point whose real part `x` has `ρ x = re x`, or whose
imaginary part `y` has `μ y = 0`. -/
theorem shiftRealPoints_eq_self {z : ι → ℂ}
    (h : μ (fun i ↦ (z i).im) = 0 ∨ ρ (fun i ↦ (z i).re) = piOfRealCLM ι (fun i ↦ (z i).re)) :
    shiftRealPoints ρ μ z = z := by
  rcases h with h | h <;> simp [shiftRealPoints_def, h]

/-- The map is the identity off the set of points whose real part lies in the closed support of
`ρ - re` and whose imaginary part lies in the closed support of `μ`. -/
theorem shiftRealPoints_eq_self_of_notMem {z : ι → ℂ}
    (hz : z ∉ {z : ι → ℂ | (fun i ↦ (z i).re) ∈ tsupport (fun x ↦ ρ x - piOfRealCLM ι x) ∧
      (fun i ↦ (z i).im) ∈ tsupport μ}) :
    shiftRealPoints ρ μ z = z := by
  simp only [mem_ofPred_eq, not_and_or] at hz
  refine shiftRealPoints_eq_self ?_
  rcases hz with hz | hz
  · exact Or.inr (sub_eq_zero.1
      (image_eq_zero_of_notMem_tsupport (f := fun x ↦ ρ x - piOfRealCLM ι x) hz))
  · exact Or.inl (image_eq_zero_of_notMem_tsupport hz)

/-- The set off which `shiftRealPoints ρ μ` is the identity is compact when `ρ - re` and `μ`
are compactly supported. -/
theorem isCompact_shiftRealPoints_support
    (hρ : HasCompactSupport fun x ↦ ρ x - piOfRealCLM ι x) (hμ : HasCompactSupport μ) :
    IsCompact {z : ι → ℂ | (fun i ↦ (z i).re) ∈ tsupport (fun x ↦ ρ x - piOfRealCLM ι x) ∧
      (fun i ↦ (z i).im) ∈ tsupport μ} := by
  -- The set is the preimage of a compact product under the homeomorphism `z ↦ (re z, im z)`.
  convert (piEquivRealProdCLM ι).toHomeomorph.isCompact_preimage.2
    (hρ.isCompact.prod hμ.isCompact) using 1
  ext z
  simp

/-- The map is the identity at every point whose real part lies in an open set on which
`ρ = re`. -/
theorem shiftRealPoints_eq_self_of_isOpen {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hρU : EqOn ρ (piOfRealCLM ι) U) {z : ι → ℂ} (hz : (fun i ↦ (z i).re) ∈ U) :
    shiftRealPoints ρ μ z = z := by
  refine shiftRealPoints_eq_self_of_notMem fun h ↦ ?_
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) h.1
  filter_upwards [hU.mem_nhds hz] with x hx
  simp [hρU hx]

/-- The derivative of `shiftRealPoints ρ μ` at `z`: with `σ = ρ - re`, `x` and `y` the real
and imaginary parts of `z`, it is `v ↦ v + μ y • Dσ x (re v) + Dμ y (im v) • σ x`, provided `σ`
is differentiable at `x` and `μ` at `y`. -/
theorem hasFDerivAt_shiftRealPoints [Finite ι] {z : ι → ℂ}
    (hρ : DifferentiableAt ℝ (fun x ↦ ρ x - piOfRealCLM ι x) (piReCLM ι z))
    (hμ : DifferentiableAt ℝ μ (piImCLM ι z)) :
    HasFDerivAt (shiftRealPoints ρ μ) (ContinuousLinearMap.id ℝ (ι → ℂ) +
      μ (piImCLM ι z) • (fderiv ℝ (fun x ↦ ρ x - piOfRealCLM ι x) (piReCLM ι z)).comp
        (piReCLM ι) +
      ((fderiv ℝ μ (piImCLM ι z)).comp (piImCLM ι)).smulRight
        (ρ (piReCLM ι z) - piOfRealCLM ι (piReCLM ι z))) z := by
  have := Fintype.ofFinite ι
  have hd := (hasFDerivAt_id z).add
    ((hμ.hasFDerivAt.comp z (piImCLM ι).hasFDerivAt).smul
      (hρ.hasFDerivAt.comp z (piReCLM ι).hasFDerivAt))
  rw [← add_assoc] at hd
  convert hd using 1
  · ext w : 1
    simp [shiftRealPoints_def, piReCLM_apply, piImCLM_apply]
  · simp only [Function.comp_apply]

variable [Fintype ι]

/-- **The derivative of the shift of the real points is close to the identity.** If `ρ - re`
and `μ` are differentiable, with `‖ρ x - re x‖ ≤ a`, `‖D(ρ - re) x‖ ≤ b`, `|μ y| ≤ M` and
`‖Dμ y‖ ≤ M'` everywhere, then the derivative of `shiftRealPoints ρ μ` lies within
`M * b + M' * a` of the identity at every point. -/
theorem norm_fderiv_shiftRealPoints_sub_id_le
    (hρ : Differentiable ℝ fun x ↦ ρ x - piOfRealCLM ι x) (hμ : Differentiable ℝ μ)
    {a b M M' : ℝ} (ha : ∀ x, ‖ρ x - piOfRealCLM ι x‖ ≤ a)
    (hb : ∀ x, ‖fderiv ℝ (fun x ↦ ρ x - piOfRealCLM ι x) x‖ ≤ b)
    (hM : ∀ y, |μ y| ≤ M) (hM' : ∀ y, ‖fderiv ℝ μ y‖ ≤ M') (z : ι → ℂ) :
    ‖fderiv ℝ (shiftRealPoints ρ μ) z - ContinuousLinearMap.id ℝ (ι → ℂ)‖ ≤ M * b + M' * a := by
  set σ : (ι → ℝ) → ι → ℂ := fun x ↦ ρ x - piOfRealCLM ι x
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  rw [(hasFDerivAt_shiftRealPoints (hρ _) (hμ _)).fderiv, add_assoc, add_sub_cancel_left]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  have h₁ : |μ (piImCLM ι z)| * ‖fderiv ℝ σ (piReCLM ι z) (piReCLM ι v)‖ ≤ M * (b * ‖v‖) :=
    mul_le_mul (hM _) (((fderiv ℝ σ _).le_opNorm _).trans
      (mul_le_mul (hb _) (norm_piReCLM_apply_le v) (norm_nonneg _) hb0)) (norm_nonneg _) hM0
  have h₂ : ‖fderiv ℝ μ (piImCLM ι z) (piImCLM ι v)‖ * ‖σ (piReCLM ι z)‖ ≤ M' * ‖v‖ * a :=
    mul_le_mul (((fderiv ℝ μ _).le_opNorm _).trans
      (mul_le_mul (hM' _) (norm_piImCLM_apply_le v) (norm_nonneg _) hM'0)) (ha _)
      (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  linarith

/-- **The shift of the real points is a diffeomorphism.** If `ρ - re` and `μ` are `C^k`,
`1 ≤ k`, with `‖ρ x - re x‖ ≤ a`, `‖D(ρ - re) x‖ ≤ b`, `|μ y| ≤ M` and `‖Dμ y‖ ≤ M'`
everywhere, and `M * b + M' * a < 1`, then `shiftRealPoints ρ μ` is a `C^k` diffeomorphism
of `ι → ℂ`. -/
theorem exists_diffeomorph_coe_eq_shiftRealPoints {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hρ : ContDiff ℝ k fun x ↦ ρ x - piOfRealCLM ι x) (hμ : ContDiff ℝ k μ)
    {a b M M' : ℝ} (ha : ∀ x, ‖ρ x - piOfRealCLM ι x‖ ≤ a)
    (hb : ∀ x, ‖fderiv ℝ (fun x ↦ ρ x - piOfRealCLM ι x) x‖ ≤ b)
    (hM : ∀ y, |μ y| ≤ M) (hM' : ∀ y, ‖fderiv ℝ μ y‖ ≤ M') (hsmall : M * b + M' * a < 1) :
    ∃ e : (ι → ℂ) ≃ₘ^k⟮𝓘(ℝ, ι → ℂ), 𝓘(ℝ, ι → ℂ)⟯ (ι → ℂ), ⇑e = shiftRealPoints ρ μ := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  -- The perturbation `u` of the identity: it is `C^k`, and its derivative obeys the estimate.
  set u : (ι → ℂ) → ι → ℂ := shiftRealPoints ρ μ - id
  have hu : ContDiff ℝ k u := by
    rw [show u = fun z ↦ μ (piImCLM ι z) • (ρ (piReCLM ι z) - piOfRealCLM ι (piReCLM ι z)) by
      ext z : 1; simp [u, shiftRealPoints_def, piReCLM_apply, piImCLM_apply]]
    exact (hμ.comp (piImCLM ι).contDiff).smul (hρ.comp (piReCLM ι).contDiff)
  have hderiv : ∀ z, ‖fderiv ℝ u z‖₊ ≤ (M * b + M' * a).toNNReal := fun z ↦ by
    have hs : DifferentiableAt ℝ (shiftRealPoints ρ μ) z :=
      (hasFDerivAt_shiftRealPoints ((hρ.differentiable hk0) _)
        ((hμ.differentiable hk0) _)).differentiableAt
    rw [(hs.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal']
    exact le_max_of_le_left (norm_fderiv_shiftRealPoints_sub_id_le (hρ.differentiable hk0)
      (hμ.differentiable hk0) ha hb hM hM' z)
  have hlip : LipschitzWith (M * b + M' * a).toNNReal u :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable hk0) hderiv
  exact ⟨hlip.idAddDiffeomorph (Real.toNNReal_lt_one.2 hsmall) hu hk, by
    rw [LipschitzWith.coe_idAddDiffeomorph]
    ext z : 1
    simp [u]⟩

/-- **For a fixed cut-off, the shift of a `C^1`-close parametrization is a diffeomorphism.**
For a compactly supported `C^k` function `μ`, `1 ≤ k`, there is `ε > 0` such that
`shiftRealPoints ρ μ` is a `C^k` diffeomorphism of `ι → ℂ` for every `ρ` with `ρ - re` of
class `C^k` and with `‖ρ x - re x‖ ≤ ε` and `‖D(ρ - re) x‖ ≤ ε` everywhere. -/
theorem exists_pos_forall_exists_diffeomorph_coe_eq_shiftRealPoints {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (hμ : ContDiff ℝ k μ) (hμc : HasCompactSupport μ) :
    ∃ ε > 0, ∀ ρ : (ι → ℝ) → ι → ℂ, ContDiff ℝ k (fun x ↦ ρ x - piOfRealCLM ι x) →
      (∀ x, ‖ρ x - piOfRealCLM ι x‖ ≤ ε) →
      (∀ x, ‖fderiv ℝ (fun x ↦ ρ x - piOfRealCLM ι x) x‖ ≤ ε) →
      ∃ e : (ι → ℂ) ≃ₘ^k⟮𝓘(ℝ, ι → ℂ), 𝓘(ℝ, ι → ℂ)⟯ (ι → ℂ), ⇑e = shiftRealPoints ρ μ := by
  obtain ⟨M, hM⟩ := hμ.continuous.bounded_above_of_compact_support hμc
  obtain ⟨M', hM'⟩ :=
    (hμ.continuous_fderiv (zero_lt_one.trans_le hk).ne').bounded_above_of_compact_support
      (hμc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  refine ⟨1 / (2 * (M + M' + 1)), by positivity, fun ρ hρ ha hb ↦
    exists_diffeomorph_coe_eq_shiftRealPoints hk hρ hμ ha hb (fun y ↦ by simpa using hM y) hM' ?_⟩
  rw [← add_mul, mul_one_div, div_lt_one (by positivity)]
  linarith

end SymplecticGeometry

end
