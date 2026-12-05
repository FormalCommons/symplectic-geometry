/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.RCLike.Extend
import SymplecticGeometry.LinearAlgebra.BilinearMap.Sum
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# The difference rule and constants for the Levi form of functions

Tau Ceti's `TauCeti.leviForm` of a real function on a complex normed space comes with the sum
rule `TauCeti.leviForm_add` and the rule `TauCeti.leviForm_neg` for negation. This file adds the
rule for a difference, `L(f - g) = L f - L g` at a point where `f` and `g` are of class `C²`
(`TauCeti.leviForm_sub`), the analogue for functions of Tau Ceti's
`LinearMap.BilinForm.leviForm_sub` for bilinear forms, and the invariance of the Levi form under
adding a constant on either side, `L(c + f) = L(f + c) = L f`, which needs no smoothness
(`TauCeti.leviForm_const_add`, `TauCeti.leviForm_add_const`), or under subtracting one
(`TauCeti.leviForm_sub_const`). For any real function, the Levi form on two finite linear
combinations is a double sum, since it is sesquilinear (`TauCeti.leviForm_sum_smul_sum_smul`, from
`LinearMap.apply_sum_smul_sum_smulₛₗ`). By Hermitian symmetry, the real part of the Levi
diagonal on a linear combination `∑ⱼ cⱼ • vⱼ` is the double sum
`∑ⱼₖ conj L(vⱼ, vₖ) cⱼ conj cₖ` (`TauCeti.ofReal_re_leviForm_sum_smul_sum_smul`). At a zero
`x` of `g`, the Levi diagonal of a product `f g` at a complex tangency `v` of `g` is
`f(x) L g(x)(v, v)` (`TauCeti.leviForm_mul_apply_self_of_eq_zero`), by Tau Ceti's product rule
`TauCeti.leviForm_mul_apply`. It also bounds how much the real
part of the Levi diagonal moves with the vector: for a continuous real bilinear form `B`, by `‖B‖`
(`ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_sub_apply_self_le`), and for a
function, by its second derivative (`TauCeti.abs_re_leviForm_apply_self_sub_apply_self_le`).
Finally, for `f` of class `C²`, the Levi form on fixed vectors is a continuous function of the
point (`ContDiff.continuous_leviForm_apply`), the global form of Tau Ceti's pointwise
`ContinuousAt.leviForm_apply`, and so is the Levi form evaluated along two continuous vector
fields (`ContDiff.continuous_leviForm_apply_of_continuous`).
-/

public section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℝ} {x : V}

/-- **The difference rule.** At a point where `f` and `g` are of class `C²`, the Levi form of
`f - g` is the difference of their Levi forms. -/
theorem leviForm_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    leviForm (f - g) x = leviForm f x - leviForm g x := by
  -- `hg.neg` would elaborate to `fun y ↦ -g y`, so state the form `leviForm_add` needs.
  have hg' : ContDiffAt ℝ 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, leviForm_add hf hg', leviForm_neg, sub_eq_add_neg]

/-- Adding a constant to a function does not change its Levi form. -/
@[simp]
theorem leviForm_const_add (c : ℝ) (f : V → ℝ) (x : V) :
    leviForm (fun y ↦ c + f y) x = leviForm f x := by
  have h : fderiv ℝ (fun y ↦ c + f y) = fderiv ℝ f := funext fun _ ↦ fderiv_const_add c
  rw [leviForm_def, leviForm_def, h]

/-- Adding a constant on the right to a function does not change its Levi form. -/
@[simp]
theorem leviForm_add_const (f : V → ℝ) (c : ℝ) (x : V) :
    leviForm (fun y ↦ f y + c) x = leviForm f x := by
  have h : fderiv ℝ (fun y ↦ f y + c) = fderiv ℝ f := funext fun _ ↦ fderiv_add_const c
  rw [leviForm_def, leviForm_def, h]

/-- Subtracting a constant from a function does not change its Levi form. -/
@[simp]
theorem leviForm_sub_const (f : V → ℝ) (c : ℝ) (x : V) :
    leviForm (fun y ↦ f y - c) x = leviForm f x := by
  simpa only [sub_eq_add_neg] using leviForm_add_const f (-c) x

open ComplexConjugate in
/-- **The Levi form on two linear combinations.** The Levi form of any real function `f` at `x`,
evaluated on `∑ j ∈ s, c j • v j` and `∑ k ∈ t, d k • w k`, is the double sum
`∑ j ∈ s, ∑ k ∈ t, conj (c j) * d k * L(v j, w k)`, where `L = leviForm f x`: the Levi form is
conjugate-linear in its first argument and linear in its second. -/
theorem leviForm_sum_smul_sum_smul (f : V → ℝ) (x : V) {ι κ : Type*} (s : Finset ι)
    (t : Finset κ) (c : ι → ℂ) (v : ι → V) (d : κ → ℂ) (w : κ → V) :
    leviForm f x (∑ j ∈ s, c j • v j) (∑ k ∈ t, d k • w k) =
      ∑ j ∈ s, ∑ k ∈ t, conj (c j) * d k * leviForm f x (v j) (w k) := by
  simp only [LinearMap.apply_sum_smul_sum_smulₛₗ, RingHom.id_apply, smul_eq_mul, mul_assoc]

open ComplexConjugate in
/-- **The Levi diagonal of a linear combination.** At a point where `f` is of class `C²`, the
real part of the Levi form of `f` on `ξ = ∑ j ∈ s, c j • v j`, as a complex number, is the double
sum `∑ j ∈ s, ∑ k ∈ s, conj L(v j, v k) * c j * conj (c k)`, where `L = leviForm f x`. -/
theorem ofReal_re_leviForm_sum_smul_sum_smul (hf : ContDiffAt ℝ 2 f x) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (v : ι → V) :
    ((leviForm f x (∑ j ∈ s, c j • v j) (∑ j ∈ s, c j • v j)).re : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, conj (leviForm f x (v j) (v k)) * c j * conj (c k) := by
  have hs := isSymm_leviForm hf (x := x)
  rw [Complex.conj_eq_iff_re.1 (hs.eq _ _), leviForm_sum_smul_sum_smul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hs.eq]
  ring

/-- **The Levi diagonal of a product at a zero.** Let `f` and `g` be `C²` at `x` with
`g x = 0`, and let `v` be a complex tangency of `g` at `x`: `dg_x v = 0` and `dg_x (i v) = 0`.
Then `L(f g)(x)(v, v) = f(x) L g(x)(v, v)`. -/
theorem leviForm_mul_apply_self_of_eq_zero (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hg₀ : g x = 0) {v : V} (h₁ : fderiv ℝ g x v = 0)
    (h₂ : fderiv ℝ g x (Complex.I • v) = 0) :
    leviForm (f * g) x v v = f x * leviForm g x v v := by
  have h₀ : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x)) v = 0 := by
    rw [StrongDual.extendRCLike_apply_eq_zero_iff, RCLike.I_to_complex]
    exact ⟨h₁, h₂⟩
  rw [leviForm_mul_apply hf hg, h₀, hg₀]
  simp

/-- **The Levi diagonal of a bilinear form is Lipschitz in the vector on bounded sets.** For a
continuous real bilinear form `B`, moving the vector from `w` to `v` changes the real part of the
Levi diagonal of `B` by at most `‖B‖ (‖v‖ + ‖w‖) ‖v - w‖ / 2`. -/
theorem _root_.ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_sub_apply_self_le
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    |(B.toBilinForm.leviForm v v).re - (B.toBilinForm.leviForm w w).re| ≤
      ‖B‖ * (‖v‖ + ‖w‖) * ‖v - w‖ / 2 := by
  have h₁ := B.norm_apply_apply_sub_apply_apply_le v w
  have h₂ := B.norm_apply_apply_sub_apply_apply_le (Complex.I • v) (Complex.I • w)
  rw [← smul_sub, norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul,
    one_mul] at h₂
  rw [Real.norm_eq_abs] at h₁ h₂
  simp only [LinearMap.BilinForm.re_leviForm_apply, ContinuousLinearMap.toBilinForm_apply]
  rw [abs_le]
  constructor <;> linarith [abs_le.1 h₁, abs_le.1 h₂]

/-- **The Levi diagonal is Lipschitz in the vector on bounded sets.** Moving the vector from `w`
to `v` changes the real part of the Levi diagonal of `f` at `x` by at most
`‖D²f(x)‖ (‖v‖ + ‖w‖) ‖v - w‖ / 2`. -/
theorem abs_re_leviForm_apply_self_sub_apply_self_le (f : V → ℝ) (x v w : V) :
    |(leviForm f x v v).re - (leviForm f x w w).re| ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ * (‖v‖ + ‖w‖) * ‖v - w‖ / 2 := by
  rw [leviForm_def]
  exact ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_sub_apply_self_le _ v w

/-- For `f` of class `C²`, the Levi form of `f` evaluated on fixed vectors `v`, `w` is a
continuous function of the point. -/
theorem _root_.ContDiff.continuous_leviForm_apply (hf : ContDiff ℝ 2 f) (v w : V) :
    Continuous fun y ↦ leviForm f y v w :=
  continuous_iff_continuousAt.2 fun _ ↦
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
      |>.continuousAt.leviForm_apply v w

/-- For `f` of class `C²` and continuous vector fields `X`, `Y`, the Levi form of `f` at `y`
evaluated on `X y` and `Y y` is a continuous function of `y`. -/
theorem _root_.ContDiff.continuous_leviForm_apply_of_continuous (hf : ContDiff ℝ 2 f)
    {X Y : V → V} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun y ↦ leviForm f y (X y) (Y y) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hD {X' Y' : V → V} (hX' : Continuous X') (hY' : Continuous Y') :
      Continuous fun y ↦ fderiv ℝ (fderiv ℝ f) y (X' y) (Y' y) :=
    (h2.clm_apply hX').clm_apply hY'
  have hIX : Continuous fun y ↦ Complex.I • X y := hX.const_smul _
  have hIY : Continuous fun y ↦ Complex.I • Y y := hY.const_smul _
  have hre : Continuous fun y ↦ (leviForm f y (X y) (Y y)).re := by
    simp only [re_leviForm_apply]
    exact ((hD hX hY).add (hD hIX hIY)).div_const _
  have him : Continuous fun y ↦ (leviForm f y (X y) (Y y)).im := by
    simp only [im_leviForm_apply]
    exact ((hD hIX hY).sub (hD hX hIY)).div_const _
  simpa only [Function.comp_def, Pi.add_def, Complex.re_add_im] using
    (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul_const Complex.I)

end TauCeti

end
