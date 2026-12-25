/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Pointwise bounds on the coefficients of Floer's equation of a half-cylinder

Let `F` be a finite-dimensional complex normed space, `J' : ℝ → F → AlmostComplexStructure F`
and `X' : ℝ × F → F` of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with
`J' t 0 = i` and `X' (t, 0) = 0`. A map `v : ℝ × ℝ → F` that solves Floer's equation
`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` reads on `ℂ`, through `Complex.equivRealProdCLM`, as
`∂ₛw + A z ∂ₜw = f z` with `w z = v (z.re, z.im)`, `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)` (`SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`).
This file bounds `A` and `f` and their first derivatives by `w` and `Dw`, uniformly in `z` for
large `z.re`, once `v (s, t)` decays exponentially in `s`.

## Main results

* `SymplecticGeometry.exists_forall_norm_le_of_continuousOn_of_periodic`: a map on
  `univ ×ˢ ball 0 r` that is continuous and `1`-periodic in `t` is bounded on
  `univ ×ˢ closedBall 0 r'` for `r' < r`.
* `SymplecticGeometry.exists_norm_fderiv_le_and_norm_sub_apply_zero_le`: for such a map of
  class `C¹`, one constant bounds its derivative there and makes it Lipschitz in `x`.
* `SymplecticGeometry.norm_fderiv_comp_im_prod_le`: the derivative of
  `z ↦ g (z.im, w z)` is at most `‖Dg‖ (1 + ‖Dw‖)`.
* `SymplecticGeometry.Floer.exists_norm_coefficients_le_of_norm_le_exp`: for `z.re` large,
  `‖A z w' - i w'‖ ≤ C ‖w z‖ ‖w'‖`, `‖DA z‖ ≤ C (1 + ‖Dw z‖)`, `‖f z‖ ≤ C ‖w z‖` and
  `‖Df z‖ ≤ C (‖w z‖ + ‖Dw z‖)`. These are the bounds that the interior estimates of
  `SymplecticGeometry.Analysis.Complex.Wirtinger.PointwiseEstimate` need, applied to the
  equation and to its derivative in `s`. The last bound uses `X' (t, 0) = 0`, which
  `SymplecticGeometry.Floer.eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp` derives from the
  equation: then `f` vanishes for `w = 0`, and so does its derivative in `t`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
* [D. Salamon, *Lectures on Floer homology*, Lecture 2][Salamon1999]
-/

public section

open Complex Filter Metric Set Topology TauCeti

namespace SymplecticGeometry

section Generic

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]

/-- A map on `univ ×ˢ ball 0 r ⊆ ℝ × V` that is continuous there and `1`-periodic in its first
variable is bounded on `univ ×ˢ closedBall 0 r'` for every `r' < r`. This is Tau Ceti's
`Function.Periodic.exists_bound_of_continuous_uncurry` applied on the compact `closedBall 0 r'`. -/
theorem exists_forall_norm_le_of_continuousOn_of_periodic [ProperSpace V] {g : ℝ × V → E}
    {r r' : ℝ} (hr' : r' < r) (hg : ContinuousOn g (univ ×ˢ ball 0 r))
    (hper : ∀ t x, g (t + 1, x) = g (t, x)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ∀ x ∈ closedBall (0 : V) r', ‖g (t, x)‖ ≤ M := by
  have : CompactSpace (closedBall (0 : V) r') :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 r')
  obtain ⟨B, hB⟩ := Function.Periodic.exists_bound_of_continuous_uncurry
    (f := fun t (x : closedBall (0 : V) r') ↦ g (t, x)) (fun t ↦ funext fun x ↦ hper t x)
    one_ne_zero (hg.comp_continuous (by fun_prop)
      fun p ↦ ⟨mem_univ _, closedBall_subset_ball hr' p.2.property⟩)
  exact ⟨max B 0, le_max_right _ _, fun t x hx ↦ (hB t ⟨x, hx⟩).trans (le_max_left _ _)⟩

variable [NormedSpace ℝ V] [NormedSpace ℝ E]

/-- The derivative of a map on `ℝ × V` that is `1`-periodic in its first variable is
`1`-periodic in its first variable. -/
theorem fderiv_add_one_fst_eq {g : ℝ × V → E} (hper : ∀ t x, g (t + 1, x) = g (t, x))
    (t : ℝ) (x : V) : fderiv ℝ g (t + 1, x) = fderiv ℝ g (t, x) := by
  have h : (fun p : ℝ × V ↦ g (p + (1, 0))) = g := by
    funext p
    rcases p with ⟨s, y⟩
    simpa [Prod.mk_add_mk] using hper s y
  conv_rhs => rw [← h]
  rw [fderiv_comp_add_right]
  simp [Prod.mk_add_mk]

/-- If `g` is differentiable with `‖Dg‖ ≤ M` at the points `(t, y)`, `y ∈ closedBall 0 r'`,
then `‖g (t, x) - g (t, 0)‖ ≤ M ‖x‖` for `x ∈ closedBall 0 r'`. -/
theorem norm_sub_apply_zero_le_of_norm_fderiv_le {g : ℝ × V → E} {t r' M : ℝ}
    (hg : ∀ y ∈ closedBall (0 : V) r', DifferentiableAt ℝ g (t, y))
    (hM : ∀ y ∈ closedBall (0 : V) r', ‖fderiv ℝ g (t, y)‖ ≤ M) {x : V}
    (hx : x ∈ closedBall (0 : V) r') : ‖g (t, x) - g (t, 0)‖ ≤ M * ‖x‖ := by
  have h0 : (0 : V) ∈ closedBall (0 : V) r' :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hx))
  have hd : ∀ y ∈ closedBall (0 : V) r', HasFDerivAt (fun y ↦ g (t, y))
      (fderiv ℝ g (t, y) ∘L ContinuousLinearMap.inr ℝ ℝ V) y := fun y hy ↦
    (hg y hy).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have := (convex_closedBall (0 : V) r').norm_image_sub_le_of_norm_hasFDerivWithin_le (C := M)
    (fun y hy ↦ (hd y hy).hasFDerivWithinAt) (fun y hy ↦ ?_) h0 hx
  · simpa using this
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ g (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ V‖
        ≤ ‖fderiv ℝ g (t, y)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ V) (norm_nonneg _)
      _ ≤ M := by simpa using hM y hy

/-- A map that is `C¹` on `univ ×ˢ ball 0 r ⊆ ℝ × V` and `1`-periodic in its first variable
has, for `r' < r`, a constant `M` that bounds its derivative on `univ ×ˢ closedBall 0 r'` and
with `‖g (t, x) - g (t, 0)‖ ≤ M ‖x‖` there. -/
theorem exists_norm_fderiv_le_and_norm_sub_apply_zero_le [ProperSpace V] {g : ℝ × V → E}
    {r r' : ℝ} (hr' : r' < r) (hg : ContDiffOn ℝ 1 g (univ ×ˢ ball 0 r))
    (hper : ∀ t x, g (t + 1, x) = g (t, x)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ∀ x ∈ closedBall (0 : V) r',
      ‖fderiv ℝ g (t, x)‖ ≤ M ∧ ‖g (t, x) - g (t, 0)‖ ≤ M * ‖x‖ := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : V) r) := isOpen_univ.prod isOpen_ball
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le_of_continuousOn_of_periodic hr'
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl) (fderiv_add_one_fst_eq hper)
  refine ⟨M, hM0, fun t x hx ↦ ⟨hM t x hx,
    norm_sub_apply_zero_le_of_norm_fderiv_le (fun y hy ↦ ?_) (hM t) hx⟩⟩
  exact (hg.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds ⟨mem_univ _, closedBall_subset_ball hr' hy⟩)

/-- If `g` vanishes along `s ↦ (s, 0)` and is differentiable at `(t, 0)`, its derivative in
the first variable vanishes there. -/
theorem fderiv_apply_one_zero_eq_zero {g : ℝ × V → E} (hg0 : ∀ s, g (s, 0) = 0) {t : ℝ}
    (hg : DifferentiableAt ℝ g (t, 0)) : fderiv ℝ g (t, 0) (1, 0) = 0 := by
  have hg' : HasFDerivAt g (fderiv ℝ g (t, 0)) ((fun s : ℝ ↦ (s, (0 : V))) t) := hg.hasFDerivAt
  have hd := hg'.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : V)))
  have hfun : (g ∘ fun s : ℝ ↦ (s, (0 : V))) = fun _ ↦ 0 := funext hg0
  rw [hfun] at hd
  exact hd.unique (hasDerivAt_const t 0)

/-- The chain rule for `z ↦ g (z.im, w z)`, a map read on `ℂ` along the second coordinate of
`ℝ × V`. -/
theorem fderiv_comp_im_prod {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z) :
    fderiv ℝ (fun z ↦ g (z.im, w z)) z = fderiv ℝ g (z.im, w z) ∘L (imCLM.prod (fderiv ℝ w z)) :=
  (hg.hasFDerivAt.comp z (imCLM.hasFDerivAt.prodMk hw.hasFDerivAt)).fderiv

/-- The derivative of `z ↦ g (z.im, w z)` is at most `‖Dg‖ (1 + ‖Dw‖)`. -/
theorem norm_fderiv_comp_im_prod_le {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z) :
    ‖fderiv ℝ (fun z ↦ g (z.im, w z)) z‖ ≤ ‖fderiv ℝ g (z.im, w z)‖ * (1 + ‖fderiv ℝ w z‖) := by
  rw [fderiv_comp_im_prod hg hw]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, imCLM_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)

/-- The derivative of `z ↦ g (z.im, w z)` is at most `B + ‖Dg‖ ‖Dw‖`, where `B` bounds the
derivative `∂ₜ g = Dg (1, 0)` of `g` in its first variable at `(z.im, w z)`. This is sharper
than `norm_fderiv_comp_im_prod_le` where `∂ₜ g` is small, as near `ℝ × {0}` for a `g` that
vanishes there. -/
theorem norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le {g : ℝ × V → E} {w : ℂ → V}
    {z : ℂ} {B : ℝ} (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z)
    (hB : ‖fderiv ℝ g (z.im, w z) (1, 0)‖ ≤ B) :
    ‖fderiv ℝ (fun z ↦ g (z.im, w z)) z‖ ≤ B + ‖fderiv ℝ g (z.im, w z)‖ * ‖fderiv ℝ w z‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  rw [fderiv_comp_im_prod hg hw]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hsplit : (imCLM.prod (fderiv ℝ w z)) h =
      h.im • ((1 : ℝ), (0 : V)) + (0, fderiv ℝ w z h) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, hsplit, map_add, map_smul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hB (abs_im_le_norm h) (abs_nonneg _) hB0
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

end Generic

namespace Floer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {J' : ℝ → F → AlmostComplexStructure F} {X' : ℝ × F → F} {v : ℝ × ℝ → F} {a : ℝ}

/-- **Pointwise bounds on the coefficients of Floer's equation read on `ℂ`.** Let `J'` and
`X'` be of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i` and
`X' (t, 0) = 0`, and let `v` be differentiable on `Ioi a ×ˢ univ` with
`‖v (s, t)‖ ≤ C e^{-κ s}`, `κ > 0`. With `w z = v (z.re, z.im)`, `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)`, there are `s₀ > a` and `C'` such that at every `z` with
`s₀ ≤ z.re`: `‖A z w' - i w'‖ ≤ C' ‖w z‖ ‖w'‖` for all `w'`, `‖DA z‖ ≤ C' (1 + ‖Dw z‖)`,
`‖f z‖ ≤ C' ‖w z‖` and `‖Df z‖ ≤ C' (‖w z‖ + ‖Dw z‖)`. -/
theorem exists_norm_coefficients_le_of_norm_le_exp {r κ C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 2
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 2 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hJ0 : ∀ t w, J' t 0 w = I • w) (hX0 : ∀ t, X' (t, 0) = 0)
    (hv : DifferentiableOn ℝ v (Ioi a ×ˢ univ))
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₀, a < s₀ ∧ ∃ C', ∀ z : ℂ, s₀ ≤ z.re →
      (∀ w', ‖LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap w' - I • w'‖
          ≤ C' * ‖v (z.re, z.im)‖ * ‖w'‖) ∧
      ‖fderiv ℝ (fun z : ℂ ↦
          LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z‖ ≤
        C' * (1 + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖) ∧
      ‖J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))‖ ≤ C' * ‖v (z.re, z.im)‖ ∧
      ‖fderiv ℝ (fun z : ℂ ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))) z‖ ≤
        C' * (‖v (z.re, z.im)‖ + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖) := by
  set U : Set (ℝ × F) := univ ×ˢ ball 0 r
  set Ĵ : ℝ × F → F →L[ℝ] F :=
    fun p ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap with hĴ
  set G : ℝ × F → F := fun p ↦ J' p.1 p.2 (X' p) with hGdef
  set G₁ : ℝ × F → F := fun p ↦ fderiv ℝ G p (1, 0) with hG₁def
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hG : ContDiffOn ℝ 2 G U :=
    (hJ.clm_apply hX).congr fun p _ ↦ by simp [hĴ, hGdef]
  have hG₁ : ContDiffOn ℝ 1 G₁ U :=
    (hG.fderiv_of_isOpen (m := 1) hU (by norm_num)).clm_apply contDiffOn_const
  have hr' : r / 2 < r := half_lt_self hr
  have hsub : ∀ t, ∀ x ∈ closedBall (0 : F) (r / 2), (t, x) ∈ U :=
    fun t x hx ↦ ⟨mem_univ _, closedBall_subset_ball hr' hx⟩
  have hdiff {E' : Type _} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : WithTop ℕ∞}
      {g : ℝ × F → E'} (hg : ContDiffOn ℝ n g U) (hn : n ≠ 0) (t : ℝ) (x : F)
      (hx : x ∈ closedBall (0 : F) (r / 2)) : DifferentiableAt ℝ g (t, x) :=
    (hg.differentiableOn hn).differentiableAt (hU.mem_nhds (hsub t x hx))
  -- Periodicity in `t`.
  have hĴper : ∀ t x, Ĵ (t + 1, x) = Ĵ (t, x) := fun t x ↦ by simp [hĴ, hJper]
  have hGper : ∀ t x, G (t + 1, x) = G (t, x) := fun t x ↦ by simp [hGdef, hJper, hXper]
  have hG₁per : ∀ t x, G₁ (t + 1, x) = G₁ (t, x) := fun t x ↦ by
    simp only [hG₁def, fderiv_add_one_fst_eq hGper]
  -- `G` vanishes along `t ↦ (t, 0)`, hence so does its derivative in `t`.
  have hG0 : ∀ t, G (t, 0) = 0 := fun t ↦ by simp [hGdef, hX0]
  have hG₁0 : ∀ t, G₁ (t, 0) = 0 := fun t ↦ fderiv_apply_one_zero_eq_zero hG0
    (hdiff hG two_ne_zero t 0 (mem_closedBall_self (by positivity)))
  -- Uniform bounds on the derivatives.
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' (hJ.of_le (by norm_num)) hĴper
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' (hG.of_le (by norm_num)) hGper
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' hG₁ hG₁per
  -- Choice of `s₀`: beyond it, `v` stays in `closedBall 0 (r / 2)`.
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hexp.eventually (ge_mem_nhds (half_pos hr)))
  refine ⟨max s₁ (a + 1), lt_max_of_lt_right (lt_add_one a), M₁ + M₂ + M₃, fun z hz ↦ ?_⟩
  have ha : a < z.re := (lt_add_one a).trans_le ((le_max_right _ _).trans hz)
  have hx : v (z.re, z.im) ∈ closedBall (0 : F) (r / 2) := mem_closedBall_zero_iff.2
    ((hdecay _ _ ha).trans (hs₁ _ ((le_max_left _ _).trans hz)))
  have hwdef : (fun z : ℂ ↦ v (z.re, z.im)) = v ∘ equivRealProdCLM := funext fun z ↦ by simp
  have hw : DifferentiableAt ℝ (fun z : ℂ ↦ v (z.re, z.im)) z := by
    have hvz : DifferentiableAt ℝ v (equivRealProdCLM z) := by
      simpa using hv.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (z.re, z.im) ∈ Ioi a ×ˢ univ from ⟨ha, mem_univ _⟩))
    rw [hwdef]
    exact hvz.comp z equivRealProdCLM.differentiableAt
  set x := v (z.re, z.im)
  obtain ⟨hD₁, hlip₁⟩ := hM₁ z.im x hx
  obtain ⟨hD₂, hlip₂⟩ := hM₂ z.im x hx
  have hlip₃ := (hM₃ z.im x hx).2
  rw [hG0, sub_zero] at hlip₂
  rw [hG₁0, sub_zero] at hlip₃
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hdw0 : 0 ≤ ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ := norm_nonneg _
  refine ⟨fun w' ↦ ?_, ?_, ?_, ?_⟩
  · have h : Ĵ (z.im, x) w' - I • w' = (Ĵ (z.im, x) - Ĵ (z.im, 0)) w' := by
      simp [hĴ, hJ0]
    calc _ = ‖(Ĵ (z.im, x) - Ĵ (z.im, 0)) w'‖ := congrArg norm h
      _ ≤ ‖Ĵ (z.im, x) - Ĵ (z.im, 0)‖ * ‖w'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₁ + M₂ + M₃) * ‖x‖ * ‖w'‖ := by gcongr; nlinarith
  · have h := norm_fderiv_comp_im_prod_le (g := Ĵ) (hdiff hJ two_ne_zero z.im x hx) hw
    rw [hwdef] at h
    refine h.trans ?_
    gcongr
    linarith
  · calc ‖G (z.im, x)‖ ≤ M₂ * ‖x‖ := hlip₂
      _ ≤ (M₁ + M₂ + M₃) * ‖x‖ := by gcongr; linarith
  · have h := norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le (g := G)
      (hdiff hG two_ne_zero z.im x hx) hw hlip₃
    rw [hwdef] at h
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hD₂ hdw0]

end Floer

end SymplecticGeometry

end
