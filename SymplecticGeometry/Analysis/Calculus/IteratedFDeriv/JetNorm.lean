/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# The jet norm of a function at a point

For a function `f : E → F` between normed spaces over `𝕜`, a point `z` and an order `r`, the
`r`-jet norm `SymplecticGeometry.jetNormAt 𝕜 r f z` is the sum, over the orders `j ≤ r`, of the
norms `‖iteratedFDeriv 𝕜 j f z‖` of the derivatives of `f` at `z`.

## Main results

* `iteratedFDeriv_const_smul_apply_of_field`: the iterated derivative of `c • f` is `c` times
  that of `f`, with no smoothness assumption, from Mathlib's
  `ContinuousLinearEquiv.iteratedFDeriv_comp_left` applied to `ContinuousLinearEquiv.smulLeft`.
* `SymplecticGeometry.jetNormAt_nonneg` and `SymplecticGeometry.jetNormAt_mono`: the jet norm is
  nonnegative and monotone in the order.
* `SymplecticGeometry.norm_iteratedFDeriv_le_jetNormAt`: each derivative of order at most `r` is
  bounded in norm by the `r`-jet norm, and its cases `SymplecticGeometry.norm_le_jetNormAt` for the
  value, `SymplecticGeometry.norm_fderiv_le_jetNormAt` for the first derivative and
  `SymplecticGeometry.norm_fderiv_fderiv_le_jetNormAt` for the second, from Tau Ceti's
  `TauCeti.norm_fderiv_fderiv`.
* `Convex.norm_image_sub_le_of_jetNormAt_le`: a function differentiable on a convex set whose
  jet norm of order at least `1` is at most `C` there is `C`-Lipschitz on it, from Mathlib's
  `Convex.norm_image_sub_le_of_norm_fderiv_le`.
  `Convex.abs_norm_image_sub_norm_image_le_of_jetNormAt_le` gives the same bound for the change
  of `‖f‖`.
* `SymplecticGeometry.continuous_jetNormAt`: the `r`-jet norm of a `C^r` function is continuous,
  and so bounded on compact sets (`SymplecticGeometry.exists_jetNormAt_le_of_isCompact`).
* `SymplecticGeometry.jetNormAt_zero`: the jet norm of order `0` is `‖f z‖`.
* `SymplecticGeometry.jetNormAt_congr_of_eventuallyEq`: the jet norm at `z` depends only on the
  germ of the function at `z`.
* `SymplecticGeometry.jetNormAt_add_le`: the triangle inequality, for functions that are `C^r`
  at `z`, from Mathlib's `iteratedFDeriv_add_apply`, and its form for a difference
  `SymplecticGeometry.jetNormAt_sub_le`.
* `SymplecticGeometry.jetNormAt_smul`: the jet norm of `c • f` is `‖c‖` times that of `f`, for every
  `f`.
* `SymplecticGeometry.jetNormAt_succ`: the `(r + 1)`-jet norm of `f` is `‖f z‖` plus the `r`-jet
  norm of `fderiv 𝕜 f`, from Mathlib's `norm_iteratedFDeriv_fderiv`, so that the `r`-jet norm of
  `fderiv 𝕜 f` is at most the `(r + 1)`-jet norm of `f` (`SymplecticGeometry.jetNormAt_fderiv_le`),
  and the `m`-jet norm of `iteratedFDeriv 𝕜 j f` is at most the `(j + m)`-jet norm of `f`
  (`SymplecticGeometry.jetNormAt_iteratedFDeriv_le`).
* `SymplecticGeometry.jetNormAt_const`: the jet norm of a constant function.
* `SymplecticGeometry.jetNormAt_le_of_norm_iteratedFDeriv_succ_le`: a bound of the `r`-jet norm
  from a common bound of the derivatives of orders `1` to `r`, and its form
  `SymplecticGeometry.jetNormAt_le_mul_one_add_norm_of_norm_iteratedFDeriv_succ_le`, a constant
  times `1 + ‖f z‖`, and `SymplecticGeometry.jetNormAt_fderiv_le_of_norm_iteratedFDeriv_succ_le`,
  the bound of the `r`-jet norm of `fderiv 𝕜 f` by those of orders `1` to `r + 1`.
* `SymplecticGeometry.jetNormAt_continuousLinearMap_le`: the `r`-jet norm of a continuous linear
  map `L` at `z` is at most `‖L z‖ + ‖L‖`, so at most `1 + ‖z‖` if `‖L‖ ≤ 1`
  (`SymplecticGeometry.jetNormAt_continuousLinearMap_le_one_add_norm`).
* `SymplecticGeometry.jetNormAt_comp_fst`: the jet norm of `f ∘ Prod.fst` at `p` is that of `f`
  at `p.1`, from Tau Ceti's `Prod.norm_iteratedFDeriv_comp_fst`.
* `SymplecticGeometry.jetNormAt_comp_left_le`: the jet norm of `L ∘ f`, for a continuous linear
  map `L`, is at most `‖L‖` times that of `f`, from Mathlib's
  `ContinuousLinearMap.norm_iteratedFDeriv_comp_left`.
* `SymplecticGeometry.jetNormAt_comp_linearIsometryEquiv`: the jet norm of `f ∘ g`, for a linear
  isometry equivalence `g`, at `x` is that of `f` at `g x`, from Mathlib's
  `LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`, and that of `g ∘ f` is that of `f`
  (`SymplecticGeometry.jetNormAt_linearIsometryEquiv_comp`);
  `SymplecticGeometry.jetNormAt_clm_apply_const_le`: the jet norm of `y ↦ f y c` is at most `‖c‖`
  times that of `f`, from Mathlib's `norm_iteratedFDeriv_clm_apply_const`.
* `SymplecticGeometry.jetNormAt_comp_const_smul_le`: for `‖a‖ ≤ 1`, the jet norm of
  `z ↦ f (a • z)` at `z` is at most that of `f` at `a • z`, from Tau Ceti's
  `TauCeti.norm_iteratedFDeriv_comp_const_smul`.
* `SymplecticGeometry.jetNormAt_comp_le`: for `f` of class `C^r` at `z` and `g` of class `C^r` at
  `f z`, the jet norm of `g ∘ f` at `z` is at most
  `(r + 1)! * jetNormAt 𝕜 r g (f z) * max 1 (jetNormAt 𝕜 r f z) ^ r`, from Tau Ceti's
  `TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt` (the Faà di Bruno bound at a point).
* `SymplecticGeometry.jetNormAt_bilinear_le`: for a continuous bilinear map `B` and `f`, `g` of
  class `C^r` at `z`, the jet norm of `w ↦ B (f w) (g w)` at `z` is at most
  `2 ^ r * ‖B‖ * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z`, from Tau Ceti's
  `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt` (the Leibniz bound at a
  point).
* `SymplecticGeometry.jetNormAt_fun_smul_le`: the Leibniz bound on the jet norm of a product
  `fun y ↦ f y • g y` of functions that are `C^r` at `z`, from `jetNormAt_bilinear_le` applied to
  `ContinuousLinearMap.lsmul`, and its form `SymplecticGeometry.jetNormAt_fun_mul_le` for a
  product `fun y ↦ f y * g y` in a normed algebra, from `ContinuousLinearMap.mul`.
* `SymplecticGeometry.jetNormAt_inv`: on `ℝ` or `ℂ`, the real `r`-jet norm of `y ↦ y⁻¹` at
  `w ≠ 0` is `∑ j ≤ r, j! / ‖w‖ ^ (j + 1)`, from Tau Ceti's `TauCeti.norm_iteratedFDeriv_real_inv`.
* `SymplecticGeometry.jetNormAt_inv_comp_le`: if `h` is `C^r` at `z` and `c ≤ ‖h z‖` with
  `0 < c`, the `r`-jet norm of `w ↦ (h w)⁻¹` at `z` is bounded in terms of `r`, `c` and the
  `r`-jet norm of `h` at `z`, from `jetNormAt_comp_le` and `jetNormAt_inv`, and so is that of
  `w ↦ g w / h w` in terms of the jets of `g` and `h`
  (`SymplecticGeometry.jetNormAt_div_le`, from `jetNormAt_fun_mul_le`). So a bound on the jets
  of `h` and a lower bound on `‖h z‖` give a bound on the jets of the quotient that is linear in
  those of `g` (`SymplecticGeometry.exists_jetNormAt_div_le_mul`), so a bound on the jets of the
  quotient if those of `g` are bounded too (`SymplecticGeometry.exists_jetNormAt_div_le`), and
  bounds on the jets of perturbations of `g` and `h` bound linearly the jets of the change of the
  quotient
  (`SymplecticGeometry.exists_jetNormAt_add_div_add_sub_div_le`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open scoped Topology

/-- The iterated derivative of `c • f` is `c` times that of `f`, for every `f`, when `c` lies in a
normed field: unlike `iteratedFDeriv_const_smul_apply`, no smoothness of `f` is assumed. -/
theorem iteratedFDeriv_const_smul_apply_of_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass 𝕜 R F]
    (i : ℕ) (f : E → F) (x : E) (c : R) :
    iteratedFDeriv 𝕜 i (c • f) x = c • iteratedFDeriv 𝕜 i f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  -- `ContinuousLinearEquiv.smulLeft` asks for `SMulCommClass Rˣ 𝕜 F`.
  have := SMulCommClass.symm 𝕜 R F
  -- For `c ≠ 0`, multiplication by `c` is a continuous linear equivalence over `𝕜`, and iterated
  -- derivatives commute with such a map with no smoothness assumption.
  have hL : c • f = ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (Units.mk0 c hc) ∘ f := by
    ext; simp
  rw [hL, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  ext; simp

namespace SymplecticGeometry

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **`r`-jet norm** of `f` at `z`: the sum, over the orders `j ≤ r`, of the norms of the
`j`-th derivatives `iteratedFDeriv 𝕜 j f z`. -/
noncomputable def jetNormAt (r : ℕ) (f : E → F) (z : E) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv 𝕜 j f z‖

theorem jetNormAt_def (r : ℕ) (f : E → F) (z : E) :
    jetNormAt 𝕜 r f z = ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv 𝕜 j f z‖ :=
  (rfl)

variable {𝕜}

theorem jetNormAt_nonneg (r : ℕ) (f : E → F) (z : E) : 0 ≤ jetNormAt 𝕜 r f z := by
  rw [jetNormAt_def]
  positivity

/-- The jet norm grows with the order. -/
theorem jetNormAt_mono (f : E → F) (z : E) : Monotone fun r ↦ jetNormAt 𝕜 r f z :=
  fun r r' hr ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (by omega)) fun _ _ _ ↦ norm_nonneg _

/-- Each derivative of order `j ≤ r` is bounded in norm by the `r`-jet norm. -/
theorem norm_iteratedFDeriv_le_jetNormAt {j r : ℕ} (hj : j ≤ r) (f : E → F) (z : E) :
    ‖iteratedFDeriv 𝕜 j f z‖ ≤ jetNormAt 𝕜 r f z := by
  rw [jetNormAt_def]
  exact Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv 𝕜 l f z‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range_succ_iff.2 hj)

/-- The value is bounded in norm by every jet norm. -/
theorem norm_le_jetNormAt (r : ℕ) (f : E → F) (z : E) : ‖f z‖ ≤ jetNormAt 𝕜 r f z := by
  simpa only [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_le_jetNormAt (𝕜 := 𝕜)
    (Nat.zero_le r) f z

/-- The first derivative is bounded in norm by the `r`-jet norm for `1 ≤ r`. -/
theorem norm_fderiv_le_jetNormAt {r : ℕ} (hr : 1 ≤ r) (f : E → F) (z : E) :
    ‖fderiv 𝕜 f z‖ ≤ jetNormAt 𝕜 r f z := by
  simpa only [norm_iteratedFDeriv_one] using norm_iteratedFDeriv_le_jetNormAt hr f z

/-- The second derivative is bounded in norm by the `r`-jet norm for `2 ≤ r`. -/
theorem norm_fderiv_fderiv_le_jetNormAt {r : ℕ} (hr : 2 ≤ r) (f : E → F) (z : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) z‖ ≤ jetNormAt 𝕜 r f z := by
  simpa only [TauCeti.norm_fderiv_fderiv] using norm_iteratedFDeriv_le_jetNormAt hr f z

/-- The mean value inequality for a bound on a jet norm of order `r ≥ 1`: if `f` is
differentiable at each point of a convex set `s` and `jetNormAt 𝕜 r f ≤ C` on `s`, then
`‖f y - f x‖ ≤ C * ‖y - x‖` for all `x`, `y` in `s`. -/
theorem _root_.Convex.norm_image_sub_le_of_jetNormAt_le [IsRCLikeNormedField 𝕜]
    [NormedSpace ℝ E] {f : E → F} {s : Set E} {r : ℕ} {C : ℝ} {x y : E} (hs : Convex ℝ s)
    (hr : 1 ≤ r) (hf : ∀ z ∈ s, DifferentiableAt 𝕜 f z) (hC : ∀ z ∈ s, jetNormAt 𝕜 r f z ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf
    (fun z hz ↦ (norm_fderiv_le_jetNormAt hr f z).trans (hC z hz)) hx hy

/-- The mean value inequality for the norm of `f`, under a bound on a jet norm of order
`r ≥ 1`: if `f` is differentiable at each point of a convex set `s` and `jetNormAt 𝕜 r f ≤ C` on
`s`, then `|‖f y‖ - ‖f x‖| ≤ C * ‖y - x‖` for all `x`, `y` in `s`. -/
theorem _root_.Convex.abs_norm_image_sub_norm_image_le_of_jetNormAt_le [IsRCLikeNormedField 𝕜]
    [NormedSpace ℝ E] {f : E → F} {s : Set E} {r : ℕ} {C : ℝ} {x y : E} (hs : Convex ℝ s)
    (hr : 1 ≤ r) (hf : ∀ z ∈ s, DifferentiableAt 𝕜 f z) (hC : ∀ z ∈ s, jetNormAt 𝕜 r f z ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) : |‖f y‖ - ‖f x‖| ≤ C * ‖y - x‖ :=
  (abs_norm_sub_norm_le _ _).trans (hs.norm_image_sub_le_of_jetNormAt_le hr hf hC hx hy)

/-- The `r`-jet norm of a `C^r` function is a continuous function of the point. -/
theorem continuous_jetNormAt {r : ℕ} {f : E → F} (hf : ContDiff 𝕜 r f) :
    Continuous (jetNormAt 𝕜 r f) := by
  simp only [funext (jetNormAt_def 𝕜 r f)]
  exact continuous_finsetSum _ fun l hl ↦ (hf.continuous_iteratedFDeriv (by
    exact_mod_cast Finset.mem_range_succ_iff.mp hl)).norm

/-- The `r`-jet norm of a `C^r` function is bounded on a compact set by a constant `A ≥ 0`. -/
theorem exists_jetNormAt_le_of_isCompact {r : ℕ} {f : E → F} (hf : ContDiff 𝕜 r f) {s : Set E}
    (hs : IsCompact s) : ∃ A, 0 ≤ A ∧ ∀ z ∈ s, jetNormAt 𝕜 r f z ≤ A := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn (continuous_jetNormAt hf).continuousOn
  exact ⟨max A 0, le_max_right _ _,
    fun z hz ↦ ((le_abs_self _).trans (hA z hz)).trans (le_max_left _ _)⟩

/-- The jet norm of order `0` is the norm of the value. -/
@[simp]
theorem jetNormAt_zero (f : E → F) (z : E) : jetNormAt 𝕜 0 f z = ‖f z‖ := by
  rw [jetNormAt_def, Finset.sum_range_one, norm_iteratedFDeriv_zero]

/-- The zero function has jet norm `0`. -/
@[simp]
theorem jetNormAt_zero_fun (r : ℕ) (z : E) : jetNormAt 𝕜 r (0 : E → F) z = 0 := by
  simp [jetNormAt_def]

@[simp]
theorem jetNormAt_neg (r : ℕ) (f : E → F) (z : E) :
    jetNormAt 𝕜 r (-f) z = jetNormAt 𝕜 r f z := by
  simp only [jetNormAt_def, iteratedFDeriv_neg_apply, norm_neg]

/-- The jet norm at `z` depends only on the germ of the function at `z`. -/
theorem jetNormAt_congr_of_eventuallyEq (r : ℕ) {f g : E → F} {z : E} (h : f =ᶠ[𝓝 z] g) :
    jetNormAt 𝕜 r f z = jetNormAt 𝕜 r g z := by
  simp only [jetNormAt_def, (h.iteratedFDeriv 𝕜 _).eq_of_nhds]

/-- The **triangle inequality for jet norms**, for functions of class `C^r` at `z`. -/
theorem jetNormAt_add_le {r : ℕ} {f g : E → F} {z : E} (hf : ContDiffAt 𝕜 r f z)
    (hg : ContDiffAt 𝕜 r g z) :
    jetNormAt 𝕜 r (f + g) z ≤ jetNormAt 𝕜 r f z + jetNormAt 𝕜 r g z := by
  simp only [jetNormAt_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjr : (j : WithTop ℕ∞) ≤ r := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [iteratedFDeriv_add_apply (hf.of_le hjr) (hg.of_le hjr)]
  exact norm_add_le _ _

/-- The **triangle inequality for jet norms** of a difference, for functions of class `C^r` at
`z`. -/
theorem jetNormAt_sub_le {r : ℕ} {f g : E → F} {z : E} (hf : ContDiffAt 𝕜 r f z)
    (hg : ContDiffAt 𝕜 r g z) :
    jetNormAt 𝕜 r (f - g) z ≤ jetNormAt 𝕜 r f z + jetNormAt 𝕜 r g z := by
  rw [sub_eq_add_neg, ← jetNormAt_neg r g z]
  exact jetNormAt_add_le hf hg.neg

/-- The **triangle inequality for jet norms** over a finite sum of functions of class `C^r` at
`z`. -/
theorem jetNormAt_sum_le {κ : Type*} {r : ℕ} {t : Finset κ} {f : κ → E → F} {z : E}
    (hf : ∀ i ∈ t, ContDiffAt 𝕜 r (f i) z) :
    jetNormAt 𝕜 r (∑ i ∈ t, f i) z ≤ ∑ i ∈ t, jetNormAt 𝕜 r (f i) z :=
  Finset.le_sum_of_subadditive_on_pred (fun g : E → F ↦ jetNormAt 𝕜 r g z)
    (fun g : E → F ↦ ContDiffAt 𝕜 r g z) (jetNormAt_zero_fun r z).le
    (fun _ _ hf hg ↦ jetNormAt_add_le hf hg) (fun _ _ hf hg ↦ hf.add hg) f hf

/-- The `(r + 1)`-jet norm of `f` at `z` is the norm of `f z` plus the `r`-jet norm of
`fderiv 𝕜 f` at `z`. -/
theorem jetNormAt_succ (r : ℕ) (f : E → F) (z : E) :
    jetNormAt 𝕜 (r + 1) f z = ‖f z‖ + jetNormAt 𝕜 r (fderiv 𝕜 f) z := by
  simp only [jetNormAt_def, Finset.sum_range_succ' _ (r + 1), norm_iteratedFDeriv_zero,
    norm_iteratedFDeriv_fderiv, add_comm ‖f z‖]

/-- The `r`-jet norm of `fderiv 𝕜 f` at `z` is at most the `(r + 1)`-jet norm of `f` at `z`. -/
theorem jetNormAt_fderiv_le (r : ℕ) (f : E → F) (z : E) :
    jetNormAt 𝕜 r (fderiv 𝕜 f) z ≤ jetNormAt 𝕜 (r + 1) f z :=
  (le_add_of_nonneg_left (norm_nonneg (f z))).trans_eq (jetNormAt_succ r f z).symm

/-- The `m`-jet norm of the `j`-th derivative of `f` at `z` is at most the `(j + m)`-jet norm of
`f` at `z`. -/
theorem jetNormAt_iteratedFDeriv_le (j m : ℕ) (f : E → F) (z : E) :
    jetNormAt 𝕜 m (iteratedFDeriv 𝕜 j f) z ≤ jetNormAt 𝕜 (j + m) f z := by
  simp only [jetNormAt_def, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
  rw [show j + m + 1 = j + (m + 1) by omega,
    Finset.sum_range_add (fun k ↦ ‖iteratedFDeriv 𝕜 k f z‖) j (m + 1)]
  exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]).le

/-- A constant function has jet norm the norm of its value. -/
@[simp]
theorem jetNormAt_const (r : ℕ) (c : F) (z : E) :
    jetNormAt 𝕜 r (fun _ : E ↦ c) z = ‖c‖ := by
  rw [jetNormAt_def, Finset.sum_range_succ']
  simp [iteratedFDeriv_const_of_ne]

/-- If the derivatives of `f` at `z` of orders `1` to `r` have norm at most `C`, the `r`-jet norm
of `f` at `z` is at most `‖f z‖ + r * C`. -/
theorem jetNormAt_le_of_norm_iteratedFDeriv_succ_le {r : ℕ} {f : E → F} {z : E} {C : ℝ}
    (h : ∀ j < r, ‖iteratedFDeriv 𝕜 (j + 1) f z‖ ≤ C) :
    jetNormAt 𝕜 r f z ≤ ‖f z‖ + r * C := by
  rw [jetNormAt_def, Finset.sum_range_succ', norm_iteratedFDeriv_zero, add_comm ‖f z‖]
  gcongr
  calc ∑ j ∈ Finset.range r, ‖iteratedFDeriv 𝕜 (j + 1) f z‖
      ≤ ∑ _j ∈ Finset.range r, C := Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.1 hj)
    _ = r * C := by simp

/-- If the derivatives of orders `1` to `r` of `f` at `z` have norm at most `C`, the `r`-jet norm
of `f` at `z` is at most `(1 + r * C) * (1 + ‖f z‖)`. -/
theorem jetNormAt_le_mul_one_add_norm_of_norm_iteratedFDeriv_succ_le {r : ℕ} {f : E → F} {z : E}
    {C : ℝ} (h : ∀ j < r, ‖iteratedFDeriv 𝕜 (j + 1) f z‖ ≤ C) :
    jetNormAt 𝕜 r f z ≤ (1 + r * C) * (1 + ‖f z‖) := by
  have h' := jetNormAt_le_of_norm_iteratedFDeriv_succ_le h
  -- `r * C` is nonnegative: it vanishes for `r = 0`, and otherwise `0 ≤ C` by `h 0`.
  have hrC : 0 ≤ (r : ℝ) * C := by
    rcases r with _ | r
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (h 0 (Nat.succ_pos r)))
  nlinarith [mul_nonneg hrC (norm_nonneg (f z))]

/-- If the derivatives of orders `1` to `r + 1` of `f` at `z` have norm at most `C`, the `r`-jet
norm of `fderiv 𝕜 f` at `z` is at most `(r + 1) * C`. -/
theorem jetNormAt_fderiv_le_of_norm_iteratedFDeriv_succ_le {r : ℕ} {f : E → F} {z : E} {C : ℝ}
    (h : ∀ j < r + 1, ‖iteratedFDeriv 𝕜 (j + 1) f z‖ ≤ C) :
    jetNormAt 𝕜 r (fderiv 𝕜 f) z ≤ (r + 1) * C := by
  have h' := jetNormAt_le_of_norm_iteratedFDeriv_succ_le h
  rw [jetNormAt_succ] at h'
  push_cast at h'
  linarith [norm_nonneg (f z)]

/-- The `r`-jet norm of a continuous linear map `L` at `z` is at most `‖L z‖ + ‖L‖`: its
derivatives of order two or more vanish. -/
theorem jetNormAt_continuousLinearMap_le (L : E →L[𝕜] F) (r : ℕ) (z : E) :
    jetNormAt 𝕜 r L z ≤ ‖L z‖ + ‖L‖ := by
  cases r with
  | zero => simp
  | succ r =>
    rw [jetNormAt_succ, funext fun x ↦ L.fderiv (x := x), jetNormAt_const]

/-- The `r`-jet norm at `z` of a continuous linear map `L` of operator norm at most `1` is at most
`1 + ‖z‖`. -/
theorem jetNormAt_continuousLinearMap_le_one_add_norm {L : E →L[𝕜] F} (hL : ‖L‖ ≤ 1) (r : ℕ)
    (z : E) : jetNormAt 𝕜 r L z ≤ 1 + ‖z‖ := by
  have := L.le_of_opNorm_le hL z
  linarith [jetNormAt_continuousLinearMap_le L r z]

/-- The jet norm of a scalar multiple `c • f` is `‖c‖` times that of `f`, for every `f`. -/
@[simp]
theorem jetNormAt_smul {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass 𝕜 R F]
    (r : ℕ) (f : E → F) (z : E) (c : R) :
    jetNormAt 𝕜 r (c • f) z = ‖c‖ * jetNormAt 𝕜 r f z := by
  simp [jetNormAt_def, Finset.mul_sum, iteratedFDeriv_const_smul_apply_of_field, norm_smul]

section Bounds

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H]

open scoped Nat

/-- The jet norm of `f ∘ Prod.fst` at `p` is the jet norm of `f` at `p.1`. -/
@[simp]
theorem jetNormAt_comp_fst (r : ℕ) (f : E → F) (p : E × G) :
    jetNormAt 𝕜 r (f ∘ Prod.fst) p = jetNormAt 𝕜 r f p.1 := by
  simp only [jetNormAt_def, Prod.norm_iteratedFDeriv_comp_fst]

/-- Composing on the right with a linear isometry equivalence `g` does not change the jet norm:
the jet norm of `f ∘ g` at `x` is that of `f` at `g x`. -/
theorem jetNormAt_comp_linearIsometryEquiv (g : G ≃ₗᵢ[𝕜] E) (r : ℕ) (f : E → F) (x : G) :
    jetNormAt 𝕜 r (f ∘ g) x = jetNormAt 𝕜 r f (g x) := by
  simp only [jetNormAt_def, g.norm_iteratedFDeriv_comp_right]

/-- Composing on the left with a linear isometry equivalence `g` does not change the jet norm:
the jet norm of `g ∘ f` at `x` is that of `f` at `x`, for every `f`. -/
theorem jetNormAt_linearIsometryEquiv_comp (g : F ≃ₗᵢ[𝕜] G) (r : ℕ) (f : E → F) (x : E) :
    jetNormAt 𝕜 r (g ∘ f) x = jetNormAt 𝕜 r f x := by
  simp only [jetNormAt_def, g.norm_iteratedFDeriv_comp_left]

/-- For a family `f` of continuous linear maps that is `C^r` at `x` and a vector `c`, the jet norm
of `y ↦ f y c` at `x` is at most `‖c‖` times that of `f`. -/
theorem jetNormAt_clm_apply_const_le {f : E → F →L[𝕜] G} {r : ℕ} {x : E}
    (hf : ContDiffAt 𝕜 r f x) (c : F) :
    jetNormAt 𝕜 r (fun y ↦ f y c) x ≤ ‖c‖ * jetNormAt 𝕜 r f x := by
  simp only [jetNormAt_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ norm_iteratedFDeriv_clm_apply_const hf
    (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The jet norm of `L ∘ f`, for a continuous linear map `L` and a map `f` that is `C^r` at `z`,
is at most `‖L‖` times the jet norm of `f`. -/
theorem jetNormAt_comp_left_le (L : F →L[𝕜] G) {r : ℕ} {f : E → F} {z : E}
    (hf : ContDiffAt 𝕜 r f z) :
    jetNormAt 𝕜 r (L ∘ f) z ≤ ‖L‖ * jetNormAt 𝕜 r f z := by
  simp only [jetNormAt_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ L.norm_iteratedFDeriv_comp_left hf
    (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The jet norm of `y ↦ L ∘L f y`, for a continuous linear map `L` and a map `f` into a space of
continuous linear maps that is `C^r` at `z`, is at most `‖L‖` times the jet norm of `f`. -/
theorem jetNormAt_clm_comp_left_le (L : G →L[𝕜] H) {r : ℕ} {f : E → F →L[𝕜] G} {z : E}
    (hf : ContDiffAt 𝕜 r f z) :
    jetNormAt 𝕜 r (fun y ↦ L ∘L f y) z ≤ ‖L‖ * jetNormAt 𝕜 r f z := by
  have hL : ‖ContinuousLinearMap.compL 𝕜 F G H L‖ ≤ ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun g ↦ by
      rw [ContinuousLinearMap.compL_apply]
      exact ContinuousLinearMap.opNorm_comp_le L g
  exact (jetNormAt_comp_left_le (ContinuousLinearMap.compL 𝕜 F G H L) hf).trans
    (mul_le_mul_of_nonneg_right hL (jetNormAt_nonneg _ _ _))

/-- The jet norm of the rescaling `z ↦ f (a • z)` at `z` is at most that of `f` at `a • z`, when
`‖a‖ ≤ 1`, for every `f`. -/
theorem jetNormAt_comp_const_smul_le (r : ℕ) (f : E → F) {a : 𝕜} (ha : ‖a‖ ≤ 1) (z : E) :
    jetNormAt 𝕜 r (fun z ↦ f (a • z)) z ≤ jetNormAt 𝕜 r f (a • z) := by
  simp only [jetNormAt_def, TauCeti.norm_iteratedFDeriv_comp_const_smul]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)

/-- The **jet norm of a composition**: if `f` is `C^r` at `z` and `g` is `C^r` at `f z`, the
`r`-jet norm of `g ∘ f` at `z` is at most `(r + 1)!` times the `r`-jet norm of `g` at `f z` times
`max 1 (jetNormAt 𝕜 r f z) ^ r`. -/
theorem jetNormAt_comp_le {r : ℕ} {g : F → G} {f : E → F} {z : E}
    (hg : ContDiffAt 𝕜 r g (f z)) (hf : ContDiffAt 𝕜 r f z) :
    jetNormAt 𝕜 r (g ∘ f) z ≤
      (r + 1)! * jetNormAt 𝕜 r g (f z) * max 1 (jetNormAt 𝕜 r f z) ^ r := by
  set D := max 1 (jetNormAt 𝕜 r f z)
  have hD : 1 ≤ D := le_max_left _ _
  have hC := jetNormAt_nonneg (𝕜 := 𝕜) r g (f z)
  rw [jetNormAt_def]
  calc ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv 𝕜 j (g ∘ f) z‖
      ≤ ∑ _j ∈ Finset.range (r + 1), (r ! * jetNormAt 𝕜 r g (f z) * D ^ r : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        refine (TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt (D := D)
          (hg.of_le (by exact_mod_cast hjr)) (hf.of_le (by exact_mod_cast hjr))
          (fun i hi ↦ norm_iteratedFDeriv_le_jetNormAt (hi.trans hjr) g (f z))
          (fun i hi₁ hi ↦ ?_)).trans ?_
        · calc ‖iteratedFDeriv 𝕜 i f z‖ ≤ jetNormAt 𝕜 r f z :=
                norm_iteratedFDeriv_le_jetNormAt (hi.trans hjr) f z
            _ ≤ D := le_max_right _ _
            _ ≤ D ^ i := le_self_pow₀ hD (by omega)
        · gcongr
    _ = (r + 1)! * jetNormAt 𝕜 r g (f z) * D ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
        push_cast
        ring

/-- The **jet norm of a bilinear combination**: for a continuous bilinear map `B` and maps `f`,
`g` that are `C^r` at `z`, the `r`-jet norm of `w ↦ B (f w) (g w)` at `z` is at most
`2 ^ r * ‖B‖` times the product of the `r`-jet norms of `f` and `g` at `z`. -/
theorem jetNormAt_bilinear_le (B : F →L[𝕜] G →L[𝕜] H) {r : ℕ} {f : E → F} {g : E → G} {z : E}
    (hf : ContDiffAt 𝕜 r f z) (hg : ContDiffAt 𝕜 r g z) :
    jetNormAt 𝕜 r (fun w ↦ B (f w) (g w)) z ≤
      2 ^ r * ‖B‖ * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by
  set a : ℕ → ℝ := fun i ↦ ‖iteratedFDeriv 𝕜 i f z‖
  set b : ℕ → ℝ := fun i ↦ ‖iteratedFDeriv 𝕜 i g z‖
  have ha : ∀ i, 0 ≤ a i := fun _ ↦ norm_nonneg _
  have hb : ∀ i, 0 ≤ b i := fun _ ↦ norm_nonneg _
  simp only [jetNormAt_def]
  calc ∑ n ∈ Finset.range (r + 1), ‖iteratedFDeriv 𝕜 n (fun w ↦ B (f w) (g w)) z‖
      ≤ ∑ n ∈ Finset.range (r + 1), ‖B‖ * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * a i * b (n - i) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnr : n ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        exact B.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt hf hg (by exact_mod_cast hnr)
    _ ≤ ∑ n ∈ Finset.range (r + 1), ‖B‖ * ∑ i ∈ Finset.range (n + 1),
          2 ^ r * (a i * b (n - i)) := by
        refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg B)
        have hc : (n.choose i : ℝ) ≤ 2 ^ r := by
          exact_mod_cast (Nat.choose_le_two_pow n i).trans
            (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (mul_nonneg (ha i) (hb _))
    _ = 2 ^ r * ‖B‖ * ∑ m ∈ Finset.range (r + 1), a m * ∑ k ∈ Finset.range (r + 1 - m), b k := by
        simp_rw [← Finset.mul_sum, Finset.sum_range_diag_flip (r + 1) fun m k ↦ a m * b k,
          ← Finset.mul_sum]
        ring
    _ ≤ 2 ^ r * ‖B‖ * ∑ m ∈ Finset.range (r + 1), a m * ∑ k ∈ Finset.range (r + 1), b k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by omega)) fun k _ _ ↦ hb k) (ha m)
    _ = 2 ^ r * ‖B‖ * (∑ m ∈ Finset.range (r + 1), a m) * ∑ k ∈ Finset.range (r + 1), b k := by
        rw [← Finset.sum_mul]
        ring

/-- The **Leibniz bound for jet norms**: for functions `f` and `g` that are `C^r` at `z`, the
`r`-jet norm of `fun y ↦ f y • g y` at `z` is at most `2 ^ r` times the product of the `r`-jet
norms of `f` and `g`. -/
theorem jetNormAt_fun_smul_le {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {r : ℕ} {f : E → 𝕜'} {g : E → F} {z : E}
    (hf : ContDiffAt 𝕜 r f z) (hg : ContDiffAt 𝕜 r g z) :
    jetNormAt 𝕜 r (fun y ↦ f y • g y) z ≤ 2 ^ r * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by
  have h := jetNormAt_bilinear_le (ContinuousLinearMap.lsmul 𝕜 𝕜' : 𝕜' →L[𝕜] F →L[𝕜] F) hf hg
  simp only [ContinuousLinearMap.lsmul_apply] at h
  refine h.trans ?_
  have := jetNormAt_nonneg (𝕜 := 𝕜) r f z
  have := jetNormAt_nonneg (𝕜 := 𝕜) r g z
  -- The bilinear map `lsmul` has norm at most `1`.
  calc 2 ^ r * ‖(ContinuousLinearMap.lsmul 𝕜 𝕜' : 𝕜' →L[𝕜] F →L[𝕜] F)‖ * jetNormAt 𝕜 r f z *
        jetNormAt 𝕜 r g z
      ≤ 2 ^ r * 1 * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by
        gcongr
        exact ContinuousLinearMap.opNorm_lsmul_le
    _ = 2 ^ r * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by ring

/-- The **Leibniz bound for jet norms of a product**: for functions `f` and `g` with values in a
normed algebra over `𝕜` that are `C^r` at `z`, the `r`-jet norm of `fun y ↦ f y * g y` at `z` is
at most `2 ^ r` times the product of the `r`-jet norms of `f` and `g`. -/
theorem jetNormAt_fun_mul_le {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {r : ℕ} {f g : E → A} {z : E}
    (hf : ContDiffAt 𝕜 r f z) (hg : ContDiffAt 𝕜 r g z) :
    jetNormAt 𝕜 r (fun y ↦ f y * g y) z ≤ 2 ^ r * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by
  have h := jetNormAt_bilinear_le (ContinuousLinearMap.mul 𝕜 A) hf hg
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine h.trans ?_
  have := jetNormAt_nonneg (𝕜 := 𝕜) r f z
  have := jetNormAt_nonneg (𝕜 := 𝕜) r g z
  -- The bilinear map `mul` has norm at most `1`.
  calc 2 ^ r * ‖ContinuousLinearMap.mul 𝕜 A‖ * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z
      ≤ 2 ^ r * 1 * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by
        gcongr
        exact ContinuousLinearMap.opNorm_mul_le 𝕜 A
    _ = 2 ^ r * jetNormAt 𝕜 r f z * jetNormAt 𝕜 r g z := by ring

section Inv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜' : Type*} [RCLike 𝕜']

/-- On `𝕜' = ℝ` or `ℂ`, the real `r`-jet norm of `y ↦ y⁻¹` at a point `w ≠ 0` is
`∑ j ≤ r, j! / ‖w‖ ^ (j + 1)`. -/
theorem jetNormAt_inv (r : ℕ) {w : 𝕜'} (hw : w ≠ 0) :
    jetNormAt ℝ r (fun y : 𝕜' ↦ y⁻¹) w = ∑ j ∈ Finset.range (r + 1), (j ! : ℝ) / ‖w‖ ^ (j + 1) := by
  simp only [jetNormAt_def, TauCeti.norm_iteratedFDeriv_real_inv _ hw]

/-- The **jet norm of a reciprocal**: if `h : E → 𝕜'`, with `𝕜' = ℝ` or `ℂ`, is `C^r` at `z` and
`c ≤ ‖h z‖` with `0 < c`, the `r`-jet norm of `w ↦ (h w)⁻¹` at `z` is at most
`(r + 1)! * (∑ j ≤ r, j! / c ^ (j + 1)) * max 1 (jetNormAt ℝ r h z) ^ r`. -/
theorem jetNormAt_inv_comp_le {r : ℕ} {h : E → 𝕜'} {z : E} {c : ℝ} (hc : 0 < c)
    (hh : ContDiffAt ℝ r h z) (hz : c ≤ ‖h z‖) :
    jetNormAt ℝ r (fun w ↦ (h w)⁻¹) z ≤
      (r + 1)! * (∑ j ∈ Finset.range (r + 1), (j ! : ℝ) / c ^ (j + 1)) *
        max 1 (jetNormAt ℝ r h z) ^ r := by
  have hw : h z ≠ 0 := norm_pos_iff.1 (hc.trans_le hz)
  refine (jetNormAt_comp_le (g := fun y : 𝕜' ↦ y⁻¹) (contDiffAt_id.inv hw) hh).trans ?_
  rw [jetNormAt_inv r hw]
  gcongr

/-- The **jet norm of a quotient**: if `g, h : E → 𝕜'`, with `𝕜' = ℝ` or `ℂ`, are `C^r` at `z` and
`c ≤ ‖h z‖` with `0 < c`, the `r`-jet norm of `w ↦ g w / h w` at `z` is at most `2 ^ r` times the
bound of `jetNormAt_inv_comp_le` on the jets of `w ↦ (h w)⁻¹` times the `r`-jet norm of `g`. -/
theorem jetNormAt_div_le {r : ℕ} {g h : E → 𝕜'} {z : E} {c : ℝ} (hc : 0 < c)
    (hg : ContDiffAt ℝ r g z) (hh : ContDiffAt ℝ r h z) (hz : c ≤ ‖h z‖) :
    jetNormAt ℝ r (fun w ↦ g w / h w) z ≤
      2 ^ r * ((r + 1)! * (∑ j ∈ Finset.range (r + 1), (j ! : ℝ) / c ^ (j + 1)) *
        max 1 (jetNormAt ℝ r h z) ^ r) * jetNormAt ℝ r g z := by
  have hw : h z ≠ 0 := norm_pos_iff.1 (hc.trans_le hz)
  simp_rw [div_eq_inv_mul (g _)]
  refine (jetNormAt_fun_mul_le (hh.inv hw) hg).trans ?_
  have := jetNormAt_nonneg (𝕜 := ℝ) r g z
  gcongr
  exact jetNormAt_inv_comp_le hc hh hz

/-- The **uniform linear jet bound for a quotient**: for `0 < c` and `A`, there is a constant
`K ≥ 0` such that, for all `g, h : E → 𝕜'`, with `𝕜' = ℝ` or `ℂ`, and every point `z` where both
are `C^r`, the `r`-jet norm of `h` is at most `A` and `c ≤ ‖h z‖`, the `r`-jet norm of
`w ↦ g w / h w` at `z` is at most `K` times that of `g`. -/
theorem exists_jetNormAt_div_le_mul (r : ℕ) {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g h : E → 𝕜'} {z : E}, ContDiffAt ℝ r g z → ContDiffAt ℝ r h z →
      jetNormAt ℝ r h z ≤ A → c ≤ ‖h z‖ →
      jetNormAt ℝ r (fun w ↦ g w / h w) z ≤ K * jetNormAt ℝ r g z := by
  refine ⟨2 ^ r * ((r + 1)! * (∑ j ∈ Finset.range (r + 1), (j ! : ℝ) / c ^ (j + 1)) *
      max 1 A ^ r), by positivity,
    fun {g} _ {z} hg hh hhA hz ↦ (jetNormAt_div_le hc hg hh hz).trans ?_⟩
  have := jetNormAt_nonneg (𝕜 := ℝ) r g z
  gcongr

/-- The **uniform jet bound for a quotient**: for `0 < c` and `A`, there is a constant `C` such
that, for all `g, h : E → 𝕜'`, with `𝕜' = ℝ` or `ℂ`, and every point `z` where both are `C^r` with
`r`-jet norms at most `A` and `c ≤ ‖h z‖`, the `r`-jet norm of `w ↦ g w / h w` at `z` is at most
`C`. -/
theorem exists_jetNormAt_div_le (r : ℕ) {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, ∀ {g h : E → 𝕜'} {z : E}, ContDiffAt ℝ r g z → ContDiffAt ℝ r h z →
      jetNormAt ℝ r g z ≤ A → jetNormAt ℝ r h z ≤ A → c ≤ ‖h z‖ →
      jetNormAt ℝ r (fun w ↦ g w / h w) z ≤ C := by
  obtain ⟨K, hK, hdiv⟩ := exists_jetNormAt_div_le_mul (E := E) (𝕜' := 𝕜') r hc A
  exact ⟨K * A, fun hg hh hgA hhA hz ↦ (hdiv hg hh hhA hz).trans (by gcongr)⟩

/-- The **jet norm of a perturbed quotient**: for `0 < c` and `B`, there is a constant `C` such
that, for all `g, h, g', h' : E → 𝕜'`, with `𝕜' = ℝ` or `ℂ`, and every point `z` where all four
are `C^r`, the `r`-jet norms of `g` and `h` are at most `B`, `c ≤ ‖h z‖` and the `r`-jet norm of
`h'` is at most `c / 2`, the `r`-jet norm at `z` of
`w ↦ (g w + g' w) / (h w + h' w) - g w / h w` is at most `C` times the larger of the `r`-jet
norms of `g'` and `h'`. -/
theorem exists_jetNormAt_add_div_add_sub_div_le (r : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, ∀ {g h g' h' : E → 𝕜'} {z : E}, ContDiffAt ℝ r g z → ContDiffAt ℝ r h z →
      ContDiffAt ℝ r g' z → ContDiffAt ℝ r h' z →
      jetNormAt ℝ r g z ≤ B → jetNormAt ℝ r h z ≤ B → c ≤ ‖h z‖ →
      jetNormAt ℝ r h' z ≤ c / 2 →
      jetNormAt ℝ r (fun w ↦ (g w + g' w) / (h w + h' w) - g w / h w) z ≤
        C * max (jetNormAt ℝ r g' z) (jetNormAt ℝ r h' z) := by
  set c' := c / 2 * c
  have hc' : 0 < c' := by positivity
  set A := 2 ^ r * (B + c / 2) * B with hA
  obtain ⟨K, hK, hdiv⟩ := exists_jetNormAt_div_le_mul (E := E) (𝕜' := 𝕜') r hc' A
  refine ⟨K * (2 ^ (r + 1) * B), fun {g h g' h'} {z} hg hh hg' hh' hgB hhB hcz hh'c ↦ ?_⟩
  set m := max (jetNormAt ℝ r g' z) (jetNormAt ℝ r h' z)
  have hB : 0 ≤ B := (jetNormAt_nonneg _ _ _).trans hgB
  have hhz : h z ≠ 0 := norm_pos_iff.1 (hc.trans_le hcz)
  have hh'z : ‖h' z‖ ≤ c / 2 := (norm_le_jetNormAt r h' z).trans hh'c
  have hc2 : c / 2 ≤ ‖h z + h' z‖ := by
    have := norm_sub_le_norm_add (h z) (h' z)
    linarith
  have hhz' : h z + h' z ≠ 0 := norm_pos_iff.1 ((half_pos hc).trans_le hc2)
  -- Near `z`, the difference of quotients is a single quotient.
  have heq : (fun w ↦ (g w + g' w) / (h w + h' w) - g w / h w) =ᶠ[𝓝 z]
      fun w ↦ (g' w * h w - g w * h' w) / ((h w + h' w) * h w) := by
    filter_upwards [hh.continuousAt.eventually_ne hhz,
      (hh.add hh').continuousAt.eventually_ne hhz'] with w hw hw'
    have hw'' : h w + h' w ≠ 0 := hw'
    field_simp
    ring
  -- The jets of the numerator and of the denominator.
  have hN : jetNormAt ℝ r (fun w ↦ g' w * h w - g w * h' w) z ≤ 2 ^ (r + 1) * B * m := by
    have h₁ := jetNormAt_fun_mul_le hg' hh
    have h₂ := jetNormAt_fun_mul_le hg hh'
    refine (jetNormAt_sub_le (f := fun w ↦ g' w * h w) (g := fun w ↦ g w * h' w)
      (hg'.mul hh) (hg.mul hh')).trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) r g' z
    have := jetNormAt_nonneg (𝕜 := ℝ) r h' z
    have hg'm : jetNormAt ℝ r g' z ≤ m := le_max_left _ _
    have hh'm : jetNormAt ℝ r h' z ≤ m := le_max_right _ _
    have := jetNormAt_nonneg (𝕜 := ℝ) r h z
    have h₁' : 2 ^ r * jetNormAt ℝ r g' z * jetNormAt ℝ r h z ≤ 2 ^ r * m * B := by
      gcongr
    have h₂' : 2 ^ r * jetNormAt ℝ r g z * jetNormAt ℝ r h' z ≤ 2 ^ r * B * m := by
      gcongr
    rw [pow_succ]
    linarith
  have hD : jetNormAt ℝ r (fun w ↦ (h w + h' w) * h w) z ≤ A := by
    refine (jetNormAt_fun_mul_le (hh.add hh') hh).trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) r h z
    have hs : jetNormAt ℝ r (fun w ↦ h w + h' w) z ≤ B + c / 2 :=
      (jetNormAt_add_le (f := h) (g := h') hh hh').trans (add_le_add hhB hh'c)
    have := (jetNormAt_nonneg (𝕜 := ℝ) _ _ _).trans hs
    rw [hA]
    gcongr
  have hcD : c' ≤ ‖(h z + h' z) * h z‖ := by
    rw [norm_mul]
    exact mul_le_mul hc2 hcz hc.le (norm_nonneg _)
  rw [jetNormAt_congr_of_eventuallyEq r heq]
  refine (hdiv ((hg'.mul hh).sub (hg.mul hh')) ((hh.add hh').mul hh) hD hcD).trans ?_
  calc _ ≤ K * (2 ^ (r + 1) * B * m) := by gcongr
    _ = _ := by ring

end Inv

end Bounds
end SymplecticGeometry

end
