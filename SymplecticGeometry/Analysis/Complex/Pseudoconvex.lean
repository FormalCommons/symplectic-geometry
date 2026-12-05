/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex

import SymplecticGeometry.Analysis.Complex.LeviForm.Basic

/-!
# Strong pseudoconvexity persists near a point

For a real function `f` on a finite-dimensional complex vector space that is `C²` at `x`, strong
`q`-pseudoconvexity at `x` (Tau Ceti's `TauCeti.IsStronglyPseudoconvexAt`) holds at all points
near `x`, and so does strict plurisubharmonicity:

* `TauCeti.IsStronglyPseudoconvexAt.eventually`,
* `TauCeti.IsStrictlyPlurisubharmonicAt.eventually`.

Near a point where `f` is `C²` and strictly plurisubharmonic, the real part of its Levi form is
at least `c * ‖v‖ ^ 2` for a single `c > 0`
(`TauCeti.IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm`); this
is the bound on a compact set below, on `{x}`, together with Tau Ceti's
`TauCeti.abs_re_leviForm_apply_self_sub_le`.

Both survive adding `t • g` for a function `g` that is `C²` at `x`, at all `(t, y)` near `(0, x)`,
since the second derivative of `f + t • g` is jointly continuous there:

* `TauCeti.IsStronglyPseudoconvexAt.eventually_add_smul`,
* `TauCeti.IsStrictlyPlurisubharmonicAt.eventually_add_smul`.

The first of these is proved directly; the openness statements above are its case `g = 0`.

On a compact set at every point of which `f` is `C²` and strictly plurisubharmonic, its Levi form
is at least `c * ‖v‖ ^ 2` for a single `c > 0`:

* `IsCompact.exists_pos_mul_sq_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt`.

Since the first two derivatives of `f` are bounded on that set, the Levi form is then also at least
`c * max ‖D²f z‖ ‖Df z‖ * ‖v‖ ^ 2` there:

* `IsCompact.exists_pos_mul_max_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt`.

Adding a constant to `f` does not change whether it is strictly plurisubharmonic, in any dimension
(`TauCeti.isStrictlyPlurisubharmonicAt_const_add_iff`).

The second derivatives of `f` and `g` are continuous at `x` (Tau Ceti's
`ContDiffAt.continuousAt_fderiv_fderiv`), and the bilinear forms whose Levi form is positive on a
subspace of codimension at most `q` form an open set
(`TauCeti.isOpen_setOf_re_leviForm_posOnSubspace`). The bound on a compact set is Tau Ceti's
`IsCompact.exists_pos_mul_sq_norm_le_re_leviForm` applied to the second derivative of `f`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

open Filter Topology
open scoped ContDiff

namespace TauCeti

section Const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Adding a constant to a function does not change whether it is strictly plurisubharmonic. -/
@[simp]
theorem isStrictlyPlurisubharmonicAt_const_add_iff (c : ℝ) (f : V → ℝ) (x : V) :
    IsStrictlyPlurisubharmonicAt (fun y ↦ c + f y) x ↔ IsStrictlyPlurisubharmonicAt f x := by
  simp only [isStrictlyPlurisubharmonicAt_iff, leviForm_const_add]

end Const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {f : V → ℝ} {x : V}

/-- **Strong `q`-pseudoconvexity survives small multiples of a `C²` function.** If `f` is `C²`
and strongly `q`-pseudoconvex at `x`, and `g` is `C²` at `x`, then `f + t • g` is strongly
`q`-pseudoconvex at `y` for all `(t, y)` near `(0, x)`. -/
theorem IsStronglyPseudoconvexAt.eventually_add_smul {q : ℕ} {g : V → ℝ}
    (h : IsStronglyPseudoconvexAt q f x) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∀ᶠ p : ℝ × V in 𝓝 (0, x), IsStronglyPseudoconvexAt q (f + p.1 • g) p.2 := by
  -- The second derivative of `f + t • g` at `y`, near `x`, as a jointly continuous function.
  have hc : ContinuousAt (fun p : ℝ × V ↦
      fderiv ℝ (fderiv ℝ f) p.2 + p.1 • fderiv ℝ (fderiv ℝ g) p.2) (0, x) :=
    ((hf.continuousAt_fderiv_fderiv le_rfl).comp continuousAt_snd).add
      (continuousAt_fst.smul ((hg.continuousAt_fderiv_fderiv le_rfl).comp continuousAt_snd))
  have hmem := hc.eventually_mem ((isOpen_setOf_re_leviForm_posOnSubspace q).mem_nhds
    (by simpa only [Set.mem_ofPred_eq, leviForm_def, zero_smul, add_zero] using
      isStronglyPseudoconvexAt_iff.mp h))
  filter_upwards [hmem, continuousAt_snd.eventually (hf.eventually (by simp)),
    continuousAt_snd.eventually (hg.eventually (by simp))] with p hp hfp hgp
  obtain ⟨P, hP, hpos⟩ := hp
  refine isStronglyPseudoconvexAt_iff.mpr ⟨P, hP, fun v hv hv0 ↦ ?_⟩
  have := hpos v hv hv0
  have hgs : ContDiffAt ℝ 2 (p.1 • g) p.2 := hgp.const_smul p.1
  rw [leviForm_add hfp hgs, leviForm_smul, leviForm_def, leviForm_def,
    ← LinearMap.BilinForm.leviForm_smul, ← LinearMap.BilinForm.leviForm_add]
  -- The two bilinear forms agree, since `toBilinForm` is linear.
  convert this using 5
  ext
  simp

/-- **Strict plurisubharmonicity survives small multiples of a `C²` function.** If `f` is `C²` and
strictly plurisubharmonic at `x`, and `g` is `C²` at `x`, then `f + t • g` is strictly
plurisubharmonic at `y` for all `(t, y)` near `(0, x)`. -/
theorem IsStrictlyPlurisubharmonicAt.eventually_add_smul {g : V → ℝ}
    (h : IsStrictlyPlurisubharmonicAt f x) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∀ᶠ p : ℝ × V in 𝓝 (0, x), IsStrictlyPlurisubharmonicAt (f + p.1 • g) p.2 := by
  simpa only [isStronglyPseudoconvexAt_zero_iff] using
    (h.isStronglyPseudoconvexAt 0).eventually_add_smul hf hg

/-- **Strong `q`-pseudoconvexity is an open condition.** If `f` is `C²` at `x` and strongly
`q`-pseudoconvex at `x`, then it is strongly `q`-pseudoconvex at every point near `x`. -/
theorem IsStronglyPseudoconvexAt.eventually {q : ℕ} (h : IsStronglyPseudoconvexAt q f x)
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, IsStronglyPseudoconvexAt q f y := by
  simpa using (continuousAt_const.prodMk continuousAt_id).eventually
    (h.eventually_add_smul hf (contDiffAt_const (c := (0 : ℝ))))

/-- **Strict plurisubharmonicity is an open condition.** If `f` is `C²` at `x` and strictly
plurisubharmonic at `x`, then it is strictly plurisubharmonic at every point near `x`. -/
theorem IsStrictlyPlurisubharmonicAt.eventually (h : IsStrictlyPlurisubharmonicAt f x)
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, IsStrictlyPlurisubharmonicAt f y := by
  simpa only [isStronglyPseudoconvexAt_zero_iff] using
    (h.isStronglyPseudoconvexAt 0).eventually hf

/-- **Uniform strict plurisubharmonicity on compact sets.** If `f` is `C²` and strictly
plurisubharmonic at every point of a compact set `K`, then there is `c > 0` with
`c * ‖v‖ ^ 2 ≤ (leviForm f z v v).re` for all `z ∈ K` and all vectors `v`. -/
theorem _root_.IsCompact.exists_pos_mul_sq_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt
    {K : Set V} (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z)
    (hfs : ∀ z ∈ K, IsStrictlyPlurisubharmonicAt f z) :
    ∃ c > 0, ∀ z ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ (leviForm f z v v).re := by
  simp only [leviForm_def]
  refine hK.exists_pos_mul_sq_norm_le_re_leviForm
    (fun z hz ↦ ((hf z hz).continuousAt_fderiv_fderiv le_rfl).continuousWithinAt)
    fun z hz v hv ↦ ?_
  rw [← leviForm_def]
  exact isStrictlyPlurisubharmonicAt_iff.1 (hfs z hz) v hv

/-- **A uniform lower bound for the Levi form near a strictly plurisubharmonic point.** If `f` is
`C²` and strictly plurisubharmonic at `x`, then there is `c > 0` with
`c * ‖v‖ ^ 2 ≤ (leviForm f y v v).re` for all `y` near `x` and all vectors `v`. -/
theorem IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm
    (h : IsStrictlyPlurisubharmonicAt f x) (hf : ContDiffAt ℝ 2 f x) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ ^ 2 ≤ (leviForm f y v v).re := by
  obtain ⟨c, hc, hcx⟩ := (isCompact_singleton (x := x))
    |>.exists_pos_mul_sq_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt
      (fun _ hz ↦ (Set.mem_singleton_iff.1 hz) ▸ hf) fun _ hz ↦ (Set.mem_singleton_iff.1 hz) ▸ h
  refine ⟨c / 2, half_pos hc, ?_⟩
  -- `by exact` lets the topology of the space of bilinear maps unify with its normed one.
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero (f := fderiv ℝ (fderiv ℝ f))
    (b := fderiv ℝ (fderiv ℝ f) x) (a := 𝓝 x)).1
      (by exact (hf.continuousAt_fderiv_fderiv le_rfl).tendsto) |>.eventually
      (gt_mem_nhds hc)] with y hy v
  have h₁ := (abs_le.1 (abs_re_leviForm_apply_self_sub_le f f x y v)).1
  have h₂ : ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
    gcongr
  linarith [hcx x rfl v]

/-- **A margin against the derivatives on compact sets.** If `f` is `C²` and strictly
plurisubharmonic at every point of a compact set `K`, then there is `c > 0` with
`c * max ‖D²f z‖ ‖Df z‖ * ‖v‖ ^ 2 ≤ (leviForm f z v v).re` for all `z ∈ K` and all vectors
`v`. -/
theorem _root_.IsCompact.exists_pos_mul_max_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt
    {K : Set V} (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z)
    (hfs : ∀ z ∈ K, IsStrictlyPlurisubharmonicAt f z) :
    ∃ c > 0, ∀ z ∈ K, ∀ v,
      c * max ‖fderiv ℝ (fderiv ℝ f) z‖ ‖fderiv ℝ f z‖ * ‖v‖ ^ 2 ≤ (leviForm f z v v).re := by
  obtain ⟨μ, hμ, hμK⟩ :=
    hK.exists_pos_mul_sq_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt hf hfs
  have hc : ContinuousOn (fun z ↦ max ‖fderiv ℝ (fderiv ℝ f) z‖ ‖fderiv ℝ f z‖) K :=
    fun z hz ↦ (ContinuousAt.sup
      (((hf z hz).fderiv_right (m := 1) le_rfl).continuousAt_fderiv (by simp)).norm
      ((hf z hz).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨μ / (|B| + 1), by positivity, fun z hz v ↦ le_trans ?_ (hμK z hz v)⟩
  have hzB := hB z hz
  rw [Real.norm_of_nonneg (le_max_of_le_right (norm_nonneg _))] at hzB
  have hmax : μ / (|B| + 1) * max ‖fderiv ℝ (fderiv ℝ f) z‖ ‖fderiv ℝ f z‖ ≤ μ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith [le_abs_self B]
  exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)

end TauCeti

end
