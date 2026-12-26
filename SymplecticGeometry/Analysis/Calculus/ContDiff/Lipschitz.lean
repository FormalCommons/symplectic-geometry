/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz bounds from `C¹` regularity

Three Lipschitz bounds for `C¹` maps.

A `C^n` self-map `g` (`n ≠ 0`) of a real normed space that is the identity off a compact set is
Lipschitz: `g - id` is `C^n` with compact support, so Mathlib's
`ContDiff.lipschitzWith_of_hasCompactSupport` makes it Lipschitz, and `g = (g - id) + id`.

A map `f : E × F → G`, `C¹` on a ball around the origin and zero on the axis `{0} × F` there, has
partial derivative in `y` equal to zero on that axis. When `F` is proper, continuity of the
derivative and compactness of a closed ball of `F` make that partial derivative small on a thin
slab around the axis, and the mean value inequality makes `y ↦ f (x, y)` Lipschitz there with a
small constant.

Over `ℝ` or `ℂ`, a map that is `C¹` at every point of a compact set is Lipschitz on it: Mathlib's
`ContDiffAt.exists_lipschitzOnWith` makes it Lipschitz near each point, and
`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` concludes. Unlike Mathlib's
`ContDiffOn.exists_lipschitzOnWith`, this asks for no convexity of the set.

## Main results

* `ContDiff.exists_lipschitzWith_of_forall_notMem_eq_self`: a `C^n` self-map that is the identity
  off a compact set is Lipschitz.
* `ContDiffOn.exists_lipschitzOnWith_snd_of_apply_zero_eq_zero`: a `C¹` map that vanishes on the
  axis `{0} × F` is, for every `η > 0`, `η`-Lipschitz in `y` on `closedBall 0 r` for every
  small enough `x`.
* `IsCompact.exists_lipschitzOnWith_of_contDiffAt`: a map that is `C¹` at every point of a
  compact set is Lipschitz on it.

## Implementation notes

The second result generalizes the slab step of Tau Ceti's private lemma `exists_slab`
(`TauCeti/Dynamics/LambdaLemma/ContDiff.lean`), which bounds the first component of a self-map of
a product near the second factor. The proof has the same outline: the partial derivative in `y`
vanishes on the axis, it is continuous, compactness makes it small on a thin slab, and the mean
value inequality concludes. It differs in the compactness step, which uses
`IsCompact.eventually_forall_of_forall_eventually` in place of a thickening of a compact set
(`exists_thickening_subset_open`), and in the last step, which applies
`Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le` to `y ↦ f (x, y)` directly.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

/-- A `C^n` self-map, `n ≠ 0`, of a real normed space that is the identity off a compact set is
Lipschitz. -/
theorem ContDiff.exists_lipschitzWith_of_forall_notMem_eq_self {g : E → E}
    (hg : ContDiff ℝ n g) (hn : n ≠ 0) {C : Set E} (hC : IsCompact C)
    (hgC : ∀ x ∉ C, g x = x) : ∃ K : ℝ≥0, LipschitzWith K g := by
  obtain ⟨K, hK⟩ := (hg.sub contDiff_id).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hC fun x hx ↦ by simp [hgC x hx]) hn
  exact ⟨K + 1, by simpa using hK.add LipschitzWith.id⟩

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Let `f : E × F → G` be `C¹` on the ball of radius `R` around the origin, with `F` proper, and
vanish on the axis `{0} × F` inside that ball. Then for `r < R` and every `η > 0` there is `δ > 0`
such that for `‖x‖ ≤ δ` the map `y ↦ f (x, y)` is `η`-Lipschitz on `closedBall 0 r`. -/
theorem ContDiffOn.exists_lipschitzOnWith_snd_of_apply_zero_eq_zero [ProperSpace F]
    {f : E × F → G} {R r : ℝ} (hrR : r < R) (hf : ContDiffOn ℝ 1 f (ball 0 R))
    (hf0 : ∀ y : F, ‖y‖ < R → f (0, y) = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : E, ‖x‖ ≤ δ → LipschitzOnWith η (fun y ↦ f (x, y)) (closedBall 0 r) := by
  have hdiff (p : E × F) (hp : p ∈ ball 0 R) : HasFDerivAt f (fderiv ℝ f p) p :=
    ((hf.differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_ball.mem_nhds hp)).hasFDerivAt
  -- Along the slice through `p`, the derivative of `f` is `fderiv ℝ f p ∘L inr`.
  have hslice (p : E × F) (hp : p ∈ ball 0 R) :
      HasFDerivAt (fun y ↦ f (p.1, y)) ((fderiv ℝ f p).comp (.inr ℝ E F)) p.2 :=
    (hdiff p hp).comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  -- On the axis `{0} × F` this partial derivative vanishes, and it is continuous on the ball, so
  -- it is smaller than `η` near each point `(0, y)` with `‖y‖ ≤ r`.
  have hnear (y : F) (hy : y ∈ closedBall (0 : F) r) : ∀ᶠ p : E × F in 𝓝 (0, y),
      p ∈ ball 0 R ∧ ‖(fderiv ℝ f p).comp (.inr ℝ E F)‖₊ < η := by
    have hyR : ‖y‖ < R := (mem_closedBall_zero_iff.1 hy).trans_lt hrR
    have hmem : ((0 : E), y) ∈ ball (0 : E × F) R := by simpa using hyR
    have hzero : (fderiv ℝ f (0, y)).comp (.inr ℝ E F) = 0 := by
      refine (hslice _ hmem).unique (hasFDerivAt_zero_of_eventually_const (0 : G) ?_)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hyR)] with z hz
      exact hf0 z (mem_ball_zero_iff.1 hz)
    have hcont : ContinuousAt (fun p ↦ (fderiv ℝ f p).comp (.inr ℝ E F)) (0, y) :=
      (((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
        (isOpen_ball.mem_nhds hmem)).clm_comp continuousAt_const)
    refine (isOpen_ball.eventually_mem hmem).and (hcont.eventually (p := fun L ↦ ‖L‖₊ < η) ?_)
    beta_reduce; rw [hzero]
    exact isOpen_lt continuous_nnNorm continuous_const |>.mem_nhds (by simpa using hη)
  obtain ⟨ρ, hρ, hρK⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_closedBall (0 : F) r).eventually_forall_of_forall_eventually
      (P := fun x y ↦ (x, y) ∈ ball (0 : E × F) R ∧ ‖(fderiv ℝ f (x, y)).comp (.inr ℝ E F)‖₊ < η)
      hnear)
  refine ⟨ρ / 2, half_pos hρ, fun x hx ↦ ?_⟩
  have hK := hρK (y := x) (by rw [dist_zero_right]; linarith [half_lt_self hρ])
  exact (convex_closedBall (0 : F) r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun y hy ↦ (hslice (x, y) (hK y hy).1).hasFDerivWithinAt) fun y hy ↦ (hK y hy).2.le

section RCLike

variable {𝕂 E' F' : Type*} [RCLike 𝕂] [NormedAddCommGroup E'] [NormedSpace 𝕂 E']
  [NormedAddCommGroup F'] [NormedSpace 𝕂 F']

/-- Over `ℝ` or `ℂ`, a map that is `C¹` at every point of a compact set `K` is Lipschitz on
`K`. -/
theorem IsCompact.exists_lipschitzOnWith_of_contDiffAt {f : E' → F'} {K : Set E'}
    (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt 𝕂 1 f y) : ∃ L, LipschitzOnWith L f K :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun y hy ↦ by
    obtain ⟨L, t, ht, h⟩ := (hf y hy).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

end RCLike

end
