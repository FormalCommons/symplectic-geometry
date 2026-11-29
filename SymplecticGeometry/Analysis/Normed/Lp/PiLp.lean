/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# `Lᵖ` products

Mathlib's `LinearIsometryEquiv.piLpCongrLeft p 𝕜 E e` moves the coordinates of `Lᵖ(ι, E)` along an
equivalence `e : ι ≃ ι'`. Tau Ceti shows that the identity of `ι` gives the identity
(`LinearIsometryEquiv.piLpCongrLeft_refl`). This file adds the matching statement for
composition. It also bounds the operator norm of a coordinate projection `PiLp.proj p β i` by
one, so that following a continuous semilinear map into `PiLp p β` by a coordinate projection
does not increase its operator norm. From Tau Ceti's `PiLp.norm_le_sum_norm`, a vector
whose coordinates all have norm at most `B` has norm at most `card ι * B`; for `p = 2`, Tau
Ceti's `PiLp.dist_le_sqrt_card_mul_dist_ofLp` improves this to `√(card ι) * B`. Over proper
coordinate spaces the vectors with all coordinates of norm at most `B` form a compact set, and a
coordinate bounded by `B` on a set stays below `B + r` on its open `r`-thickening. When the
coordinates lie in normed star groups, applying `star` to every coordinate preserves the norm,
for every `p`; the proof compares the two norms both ways with Tau Ceti's `PiLp.norm_mono`, as
Tau Ceti's `PiLp.norm_norm` does.

## Main results

* `LinearIsometryEquiv.piLpCongrLeft_trans`: reindexing along `e` and then along `f` is
  reindexing along `e.trans f`.
* `PiLp.norm_proj_le`: `‖PiLp.proj p β i‖ ≤ 1`.
* `PiLp.norm_proj_comp_le`: `‖PiLp.proj p β i ∘L L‖ ≤ ‖L‖` for every continuous semilinear
  map `L` into `PiLp p β`.
* `PiLp.norm_le_card_mul_of_norm_apply_le`: `‖x‖ ≤ card ι * B` when `‖x i‖ ≤ B` for every `i`.
* `PiLp.norm_le_sqrt_card_mul_of_norm_apply_le`: `‖x‖ ≤ √(card ι) * B` for `x : PiLp 2 γ` when
  `‖x i‖ ≤ B` for every `i`.
* `PiLp.isCompact_setOf_forall_norm_apply_le`: the vectors whose coordinates all have norm at
  most `B` form a compact set, when the coordinate spaces are proper.
* `PiLp.norm_apply_lt_of_mem_thickening`: a coordinate bounded by `B` on a set `s` is less than
  `B + r` on the open `r`-thickening of `s`.
* `PiLp.norm_toLp_star`, `PiLp.norm_toLp_conj`: `‖toLp p (star f)‖ = ‖toLp p f‖`, and the same
  with the conjugation `starRingEnd R` written coordinatewise.
-/

public section

namespace LinearIsometryEquiv

variable {p : ENNReal} [Fact (1 ≤ p)] {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']

/-- Reindexing the coordinates of `Lᵖ(ι, E)` along `e` and then along `f` is reindexing them
along `e.trans f`. -/
@[simp]
theorem piLpCongrLeft_trans (e : ι ≃ ι') (f : ι' ≃ ι'') :
    (piLpCongrLeft p 𝕜 E e).trans (piLpCongrLeft p 𝕜 E f) = piLpCongrLeft p 𝕜 E (e.trans f) := by
  ext z i
  simp [piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

end LinearIsometryEquiv

namespace PiLp

variable {p : ENNReal} [Fact (1 ≤ p)] {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace 𝕜 (β i)]

/-- A coordinate projection of `PiLp p β` has operator norm at most one. -/
theorem norm_proj_le (i : ι) : ‖PiLp.proj p (𝕜 := 𝕜) β i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using PiLp.norm_apply_le x i

/-- Following a continuous semilinear map into `PiLp p β` by a coordinate projection does not
increase its operator norm. -/
theorem norm_proj_comp_le {𝕜₂ E : Type*} [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜₂ E] {σ : 𝕜₂ →+* 𝕜} [RingHomIsometric σ] (L : E →SL[σ] PiLp p β) (i : ι) :
    ‖(PiLp.proj p (𝕜 := 𝕜) β i).comp L‖ ≤ ‖L‖ :=
  ((PiLp.proj p (𝕜 := 𝕜) β i).opNorm_comp_le L).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le i))

/-- For `p ≥ 1`, a vector of `PiLp p γ` whose coordinates all have norm at most `B` has norm at
most `card ι * B`. -/
theorem norm_le_card_mul_of_norm_apply_le {γ : ι → Type*} [∀ i, SeminormedAddCommGroup (γ i)]
    {x : PiLp p γ} {B : ℝ} (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ Fintype.card ι * B :=
  (norm_le_sum_norm x).trans <| (Finset.sum_le_sum fun i _ ↦ h i).trans_eq <| by simp

/-- A vector of `PiLp 2 γ` whose coordinates all have norm at most `B` has norm at most
`√(card ι) * B`. -/
theorem norm_le_sqrt_card_mul_of_norm_apply_le {γ : ι → Type*}
    [∀ i, SeminormedAddCommGroup (γ i)] {x : PiLp 2 γ} {B : ℝ} (h : ∀ i, ‖x i‖ ≤ B) :
    ‖x‖ ≤ √(Fintype.card ι) * B := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp [Subsingleton.elim x 0]
  have hB : 0 ≤ B := (norm_nonneg _).trans (h i)
  simpa [dist_zero_right] using (dist_le_sqrt_card_mul_dist_ofLp x 0).trans (by
    gcongr; simpa [dist_zero_right] using (pi_norm_le_iff_of_nonneg hB).2 h)

end PiLp

namespace PiLp

variable {p : ENNReal} {ι : Type*} {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

/-- When every coordinate space is proper, the vectors of `PiLp p β` whose coordinates all have
norm at most `B` form a compact set. -/
theorem isCompact_setOf_forall_norm_apply_le [∀ i, ProperSpace (β i)] (B : ℝ) :
    IsCompact {x : PiLp p β | ∀ i, ‖x i‖ ≤ B} := by
  have h : {x : PiLp p β | ∀ i, ‖x i‖ ≤ B} =
      homeomorph p β ⁻¹' Set.univ.pi fun _ ↦ Metric.closedBall 0 B := by
    ext x
    simp [homeomorph]
  rw [h]
  exact (homeomorph p β).isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)

/-- For `p ≥ 1`, if the coordinate `i` of every point of `s` has norm at most `B`, then the
coordinate `i` of every point of the open `r`-thickening of `s` has norm less than `B + r`. -/
theorem norm_apply_lt_of_mem_thickening [Fact (1 ≤ p)] [Fintype ι] {s : Set (PiLp p β)} {i : ι}
    {B r : ℝ} (hs : ∀ y ∈ s, ‖y i‖ ≤ B) {x : PiLp p β} (hx : x ∈ Metric.thickening r s) :
    ‖x i‖ < B + r := by
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
  have hi : ‖x i - y i‖ < r := by
    rw [← PiLp.sub_apply]
    exact (norm_apply_le _ i).trans_lt (by rwa [← dist_eq_norm])
  linarith [norm_le_insert' (x i) (y i), hs y hy]

end PiLp

namespace PiLp

variable {p : ENNReal} {ι : Type*} [Fintype ι]

/-- Applying `star` to every coordinate preserves the `Lᵖ` norm, when each coordinate lies in a
normed star group: `‖toLp p (star f)‖ = ‖toLp p f‖`. -/
@[simp]
theorem norm_toLp_star {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]
    [∀ i, StarAddMonoid (β i)] [∀ i, NormedStarGroup (β i)] (f : ∀ i, β i) :
    ‖WithLp.toLp p (star f)‖ = ‖WithLp.toLp p f‖ :=
  le_antisymm (norm_mono fun i ↦ by simp) (norm_mono fun i ↦ by simp)

/-- The vector whose coordinates are the conjugates `starRingEnd R (f i)` of those of `f` has the
`Lᵖ` norm of `f`. This is `PiLp.norm_toLp_star` with the conjugation written coordinatewise. -/
@[simp]
theorem norm_toLp_conj {R : Type*} [SeminormedCommRing R] [StarRing R] [NormedStarGroup R]
    (f : PiLp p fun _ : ι ↦ R) :
    ‖WithLp.toLp p fun i ↦ starRingEnd R (f i)‖ = ‖f‖ := by
  have h : (fun i ↦ starRingEnd R (f i)) = star (WithLp.ofLp f) := by
    ext i
    rw [starRingEnd_apply, Pi.star_apply]
  rw [h, norm_toLp_star, WithLp.toLp_ofLp]

end PiLp

end
