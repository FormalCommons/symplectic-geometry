/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# `Lᵖ` products

Mathlib's `LinearIsometryEquiv.piLpCongrLeft p 𝕜 E e` moves the coordinates of `Lᵖ(ι, E)` along an
equivalence `e : ι ≃ ι'`. Tau Ceti shows that the identity of `ι` gives the identity
(`LinearIsometryEquiv.piLpCongrLeft_refl`). This file adds the matching statement for
composition. It also bounds the operator norm of a coordinate projection `PiLp.proj p β i` by
one, so that following a continuous semilinear map into `PiLp p β` by a coordinate projection
does not increase its operator norm. Finally, from Tau Ceti's `PiLp.norm_le_sum_norm`, a vector
whose coordinates all have norm at most `B` has norm at most `card ι * B`.

## Main results

* `LinearIsometryEquiv.piLpCongrLeft_trans`: reindexing along `e` and then along `f` is
  reindexing along `e.trans f`.
* `PiLp.norm_proj_le`: `‖PiLp.proj p β i‖ ≤ 1`.
* `PiLp.norm_proj_comp_le`: `‖PiLp.proj p β i ∘L L‖ ≤ ‖L‖` for every continuous semilinear
  map `L` into `PiLp p β`.
* `PiLp.norm_le_card_mul_of_norm_apply_le`: `‖x‖ ≤ card ι * B` when `‖x i‖ ≤ B` for every `i`.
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

end PiLp

end
