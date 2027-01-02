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
does not increase its operator norm. From Tau Ceti's `PiLp.norm_le_sum_norm`, a vector
whose coordinates all have norm at most `B` has norm at most `card ι * B`; for `p = 2`, Tau
Ceti's `PiLp.norm_le_sqrt_card_mul_norm_ofLp` improves this to `√(card ι) * B`. Over proper
coordinate spaces the vectors with all coordinates of norm at most `B` form a compact set, and for
`p ≥ 1` each coordinate map is `1`-Lipschitz. When the coordinates lie in normed star groups,
applying `star` to every coordinate preserves the norm, for every `p`, by Tau Ceti's
`PiLp.norm_eq_of_forall_norm_eq`. For `p ≥ 1`, a vector indexed by `Option σ` has norm at most
the norm of its coordinate `none` plus the sum of the norms of the others. Finally, a vector
indexed by `Option σ` whose coordinate `none` is `c - Σ_j z_j a_j` and whose coordinate `some j`
is `a_j` is bounded in terms of bounds on `c`, the `a_j` and the `z_j`.

## Main results

* `LinearIsometryEquiv.piLpCongrLeft_trans`: reindexing along `e` and then along `f` is
  reindexing along `e.trans f`.
* `PiLp.norm_proj_le`: `‖PiLp.proj p β i‖ ≤ 1`.
* `PiLp.norm_proj_comp_le`: `‖PiLp.proj p β i ∘L L‖ ≤ ‖L‖` for every continuous semilinear
  map `L` into `PiLp p β`.
* `PiLp.norm_le_card_mul_of_norm_apply_le`: `‖x‖ ≤ card ι * B` when `‖x i‖ ≤ B` for every `i`.
* `PiLp.norm_le_sqrt_card_mul_of_norm_apply_le`: `‖x‖ ≤ √(card ι) * B` for `x : PiLp 2 γ` when
  `‖x i‖ ≤ B` for every `i`.
* `PiLp.isCompact_setOfPred_forall_norm_apply_le`: the vectors whose coordinates all have norm at
  most `B` form a compact set, when the coordinate spaces are proper.
* `PiLp.lipschitzWith_apply`: the coordinate map `x ↦ x i` is `1`-Lipschitz, for `p ≥ 1`.
* `PiLp.norm_toLp_star`, `PiLp.norm_toLp_conj`: `‖toLp p (star f)‖ = ‖toLp p f‖`, and the same
  with the conjugation `starRingEnd R` written coordinatewise.
* `PiLp.norm_toLp_optionElim_le`: `‖(x, a)‖ ≤ ‖x‖ + Σ_j ‖a_j‖` for the vector indexed by
  `Option σ` whose coordinate `none` is `x` and whose coordinate `some j` is `a_j`.
* `PiLp.norm_toLp_optionElim_sub_sum_mul_le`: `‖(c - Σ_j z_j a_j, a)‖ ≤ α + card σ * ((1 + ζ) β)`
  when `‖c‖ ≤ α`, `‖a_j‖ ≤ β` and `‖z_j‖ ≤ ζ`.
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
  exact (norm_le_sqrt_card_mul_norm_ofLp x).trans (by
    gcongr; simpa using (pi_norm_le_iff_of_nonneg hB).2 h)

end PiLp

namespace PiLp

variable {p : ENNReal} {ι : Type*} {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

/-- When every coordinate space is proper, the vectors of `PiLp p β` whose coordinates all have
norm at most `B` form a compact set. -/
theorem isCompact_setOfPred_forall_norm_apply_le [∀ i, ProperSpace (β i)] (B : ℝ) :
    IsCompact {x : PiLp p β | ∀ i, ‖x i‖ ≤ B} := by
  have h : {x : PiLp p β | ∀ i, ‖x i‖ ≤ B} =
      homeomorph p β ⁻¹' Set.univ.pi fun _ ↦ Metric.closedBall 0 B := by
    ext x
    simp [homeomorph]
  rw [h]
  exact (homeomorph p β).isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)

end PiLp

namespace PiLp

/-- For `p ≥ 1`, each coordinate map `x ↦ x i` of `PiLp p β` is `1`-Lipschitz. -/
theorem lipschitzWith_apply {p : ENNReal} {ι : Type*} {β : ι → Type*}
    [∀ i, PseudoEMetricSpace (β i)] [Fact (1 ≤ p)] [Fintype ι] (i : ι) :
    LipschitzWith 1 fun x : PiLp p β ↦ x i := by
  simpa [Function.comp_def] using (LipschitzWith.eval i).comp (lipschitzWith_ofLp p β)

end PiLp

namespace PiLp

variable {p : ENNReal} {ι : Type*} [Fintype ι]

/-- Applying `star` to every coordinate preserves the `Lᵖ` norm, when each coordinate lies in a
normed star group: `‖toLp p (star f)‖ = ‖toLp p f‖`. -/
@[simp]
theorem norm_toLp_star {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]
    [∀ i, StarAddMonoid (β i)] [∀ i, NormedStarGroup (β i)] (f : ∀ i, β i) :
    ‖WithLp.toLp p (star f)‖ = ‖WithLp.toLp p f‖ :=
  norm_eq_of_forall_norm_eq fun i ↦ by simp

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

namespace PiLp

variable {p : ENNReal} [Fact (1 ≤ p)] {σ : Type*} [Fintype σ]

/-- For `p ≥ 1`, the vector of `Lᵖ(Option σ, E)` whose coordinate `none` is `x` and whose
coordinate `some j` is `a j` has norm at most `‖x‖ + Σ_j ‖a j‖`. -/
theorem norm_toLp_optionElim_le {E : Type*} [SeminormedAddCommGroup E] (x : E) (a : σ → E) :
    ‖(WithLp.toLp p fun o ↦ Option.elim o x a : PiLp p fun _ : Option σ ↦ E)‖ ≤
      ‖x‖ + ∑ j, ‖a j‖ :=
  (norm_le_sum_norm _).trans_eq (Fintype.sum_option _)

variable {R : Type*} [NonUnitalSeminormedRing R]

/-- For `p ≥ 1`, the vector of `Lᵖ(Option σ, R)` whose coordinate `none` is `c - Σ_j z_j a_j` and
whose coordinate `some j` is `a_j` has norm at most `α + card σ * ((1 + ζ) * β)` when `‖c‖ ≤ α`,
`‖a_j‖ ≤ β` and `‖z_j‖ ≤ ζ` for every `j`. -/
theorem norm_toLp_optionElim_sub_sum_mul_le {c : R} {a z : σ → R} {α β ζ : ℝ} (hc : ‖c‖ ≤ α)
    (ha : ∀ j, ‖a j‖ ≤ β) (hz : ∀ j, ‖z j‖ ≤ ζ) :
    ‖(WithLp.toLp p fun o ↦ Option.elim o (c - ∑ j, z j * a j) a : PiLp p fun _ : Option σ ↦ R)‖
      ≤ α + Fintype.card σ * ((1 + ζ) * β) := by
  have hnone : ‖c - ∑ j, z j * a j‖ ≤ α + Fintype.card σ * (ζ * β) := by
    refine (norm_sub_le _ _).trans (add_le_add hc ?_)
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_mul_le_of_le (hz j) (ha j)
  calc _ ≤ ‖c - ∑ j, z j * a j‖ + ∑ j, ‖a j‖ := norm_toLp_optionElim_le _ _
    _ ≤ (α + Fintype.card σ * (ζ * β)) + ∑ _j : σ, β :=
        add_le_add hnone (Finset.sum_le_sum fun j _ ↦ ha j)
    _ = α + Fintype.card σ * ((1 + ζ) * β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end PiLp

end
