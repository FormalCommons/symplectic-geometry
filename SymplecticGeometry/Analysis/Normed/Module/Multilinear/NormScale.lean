/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Operator norms under a change of variables that scales norms

Let `L : V →L W` be surjective with `‖L v‖ = c * ‖v‖` for some `c > 0`. If a continuous
multilinear map `A` on `V` and a continuous multilinear map `B` on `W` have
`‖A v‖ = ‖B (L ∘ v)‖` for every `v`, then `‖A‖ = c ^ card ι * ‖B‖`
(`ContinuousMultilinearMap.norm_eq_pow_mul_norm_of_norm_apply_eq`). The codomains of `A` and `B`
may differ. Mathlib's `ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv` is the
case `c = 1`, with `A = B ∘ L` on the nose.
-/

public section

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι V W F G : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Let `L : V →L W` be surjective and multiply every norm by `c > 0`. If two continuous
multilinear maps `A` on `V` and `B` on `W` satisfy `‖A v‖ = ‖B (L ∘ v)‖` for every `v`, then
`‖A‖ = c ^ card ι * ‖B‖`. -/
theorem norm_eq_pow_mul_norm_of_norm_apply_eq {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V) F}
    {B : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ W) G} {L : V →L[𝕜] W}
    (hL : Function.Surjective L) {c : ℝ} (hc : 0 < c) (hLc : ∀ v, ‖L v‖ = c * ‖v‖)
    (h : ∀ v, ‖A v‖ = ‖B fun i ↦ L (v i)‖) :
    ‖A‖ = c ^ Fintype.card ι * ‖B‖ := by
  refine le_antisymm (A.opNorm_le_bound (by positivity) fun v ↦ ?_) ?_
  · have hB := B.le_opNorm fun i ↦ L (v i)
    simp only [hLc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hB
    rw [h]
    linarith
  · rw [← le_div_iff₀' (by positivity)]
    refine B.opNorm_le_bound (by positivity) fun u ↦ ?_
    choose w hw using hL
    have hw' (i : ι) : ‖w (u i)‖ = c⁻¹ * ‖u i‖ := by
      rw [eq_inv_mul_iff_mul_eq₀ hc.ne', ← hLc, hw]
    have hA := A.le_opNorm fun i ↦ w (u i)
    simp only [hw', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, h, hw] at hA
    rw [div_eq_mul_inv, ← inv_pow]
    exact hA.trans_eq (by ring)

end ContinuousMultilinearMap

end
