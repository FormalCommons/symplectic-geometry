/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Jet norms of conjugate Wirtinger derivatives

Bounds on the jet norms `SymplecticGeometry.jetNormAt` of the conjugate Wirtinger derivative
`\bar∂` of maps built from others, in terms of the jet norms of the `\bar∂` of those maps.

## Main results

* `SymplecticGeometry.exists_jetNormAt_conjWirtingerDeriv_div_le`: for `0 < A` there is a
  constant `C` such that, for complex-valued `g` and `h` of class `C^(r+1)` at `z` with `r`-jet
  norms at most `A` and `A⁻¹ ≤ ‖h z‖`, and every vector `v`, the `r`-jet norm at `z` of
  `y ↦ \bar∂(g / h)(y) v` is at most `C` times the larger of the `r`-jet norms at `z` of
  `y ↦ \bar∂g(y) v` and `y ↦ \bar∂h(y) v`. Near `z` the quotient rule
  `TauCeti.conjWirtingerDeriv_div_apply` writes `\bar∂(g / h) v` as
  `\bar∂g v / h - (g / h) (\bar∂h v / h)`, and `SymplecticGeometry.jetNormAt_div_le`,
  `SymplecticGeometry.jetNormAt_fun_smul_le` and `SymplecticGeometry.jetNormAt_add_le` bound each
  term; the bound is linear in the jets of `\bar∂g v` and `\bar∂h v` because that of
  `jetNormAt_div_le` is linear in the jet of the numerator.

This is the routine estimate behind the bounds on `\bar∂` of quotients of approximately
holomorphic functions in Donaldson's and Auroux's constructions.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2
-/

public section

namespace SymplecticGeometry

open TauCeti
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The jet bound on the conjugate Wirtinger derivative of a quotient**: for `0 < A` there is a
constant `C`, depending only on `A` and `r`, such that for complex-valued `g` and `h` of class
`C^(r+1)` at `z` with `r`-jet norms at most `A` and `A⁻¹ ≤ ‖h z‖`, every vector `v` and every `ε`
bounding the `r`-jet norms at `z` of `y ↦ \bar∂g(y) v` and `y ↦ \bar∂h(y) v`, the map
`y ↦ \bar∂(g / h)(y) v` is `C^r` at `z` with `r`-jet norm at most `C * ε` there. -/
theorem exists_jetNormAt_conjWirtingerDeriv_div_le (r : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ {g h : V → ℂ} {z : V} (v : V) {ε : ℝ},
      ContDiffAt ℝ (r + 1) g z → ContDiffAt ℝ (r + 1) h z →
      jetNormAt ℝ r g z ≤ A → jetNormAt ℝ r h z ≤ A → A⁻¹ ≤ ‖h z‖ →
      jetNormAt ℝ r (fun y ↦ conjWirtingerDeriv g y v) z ≤ ε →
      jetNormAt ℝ r (fun y ↦ conjWirtingerDeriv h y v) z ≤ ε →
      ContDiffAt ℝ r (fun y ↦ conjWirtingerDeriv (fun y ↦ g y / h y) y v) z ∧
        jetNormAt ℝ r (fun y ↦ conjWirtingerDeriv (fun y ↦ g y / h y) y v) z ≤ C * ε := by
  open scoped Nat in
  -- `K` bounds the `r`-jet norm of `w ↦ f w / h w` by `K` times that of `f`.
  set K : ℝ := 2 ^ r * ((r + 1)! * (∑ j ∈ Finset.range (r + 1), (j ! : ℝ) / A⁻¹ ^ (j + 1)) *
    max 1 A ^ r) with hK_def
  have hc : 0 < A⁻¹ := inv_pos.2 hA
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 2 ^ r * (K * A) * K, fun {g h z} v {ε} hg hh hgA hhA hz hDg hDh ↦ ?_⟩
  have hhz : h z ≠ 0 := norm_pos_iff.1 (hc.trans_le hz)
  set Dg := fun y ↦ conjWirtingerDeriv g y v
  set Dh := fun y ↦ conjWirtingerDeriv h y v
  have hgr : ContDiffAt ℝ r g z := hg.of_le (by norm_cast; omega)
  have hhr : ContDiffAt ℝ r h z := hh.of_le (by norm_cast; omega)
  have hDgr : ContDiffAt ℝ r Dg z := hg.conjWirtingerDeriv_apply le_rfl v
  have hDhr : ContDiffAt ℝ r Dh z := hh.conjWirtingerDeriv_apply le_rfl v
  -- Near `z`, `g` and `h` are differentiable and `h` does not vanish, so the quotient rule
  -- applies there.
  have heq : (fun y ↦ conjWirtingerDeriv (fun y ↦ g y / h y) y v) =ᶠ[𝓝 z]
      fun y ↦ Dg y / h y - g y / h y * (Dh y / h y) := by
    filter_upwards [hg.eventually_differentiableAt (by simp),
      hh.eventually_differentiableAt (by simp),
      hh.continuousAt.eventually_ne hhz] with y hgy hhy hy
    rw [conjWirtingerDeriv_div_apply hgy hhy hy]
    field_simp
    ring
  have hJmax : max 1 (jetNormAt ℝ r h z) ≤ max 1 A := max_le_max le_rfl hhA
  -- The `r`-jet norm of `w ↦ f w / h w` is at most `K` times that of `f`.
  have hdiv : ∀ {f : V → ℂ}, ContDiffAt ℝ r f z →
      jetNormAt ℝ r (fun w ↦ f w / h w) z ≤ K * jetNormAt ℝ r f z := fun {f} hf ↦
    (jetNormAt_div_le hc hf hhr hz).trans
      (by have := jetNormAt_nonneg (𝕜 := ℝ) r f z; rw [hK_def]; gcongr)
  have hdivC : ∀ {f : V → ℂ}, ContDiffAt ℝ r f z → ContDiffAt ℝ r (fun w ↦ f w / h w) z :=
    fun {f} hf ↦ by simp_rw [div_eq_inv_mul, ← smul_eq_mul]; exact (hhr.inv hhz).smul hf
  have ha : ContDiffAt ℝ r (fun y ↦ Dg y / h y) z := hdivC hDgr
  have hq : ContDiffAt ℝ r (fun y ↦ g y / h y) z := hdivC hgr
  have hb : ContDiffAt ℝ r (fun y ↦ Dh y / h y) z := hdivC hDhr
  have hqb : ContDiffAt ℝ r (fun y ↦ g y / h y * (Dh y / h y)) z := hq.mul hb
  refine ⟨(ha.sub hqb).congr_of_eventuallyEq heq, ?_⟩
  rw [jetNormAt_congr_of_eventuallyEq r heq]
  have hsub : (fun y ↦ Dg y / h y - g y / h y * (Dh y / h y)) =
      (fun y ↦ Dg y / h y) + -fun y ↦ g y / h y * (Dh y / h y) := by
    ext y; simp [sub_eq_add_neg]
  have hJa : jetNormAt ℝ r (fun y ↦ Dg y / h y) z ≤ K * ε :=
    (hdiv hDgr).trans (mul_le_mul_of_nonneg_left hDg hK)
  have hJb : jetNormAt ℝ r (fun y ↦ Dh y / h y) z ≤ K * ε :=
    (hdiv hDhr).trans (mul_le_mul_of_nonneg_left hDh hK)
  have hJq : jetNormAt ℝ r (fun y ↦ g y / h y) z ≤ K * A :=
    (hdiv hgr).trans (mul_le_mul_of_nonneg_left hgA hK)
  have hJqb : jetNormAt ℝ r (fun y ↦ g y / h y * (Dh y / h y)) z ≤ 2 ^ r * (K * A) * (K * ε) := by
    have h2 := jetNormAt_fun_smul_le hq hb
    simp only [smul_eq_mul] at h2
    refine h2.trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) r (fun y ↦ Dh y / h y) z
    gcongr
  rw [hsub]
  refine (jetNormAt_add_le (g := -fun y ↦ g y / h y * (Dh y / h y)) ha hqb.neg).trans ?_
  rw [jetNormAt_neg]
  linarith

end SymplecticGeometry

end
