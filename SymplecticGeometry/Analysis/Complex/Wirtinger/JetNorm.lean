/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Jet norms and Wirtinger derivatives

Bounds on the Wirtinger derivatives of a map by its jet norms `SymplecticGeometry.jetNormAt`, and
bounds on the jet norms of the conjugate Wirtinger derivative `\bar∂` of maps built from others,
in terms of the jet norms of the `\bar∂` of those maps.

## Main results

* `SymplecticGeometry.exists_jetNormAt_conjWirtingerDeriv_div_le`: for `0 < A` there is a
  constant `C` such that, for complex-valued `g` and `h` of class `C^(r+1)` at `z` with `r`-jet
  norms at most `A` and `A⁻¹ ≤ ‖h z‖`, and every vector `v`, the `r`-jet norm at `z` of
  `y ↦ \bar∂(g / h)(y) v` is at most `C` times the larger of the `r`-jet norms at `z` of
  `y ↦ \bar∂g(y) v` and `y ↦ \bar∂h(y) v`. Near `z` the quotient rule
  `TauCeti.conjWirtingerDeriv_div_apply` writes `\bar∂(g / h) v` as
  `\bar∂g v / h - (g / h) (\bar∂h v / h)`, and `SymplecticGeometry.exists_jetNormAt_div_le_mul`,
  `SymplecticGeometry.jetNormAt_fun_mul_le` and `SymplecticGeometry.jetNormAt_sub_le` bound each
  term; the bound is linear in the jets of `\bar∂g v` and `\bar∂h v` because that of
  `exists_jetNormAt_div_le_mul` is linear in the jet of the numerator.
* `SymplecticGeometry.norm_wirtingerDeriv_single_le_of_jetNormAt_le`: on `ℂⁿ`, the value of `f`
  and its Wirtinger derivatives `∂ᵢ f` and `∂ⱼ ∂ᵢ f` along the coordinate vectors are bounded by
  the `2`-jet norm of `f`.
* `SymplecticGeometry.norm_conjWirtingerDeriv_single_le_of_jetNormAt_le`: for `f` of class `C³`,
  `\bar∂ⱼ f`, `\bar∂ⱼ ∂ᵢ f` and `\bar∂ₖ ∂ⱼ ∂ᵢ f` are bounded by the `2`-jet norms of the
  `y ↦ \bar∂f(y) eₖ`; `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm` and
  `ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_apply_le` move the
  `\bar∂` inside.

These two turn a bound on `2`-jets into pointwise bounds on the Wirtinger jet of `f`, as in the
local transversality step of Giroux's construction.

The quotient bound is the routine estimate behind the bounds on `\bar∂` of quotients of
approximately holomorphic functions in Donaldson's and Auroux's constructions.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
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
  have hc : 0 < A⁻¹ := inv_pos.2 hA
  -- `K` bounds the `r`-jet norm of `w ↦ f w / h w` by `K` times that of `f`.
  obtain ⟨K, hK, hdivK⟩ := exists_jetNormAt_div_le_mul (E := V) (𝕜' := ℂ) r hc A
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
  have hdiv : ∀ {f : V → ℂ}, ContDiffAt ℝ r f z →
      jetNormAt ℝ r (fun w ↦ f w / h w) z ≤ K * jetNormAt ℝ r f z := fun hf ↦
    hdivK hf hhr hhA hz
  have hdivC : ∀ {f : V → ℂ}, ContDiffAt ℝ r f z → ContDiffAt ℝ r (fun w ↦ f w / h w) z :=
    fun {f} hf ↦ by simp_rw [div_eq_inv_mul]; exact (hhr.inv hhz).mul hf
  have ha : ContDiffAt ℝ r (fun y ↦ Dg y / h y) z := hdivC hDgr
  have hq : ContDiffAt ℝ r (fun y ↦ g y / h y) z := hdivC hgr
  have hb : ContDiffAt ℝ r (fun y ↦ Dh y / h y) z := hdivC hDhr
  have hqb : ContDiffAt ℝ r (fun y ↦ g y / h y * (Dh y / h y)) z := hq.mul hb
  refine ⟨(ha.sub hqb).congr_of_eventuallyEq heq, ?_⟩
  rw [jetNormAt_congr_of_eventuallyEq r heq]
  have hJa : jetNormAt ℝ r (fun y ↦ Dg y / h y) z ≤ K * ε :=
    (hdiv hDgr).trans (mul_le_mul_of_nonneg_left hDg hK)
  have hJb : jetNormAt ℝ r (fun y ↦ Dh y / h y) z ≤ K * ε :=
    (hdiv hDhr).trans (mul_le_mul_of_nonneg_left hDh hK)
  have hJq : jetNormAt ℝ r (fun y ↦ g y / h y) z ≤ K * A :=
    (hdiv hgr).trans (mul_le_mul_of_nonneg_left hgA hK)
  have hJqb : jetNormAt ℝ r (fun y ↦ g y / h y * (Dh y / h y)) z ≤ 2 ^ r * (K * A) * (K * ε) := by
    refine (jetNormAt_fun_mul_le hq hb).trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) r (fun y ↦ Dh y / h y) z
    gcongr
  refine (jetNormAt_sub_le (f := fun y ↦ Dg y / h y) ha hqb).trans ?_
  linarith

section EuclideanSpace

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- At a point `z` where `f : ℂⁿ → ℂ` is real `C²` with `2`-jet norm at most `A`, the value of `f`
and its Wirtinger derivatives `∂ᵢ f` and `∂ⱼ ∂ᵢ f` along the coordinate vectors have norm at
most `A`. -/
theorem norm_wirtingerDeriv_single_le_of_jetNormAt_le {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} {A : ℝ} (hf : ContDiffAt ℝ 2 f z) (hA : jetNormAt ℝ 2 f z ≤ A) :
    ‖f z‖ ≤ A ∧ (∀ i, ‖wirtingerDeriv f z (EuclideanSpace.single i 1)‖ ≤ A) ∧
      ∀ i j, ‖wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1)‖ ≤ A := by
  refine ⟨(norm_le_jetNormAt 2 f z).trans hA, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h := norm_wirtingerDeriv_apply_le f z (EuclideanSpace.single i (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans ((norm_fderiv_le_jetNormAt (by norm_num) f z).trans hA)
  · have h := hf.norm_wirtingerDeriv_wirtingerDeriv_apply_le (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one] at h
    exact h.trans ((norm_iteratedFDeriv_le_jetNormAt le_rfl f z).trans hA)

/-- At a point `z` where `f : ℂⁿ → ℂ` is real `C³` and each `y ↦ \bar∂ⱼ f(y)` has `2`-jet norm at
most `ε` at `z`, the derivatives `\bar∂ⱼ f`, `\bar∂ⱼ ∂ᵢ f` and `\bar∂ₖ ∂ⱼ ∂ᵢ f` along the
coordinate vectors have norm at most `ε` at `z`. -/
theorem norm_conjWirtingerDeriv_single_le_of_jetNormAt_le {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} {ε : ℝ} (hf : ContDiffAt ℝ 3 f z)
    (hε : ∀ j, jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z ≤ ε) :
    (∀ j, ‖conjWirtingerDeriv f z (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      (∀ i j, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      ∀ i j k, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv
        (fun y' ↦ wirtingerDeriv f y' (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1)) z (EuclideanSpace.single k 1)‖ ≤ ε := by
  refine ⟨fun j ↦ (norm_le_jetNormAt 2 _ z).trans (hε j), fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · rw [← wirtingerDeriv_conjWirtingerDeriv_comm (hf.of_le (by norm_num))]
    have h := norm_wirtingerDeriv_apply_le
      (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z
      (EuclideanSpace.single i (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans ((norm_fderiv_le_jetNormAt (by norm_num) _ z).trans (hε j))
  · have h := hf.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_apply_le
      (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one] at h
    exact h.trans ((norm_iteratedFDeriv_le_jetNormAt le_rfl _ z).trans (hε k))

end EuclideanSpace

end SymplecticGeometry

end
