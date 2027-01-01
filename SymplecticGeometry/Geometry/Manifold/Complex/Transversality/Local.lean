/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.Complex.HyperplaneAvoidance
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Local transversality of holomorphic functions along a real hyperplane

On `EuclideanSpace ℂ (Option τ)`, with the normal coordinate `z none` and the coordinates
`z (some j)`, consider the real hyperplane `{z | (z none).re = 0}`; its complex tangencies are
the vectors `v` with `v none = 0`. A holomorphic function `f` on the ball of radius `R > 1`,
bounded by `A`, is perturbed by a small affine function to
`f_w z = f z + w none + Σ_j w (some j) * z (some j)`, so that on the closed unit ball intersected
with the hyperplane, `f_w` and its derivatives `∂_j f_w` along the complex tangencies are never
both small: for every `δ` with `0 < δ < δ₀`, some `w` with `‖w‖ ≤ δ` makes their maximum at least
`c * δ / log (1 / δ) ^ p`. The constants `p`, `c > 0` and `δ₀ > 0` depend only on `card τ`, `R`
and `A`.

## Main definitions

* `SymplecticGeometry.hyperplaneTransversalityMap f`: the holomorphic map
  `z ↦ (-(f z - Σ_j z (some j) * ∂_j f z), -∂_j f z)`, which, where `f` is differentiable at `z`,
  sends `z` to the unique `w` for which `f_w z = 0` and `∂_j f_w z = 0` for all `j`.

## Main results

* `SymplecticGeometry.add_hyperplaneTransversalityMap_none_add_sum_mul_eq_zero` and
  `SymplecticGeometry.fderiv_add_hyperplaneTransversalityMap_none_add_sum_mul_apply_single_eq_zero`:
  `f_w z = 0`, and `∂_j f_w z = 0` where `f` is differentiable at `z`, for
  `w = hyperplaneTransversalityMap f z`.
* `SymplecticGeometry.differentiableOn_hyperplaneTransversalityMap`: `hyperplaneTransversalityMap f`
  is holomorphic where `f` is.
* `SymplecticGeometry.norm_hyperplaneTransversalityMap_le`: it is bounded in terms of a bound of
  `f` on a ball about the point, through Cauchy's estimate
  `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`.
* `SymplecticGeometry.norm_sub_hyperplaneTransversalityMap_le`: the distance from `w` to its
  value at `z` is at most a constant times `max ‖f_w z‖ ‖(∂_j f_w z)_j‖`.
* `SymplecticGeometry.exists_norm_le_forall_le_max_of_differentiableOn`: the local
  transversality estimate along the real hyperplane.

## Proof

The last result applies the avoidance estimate along a real hyperplane,
`SymplecticGeometry.exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le`, to
`hyperplaneTransversalityMap f` on the ball of radius `(1 + R) / 2`, where Cauchy's estimate on
balls of radius `(R - 1) / 2` bounds it in terms of `A`. A point `w` far from the image of the
hyperplane is then far from each value, and the second bound turns that into the lower bound on
`f_w` and its derivatives. This is the pattern of the proof of
`SymplecticGeometry.exists_norm_le_max_ge_of_dbar_le` (`LocalTransversality.lean`), for the map
of Giroux–Pardon's proof of their Proposition 4.1 in place of Auroux's.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Proposition 4.1.
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
-/

public section

open Metric

namespace SymplecticGeometry

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The map `F z = (-(f z - Σ_j z_j ∂_j f z), -∂_1 f z, …, -∂_m f z)` of Giroux–Pardon's proof
of their Proposition 4.1, for `f` on `EuclideanSpace ℂ (Option τ)`: the coordinate `none` is the
normal one, and `∂_j f z` is the derivative of `f` at `z` along the coordinate vector of `some j`.
Where `f` is differentiable at `z`, its value there is the affine correction `w` for which
`f z + w none + Σ_j w (some j) * z (some j)` and its derivatives along the coordinates `some j`
vanish at `z`. -/
noncomputable def hyperplaneTransversalityMap (f : EuclideanSpace ℂ (Option τ) → ℂ)
    (z : EuclideanSpace ℂ (Option τ)) : EuclideanSpace ℂ (Option τ) :=
  WithLp.toLp 2 fun o ↦ Option.elim o
    (-(f z - ∑ j, z (some j) * fderiv ℂ f z (EuclideanSpace.single (some j) 1)))
    (fun j ↦ -fderiv ℂ f z (EuclideanSpace.single (some j) 1))

theorem hyperplaneTransversalityMap_none (f : EuclideanSpace ℂ (Option τ) → ℂ)
    (z : EuclideanSpace ℂ (Option τ)) :
    hyperplaneTransversalityMap f z none =
      -(f z - ∑ j, z (some j) * fderiv ℂ f z (EuclideanSpace.single (some j) 1)) :=
  (rfl)

theorem hyperplaneTransversalityMap_some (f : EuclideanSpace ℂ (Option τ) → ℂ)
    (z : EuclideanSpace ℂ (Option τ)) (j : τ) :
    hyperplaneTransversalityMap f z (some j) =
      -fderiv ℂ f z (EuclideanSpace.single (some j) 1) :=
  (rfl)

/-- `hyperplaneTransversalityMap f` is holomorphic on an open set where `f` is. -/
theorem differentiableOn_hyperplaneTransversalityMap {f : EuclideanSpace ℂ (Option τ) → ℂ}
    {s : Set (EuclideanSpace ℂ (Option τ))} (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) :
    DifferentiableOn ℂ (hyperplaneTransversalityMap f) s := by
  have hD : DifferentiableOn ℂ (fderiv ℂ f) s :=
    (hf.analyticOnNhd_of_finiteDimensional hs).fderiv.differentiableOn
  have hd (v : EuclideanSpace ℂ (Option τ)) : DifferentiableOn ℂ (fun y ↦ fderiv ℂ f y v) s :=
    hD.clm_apply (differentiableOn_const v)
  rw [differentiableOn_piLp]
  rintro (_ | j)
  · simp only [hyperplaneTransversalityMap_none]
    refine (hf.sub (DifferentiableOn.fun_sum fun j _ ↦ ?_)).neg
    exact ((EuclideanSpace.proj (some j) : EuclideanSpace ℂ (Option τ) →L[ℂ] ℂ).differentiableOn
      ).mul (hd _)
  · simp only [hyperplaneTransversalityMap_some]
    exact (hd _).neg

/-- **The bound on `hyperplaneTransversalityMap`.** If `f` is holomorphic on `ball z ρ` and
bounded there by `A`, then `‖hyperplaneTransversalityMap f z‖ ≤ (1 + m (1 + ‖z‖) / ρ) A`, where
`m = card τ`: Cauchy's estimate bounds each `∂_j f z` by `A / ρ`. -/
theorem norm_hyperplaneTransversalityMap_le {f : EuclideanSpace ℂ (Option τ) → ℂ}
    {z : EuclideanSpace ℂ (Option τ)} {ρ A : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball z ρ))
    (hA : ∀ y ∈ ball z ρ, ‖f y‖ ≤ A) :
    ‖hyperplaneTransversalityMap f z‖ ≤ (1 + Fintype.card τ * (1 + ‖z‖) / ρ) * A := by
  have hd := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hf hρ hA
  have hj (j : τ) : ‖-fderiv ℂ f z (EuclideanSpace.single (some j) 1)‖ ≤ A / ρ := by
    simpa using (fderiv ℂ f z).le_of_opNorm_le hd (EuclideanSpace.single (some j) 1)
  have heq : hyperplaneTransversalityMap f z = WithLp.toLp 2 fun o ↦ Option.elim o
      (-f z - ∑ j, z (some j) * -fderiv ℂ f z (EuclideanSpace.single (some j) 1))
      (fun j ↦ -fderiv ℂ f z (EuclideanSpace.single (some j) 1)) := by
    ext (_ | j)
    · simp only [hyperplaneTransversalityMap_none, Option.elim_none, mul_neg,
        Finset.sum_neg_distrib]
      ring
    · simp only [hyperplaneTransversalityMap_some, Option.elim_some]
  rw [heq]
  refine (PiLp.norm_toLp_optionElim_sub_sum_mul_le (by simpa using hA z (mem_ball_self hρ)) hj
    fun j ↦ PiLp.norm_apply_le z (some j)).trans_eq ?_
  field_simp

/-- The derivative of the affine correction `f_w` along the coordinate vector of `some j` is that
of `f` plus `w (some j)`. -/
private theorem fderiv_add_const_add_sum_mul_single {f : EuclideanSpace ℂ (Option τ) → ℂ}
    {z : EuclideanSpace ℂ (Option τ)} (hf : DifferentiableAt ℂ f z)
    (w : EuclideanSpace ℂ (Option τ)) (j : τ) :
    fderiv ℂ (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i)) z
        (EuclideanSpace.single (some j) 1) =
      fderiv ℂ f z (EuclideanSpace.single (some j) 1) + w (some j) := by
  set L : EuclideanSpace ℂ (Option τ) →L[ℂ] ℂ := ∑ i, w (some i) • EuclideanSpace.proj (some i)
  have hL (y : EuclideanSpace ℂ (Option τ)) : L y = ∑ i, w (some i) * y (some i) := by simp [L]
  have h : (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i)) =
      fun y ↦ f y + w none + L y := by simp only [hL]
  have hD : HasFDerivAt (fun y ↦ f y + w none + L y) (fderiv ℂ f z + L) z :=
    (hf.hasFDerivAt.add_const (w none)).add L.hasFDerivAt
  rw [h, hD.fderiv]
  simp [L, PiLp.single_apply]

/-- **The distance to `hyperplaneTransversalityMap f z`.** Where `f` is differentiable at `z`,
for the affine correction `f_w y = f y + w none + Σ_j w (some j) * y (some j)` and the vector
`(∂_j f_w z)_j` of its derivatives along the coordinates `some j`,
`‖w - hyperplaneTransversalityMap f z‖ ≤ (1 + m (1 + ‖z‖)) max ‖f_w z‖ ‖(∂_j f_w z)_j‖`, where
`m = card τ`. -/
theorem norm_sub_hyperplaneTransversalityMap_le {f : EuclideanSpace ℂ (Option τ) → ℂ}
    {z : EuclideanSpace ℂ (Option τ)} (hf : DifferentiableAt ℂ f z)
    (w : EuclideanSpace ℂ (Option τ)) :
    ‖w - hyperplaneTransversalityMap f z‖ ≤ (1 + Fintype.card τ * (1 + ‖z‖)) *
      max ‖f z + w none + ∑ j, w (some j) * z (some j)‖
        ‖(WithLp.toLp 2 fun j ↦ fderiv ℂ (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i))
          z (EuclideanSpace.single (some j) 1) : EuclideanSpace ℂ τ)‖ := by
  set a : EuclideanSpace ℂ τ := WithLp.toLp 2 fun j ↦
    fderiv ℂ (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i)) z
      (EuclideanSpace.single (some j) 1)
  have ha (j : τ) : a j = fderiv ℂ f z (EuclideanSpace.single (some j) 1) + w (some j) :=
    fderiv_add_const_add_sum_mul_single hf w j
  set m := max ‖f z + w none + ∑ j, w (some j) * z (some j)‖ ‖a‖
  have heq : w - hyperplaneTransversalityMap f z = WithLp.toLp 2 fun o ↦ Option.elim o
      ((f z + w none + ∑ j, w (some j) * z (some j)) - ∑ j, z (some j) * a j) a := by
    ext (_ | j)
    · simp only [PiLp.sub_apply, hyperplaneTransversalityMap_none, Option.elim_none, ha, mul_add,
        Finset.sum_add_distrib]
      simp only [mul_comm (z (some _)) (w (some _))]
      ring
    · simp only [PiLp.sub_apply, hyperplaneTransversalityMap_some, Option.elim_some, ha]
      ring
  rw [heq]
  refine (PiLp.norm_toLp_optionElim_sub_sum_mul_le (α := m) (β := m) (le_max_left _ _)
    (fun j ↦ (PiLp.norm_apply_le a j).trans (le_max_right _ _))
    fun j ↦ PiLp.norm_apply_le z (some j)).trans_eq ?_
  ring

/-- At `z`, the affine correction of `f` by `hyperplaneTransversalityMap f z` vanishes:
`f z + F z none + Σ_j F z (some j) * z (some j) = 0`. -/
theorem add_hyperplaneTransversalityMap_none_add_sum_mul_eq_zero
    (f : EuclideanSpace ℂ (Option τ) → ℂ) (z : EuclideanSpace ℂ (Option τ)) :
    f z + hyperplaneTransversalityMap f z none +
      ∑ j, hyperplaneTransversalityMap f z (some j) * z (some j) = 0 := by
  simp only [hyperplaneTransversalityMap_none, hyperplaneTransversalityMap_some, neg_mul,
    Finset.sum_neg_distrib, mul_comm (z (some _))]
  ring

/-- Where `f` is differentiable at `z`, the derivatives at `z` of the affine correction of `f` by
`hyperplaneTransversalityMap f z` along the coordinate vectors of `some j` vanish. -/
theorem fderiv_add_hyperplaneTransversalityMap_none_add_sum_mul_apply_single_eq_zero
    {f : EuclideanSpace ℂ (Option τ) → ℂ} {z : EuclideanSpace ℂ (Option τ)}
    (hf : DifferentiableAt ℂ f z) (j : τ) :
    fderiv ℂ (fun y ↦ f y + hyperplaneTransversalityMap f z none +
        ∑ i, hyperplaneTransversalityMap f z (some i) * y (some i)) z
      (EuclideanSpace.single (some j) 1) = 0 := by
  rw [fderiv_add_const_add_sum_mul_single hf, hyperplaneTransversalityMap_some]
  ring

/-- **Local transversality along a real hyperplane.** Let `1 < R` and `A` be real. There are an
exponent `p`, a constant `c > 0` and `δ₀ > 0`, depending only on `card τ`, `R` and `A`, such that
for every `0 < δ < δ₀` and every `f` holomorphic on `ball 0 R` in `EuclideanSpace ℂ (Option τ)`
with `‖f‖ ≤ A` there, some `w` with `‖w‖ ≤ δ` has the following property. For the affine
correction `f_w y = f y + w none + Σ_j w (some j) * y (some j)`, at every `z` of the closed unit
ball on the real hyperplane `(z none).re = 0`, the larger of `‖f_w z‖` and of the norm of the
vector `(∂_j f_w z)_j` of derivatives of `f_w` along the complex tangencies of the hyperplane is
at least `c * δ / log (1 / δ) ^ p`.

Giroux–Pardon's Proposition 4.1 [GirouxPardon2017] takes `A = 1`, holds for every `η < 1 / 3`,
and gives `w` with `‖w‖ ≤ η |log η| ^ p` and `‖f_w z‖ + ‖df_w z|_ξ‖ > η`; here `δ` is below an
unspecified `δ₀`, and the lower bound has an unspecified constant `c`. -/
theorem exists_norm_le_forall_le_max_of_differentiableOn {R : ℝ} (hR : 1 < R) (A : ℝ) :
    ∃ p : ℕ, ∃ c > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : EuclideanSpace ℂ (Option τ) → ℂ, DifferentiableOn ℂ f (ball 0 R) →
        (∀ z ∈ ball 0 R, ‖f z‖ ≤ A) →
        ∃ w : EuclideanSpace ℂ (Option τ), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall 0 1, (z none).re = 0 →
            c * δ / Real.log (1 / δ) ^ p ≤
              max ‖f z + w none + ∑ j, w (some j) * z (some j)‖
                ‖(WithLp.toLp 2 fun j ↦
                  fderiv ℂ (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i)) z
                    (EuclideanSpace.single (some j) 1) : EuclideanSpace ℂ τ)‖ := by
  set m : ℝ := (Fintype.card τ : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set R' := (1 + R) / 2
  set ρ := (R - 1) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  set B := max ((1 + m * (1 + R') / ρ) * A) 1
  obtain ⟨p, -, δ₀, hδ₀, havoid⟩ :=
    exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le (σ := Option τ) none
      (R := R') (by simp only [R']; linarith) B
  refine ⟨p, 1 / (1 + 2 * m), by positivity, δ₀, hδ₀, fun δ hδ hδδ₀ f hf hfA ↦ ?_⟩
  obtain ⟨hlog, havoid⟩ := havoid δ hδ hδδ₀
  set ε := δ / Real.log (1 / δ) ^ p
  have hε : 0 < ε := div_pos hδ (pow_pos hlog _)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hfA 0 (mem_ball_self (by linarith)))
  have hball {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 R') : ball z ρ ⊆ ball 0 R := by
    refine ball_subset_ball' ?_
    have := mem_ball_zero_iff.1 hz
    rw [dist_zero_right]
    simp only [R', ρ] at this ⊢
    linarith
  obtain ⟨w, hw, hdist⟩ := havoid (hyperplaneTransversalityMap f)
    (differentiableOn_hyperplaneTransversalityMap
      (hf.mono (ball_subset_ball (by simp only [R']; linarith))) isOpen_ball)
    (fun z hz ↦ by
      refine (norm_hyperplaneTransversalityMap_le hρ (hf.mono (hball hz))
        fun y hy ↦ hfA y (hball hz hy)).trans (le_trans ?_ (le_max_left _ _))
      have : ‖z‖ ≤ R' := (mem_ball_zero_iff.1 hz).le
      gcongr)
  refine ⟨w, hw, fun z hz hzH ↦ ?_⟩
  have hzR : z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) R :=
    closedBall_subset_ball hR hz
  have h1 : infDist w (hyperplaneTransversalityMap f '' (closedBall 0 1 ∩ {z | (z none).re = 0}))
      ≤ ‖w - hyperplaneTransversalityMap f z‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (Set.mem_image_of_mem _ ⟨hz, hzH⟩)
  have h2 := norm_sub_hyperplaneTransversalityMap_le
    (hf.differentiableAt (isOpen_ball.mem_nhds hzR)) w
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  set M := max ‖f z + w none + ∑ j, w (some j) * z (some j)‖
    ‖(WithLp.toLp 2 fun j ↦ fderiv ℂ (fun y ↦ f y + w none + ∑ i, w (some i) * y (some i)) z
      (EuclideanSpace.single (some j) 1) : EuclideanSpace ℂ τ)‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  -- `ε ≤ B ε < ‖w - F z‖ ≤ (1 + m (1 + ‖z‖)) M ≤ (1 + 2 m) M`.
  have hBε : ε ≤ B * ε := le_mul_of_one_le_left hε.le (le_max_right _ _)
  have h3 : (1 + (Fintype.card τ : ℝ) * (1 + ‖z‖)) * M ≤ (1 + 2 * m) * M :=
    mul_le_mul_of_nonneg_right (by nlinarith [hm, hz1]) hM
  rw [mul_div_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end SymplecticGeometry

end
