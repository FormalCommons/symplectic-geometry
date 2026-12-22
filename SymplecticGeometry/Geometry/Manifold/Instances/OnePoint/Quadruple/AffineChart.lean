/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio

/-!
# The affine reading of a cross ratio with moving points

Let `𝕜'` be a proper nontrivially normed field, such as `ℂ`, which is a normed algebra over a
nontrivially normed field `𝕜`, such as `ℝ` or `ℂ` itself. For points `a x`, `b x`, `c x` of
the projective line `OnePoint 𝕜'` and `ζ x` of `𝕜'` that depend on a parameter `x` of a manifold
over `𝕜`, the affine coordinate `OnePoint.affineChart` of the cross ratio
`OnePoint.crossRatio (a x) (b x) (c x) (ζ x)` is `C^n` at `x₀` as soon as the cross ratio is finite
at `x₀`, `ζ` is `C^n` at `x₀`, and each of `a`, `b`, `c` is continuous at `x₀` and `C^n` at `x₀`
when read in the chart of `OnePoint 𝕜'` at its value at `x₀`: the affine chart where that value is
finite, the inverted chart `OnePoint.invChart` where it is `∞`
(`OnePoint.contMDiffAt_affineChart_crossRatio`). For fixed `a`, `b`, `c` this gives that
`ζ ↦ affineChart (crossRatio a b c ζ)` is differentiable over `𝕜'`, so holomorphic for `𝕜' = ℂ`,
wherever the cross ratio is finite (`OnePoint.differentiableAt_affineChart_crossRatio`).

The parameter space need not be a manifold over `𝕜'`, and the points are not asked to be
distinct, so Tau Ceti's `OnePoint.contMDiffAt_crossRatio` does not apply. The proof is in
homogeneous coordinates. Each moving point has, near `x₀`, homogeneous coordinates that are `C^n`
at `x₀`: `[w : 1]` from the affine chart, or `[1 : w]` from the inverted chart
(`OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt`, the analogue of
Tau Ceti's `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk` for a parameter
space over a smaller field). The cross ratio is then a quotient of products of `2 × 2`
determinants of these coordinates (`OnePoint.crossRatio_eq_det`). It is finite at `x₀`, so its
denominator does not vanish there, nor near `x₀`, and its affine reading near `x₀` is a quotient
of `C^n` functions.

## Main results

* `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt`: local `C^n`
  homogeneous coordinates of a point of the projective line that moves `C^n` in a chart.
* `OnePoint.contMDiffAt_affineChart_crossRatio`: the affine reading of a cross ratio is `C^n` in
  points that move `C^n`, where it is finite.
* `OnePoint.differentiableAt_affineChart_crossRatio`: the affine reading of a cross ratio is
  differentiable in its fourth point, where it is finite.

## References

* Lars Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 3, §3.2 (the cross
  ratio).
-/

public section

open Filter Topology
open scoped Manifold

namespace OnePoint

variable {𝕜 𝕜' E H M : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [ProperSpace 𝕜'] [DecidableEq 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

omit [NormedAlgebra 𝕜 𝕜'] in
/-- A point of the projective line other than `0` has the homogeneous coordinates `[1 : w]`, where
`w` is its inverted coordinate. -/
theorem equivProjectivization_eq_mk_invChart {x : OnePoint 𝕜'}
    (hx : x ≠ ((0 : 𝕜') : OnePoint 𝕜')) :
    equivProjectivization 𝕜' x = Projectivization.mk 𝕜' ![1, invChart x] (by simp) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    have hz : z ≠ 0 := by
      rintro rfl
      exact hx rfl
    rw [equivProjectivization_apply_coe, Projectivization.mk_eq_mk_iff']
    exact ⟨z, by ext i; fin_cases i <;> simp [hz]⟩

/-- **Local homogeneous coordinates of a moving point of the projective line.** If `f` is
continuous at `x₀`, and `C^n` at `x₀` when read in the chart of `OnePoint 𝕜'` at `f x₀`, then near
`x₀` the point `f x` has nonzero homogeneous coordinates that are `C^n` at `x₀`. The parameter
space is a manifold over a field `𝕜` over which `𝕜'` is a normed algebra. -/
theorem exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt
    {f : M → OnePoint 𝕜'} {x₀ : M} (hf : ContinuousAt f x₀)
    (hf' : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ chartAt 𝕜' (f x₀) (f x)) x₀) :
    ∃ v : M → Fin 2 → 𝕜', ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∃ h : v x ≠ 0,
        equivProjectivization 𝕜' (f x) = Projectivization.mk 𝕜' (v x) h := by
  rcases eq_or_ne (f x₀) ∞ with h | h
  · rw [h, chartAt_infty] at hf'
    refine ⟨fun x ↦ ![1, invChart (f x)], ?_, ?_⟩
    · refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
      fin_cases i
      · exact contMDiffAt_const
      · exact hf'
    · filter_upwards [hf.eventually_ne (by simp [h] : f x₀ ≠ ((0 : 𝕜') : OnePoint 𝕜'))]
        with x hx
      exact ⟨by simp, equivProjectivization_eq_mk_invChart hx⟩
  · rw [← coe_affineChart_of_ne_infty h, chartAt_coe] at hf'
    refine ⟨fun x ↦ ![affineChart (f x), 1], ?_, ?_⟩
    · refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
      fin_cases i
      · exact hf'
      · exact contMDiffAt_const
    · filter_upwards [hf.eventually_ne h] with x hx
      exact ⟨by simp, by rw [← equivProjectivization_apply_coe, coe_affineChart_of_ne_infty hx]⟩

/-- **The affine reading of a cross ratio is `C^n` in moving points.** Let `a`, `b`, `c` be maps
from a manifold over `𝕜` to the projective line `OnePoint 𝕜'`, each continuous at `x₀` and `C^n`
at `x₀` when read in the chart at its value at `x₀` (the affine chart if that value is finite, the
inverted chart if it is `∞`), and let `ζ` be `C^n` at `x₀`. If the cross ratio
`crossRatio (a x₀) (b x₀) (c x₀) (ζ x₀)` is finite, then the affine coordinate of
`crossRatio (a x) (b x) (c x) (ζ x)` is `C^n` at `x₀`. Finiteness at `x₀` makes `a x₀`, `b x₀`,
`c x₀` pairwise distinct, since the cross ratio is `∞` otherwise. -/
theorem contMDiffAt_affineChart_crossRatio {a b c : M → OnePoint 𝕜'} {ζ : M → 𝕜'} {x₀ : M}
    (hfin : crossRatio (a x₀) (b x₀) (c x₀) (ζ x₀) ≠ ∞)
    (ha : ContinuousAt a x₀)
    (ha' : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ chartAt 𝕜' (a x₀) (a x)) x₀)
    (hb : ContinuousAt b x₀)
    (hb' : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ chartAt 𝕜' (b x₀) (b x)) x₀)
    (hc : ContinuousAt c x₀)
    (hc' : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ chartAt 𝕜' (c x₀) (c x)) x₀)
    (hζ : ContMDiffAt I 𝓘(𝕜, 𝕜') n ζ x₀) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ affineChart (crossRatio (a x) (b x) (c x) (ζ x))) x₀ := by
  have hne : a x₀ ≠ b x₀ ∧ a x₀ ≠ c x₀ ∧ b x₀ ≠ c x₀ := by
    by_contra h
    exact hfin (crossRatio_of_not_pairwise_ne _ h)
  have hmul {f g : M → 𝕜'} (hf : ContMDiffAt I 𝓘(𝕜, 𝕜') n f x₀)
      (hg : ContMDiffAt I 𝓘(𝕜, 𝕜') n g x₀) : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ f x * g x) x₀ :=
    (contDiff_mul (𝕜 := 𝕜)).contDiffAt.comp_contMDiffAt (hf.prodMk_space hg)
  have hdet {p q : M → Fin 2 → 𝕜'} (hp : ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n p x₀)
      (hq : ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n q x₀) :
      ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ (Matrix.of ![p x, q x]).det) x₀ := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : ContDiff 𝕜 n fun u : (Fin 2 → 𝕜') × (Fin 2 → 𝕜') ↦
        u.1 0 * u.2 1 - u.1 1 * u.2 0 := by
      fun_prop
    exact h.contDiffAt.comp_contMDiffAt (hp.prodMk_space hq)
  obtain ⟨va, hva, hea⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt ha ha'
  obtain ⟨vb, hvb, heb⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt hb hb'
  obtain ⟨vc, hvc, hec⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_chartAt hc hc'
  -- Homogeneous coordinates `[ζ : 1]` of the fourth point.
  let vζ : M → Fin 2 → 𝕜' := fun x ↦ ![ζ x, 1]
  have hvζ : ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n vζ x₀ := by
    refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
    fin_cases i
    · exact hζ
    · exact contMDiffAt_const
  -- The numerator and the denominator of the cross ratio in homogeneous coordinates.
  let N : M → 𝕜' := fun x ↦ (Matrix.of ![vc x, vb x]).det * (Matrix.of ![va x, vζ x]).det
  let D : M → 𝕜' := fun x ↦ (Matrix.of ![va x, vb x]).det * (Matrix.of ![vc x, vζ x]).det
  have hN : ContMDiffAt I 𝓘(𝕜, 𝕜') n N x₀ := hmul (hdet hvc hvb) (hdet hva hvζ)
  have hD : ContMDiffAt I 𝓘(𝕜, 𝕜') n D x₀ := hmul (hdet hva hvb) (hdet hvc hvζ)
  have heq : ∀ᶠ x in 𝓝 x₀,
      crossRatio (a x) (b x) (c x) (ζ x) = projDiv (N x : OnePoint 𝕜') (D x) := by
    filter_upwards [hea, heb, hec, (ha.ne_iff_eventually_ne hb).1 hne.1,
      (ha.ne_iff_eventually_ne hc).1 hne.2.1, (hb.ne_iff_eventually_ne hc).1 hne.2.2]
      with x ⟨ha0, hax⟩ ⟨hb0, hbx⟩ ⟨hc0, hcx⟩ hab hac hbc
    have hv : ∀ k, ![va x, vb x, vc x, vζ x] k ≠ 0 := by
      intro k
      fin_cases k <;> simp [ha0, hb0, hc0, vζ]
    have hp : ∀ k, equivProjectivization 𝕜' (![a x, b x, c x, (ζ x : OnePoint 𝕜')] k) =
        Projectivization.mk 𝕜' _ (hv k) := by
      intro k
      fin_cases k
      · exact hax
      · exact hbx
      · exact hcx
      · exact equivProjectivization_apply_coe _ _
    exact crossRatio_eq_det hv hp hab hac hbc
  have hD0 : D x₀ ≠ 0 := by
    intro h
    apply hfin
    rw [heq.self_of_nhds, h, coe_projDiv_coe_zero]
  have hdiv : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ N x * (D x)⁻¹) x₀ :=
    hmul hN ((contDiffAt_inv 𝕜 hD0).comp_contMDiffAt hD)
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [heq, hD.continuousAt.eventually_ne hD0] with x hx hx0
  rw [hx, coe_projDiv_coe _ hx0, affineChart_coe, div_eq_mul_inv]

omit [NormedAlgebra 𝕜 𝕜'] in
/-- **The affine reading of a cross ratio is differentiable in its fourth point.** For fixed
points `a`, `b`, `c` of the projective line `OnePoint 𝕜'`, the map
`ζ ↦ affineChart (crossRatio a b c ζ)` is differentiable over `𝕜'` at each `ζ` at which the cross
ratio is finite; for `𝕜' = ℂ` it is holomorphic there. -/
theorem differentiableAt_affineChart_crossRatio {a b c : OnePoint 𝕜'} {ζ : 𝕜'}
    (hfin : crossRatio a b c ζ ≠ ∞) :
    DifferentiableAt 𝕜' (fun ζ : 𝕜' ↦ affineChart (crossRatio a b c ζ)) ζ :=
  ((contMDiffAt_affineChart_crossRatio (𝕜 := 𝕜') (M := 𝕜') (I := 𝓘(𝕜', 𝕜')) (n := 1)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (c := fun _ ↦ c) (ζ := id) (x₀ := ζ) hfin continuousAt_const
    contMDiffAt_const continuousAt_const contMDiffAt_const continuousAt_const contMDiffAt_const
    contMDiffAt_id).mdifferentiableAt one_ne_zero).differentiableAt

end OnePoint

end
