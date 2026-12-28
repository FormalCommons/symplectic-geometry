/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv
import SymplecticGeometry.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Projectivization
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The affine reading of a cross ratio with moving points

Let `𝕜'` be a proper nontrivially normed field, such as `ℂ`, which is a normed algebra over a
nontrivially normed field `𝕜`, such as `ℝ` or `ℂ` itself. For points `a x`, `b x`, `c x`, `d x`
of the projective line `OnePoint 𝕜'` that depend on a parameter `x` of a manifold over `𝕜`, the
affine coordinate `OnePoint.affineChart` of the cross ratio
`OnePoint.crossRatio (a x) (b x) (c x) (d x)` is `C^n` at `x₀` as soon as the cross ratio is finite
at `x₀` and `a`, `b`, `c`, `d` are `C^n` at `x₀`, with `OnePoint 𝕜'` modelled on `𝓘(𝕜, 𝕜')`
(`OnePoint.contMDiffAt_affineChart_crossRatio`); any of the four points may be `∞` at `x₀`. A
map `f` into `OnePoint 𝕜'` is `C^n` at `x₀` exactly when it is continuous at `x₀` and, read in
the affine chart if `f x₀` is finite and in the inverted chart `OnePoint.invChart` if
`f x₀ = ∞`, is `C^n` at `x₀`
(`OnePoint.contMDiffAt_iff_of_ne_infty` and `OnePoint.contMDiffAt_iff_of_eq_infty`). For fixed
`a`, `b`, `c`, the map `ζ ↦ affineChart (crossRatio a b c ζ)` is `C^n` over `𝕜'`, for every `n`,
wherever the cross ratio is finite (`OnePoint.contDiffAt_affineChart_crossRatio`); in particular
it is differentiable over `𝕜'`, so holomorphic for `𝕜' = ℂ`
(`OnePoint.differentiableAt_affineChart_crossRatio`).

The parameter space need not be a manifold over `𝕜'`, and the points are not asked to be
distinct, so Tau Ceti's `OnePoint.contMDiffAt_crossRatio` does not apply. The proof is in
homogeneous coordinates. Each moving point has, near `x₀`, homogeneous coordinates that are `C^n`
at `x₀`: `[w : 1]` from the affine chart, or `[1 : w]` from the inverted chart
(`OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace`, the
analogue of Tau Ceti's `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk` for a
parameter space over a smaller field). The cross ratio is then a quotient of products of `2 × 2`
determinants of these coordinates (`OnePoint.crossRatio_eq_det`). It is finite at `x₀`, so its
denominator does not vanish there, nor near `x₀`, and its affine reading near `x₀` is a quotient
of `C^n` functions.

## Main results

* `OnePoint.contMDiffAt_affineChart_crossRatio`: the affine reading of a cross ratio is `C^n` in
  points that move `C^n`, where it is finite.
* `OnePoint.contDiffAt_affineChart_crossRatio`: the affine reading of a cross ratio is `C^n` over
  `𝕜'` in its fourth point, where it is finite.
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

/-- **The affine reading of a cross ratio is `C^n` in moving points.** Let `a`, `b`, `c`, `d` be
maps from a manifold over `𝕜` to the projective line `OnePoint 𝕜'`, modelled on `𝓘(𝕜, 𝕜')`, that
are `C^n` at `x₀`. If the cross ratio `crossRatio (a x₀) (b x₀) (c x₀) (d x₀)` is finite, then the
affine coordinate of `crossRatio (a x) (b x) (c x) (d x)` is `C^n` at `x₀`. Any of the four points
may be `∞` at `x₀`. Finiteness at `x₀` makes `a x₀`, `b x₀`, `c x₀` pairwise distinct, since the
cross ratio is `∞` otherwise. -/
theorem contMDiffAt_affineChart_crossRatio {a b c d : M → OnePoint 𝕜'} {x₀ : M}
    (hfin : crossRatio (a x₀) (b x₀) (c x₀) (d x₀) ≠ ∞)
    (ha : ContMDiffAt I 𝓘(𝕜, 𝕜') n a x₀) (hb : ContMDiffAt I 𝓘(𝕜, 𝕜') n b x₀)
    (hc : ContMDiffAt I 𝓘(𝕜, 𝕜') n c x₀) (hd : ContMDiffAt I 𝓘(𝕜, 𝕜') n d x₀) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ affineChart (crossRatio (a x) (b x) (c x) (d x))) x₀ := by
  have hne : a x₀ ≠ b x₀ ∧ a x₀ ≠ c x₀ ∧ b x₀ ≠ c x₀ := by
    by_contra h
    exact hfin (crossRatio_of_not_pairwise_ne _ h)
  have hdet {p q : M → Fin 2 → 𝕜'} (hp : ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n p x₀)
      (hq : ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n q x₀) :
      ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun x ↦ (Matrix.of ![p x, q x]).det) x₀ := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : ContDiff 𝕜 n fun u : (Fin 2 → 𝕜') × (Fin 2 → 𝕜') ↦
        u.1 0 * u.2 1 - u.1 1 * u.2 0 := by
      fun_prop
    exact h.contDiffAt.comp_contMDiffAt (hp.prodMk_space hq)
  obtain ⟨va, hva, hea⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace ha
  obtain ⟨vb, hvb, heb⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace hb
  obtain ⟨vc, hvc, hec⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace hc
  obtain ⟨vd, hvd, hed⟩ :=
    exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace hd
  -- The numerator and the denominator of the cross ratio in homogeneous coordinates.
  let N : M → 𝕜' := fun x ↦ (Matrix.of ![vc x, vb x]).det * (Matrix.of ![va x, vd x]).det
  let D : M → 𝕜' := fun x ↦ (Matrix.of ![va x, vb x]).det * (Matrix.of ![vc x, vd x]).det
  have hN : ContMDiffAt I 𝓘(𝕜, 𝕜') n N x₀ := (hdet hvc hvb).mul (hdet hva hvd)
  have hD : ContMDiffAt I 𝓘(𝕜, 𝕜') n D x₀ := (hdet hva hvb).mul (hdet hvc hvd)
  have heq : ∀ᶠ x in 𝓝 x₀,
      crossRatio (a x) (b x) (c x) (d x) = projDiv (N x : OnePoint 𝕜') (D x) := by
    filter_upwards [hea, heb, hec, hed,
      (ha.continuousAt.ne_iff_eventually_ne hb.continuousAt).1 hne.1,
      (ha.continuousAt.ne_iff_eventually_ne hc.continuousAt).1 hne.2.1,
      (hb.continuousAt.ne_iff_eventually_ne hc.continuousAt).1 hne.2.2]
      with x ⟨ha0, hax⟩ ⟨hb0, hbx⟩ ⟨hc0, hcx⟩ ⟨hd0, hdx⟩ hab hac hbc
    have hv : ∀ k, ![va x, vb x, vc x, vd x] k ≠ 0 := by
      intro k
      fin_cases k <;> simp [ha0, hb0, hc0, hd0]
    have hp : ∀ k, equivProjectivization 𝕜' (![a x, b x, c x, d x] k) =
        Projectivization.mk 𝕜' _ (hv k) := by
      intro k
      fin_cases k
      · exact hax
      · exact hbx
      · exact hcx
      · exact hdx
    exact crossRatio_eq_det hv hp hab hac hbc
  rw [heq.self_of_nhds] at hfin
  refine (hN.div₀ hD (ne_zero_of_coe_projDiv_coe_ne_infty hfin)).congr_of_eventuallyEq ?_
  filter_upwards [heq, eventuallyEq_affineChart_coe_projDiv_coe hD.continuousAt hfin]
    with x hx hx'
  rw [hx, hx']

omit [NormedAlgebra 𝕜 𝕜'] in
/-- **The affine reading of a cross ratio is `C^n` in its fourth point.** For fixed points `a`,
`b`, `c` of the projective line `OnePoint 𝕜'`, the map `ζ ↦ affineChart (crossRatio a b c ζ)` is
`C^n` over `𝕜'`, for every `n`, at each `ζ` at which the cross ratio is finite. -/
theorem contDiffAt_affineChart_crossRatio {a b c : OnePoint 𝕜'} {ζ : 𝕜'}
    (hfin : crossRatio a b c ζ ≠ ∞) :
    ContDiffAt 𝕜' n (fun ζ : 𝕜' ↦ affineChart (crossRatio a b c ζ)) ζ :=
  contMDiffAt_iff_contDiffAt.1 <|
    contMDiffAt_affineChart_crossRatio (𝕜 := 𝕜') (I := 𝓘(𝕜', 𝕜')) (a := fun _ ↦ a)
      (b := fun _ ↦ b) (c := fun _ ↦ c) (d := fun z : 𝕜' ↦ (z : OnePoint 𝕜')) hfin
      contMDiffAt_const contMDiffAt_const contMDiffAt_const
      (contMDiff_coe.of_le le_top).contMDiffAt

omit [NormedAlgebra 𝕜 𝕜'] in
/-- **The affine reading of a cross ratio is differentiable in its fourth point.** For fixed
points `a`, `b`, `c` of the projective line `OnePoint 𝕜'`, the map
`ζ ↦ affineChart (crossRatio a b c ζ)` is differentiable over `𝕜'` at each `ζ` at which the cross
ratio is finite; for `𝕜' = ℂ` it is holomorphic there. -/
theorem differentiableAt_affineChart_crossRatio {a b c : OnePoint 𝕜'} {ζ : 𝕜'}
    (hfin : crossRatio a b c ζ ≠ ∞) :
    DifferentiableAt 𝕜' (fun ζ : 𝕜' ↦ affineChart (crossRatio a b c ζ)) ζ :=
  (contDiffAt_affineChart_crossRatio (n := 1) hfin).differentiableAt one_ne_zero

end OnePoint

end
