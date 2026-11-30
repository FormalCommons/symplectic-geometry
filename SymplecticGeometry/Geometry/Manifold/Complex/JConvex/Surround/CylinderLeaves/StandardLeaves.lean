/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Crossing
import SymplecticGeometry.Order.Basic

/-!
# The cylinder leaves are standard high up

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u ≥ u_T`:
at every height `R ≥ 0` with `64 γ ^ 2 + u ≤ R ^ 2`, the crossing of the leaf `u` has ended, and
the leaf `ρ u R = smoothedMin w (ρ̂ u R) (q u R)` is the leaf over `R`, `ρ̂ u R = √(R ^ 2 - u) / 8`,
which is at least `γ`. The notation is that of `CylinderLeaves/Crossing.lean`.

The leaf `ψ u` is standard from the radius `γ` on, `ψ u r = √(64 r ^ 2 + u)`, so it reaches the
height `√(64 γ ^ 2 + u)` at `γ`:

* `SymplecticGeometry.leafOverR_eq_sqrt_of_sq_le` and `SymplecticGeometry.le_leafOverR_of_sq_le`:
  at such a height the leaf over `R` is `√(R ^ 2 - u) / 8`, which is at least `γ`
  (`SymplecticGeometry.le_sqrt_sub_div_of_sq_le`).
* `SymplecticGeometry.max_leafOverR_eq_sqrt_of_sq_le`: for `δ ≤ γ`, the clamped leaf
  `max δ (leafOverR ψ δ rₐ u₃' u)` is `√(R ^ 2 - u) / 8` there too.
* `SymplecticGeometry.max_leafOverR_eq_sqrt_of_le_of_lt`: in particular, for `u ≤ u₃'`, `u ≤ 0`
  and `ψ u` standard from `r₀ > δ` on, at every height `R > 8 r₀`.
* `SymplecticGeometry.apply_lt_of_sq_le`: such a height lies above `R_a u = ψ u rₐ`, for
  `rₐ < γ`, as `ψ u` increases. So the bounds on the leaf over `R` that hold past `R_a u`
  (`leafOverR_le`, `leafOverR_mem_Ioc_and_le_add_div`) apply there, and the values of the leaf
  below `R_a u` play no role.
* `SymplecticGeometry.sq_le_of_lt_apply_of_le_leafOverR`: conversely, past `R_a u` the leaf over
  `R` is at least `γ` only at such heights, by the intermediate value theorem on `[rₐ, γ]`.

Before the end of its crossing, and past `R_a u`, the leaf over `R` is below `γ`: in the first
case it is at most `R / 8 + r₀ + δ ≤ C_L / 8 + r₀ + δ = 7 r₀ + 13 δ` up to `R_x ≤ C_L`, and in
the second at most `3 δ` up to `R_a u + 23 δ / 20`. A height where it is at least `γ` is thus past
the crossing, and the steps *for good* (`smoothedMin_cylinderCurve_eq_of_div_le`,
`smoothedMin_cylinderCurve_eq_of_add_add_div_le`) give `ρ u R = ρ̂ u R` there:

* `SymplecticGeometry.div_le_of_le_apply` and
  `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_le_apply_of_mem_Icc`: the first case.
* `SymplecticGeometry.add_add_div_lt_of_le_apply` and
  `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_le_apply_of_le`: the second case.

As in `CylinderLeaves/Crossing.lean`, the curve `g` stands for the leaf over `R`, with the
bounds that it has there.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set

namespace SymplecticGeometry

/-! ### The leaf over `R` at the standard heights -/

section OverR

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' γ u R : ℝ}

/-- At a height `R` with `64 γ ^ 2 + u ≤ R ^ 2`, the standard leaf over `R`, `√(R ^ 2 - u) / 8`,
is at least `γ`. -/
theorem le_sqrt_sub_div_of_sq_le (h : 64 * γ ^ 2 + u ≤ R ^ 2) : γ ≤ √(R ^ 2 - u) / 8 := by
  have := Real.abs_le_sqrt (x := 8 * γ) (y := R ^ 2 - u) (by linarith)
  linarith [le_abs_self (8 * γ)]

/-- **The leaf over `R` is standard high up.** Let the leaf `ψ u` be an `i`-convex shape at every
radius above its corner (`δ` for `u ≤ u₃'`, `rₐ` beyond), and standard from a radius `γ` above
that corner on: `ψ u r = √(64 r ^ 2 + u)` for `γ ≤ r`. Then at every height `R ≥ 0` with
`64 γ ^ 2 + u ≤ R ^ 2`, the leaf over `R` is `√(R ^ 2 - u) / 8`. -/
theorem leafOverR_eq_sqrt_of_sq_le
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hγ : (if u ≤ u₃' then δ else rₐ) < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hR : 0 ≤ R) (h : 64 * γ ^ 2 + u ≤ R ^ 2) :
    leafOverR ψ δ rₐ u₃' u R = √(R ^ 2 - u) / 8 := by
  have hs : 0 ≤ R ^ 2 - u := by nlinarith
  have hr := le_sqrt_sub_div_of_sq_le h
  have hψ : ψ u (√(R ^ 2 - u) / 8) = R := by
    rw [hstd _ hr, div_pow, Real.sq_sqrt hs]
    ring_nf
    exact Real.sqrt_sq hR
  rw [← hψ, leafOverR_apply_apply hconv (hγ.trans_le hr), hψ]

/-- **The leaf over `R` is at least `γ` high up.** Under the hypotheses of
`leafOverR_eq_sqrt_of_sq_le`, `γ ≤ leafOverR ψ δ rₐ u₃' u R`. -/
theorem le_leafOverR_of_sq_le
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hγ : (if u ≤ u₃' then δ else rₐ) < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hR : 0 ≤ R) (h : 64 * γ ^ 2 + u ≤ R ^ 2) : γ ≤ leafOverR ψ δ rₐ u₃' u R := by
  rw [leafOverR_eq_sqrt_of_sq_le hconv hγ hstd hR h]
  exact le_sqrt_sub_div_of_sq_le h

/-- **The clamped leaf over `R` is standard high up.** Under the hypotheses of
`leafOverR_eq_sqrt_of_sq_le`, with `δ ≤ γ`, the clamped leaf `max δ (leafOverR ψ δ rₐ u₃' u)` is
`√(R ^ 2 - u) / 8` at every height `R ≥ 0` with `64 γ ^ 2 + u ≤ R ^ 2`. -/
theorem max_leafOverR_eq_sqrt_of_sq_le
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hγ : (if u ≤ u₃' then δ else rₐ) < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hδγ : δ ≤ γ) (hR : 0 ≤ R) (h : 64 * γ ^ 2 + u ≤ R ^ 2) :
    max δ (leafOverR ψ δ rₐ u₃' u R) = √(R ^ 2 - u) / 8 := by
  rw [leafOverR_eq_sqrt_of_sq_le hconv hγ hstd hR h]
  exact max_eq_right (hδγ.trans (le_sqrt_sub_div_of_sq_le h))

/-- **The clamped leaf over `R` is standard above `8 r₀`.** Let `u ≤ u₃'` and `u ≤ 0`, and let
`ψ u` be an `i`-convex shape at every radius above `δ ≥ 0` and standard from `r₀ > δ` on. Then
at every height `R > 8 r₀` the clamped leaf `max δ (leafOverR ψ δ rₐ u₃' u R)` is
`√(R ^ 2 - u) / 8`. -/
theorem max_leafOverR_eq_sqrt_of_le_of_lt {r₀ : ℝ} (hδ : 0 ≤ δ) (hr₀ : δ < r₀) (hu : u ≤ u₃')
    (hu0 : u ≤ 0) (hR : 8 * r₀ < R) (hconv : ∀ r', δ < r' → IsConvexShapeAt (ψ u) r')
    (hstd : ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u)) :
    max δ (leafOverR ψ δ rₐ u₃' u R) = √(R ^ 2 - u) / 8 := by
  have hcor : (if u ≤ u₃' then δ else rₐ) = δ := by simp only [hu, ↓reduceIte]
  exact max_leafOverR_eq_sqrt_of_sq_le (γ := r₀) (fun r' hr' ↦ hconv r' (by rwa [hcor] at hr'))
    (by rwa [hcor]) hstd hr₀.le (by linarith) (by nlinarith)

/-- **The standard heights lie above `R_a u`.** Let the leaf `ψ u` be continuous on `[rₐ, ∞)` and
an `i`-convex shape at every radius above `rₐ`, let `rₐ < γ` and `ψ u γ = √(64 γ ^ 2 + u)`. Then
every height `R ≥ 0` with `64 γ ^ 2 + u ≤ R ^ 2` lies above `ψ u rₐ`. -/
theorem apply_lt_of_sq_le (hc : ContinuousOn (ψ u) (Ici rₐ))
    (hconv : ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r') (hrₐ : rₐ < γ)
    (hstd : ψ u γ = √(64 * γ ^ 2 + u)) (hR : 0 ≤ R) (h : 64 * γ ^ 2 + u ≤ R ^ 2) :
    ψ u rₐ < R := by
  calc ψ u rₐ < ψ u γ :=
        strictMonoOn_Ici_of_isConvexShapeAt hc hconv (mem_Ici.2 le_rfl) (mem_Ici.2 hrₐ.le) hrₐ
    _ = √(64 * γ ^ 2 + u) := hstd
    _ ≤ R := Real.sqrt_le_iff.2 ⟨hR, h⟩

/-- **Past `R_a u`, the leaf over `R` reaches `γ` only at the standard heights.** Let the leaf
`ψ u` be continuous on `[rₐ, ∞)`, an `i`-convex shape at every radius above its corner (`δ` for
`u ≤ u₃'`, `rₐ` beyond), with `δ ≤ rₐ < γ` and `ψ u γ = √(64 γ ^ 2 + u)`. At a height
`R > ψ u rₐ` where the leaf over `R` is at least `γ`, `64 γ ^ 2 + u ≤ R ^ 2`. -/
theorem sq_le_of_lt_apply_of_le_leafOverR (hδ : δ ≤ rₐ) (hc : ContinuousOn (ψ u) (Ici rₐ))
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hrₐ : rₐ < γ) (hstd : ψ u γ = √(64 * γ ^ 2 + u)) (hR : ψ u rₐ < R)
    (hγ : γ ≤ leafOverR ψ δ rₐ u₃' u R) : 64 * γ ^ 2 + u ≤ R ^ 2 := by
  have hcor : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  by_contra! h
  -- Then `R < ψ u γ`, so `R = ψ u r` for some `r ∈ (rₐ, γ)`, and the leaf over `R` is `r`.
  have hRγ : R < ψ u γ := hstd ▸ Real.lt_sqrt_of_sq_lt h
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo hrₐ.le (hc.mono Icc_subset_Ici_self) ⟨hR, hRγ⟩
  rw [leafOverR_apply_apply hconv (hcor.trans_lt hr.1)] at hγ
  linarith [hr.2]

end OverR

/-! ### The leaves at the standard heights -/

variable {r₀ δ a w_R : ℝ}

/-- **The crossing has ended where `g ≥ γ`, first case.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`,
`w_R ≤ δ / 100`, `R_p ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, `8 r₀ < γ` and `104 δ < γ`, let
`g R ≤ R / 8 + r₀ + δ` and `γ ≤ g R`. Then `R` lies past
`R_x = (7 / 4 (R_p + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`: before it, as `R_x ≤ 48 (r₀ + 2 δ)`,
the bound gives `g R < 7 r₀ + 13 δ < γ`. -/
theorem div_le_of_le_apply {R_p γ R : ℝ} {g : ℝ → ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100) (hR_p : R_p ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hgR : g R ≤ R / 8 + r₀ + δ) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ) (hγ : γ ≤ g R) :
    (7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ≤ R := by
  by_contra! h
  linarith [(div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p).2]

/-- **The leaf where `g ≥ γ`, first case.** Under the hypotheses of
`smoothedMin_cylinderCurve_eq_of_div_le` but the one on `R`, let `8 r₀ < γ`, `104 δ < γ`,
`g R ≤ R / 8 + r₀ + δ` and `γ ≤ g R`. Then `R ≥ R_x`, and the leaf
`R ↦ smoothedMin w (g R) (q u R)` is `g` at `R`. For the leaf over `R` of a leaf `u ≥ u_T`, the
last two hold at every height `R ≥ 0` with `64 γ ^ 2 + u ≤ R ^ 2` (`leafOverR_le`, which applies
by `apply_lt_of_sq_le`, and `le_leafOverR_of_sq_le`). -/
theorem smoothedMin_cylinderCurve_eq_of_le_apply_of_mem_Icc {w_Q w γ : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) (hw : 0 < w)
    (hw_Qw : w_Q ≤ w) (hwδ : 2 * w ≤ δ)
    (hg : ContinuousOn g (Ici ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hg' : DifferentiableOn ℝ g (Ioi ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hdg : ∀ R, (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) < R → deriv g R ≤ 7 / 4)
    (hgR : ∀ R, (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ≤ R →
      g R ≤ R / 8 + r₀ + δ)
    (hgR₀ : g R ≤ R / 8 + r₀ + δ) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ) (hγ : γ ≤ g R) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = g R := by
  simpa only [cylinderProfile_def] using
    smoothedMin_cylinderCurve_eq_of_div_le hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hSd hS0
      hQ hQ0 hRs hV hc hw hw_Qw hwδ hg hg' hdg hgR
      (div_le_of_le_apply hr₀ ha₀ ha hw_R hR_p hgR₀ hγr₀ hγδ hγ)

/-- **The crossing has ended where `g ≥ γ`, second case.** Let `g ≤ 3 δ` on
`(R_p + a, R_p + a + 23 δ / 20]`, let `3 δ < γ`, `R_p + a < R` and `γ ≤ g R`. Then
`R_p + a + 23 δ / 20 < R`. In the second case `R_p u + a = R_a u`, and the leaf over `R` stays in
`(5 δ / 4, 3 δ]` on that interval (`leafOverR_mem_Ioc_and_le_add_div`). -/
theorem add_add_div_lt_of_le_apply {R_p γ R : ℝ} {g : ℝ → ℝ}
    (hg3 : ∀ R' ∈ Ioc (R_p + a) (R_p + a + 23 * δ / 20), g R' ≤ 3 * δ) (hγδ : 3 * δ < γ)
    (hR : R_p + a < R) (hγ : γ ≤ g R) : R_p + a + 23 * δ / 20 < R := by
  by_contra! h
  linarith [hg3 R ⟨hR, h⟩]

/-- **The leaf where `g ≥ γ`, second case.** Under the hypotheses of
`smoothedMin_cylinderCurve_eq_of_add_add_div_le` but the one on `R`, let `g ≤ 3 δ` on
`(R_p u + a, R_p u + a + 23 δ / 20]`, let `3 δ < γ`, `R_p u + a < R` and `γ ≤ g R`. Then the leaf
`R ↦ smoothedMin w (g R) (q u R)` is `g` at `R`. For the leaf over `R` of a leaf `u ≥ u_T`, where
`R_p u + a = R_a u`, the last two hold at every height `R ≥ 0` with `64 γ ^ 2 + u ≤ R ^ 2`
(`apply_lt_of_sq_le`, `le_leafOverR_of_sq_le`). -/
theorem smoothedMin_cylinderCurve_eq_of_le_apply_of_le {w_Q w M₀ R₃ γ : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u)
    (hPa : 3 * δ / 5 ≤ P a) (hw : 0 < w) (hw_Qw : w_Q ≤ w) (hwδ : w ≤ δ / 16)
    (hR₃ : R_s u + δ / 5 ≤ R₃) (hg : ContinuousOn g (Ici (R_p u + a + 23 * δ / 20)))
    (hg' : DifferentiableOn ℝ g (Ioi (R_p u + a + 23 * δ / 20)))
    (hdg : ∀ R ∈ Ioo (R_p u + a + 23 * δ / 20) R₃, deriv g R ≤ 7 / 4)
    (hdg' : ∀ R, R_p u + a + 23 * δ / 20 < R → R₃ ≤ R → deriv g R ≤ M₀)
    (hy : g (R_p u + a + 23 * δ / 20) ≤ 5 * δ / 4 + 15 / 14 * (23 * δ / 20))
    (hgR : ∀ R, R_p u + a + 23 * δ / 20 ≤ R → g R ≤ R / 8 + r₀ + δ)
    (hg3 : ∀ R' ∈ Ioc (R_p u + a) (R_p u + a + 23 * δ / 20), g R' ≤ 3 * δ) (hγδ : 3 * δ < γ)
    (hR : R_p u + a < R) (hγ : γ ≤ g R) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = g R := by
  simpa only [cylinderProfile_def] using
    smoothedMin_cylinderCurve_eq_of_add_add_div_le hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hSd
      hS0 hS' hQ hQ0 hRs hV hc hPa hw hw_Qw hwδ hR₃ hg hg' hdg hdg' hy hgR
      (add_add_div_lt_of_le_apply hg3 hγδ hR hγ).le

end SymplecticGeometry

end
