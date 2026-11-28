/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition

import SymplecticGeometry.Algebra.BigOperators.Module
import SymplecticGeometry.Algebra.Order.Floor.Semiring
import SymplecticGeometry.Analysis.Calculus.BumpFunction.SmoothApprox
import SymplecticGeometry.Analysis.Calculus.Deriv.Rectangle
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax
/-!
# Weakly increasing chains of `i`-convex shapes

This file builds a family of `i`-convex shapes `R = C ℓ r`, smooth on `ℝ²` and weakly increasing
in `ℓ`, that follows a given family `χ` of shapes, which may be only `C²` in `r`. It is a step
towards a smooth family that is strictly increasing in `ℓ`. The first piece is one step of the
chain:

* `SymplecticGeometry.smoothedMaxPath δ η M A`: the path
  `σ ↦ (r ↦ smoothedMax δ (M r) (A r - (1 - ρ σ) η))`, `ρ = TauCeti.collaredSmoothTransition`,
  from the smoothed maximum of `M` and `A - η` (up to `σ = 1 / 4`,
  `SymplecticGeometry.smoothedMaxPath_of_le`) to that of `M` and `A` (from `σ = 3 / 4`,
  `SymplecticGeometry.smoothedMaxPath_of_ge`). It is smooth in `(σ, r)`
  (`SymplecticGeometry.contDiff_smoothedMaxPath`) and, for `η ≥ 0`, monotone in `σ`
  (`SymplecticGeometry.monotone_smoothedMaxPath`, so `Monotone.deriv_nonneg` makes its
  `σ`-derivative nonnegative), since `smoothedMax` is monotone in its second
  argument and `ρ` is monotone (`TauCeti.monotone_collaredSmoothTransition`). It consists of
  `i`-convex shapes where `M` and `A - η` are and `δ (M' + A') ≤ 2 r`
  (`SymplecticGeometry.isConvexShapeAt_smoothedMaxPath`, from
  `SymplecticGeometry.isConvexShapeAt_smoothedMax`), with margins at least the smaller of those
  of `M` and of `A - η` (`SymplecticGeometry.min_le_deriv_smoothedMaxPath_div_sub_one_div`,
  `SymplecticGeometry.min_le_iteratedDeriv_two_smoothedMaxPath_add_pow_three_div_sub_one_div`).
  Each shape of the path is the smoothed maximum of `M` and some `A - c` with `c ∈ [0, η]`
  (`SymplecticGeometry.exists_mem_Icc_smoothedMaxPath_eq`). The margins of `A - η` are those of
  `A` less `η / (A (A - η))` (`SymplecticGeometry.deriv_sub_const_div_sub_one_div_sub_const`),
  which lets a caller choose `η` from a margin of `A`.

These paths, between consecutive members `M i` and `M (i + 1)` of the chain of smoothed maxima
`M = SymplecticGeometry.smoothedMaxChain δ A`, string together into one family:

* `SymplecticGeometry.shapeChain δ η a h A N`: on the mesh `a + i h`, `i ≤ N`, the sum of `M 0`
  and, for each `i < N`, the increment of the `i`-th path at the parameter `(ℓ - a - i h) / h`
  over its value at `0`. Written as a sum rather than glued piece by piece, it is smooth on all of
  `ℝ²` (`SymplecticGeometry.contDiff_shapeChain`), monotone in `ℓ` for `h > 0` and `η ≥ 0`
  (`SymplecticGeometry.monotone_shapeChain`), `A 0` up to `ℓ = a + h / 4`
  (`SymplecticGeometry.shapeChain_of_le`) and constant in `ℓ` from `ℓ = a + (N - 1 / 4) h` on
  (`SymplecticGeometry.shapeChain_eq_of_ge`), so constant in `ℓ` near `a` and near `a + N h`
  (`SymplecticGeometry.eventually_shapeChain_eq_left`,
  `SymplecticGeometry.eventually_shapeChain_eq_right`). Where the joints match,
  `A (i + 1) - η + δ ≤ M i` for `i < N`, the sum telescopes: between `a + j h` and
  `a + (j + 1) h` it is the `j`-th path (`SymplecticGeometry.shapeChain_eq_smoothedMaxPath`), and
  from `a + N h` on it is `M N` (`SymplecticGeometry.shapeChain_eq_smoothedMaxChain`), also as
  germs along a filter on which the joints eventually match
  (`SymplecticGeometry.shapeChain_eventuallyEq_smoothedMaxPath`,
  `SymplecticGeometry.shapeChain_eventuallyEq_smoothedMaxChain`); for continuous `A i`, the
  joints match near `r` once they match strictly at `r`
  (`SymplecticGeometry.eventually_forall_sub_add_le_smoothedMaxChain`). Where the joints match,
  the member at `ℓ ≥ a + j h` lies above `M j`
  (`SymplecticGeometry.smoothedMaxChain_le_shapeChain`), and, where they match near `r`, the
  member at `ℓ ∈ [a + j h, a + (j + 1) h]` has slope at `r` at least that of some `A i`,
  `i ≤ j + 1` (`SymplecticGeometry.exists_deriv_le_deriv_shapeChain`), since a smoothed
  maximum lies above its arguments and has slope at least the smaller of theirs. Its members are
  then
  `i`-convex shapes at each `r` where the joints match nearby, the `A i` are `C²` at `r` and
  `i`-convex shapes there with `deriv (A i) r ≤ G` and `δ G ≤ r`, and the `A (i + 1) - η` are
  `i`-convex shapes at `r` (`SymplecticGeometry.isConvexShapeAt_shapeChain`): `A 0` before the
  mesh, `M N` after it, and a path between smoothed maxima on each of its intervals. Where moreover
  `A 0, …, A j` climb by `δ` near `r`, so that `M j = A j` there, a member on the `j`-th interval
  is the smoothed maximum of `A j` and some `A (j + 1) - c`, `c ∈ [0, η]`, near `r`; its value and
  first two derivatives at `r` are then within the farther of those of `A j` and `A (j + 1)` of
  any given values, up to `η + δ / 2` and a curvature term of order `1 / δ`
  (`SymplecticGeometry.abs_iteratedDeriv_shapeChain_sub_le`, from
  `SymplecticGeometry.abs_iteratedDeriv_two_smoothedMax_sub_le` and its analogues). On a mesh
  `a + i h` of `[a, b]` with `h ≤ ε`, the last two bounds give lower bounds for the member at
  `ℓ ∈ [a, b]` in terms of a family `χ` whose members at the mesh points the `A i` follow within
  `θ`: in value, by `χ ℓ' - θ - ε₀` for `ℓ' ≤ ℓ - h` where `χ` varies by less than `ε₀` over a
  step (`SymplecticGeometry.sub_le_shapeChain_of_mem_Icc_sub`), and in slope, by that of some
  `χ ℓ'`, `ℓ' ≤ ℓ + h`, less `θ` (`SymplecticGeometry.exists_sub_le_deriv_shapeChain`).

The members `A i` of such a chain are smooth stand-ins for members `χ ℓ` of a family that is only
`C²` away from an open set where it is smooth:

* `SymplecticGeometry.exists_contDiff_abs_iteratedDeriv_sub_lt_of_mem_Icc`: a smooth `g` within
  `θ` of `χ ℓ` in value and two derivatives on `[r₁, r₂]`, equal to `χ ℓ` near the band
  `[r₃, r₂]`, and equal to `χ a` near all of `[r₁, r₂]` when `ℓ = a`. It applies
  `ContDiffOn.exists_contDiff_abs_iteratedDeriv_sub_lt_of_contDiffAt` to the slice of the open
  set at `ℓ`.

Together they give the chain itself:

* `SymplecticGeometry.exists_shapeChain_of_deriv_pos`: the part of the construction that does
  not depend on which convexity criterion the members satisfy. For a family `χ`, `C²` on
  `[a, b] × [r₁, r₂]` and smooth near the band `[a, b] × [r₃, r₂]` with `∂χ/∂ℓ > 0` on it, and a
  property `P` that holds near each `χ ℓ` in value and two derivatives, it gives the
  `shapeChain` of smooth stand-ins `A i` of `χ (a + i h)` on a mesh of size
  `h = (b - a) / N` with width `δ = c h`, constant in `ℓ` near `a` and `b` with value `χ a` at
  `a`, with its last member at most `ε` above the members of `χ` and less than `ε` below `χ b`,
  and within `τ` of `χ` in value and two `r`-derivatives on the band; it bounds the member at
  `ℓ` from below: in value by `χ ℓ' - ε` for `ℓ' ≤ ℓ - ε`, and in slope by that of some
  `χ ℓ'`, `ℓ' ≤ ℓ + ε`, less `ε`; and it gives what the
  convexity of the members needs: the joints match, the `A i` and the `A i - η` satisfy `P`,
  their slopes are bounded by `G` with `δ G ≤ r₁`, and they are close to the members of `χ`.
  The chain on a given mesh, once the constants are chosen, is
  `SymplecticGeometry.exists_shapeChain_of_mesh`. First the margin `η₁` of `P` fixes the
  lowering `η` and the error of the stand-ins, so that the joints match and the stand-ins and
  their lowerings satisfy `P`
  (`SymplecticGeometry.sub_add_lt_and_forall_of_abs_iteratedDeriv_sub_lt`), then `c` is taken
  below the rate of increase of `χ` on the band
  (`IsCompact.exists_pos_mul_sub_le_sub_of_deriv_pos`), and last `h` small by uniform continuity
  in `ℓ` (`IsCompact.exists_pos_abs_iteratedDeriv_sub_lt_of_continuousOn`) and against the
  Lipschitz constant of `∂χ/∂r` in `ℓ` (`IsCompact.exists_abs_deriv_sub_le_mul`), which makes
  the curvature term of `SymplecticGeometry.abs_iteratedDeriv_shapeChain_sub_le` of order
  `h / c`. The mesh comes from `SymplecticGeometry.exists_mesh_Icc`, and the mesh cell of a
  point of `[a, b]` from `SymplecticGeometry.exists_lt_mem_Icc_add_mul`; the estimate on the band
  is `SymplecticGeometry.abs_iteratedDeriv_shapeChain_sub_lt_of_mem_band`.
* `SymplecticGeometry.exists_monotone_shapeChain`: for a family `χ` of `i`-convex shapes, the
  above with `P` the margin of stability of the shapes (step 1 of the design,
  `SymplecticGeometry.exists_forall_isConvexShapeAt_of_abs_sub_lt`); the members of the chain
  are then `i`-convex shapes by `SymplecticGeometry.isConvexShapeAt_shapeChain`, and it is
  weakly increasing in `ℓ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 and Corollary 4.29.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Set Filter Topology Complex TauCeti
open scoped ContDiff Manifold

variable {χ : ℝ → ℝ → ℝ} {r₁ r₂ : ℝ}

/-! ### The path between consecutive smoothed maxima -/

/-- The **path between consecutive smoothed maxima**: for `σ` from `0` to `1`, the shape
`r ↦ smoothedMax δ (M r) (A r - (1 - ρ σ) η)`, where `ρ = collaredSmoothTransition`. It runs
from the smoothed maximum of `M` and `A - η` to that of `M` and `A`, and is constant in `σ` near
both ends. -/
def smoothedMaxPath (δ η : ℝ) (M A : ℝ → ℝ) (σ r : ℝ) : ℝ :=
  smoothedMax δ (M r) (A r - (1 - collaredSmoothTransition σ) * η)

theorem smoothedMaxPath_def (δ η : ℝ) (M A : ℝ → ℝ) (σ r : ℝ) :
    smoothedMaxPath δ η M A σ r =
      smoothedMax δ (M r) (A r - (1 - collaredSmoothTransition σ) * η) :=
  (rfl)

variable {δ η σ r : ℝ} {M A : ℝ → ℝ}

/-- The path between smoothed maxima of `Cⁿ` functions is `Cⁿ` in `(σ, r)`. -/
theorem contDiff_smoothedMaxPath {n : ℕ∞} (hM : ContDiff ℝ n M) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (Function.uncurry (smoothedMaxPath δ η M A)) := by
  have hρ : ContDiff ℝ n collaredSmoothTransition :=
    contDiff_collaredSmoothTransition (WithTop.coe_le_coe.2 le_top)
  have h : ContDiff ℝ n fun x : ℝ × ℝ ↦
      smoothedMax δ (M x.2) (A x.2 - (1 - collaredSmoothTransition x.1) * η) :=
    (contDiff_smoothedMax δ).comp ((hM.comp contDiff_snd).prodMk ((hA.comp contDiff_snd).sub
      ((contDiff_const.sub (hρ.comp contDiff_fst)).mul contDiff_const)))
  convert h using 1
  funext ⟨σ, r⟩
  rw [Function.uncurry_apply_pair, smoothedMaxPath_def]

/-- Up to `σ = 1 / 4`, the path is the smoothed maximum of `M` and `A - η`. -/
theorem smoothedMaxPath_of_le (hσ : σ ≤ 1 / 4) :
    smoothedMaxPath δ η M A σ = fun r ↦ smoothedMax δ (M r) (A r - η) := by
  funext r
  rw [smoothedMaxPath_def, collaredSmoothTransition_eq_zero_of_le hσ, sub_zero, one_mul]

/-- From `σ = 3 / 4` on, the path is the smoothed maximum of `M` and `A`. -/
theorem smoothedMaxPath_of_ge (hσ : 3 / 4 ≤ σ) :
    smoothedMaxPath δ η M A σ = fun r ↦ smoothedMax δ (M r) (A r) := by
  funext r
  rw [smoothedMaxPath_def, collaredSmoothTransition_eq_one_of_ge hσ, sub_self, zero_mul,
    sub_zero]

/-- From `σ = 3 / 4` on, the path from the `i`-th member of the chain of smoothed maxima towards
`A (i + 1)` is the `(i + 1)`-st member. -/
theorem smoothedMaxPath_smoothedMaxChain_of_ge {A : ℕ → ℝ → ℝ} {i : ℕ} (hσ : 3 / 4 ≤ σ) :
    smoothedMaxPath δ η (smoothedMaxChain δ A i) (A (i + 1)) σ = smoothedMaxChain δ A (i + 1) := by
  rw [smoothedMaxPath_of_ge hσ, smoothedMaxChain_succ]

/-- Up to `σ = 1 / 4`, the path is `M` wherever `A - η` lies at least `δ` below `M`. -/
theorem smoothedMaxPath_eq_left (hδ : 0 < δ) (hσ : σ ≤ 1 / 4) (h : A r - η + δ ≤ M r) :
    smoothedMaxPath δ η M A σ r = M r := by
  rw [smoothedMaxPath_of_le hσ]
  exact smoothedMax_eq_left hδ h

/-- For `η ≥ 0`, the path is monotone in `σ` at each `r`. -/
theorem monotone_smoothedMaxPath (hη : 0 ≤ η) (r : ℝ) :
    Monotone fun σ ↦ smoothedMaxPath δ η M A σ r := fun σ σ' hσ ↦ by
  simp only [smoothedMaxPath_def]
  refine monotone_smoothedMax_right δ (M r) ?_
  have := monotone_collaredSmoothTransition hσ
  nlinarith

/-- For `η ≥ 0`, the shape of the path at `σ` is the smoothed maximum of `M` and `A - c` for some
`c ∈ [0, η]`, namely `c = (1 - collaredSmoothTransition σ) * η`. -/
theorem exists_mem_Icc_smoothedMaxPath_eq (hη : 0 ≤ η) (σ : ℝ) :
    ∃ c ∈ Icc 0 η, smoothedMaxPath δ η M A σ = fun r ↦ smoothedMax δ (M r) (A r - c) :=
  ⟨_, one_sub_collaredSmoothTransition_mul_mem_Icc hη σ,
    funext fun r ↦ smoothedMaxPath_def δ η M A σ r⟩

/-- For `η ≥ 0`, the path consists of `i`-convex shapes at `r` if `M` and `A` are `C²` at `r`,
`M` and `A - η` are `i`-convex shapes at `r`, and `δ (M' r + A' r) ≤ 2 r`. -/
theorem isConvexShapeAt_smoothedMaxPath (hδ : 0 < δ) (hη : 0 ≤ η) (hM : ContDiffAt ℝ 2 M r)
    (hA : ContDiffAt ℝ 2 A r) (hcM : IsConvexShapeAt M r)
    (hcA : IsConvexShapeAt (fun r ↦ A r - η) r)
    (hδr : δ * (deriv M r + deriv A r) ≤ 2 * r) (σ : ℝ) :
    IsConvexShapeAt (smoothedMaxPath δ η M A σ) r := by
  obtain ⟨c, hc, he⟩ := exists_mem_Icc_smoothedMaxPath_eq (δ := δ) (M := M) (A := A) hη σ
  rw [he]
  have hAc : IsConvexShapeAt (fun r ↦ A r - c) r := by
    convert hcA.add_const (c := η - c) (by linarith [hc.2]) using 2
    ring
  exact isConvexShapeAt_smoothedMax hM (hA.sub contDiffAt_const) hδ hcM hAc
    (by rwa [deriv_sub_const])

/-- **The path keeps the smaller margin in (4.3).** For `δ > 0`, `0 ≤ η < A r`, `M r > 0` and
`M`, `A` differentiable at `r`, the margin `χ' / r - 1 / χ` of each shape `χ` of the path at `r`
is at least the smaller of those of `M` and of `A - η`. The latter is that of `A` less
`η / (A r (A r - η))` (`deriv_sub_const_div_sub_one_div_sub_const`). -/
theorem min_le_deriv_smoothedMaxPath_div_sub_one_div (hδ : 0 < δ) (hη : 0 ≤ η)
    (hηA : η < A r) (hM₀ : 0 < M r) (hMd : DifferentiableAt ℝ M r)
    (hAd : DifferentiableAt ℝ A r) (σ : ℝ) :
    min (deriv M r / r - 1 / M r) (deriv A r / r - 1 / (A r - η)) ≤
      deriv (smoothedMaxPath δ η M A σ) r / r - 1 / smoothedMaxPath δ η M A σ r := by
  obtain ⟨c, ⟨-, hcη⟩, he⟩ := exists_mem_Icc_smoothedMaxPath_eq (δ := δ) (M := M) (A := A) hη σ
  have hAc : 0 < A r - c := by linarith
  have h := min_le_deriv_smoothedMax_div_sub_one_div hMd (hAd.sub_const c) hδ hM₀ hAc
  rw [deriv_sub_const] at h
  have hb : 1 / (A r - c) ≤ 1 / (A r - η) := one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [he]
  exact (min_le_min_left _ (by linarith)).trans h

/-- **The path keeps the smaller margin in the case `σ = r` of (4.4).** For `δ > 0`, `r > 0`,
`0 ≤ η < A r`, `M r > 0`, `M` and `A` of class `C²` at `r` with `M' r, A' r ≥ 0` and
`δ (M' r + A' r) ≤ 2 r`, the margin `χ'' + χ'³ / r - 1 / χ` of each shape `χ` of the path at
`r` is at least the smaller of those of `M` and of `A - η`. The latter is that of `A` less
`η / (A r (A r - η))` (`iteratedDeriv_two_sub_const_add_pow_three_div_sub_one_div_sub_const`). -/
theorem min_le_iteratedDeriv_two_smoothedMaxPath_add_pow_three_div_sub_one_div (hδ : 0 < δ)
    (hr : 0 < r) (hη : 0 ≤ η) (hηA : η < A r) (hM₀ : 0 < M r) (hM : ContDiffAt ℝ 2 M r)
    (hA : ContDiffAt ℝ 2 A r) (hMd : 0 ≤ deriv M r) (hAd : 0 ≤ deriv A r)
    (hδr : δ * (deriv M r + deriv A r) ≤ 2 * r) (σ : ℝ) :
    min (iteratedDeriv 2 M r + deriv M r ^ 3 / r - 1 / M r)
        (iteratedDeriv 2 A r + deriv A r ^ 3 / r - 1 / (A r - η)) ≤
      iteratedDeriv 2 (smoothedMaxPath δ η M A σ) r +
        deriv (smoothedMaxPath δ η M A σ) r ^ 3 / r - 1 / smoothedMaxPath δ η M A σ r := by
  obtain ⟨c, ⟨-, hcη⟩, he⟩ := exists_mem_Icc_smoothedMaxPath_eq (δ := δ) (M := M) (A := A) hη σ
  have hAc : 0 < A r - c := by linarith
  have h := min_le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div hM
    (hA.sub contDiffAt_const) hδ hr hM₀ hAc hMd (by rwa [deriv_sub_const])
    (by rwa [deriv_sub_const])
  rw [deriv_sub_const, iteratedDeriv_sub_const two_pos] at h
  have hb : 1 / (A r - c) ≤ 1 / (A r - η) := one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [he]
  exact (min_le_min_left _ (by linarith)).trans h

/-! ### A chain of paths between smoothed maxima -/

section shapeChain

variable {a h ℓ ℓ' : ℝ} {A : ℕ → ℝ → ℝ} {N : ℕ}

/-- The **chain of paths between smoothed maxima** on the mesh `a + i h`, `i ≤ N`: the family
`(ℓ, r) ↦ shapeChain δ η a h A N ℓ r`, starting from `smoothedMaxChain δ A 0 = A 0`, that adds for
each `i < N` the increment of the path `smoothedMaxPath δ η (M i) (A (i + 1))` at the parameter
`(ℓ - a - i h) / h` over its value at the start, where `M = smoothedMaxChain δ A`. For `h > 0`,
each increment vanishes up to `ℓ = a + (i + 1 / 4) h` and is constant in `ℓ` from
`ℓ = a + (i + 3 / 4) h` on, and where the joints match the family runs along the path from `M j`
to `M (j + 1)` while `ℓ` runs from `a + j h` to `a + (j + 1) h`
(`shapeChain_eq_smoothedMaxPath`). -/
def shapeChain (δ η a h : ℝ) (A : ℕ → ℝ → ℝ) (N : ℕ) (ℓ r : ℝ) : ℝ :=
  smoothedMaxChain δ A 0 r + ∑ i ∈ Finset.range N,
    (smoothedMaxPath δ η (smoothedMaxChain δ A i) (A (i + 1)) ((ℓ - a - i * h) / h) r -
      smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r - η))

theorem shapeChain_def (δ η a h : ℝ) (A : ℕ → ℝ → ℝ) (N : ℕ) (ℓ r : ℝ) :
    shapeChain δ η a h A N ℓ r = smoothedMaxChain δ A 0 r + ∑ i ∈ Finset.range N,
      (smoothedMaxPath δ η (smoothedMaxChain δ A i) (A (i + 1)) ((ℓ - a - i * h) / h) r -
        smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r - η)) :=
  (rfl)

/-- The chain of paths between smoothed maxima of `Cⁿ` functions is `Cⁿ` in `(ℓ, r)`. -/
theorem contDiff_shapeChain {n : ℕ∞} (hA : ∀ i ≤ N, ContDiff ℝ n (A i)) :
    ContDiff ℝ n (Function.uncurry (shapeChain δ η a h A N)) := by
  have hM {i : ℕ} (hi : i ≤ N) : ContDiff ℝ n (smoothedMaxChain δ A i) :=
    contDiff_smoothedMaxChain δ fun j hj ↦ hA j (hj.trans hi)
  have hσ (i : ℕ) : ContDiff ℝ n fun x : ℝ × ℝ ↦ ((x.1 - a - i * h) / h, x.2) :=
    (((contDiff_fst.sub contDiff_const).sub contDiff_const).div_const h).prodMk contDiff_snd
  have key : ContDiff ℝ n fun x : ℝ × ℝ ↦ smoothedMaxChain δ A 0 x.2 + ∑ i ∈ Finset.range N,
      (Function.uncurry (smoothedMaxPath δ η (smoothedMaxChain δ A i) (A (i + 1)))
          ((x.1 - a - i * h) / h, x.2) -
        smoothedMax δ (smoothedMaxChain δ A i x.2) (A (i + 1) x.2 - η)) :=
    ((hM (Nat.zero_le N)).comp contDiff_snd).add (ContDiff.sum fun i hi ↦ by
      have hi : i < N := Finset.mem_range.1 hi
      exact ((contDiff_smoothedMaxPath (hM hi.le) (hA (i + 1) hi)).comp (hσ i)).sub
        ((contDiff_smoothedMax δ).comp (((hM hi.le).comp contDiff_snd).prodMk
          (((hA (i + 1) hi).comp contDiff_snd).sub contDiff_const))))
  convert key using 1
  funext ⟨ℓ, r⟩
  simp only [Function.uncurry_apply_pair, shapeChain_def]

/-- For `h > 0` and `η ≥ 0`, the chain of paths between smoothed maxima is monotone in `ℓ` at each
`r`; so its `ℓ`-derivative is nonnegative (`Monotone.deriv_nonneg`). -/
theorem monotone_shapeChain (hh : 0 < h) (hη : 0 ≤ η) (r : ℝ) :
    Monotone fun ℓ ↦ shapeChain δ η a h A N ℓ r := fun ℓ ℓ' hℓ ↦ by
  simp only [shapeChain_def]
  gcongr with i
  exact monotone_smoothedMaxPath hη r (div_le_div_of_nonneg_right
    (sub_le_sub_right (sub_le_sub_right hℓ a) _) hh.le)

/-- For `h > 0`, the chain of paths between smoothed maxima is `A 0` up to `ℓ = a + h / 4`. -/
theorem shapeChain_of_le (hh : 0 < h) (hℓ : ℓ ≤ a + h / 4) :
    shapeChain δ η a h A N ℓ = A 0 := by
  funext r
  rw [shapeChain_def, smoothedMaxChain_zero, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := mul_nonneg i.cast_nonneg hh.le
  rw [smoothedMaxPath_of_le ((div_le_iff₀ hh).2 (by linarith)), sub_self]

/-- For `h > 0`, the chain of paths between smoothed maxima does not depend on `ℓ` from
`ℓ = a + (N - 1 / 4) h` on. -/
theorem shapeChain_eq_of_ge (hh : 0 < h) (hℓ : a + (N - 1 / 4) * h ≤ ℓ)
    (hℓ' : a + (N - 1 / 4) * h ≤ ℓ') :
    shapeChain δ η a h A N ℓ = shapeChain δ η a h A N ℓ' := by
  funext r
  simp only [shapeChain_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
  have hle : a + (i + 3 / 4) * h ≤ a + (N - 1 / 4) * h := by nlinarith
  rw [smoothedMaxPath_smoothedMaxChain_of_ge ((le_div_iff₀ hh).2 (by linarith)),
    smoothedMaxPath_smoothedMaxChain_of_ge ((le_div_iff₀ hh).2 (by linarith))]

/-- For `h > 0`, the chain of paths between smoothed maxima does not depend on `ℓ` near
`ℓ = a`. -/
theorem eventually_shapeChain_eq_left (hh : 0 < h) :
    ∀ᶠ ℓ in 𝓝 a, shapeChain δ η a h A N ℓ = shapeChain δ η a h A N a := by
  filter_upwards [Iio_mem_nhds (by linarith : a < a + h / 4)] with ℓ hℓ
  rw [shapeChain_of_le hh hℓ.le, shapeChain_of_le hh (by linarith)]

/-- For `h > 0`, the chain of paths between smoothed maxima does not depend on `ℓ` near the end
`ℓ = a + N h` of the mesh. -/
theorem eventually_shapeChain_eq_right (hh : 0 < h) :
    ∀ᶠ ℓ in 𝓝 (a + N * h), shapeChain δ η a h A N ℓ = shapeChain δ η a h A N (a + N * h) := by
  filter_upwards [Ioi_mem_nhds (by linarith : a + (N - 1 / 4) * h < a + N * h)] with ℓ hℓ
  exact shapeChain_eq_of_ge hh hℓ.le (by linarith)

/-- **The local form of the chain of paths.** For `δ > 0` and `h > 0`, at an `r` where the joints
match, `A (i + 1) r - η + δ ≤ M i r` for `i < N` with `M = smoothedMaxChain δ A`, the chain of
paths between smoothed maxima is, for `ℓ ∈ [a + j h, a + (j + 1) h]` and `j < N`, the path from
`M j` to `M (j + 1)` at the parameter `(ℓ - a - j h) / h`. -/
theorem shapeChain_eq_smoothedMaxPath (hδ : 0 < δ) (hh : 0 < h)
    (hJ : ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r) {j : ℕ} (hj : j < N)
    (hℓ : ℓ ∈ Icc (a + j * h) (a + (j + 1) * h)) :
    shapeChain δ η a h A N ℓ r =
      smoothedMaxPath δ η (smoothedMaxChain δ A j) (A (j + 1)) ((ℓ - a - j * h) / h) r := by
  rw [shapeChain_def, Finset.add_sum_range_eq_of_lt (v := fun i ↦ smoothedMaxChain δ A i r) hj
    (fun i hij ↦ ?_) (fun i hij hiN ↦ ?_), smoothedMax_eq_left hδ (hJ j hj), add_sub_cancel]
  · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [smoothedMax_eq_left hδ (hJ i (hij.trans hj)),
      smoothedMaxPath_smoothedMaxChain_of_ge ((le_div_iff₀ hh).2 (by nlinarith [hℓ.1]))]
  · have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    have hσ : (ℓ - a - i * h) / h ≤ 1 / 4 := (div_le_iff₀ hh).2 (by nlinarith [hℓ.2])
    rw [smoothedMaxPath_eq_left hδ hσ (hJ i hiN), smoothedMax_eq_left hδ (hJ i hiN), sub_self]

/-- For `δ > 0` and `h > 0`, at an `r` where the joints match, `A (i + 1) r - η + δ ≤ M i r` for
`i < N` with `M = smoothedMaxChain δ A`, the chain of paths between smoothed maxima is `M N` from
`ℓ = a + N h` on. -/
theorem shapeChain_eq_smoothedMaxChain (hδ : 0 < δ) (hh : 0 < h)
    (hJ : ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r) (hℓ : a + N * h ≤ ℓ) :
    shapeChain δ η a h A N ℓ r = smoothedMaxChain δ A N r := by
  have key : ∀ i ∈ Finset.range N,
      smoothedMaxPath δ η (smoothedMaxChain δ A i) (A (i + 1)) ((ℓ - a - i * h) / h) r -
        smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r - η) =
          smoothedMaxChain δ A (i + 1) r - smoothedMaxChain δ A i r := by
    intro i hi
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    rw [smoothedMax_eq_left hδ (hJ i (Finset.mem_range.1 hi)),
      smoothedMaxPath_smoothedMaxChain_of_ge ((le_div_iff₀ hh).2 (by nlinarith))]
  rw [shapeChain_def, Finset.sum_congr rfl key,
    Finset.sum_range_sub fun i ↦ smoothedMaxChain δ A i r]
  ring

/-- For `δ > 0` and `h > 0`, along a filter on which the joints eventually match,
`A (i + 1) - η + δ ≤ M i` for `i < N` with `M = smoothedMaxChain δ A`, the shape of the chain of
paths between smoothed maxima at `ℓ ∈ [a + j h, a + (j + 1) h]`, `j < N`, is eventually that of
the path from `M j` to `M (j + 1)` at the parameter `(ℓ - a - j h) / h`. -/
theorem shapeChain_eventuallyEq_smoothedMaxPath {l : Filter ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hJ : ∀ᶠ r in l, ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r) {j : ℕ}
    (hj : j < N) (hℓ : ℓ ∈ Icc (a + j * h) (a + (j + 1) * h)) :
    shapeChain δ η a h A N ℓ =ᶠ[l]
      smoothedMaxPath δ η (smoothedMaxChain δ A j) (A (j + 1)) ((ℓ - a - j * h) / h) :=
  hJ.mono fun _ hr ↦ shapeChain_eq_smoothedMaxPath hδ hh hr hj hℓ

/-- For `δ > 0` and `h > 0`, along a filter on which the joints eventually match,
`A (i + 1) - η + δ ≤ M i` for `i < N` with `M = smoothedMaxChain δ A`, the shape of the chain of
paths between smoothed maxima at `ℓ ≥ a + N h` is eventually `M N`. -/
theorem shapeChain_eventuallyEq_smoothedMaxChain {l : Filter ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hJ : ∀ᶠ r in l, ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r)
    (hℓ : a + N * h ≤ ℓ) :
    shapeChain δ η a h A N ℓ =ᶠ[l] smoothedMaxChain δ A N :=
  hJ.mono fun _ hr ↦ shapeChain_eq_smoothedMaxChain hδ hh hr hℓ

/-- For `δ > 0`, if the `A i`, `i ≤ N`, are continuous at `r` and the joints match strictly at
`r`, `A (i + 1) r - η + δ < A i r` for `i < N`, then the joints match near `r`:
`A (i + 1) - η + δ ≤ M i` for `i < N` with `M = smoothedMaxChain δ A`. -/
theorem eventually_forall_sub_add_le_smoothedMaxChain (hδ : 0 < δ)
    (hA : ∀ i ≤ N, ContinuousAt (A i) r) (hJ : ∀ i < N, A (i + 1) r - η + δ < A i r) :
    ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r' := by
  have h : ∀ᶠ r' in 𝓝 r, ∀ i ∈ Iio N, A (i + 1) r' - η + δ < A i r' :=
    (finite_Iio N).eventually_all.2 fun i hi ↦
      (((hA (i + 1) hi).sub continuousAt_const).add continuousAt_const).eventually_lt
        (hA i hi.le) (hJ i hi)
  filter_upwards [h] with r' hr' i hi
  exact (hr' i hi).le.trans (le_smoothedMaxChain hδ A i r')

/-- For `δ, h > 0` and `η ≥ 0`, at an `r` where the joints match, `A (i + 1) r - η + δ ≤ M i r`
for `i < N` with `M = smoothedMaxChain δ A`, the chain of paths between smoothed maxima lies above
`M j r` from `ℓ = a + j h` on, for `j ≤ N`. -/
theorem smoothedMaxChain_le_shapeChain (hδ : 0 < δ) (hh : 0 < h) (hη : 0 ≤ η)
    (hJ : ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r) {j : ℕ} (hj : j ≤ N)
    (hℓ : a + j * h ≤ ℓ) : smoothedMaxChain δ A j r ≤ shapeChain δ η a h A N ℓ r := by
  rcases hj.lt_or_eq with hj | rfl
  · calc smoothedMaxChain δ A j r ≤ shapeChain δ η a h A N (a + j * h) r := by
          rw [shapeChain_eq_smoothedMaxPath hδ hh hJ hj ⟨le_rfl, by nlinarith⟩,
            smoothedMaxPath_def]
          exact (le_max_left _ _).trans (max_le_smoothedMax hδ _ _)
      _ ≤ shapeChain δ η a h A N ℓ r := monotone_shapeChain hh hη r hℓ
  · exact (shapeChain_eq_smoothedMaxChain hδ hh hJ hℓ).ge

/-- For `δ, h > 0` and `j < N`, let the `A i`, `i ≤ j + 1`, be differentiable at `r` and let the
joints match near `r`: `A (i + 1) - η + δ ≤ M i` for `i < N`, with `M = smoothedMaxChain δ A`.
Then for `ℓ ∈ [a + j h, a + (j + 1) h]`, the slope at `r` of the member of the chain of paths
between smoothed maxima at `ℓ` is at least that of some `A i` with `i ≤ j + 1`. -/
theorem exists_deriv_le_deriv_shapeChain (hδ : 0 < δ) (hh : 0 < h) {j : ℕ}
    (hA : ∀ i ≤ j + 1, DifferentiableAt ℝ (A i) r)
    (hJ : ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r')
    (hj : j < N) (hℓ : ℓ ∈ Icc (a + j * h) (a + (j + 1) * h)) :
    ∃ i ≤ j + 1, deriv (A i) r ≤ deriv (shapeChain δ η a h A N ℓ) r := by
  obtain ⟨i, hi, hmin⟩ :=
    (Finset.range (j + 2)).exists_min_image (fun i ↦ deriv (A i) r) ⟨0, by simp⟩
  have hm (k : ℕ) (hk : k ≤ j + 1) : deriv (A i) r ≤ deriv (A k) r :=
    hmin k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨i, Nat.le_of_lt_succ (Finset.mem_range.1 hi), ?_⟩
  set c := (1 - collaredSmoothTransition ((ℓ - a - j * h) / h)) * η
  have hpath : smoothedMaxPath δ η (smoothedMaxChain δ A j) (A (j + 1)) ((ℓ - a - j * h) / h) =
      fun r ↦ smoothedMax δ (smoothedMaxChain δ A j r) (A (j + 1) r - c) :=
    funext fun r ↦ smoothedMaxPath_def δ η _ _ _ r
  rw [(shapeChain_eventuallyEq_smoothedMaxPath hδ hh hJ hj hℓ).deriv_eq, hpath]
  have hA' := (hA (j + 1) le_rfl).sub_const c
  refine (le_min (le_deriv_smoothedMaxChain δ (fun k hk ↦ hA k (by omega))
    fun k hk ↦ hm k (by omega)) ?_).trans
    (min_deriv_le_deriv_smoothedMax (differentiableAt_smoothedMaxChain δ
      fun k hk ↦ hA k (by omega)) hA')
  rw [deriv_sub_const]
  exact hm (j + 1) le_rfl

/-- **The chain of paths consists of `i`-convex shapes.** For `δ, h > 0` and `η ≥ 0`, let the
`A i`, `i ≤ N`, be `C²` at `r` and `i`-convex shapes there with `deriv (A i) r ≤ G` and
`δ G ≤ r`, let the `A (i + 1) - η`, `i < N`, be `i`-convex shapes at `r`, and let the joints match
near `r`: `A (i + 1) - η + δ ≤ M i` for `i < N`, with `M = smoothedMaxChain δ A`. Then every member
of the chain of paths between smoothed maxima is an `i`-convex shape at `r`. -/
theorem isConvexShapeAt_shapeChain {G : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hη : 0 ≤ η)
    (hA : ∀ i ≤ N, ContDiffAt ℝ 2 (A i) r)
    (hJ : ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r')
    (hc : ∀ i ≤ N, IsConvexShapeAt (A i) r)
    (hcη : ∀ i < N, IsConvexShapeAt (fun r ↦ A (i + 1) r - η) r)
    (hG : ∀ i ≤ N, deriv (A i) r ≤ G) (hδG : δ * G ≤ r) (ℓ : ℝ) :
    IsConvexShapeAt (shapeChain δ η a h A N ℓ) r := by
  have hM {j : ℕ} (hj : j ≤ N) : IsConvexShapeAt (smoothedMaxChain δ A j) r :=
    isConvexShapeAt_smoothedMaxChain hδ (fun i hi ↦ hA i (hi.trans hj))
      (fun i hi ↦ hc i (hi.trans hj)) (fun i hi ↦ hG i (hi.trans hj)) hδG
  rcases le_or_gt ℓ a with hℓa | hℓa
  · rw [shapeChain_of_le hh (by linarith)]
    exact hc 0 (Nat.zero_le N)
  rcases le_or_gt (a + N * h) ℓ with hℓN | hℓN
  · exact (hM le_rfl).congr_of_eventuallyEq
      (shapeChain_eventuallyEq_smoothedMaxChain hδ hh hJ hℓN)
  -- `ℓ` lies in the `j`-th interval of the mesh for some `j < N`.
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hℓN; linarith
  obtain ⟨j, hj, hℓj⟩ := exists_lt_mem_Icc_add_mul hh hN ⟨hℓa.le, hℓN.le⟩
  refine IsConvexShapeAt.congr_of_eventuallyEq ?_
    (shapeChain_eventuallyEq_smoothedMaxPath hδ hh hJ hj hℓj)
  have hd : ∀ i ≤ j, DifferentiableAt ℝ (A i) r := fun i hi ↦
    (hA i (hi.trans hj.le)).differentiableAt two_ne_zero
  have hdM := deriv_smoothedMaxChain_le δ hd fun i hi ↦ hG i (hi.trans hj.le)
  have hdA := hG (j + 1) hj
  refine isConvexShapeAt_smoothedMaxPath hδ hη
    (contDiffAt_smoothedMaxChain δ fun i hi ↦ hA i (hi.trans hj.le)) (hA (j + 1) hj) (hM hj.le)
    (hcη j hj) ?_ _
  nlinarith

/-- **The chain of paths stays `C²`-close to what its ends are close to.** For `δ, h > 0` and
`η ≥ 0`, let `A j` and `A (j + 1)` be `C²` at `r`, let the joints match near `r`,
`A (i + 1) - η + δ ≤ M i` for `i < N` with `M = smoothedMaxChain δ A`, and let `A 0, …, A j` each
lie at least `δ` below the next near `r`, so that `M j = A j` near `r`. If `C / δ` bounds the
curvature of `smoothedAbs δ`, then for `ℓ ∈ [a + j h, a + (j + 1) h]` and any values `φ 0`,
`φ 1`, `φ 2`, the value and the first two derivatives at `r` of the member of the chain at `ℓ`
are as close to `φ 0`, `φ 1`, `φ 2` as the farther of those of `A j` and `A (j + 1)`, up to
`η + δ / 2` for the value and `C (A j' r - A (j + 1)' r)² / (2 δ)` for the second derivative. -/
theorem abs_iteratedDeriv_shapeChain_sub_le {C : ℝ} {j : ℕ} (hδ : 0 < δ) (hh : 0 < h)
    (hη : 0 ≤ η) (hAj : ContDiffAt ℝ 2 (A j) r) (hAj₁ : ContDiffAt ℝ 2 (A (j + 1)) r)
    (hJ : ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r')
    (hup : ∀ᶠ r' in 𝓝 r, ∀ i < j, A i r' + δ ≤ A (i + 1) r')
    (hC : ∀ t, iteratedDeriv 2 (smoothedAbs δ) t ≤ C / δ) (hj : j < N)
    (hℓ : ℓ ∈ Icc (a + j * h) (a + (j + 1) * h)) (φ : ℕ → ℝ) :
    |shapeChain δ η a h A N ℓ r - φ 0| ≤
        max |A j r - φ 0| |A (j + 1) r - φ 0| + η + δ / 2 ∧
      |deriv (shapeChain δ η a h A N ℓ) r - φ 1| ≤
        max |deriv (A j) r - φ 1| |deriv (A (j + 1)) r - φ 1| ∧
      |iteratedDeriv 2 (shapeChain δ η a h A N ℓ) r - φ 2| ≤
        max |iteratedDeriv 2 (A j) r - φ 2| |iteratedDeriv 2 (A (j + 1)) r - φ 2| +
          C * (deriv (A j) r - deriv (A (j + 1)) r) ^ 2 / (2 * δ) := by
  obtain ⟨c, ⟨hc₀, hcη⟩, he⟩ := exists_mem_Icc_smoothedMaxPath_eq
    (δ := δ) (M := smoothedMaxChain δ A j) (A := A (j + 1)) hη ((ℓ - a - j * h) / h)
  -- Near `r`, the member of the chain at `ℓ` is the smoothed maximum of `A j` and `A (j + 1) - c`.
  have hloc : shapeChain δ η a h A N ℓ =ᶠ[𝓝 r]
      fun r' ↦ smoothedMax δ (A j r') (A (j + 1) r' - c) := by
    filter_upwards [shapeChain_eventuallyEq_smoothedMaxPath hδ hh hJ hj hℓ,
      smoothedMaxChain_eventuallyEq hδ hup] with r' h₁ h₂
    rw [h₁, he]
    exact congrArg (smoothedMax δ · (A (j + 1) r' - c)) h₂
  have hd : DifferentiableAt ℝ (A j) r := hAj.differentiableAt two_ne_zero
  have hd₁ : DifferentiableAt ℝ (A (j + 1)) r := hAj₁.differentiableAt two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [hloc.eq_of_nhds]
    have hc : |A (j + 1) r - c - φ 0| ≤ |A (j + 1) r - φ 0| + η := by
      rw [sub_right_comm]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hc₀]; linarith)
    have hm : max |A j r - φ 0| |A (j + 1) r - c - φ 0| ≤
        max |A j r - φ 0| |A (j + 1) r - φ 0| + η :=
      max_le (by linarith [le_max_left |A j r - φ 0| |A (j + 1) r - φ 0|])
        (hc.trans (by linarith [le_max_right |A j r - φ 0| |A (j + 1) r - φ 0|]))
    linarith [abs_smoothedMax_sub_le hδ (A j r) (A (j + 1) r - c) (φ 0)]
  · rw [hloc.deriv_eq]
    simpa only [deriv_sub_const] using abs_deriv_smoothedMax_sub_le hd (hd₁.sub_const c) (φ 1)
  · rw [hloc.iteratedDeriv_eq 2]
    simpa only [deriv_sub_const, iteratedDeriv_sub_const two_pos] using
      abs_iteratedDeriv_two_smoothedMax_sub_le hAj (hAj₁.sub contDiffAt_const) hδ.le (hC _) (φ 2)

end shapeChain

/-- A member `χ ℓ` of a family that is `C²` in `r` over `[a, b] × [r₁, r₂]` and smooth on an open
set `U` containing `[a, b] × [r₃, r₂]` and `{a} × [r₁, r₂]` has, for every `θ > 0`, a smooth
replacement `g` whose value and first two derivatives are within `θ` of those of `χ ℓ` on
`[r₁, r₂]`, which agrees with `χ ℓ` near `[r₃, r₂]`, and which for `ℓ = a` agrees with `χ a`
near `[r₁, r₂]`. -/
theorem exists_contDiff_abs_iteratedDeriv_sub_lt_of_mem_Icc {a b r₃ ℓ θ : ℝ} {U : Set (ℝ × ℝ)}
    (hC2 : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ContDiffAt ℝ 2 (χ x.1) x.2) (hU : IsOpen U)
    (hEU : {a} ×ˢ Icc r₁ r₂ ∪ Icc a b ×ˢ Icc r₃ r₂ ⊆ U)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry χ) U) (hℓ : ℓ ∈ Icc a b) (hθ : 0 < θ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ k ≤ 2, ∀ r ∈ Icc r₁ r₂, |iteratedDeriv k g r - iteratedDeriv k (χ ℓ) r| < θ) ∧
      g =ᶠ[𝓝ˢ (Icc r₃ r₂)] χ ℓ ∧ (ℓ = a → g =ᶠ[𝓝ˢ (Icc r₁ r₂)] χ a) := by
  -- The slice of `U` at `ℓ` is open, and `χ ℓ` is smooth on it.
  have hcont : Continuous fun r : ℝ ↦ (ℓ, r) := by fun_prop
  have hS : IsOpen {r | (ℓ, r) ∈ U} := hU.preimage hcont
  have hχS : ContDiffOn ℝ ∞ (χ ℓ) {r | (ℓ, r) ∈ U} :=
    hsmooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hr ↦ hr
  -- The approximation that agrees with `χ ℓ` near `[c, r₂]`, for `[c, r₂]` in the slice.
  have key : ∀ c, Icc c r₂ ⊆ {r | (ℓ, r) ∈ U} → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ k ≤ 2, ∀ r ∈ Icc r₁ r₂, |iteratedDeriv k g r - iteratedDeriv k (χ ℓ) r| < θ) ∧
      g =ᶠ[𝓝ˢ (Icc c r₂)] χ ℓ := fun c hc ↦
    hχS.exists_contDiff_abs_iteratedDeriv_sub_lt_of_contDiffAt
      (fun r hr ↦ hC2 (ℓ, r) ⟨hℓ, hr⟩) hS hc hθ
  by_cases ha : ℓ = a
  · subst ha
    obtain ⟨g, hg, hgθ, hgc⟩ := key (min r₁ r₃) fun r hr ↦ by
      rcases le_or_gt r₁ r with h | h
      · exact hEU (Or.inl ⟨rfl, h, hr.2⟩)
      · exact hEU (Or.inr ⟨⟨le_rfl, hℓ.2⟩, (min_le_iff.1 hr.1).resolve_left h.not_ge, hr.2⟩)
    exact ⟨g, hg, hgθ, hgc.filter_mono (nhdsSet_mono (Icc_subset_Icc_left (min_le_right _ _))),
      fun _ ↦ hgc.filter_mono (nhdsSet_mono (Icc_subset_Icc_left (min_le_left _ _)))⟩
  · obtain ⟨g, hg, hgθ, hgc⟩ := key r₃ fun r hr ↦ hEU (Or.inr ⟨hℓ, hr⟩)
    exact ⟨g, hg, hgθ, hgc, fun h ↦ absurd h ha⟩

/-- A step of the chain theorems at a point `r`: let `P` hold for every function within `η₁` in
value and first two derivatives at `r` of one of the members `χ (t i)`, let the `A i` be within
`θ` of the `χ (t i)` in value and first two derivatives at `r`, let consecutive members differ at
`r` by less than `ε₀`, and let `θ + η < η₁` and `2 θ + ε₀ + δ ≤ η` with `η > 0`. Then the joints
match strictly at `r`, `A (i + 1) r - η + δ < A i r` for `i < N`, and `P` holds for each `A i`
and each `A i - η`. -/
theorem sub_add_lt_and_forall_of_abs_iteratedDeriv_sub_lt {P : (ℝ → ℝ) → Prop}
    {A : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {N : ℕ} {r θ η δ η₁ ε₀ : ℝ}
    (hstab : ∀ i, ∀ g : ℝ → ℝ,
      (∀ k ≤ 2, |iteratedDeriv k g r - iteratedDeriv k (χ (t i)) r| < η₁) → P g)
    (hAθ : ∀ i, ∀ k ≤ 2, |iteratedDeriv k (A i) r - iteratedDeriv k (χ (t i)) r| < θ)
    (hu : ∀ i < N, |χ (t (i + 1)) r - χ (t i) r| < ε₀) (hη : 0 < η) (hθη₁ : θ + η < η₁)
    (hJη : 2 * θ + ε₀ + δ ≤ η) :
    (∀ i < N, A (i + 1) r - η + δ < A i r) ∧ (∀ i, P (A i)) ∧ ∀ i, P (fun r ↦ A i r - η) := by
  refine ⟨fun i hi ↦ ?_, fun i ↦ hstab i _ fun k hk ↦ (hAθ i k hk).trans (by linarith),
    fun i ↦ hstab i _ fun k hk ↦ ?_⟩
  · have h₁ := (abs_lt.1 (hAθ (i + 1) 0 (by norm_num))).2
    have h₂ := (abs_lt.1 (hAθ i 0 (by norm_num))).1
    have h₃ := (abs_lt.1 (hu i hi)).2
    simp only [iteratedDeriv_zero] at h₁ h₂
    linarith
  · have h := hAθ i k hk
    interval_cases k
    · simp only [iteratedDeriv_zero] at h ⊢
      have h' : |A i r - η - χ (t i) r| ≤ |A i r - χ (t i) r| + η := by
        rw [sub_right_comm]
        exact (abs_sub _ _).trans (by rw [abs_of_pos hη])
      linarith
    · simp only [iteratedDeriv_one, deriv_sub_const] at h ⊢
      linarith
    · rw [iteratedDeriv_sub_const two_pos]
      linarith

/-- **The chain of paths follows the family on the band** `[a, b] × [r₃, r₂]`: let `δ, h > 0`,
`η ≥ 0`, let the `A i` be `C²` and equal to `χ (t i)` near `[r₃, r₂]`, on the mesh
`t i = a + i h`, `i ≤ N`, with `a + N h = b`, and let the joints match near `r`. Let `χ` climb in
`ℓ` at rate at least `m` on the band, with `δ < m h`, let `∂χ/∂r` be `L`-Lipschitz in `ℓ` there,
let `Q / δ` bound the curvature of `smoothedAbs δ`, with `Q L² h² ≤ τ δ`, and let the value and
first two derivatives of `χ` vary by less than `ε₀` over steps in `ℓ` of at most `h`. If
`ε₀, η, δ ≤ τ / 4`, then at each point of the band the members of `shapeChain δ η a h A N` are
within `τ` of those of `χ` in value and first two derivatives.

This is the step on the band of `exists_monotone_shapeChain`. -/
theorem abs_iteratedDeriv_shapeChain_sub_lt_of_mem_band {A : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    {N k : ℕ} {a b r₃ δ η h m L Q ε₀ τ ℓ r : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hη : 0 ≤ η)
    (hN : 0 < N) (hNh : a + N * h = b) (ht : ∀ i ≤ N, t i = a + i * h)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hAb : ∀ i, A i =ᶠ[𝓝ˢ (Icc r₃ r₂)] χ (t i))
    (hJ : ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r')
    (hrate : ∀ r ∈ Icc r₃ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b, ℓ ≤ ℓ' →
      m * (ℓ' - ℓ) ≤ χ ℓ' r - χ ℓ r) (hδm : δ < m * h)
    (hL : ∀ r ∈ Icc r₃ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b,
      |deriv (χ ℓ') r - deriv (χ ℓ) r| ≤ L * |ℓ' - ℓ|)
    (hQ : 0 ≤ Q) (hQδ : ∀ s, iteratedDeriv 2 (smoothedAbs δ) s ≤ Q / δ)
    (hQL : Q * L ^ 2 * h ^ 2 ≤ τ * δ)
    (hu : ∀ k ≤ 2, ∀ r ∈ Icc r₃ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b, |ℓ' - ℓ| ≤ h →
      |iteratedDeriv k (χ ℓ') r - iteratedDeriv k (χ ℓ) r| < ε₀)
    (hε₀ : ε₀ ≤ τ / 4) (hητ : η ≤ τ / 4) (hδτ : δ ≤ τ / 4)
    (hℓ : ℓ ∈ Icc a b) (hr : r ∈ Icc r₃ r₂) (hk : k ≤ 2) :
    |iteratedDeriv k (shapeChain δ η a h A N ℓ) r - iteratedDeriv k (χ ℓ) r| < τ := by
  have htI (i : ℕ) (hi : i ≤ N) : t i ∈ Icc a b := by
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    rw [ht i hi]
    exact ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩
  have hstep (i : ℕ) (hi : i < N) : t (i + 1) - t i = h := by
    rw [ht _ hi, ht _ hi.le]
    push_cast
    ring
  obtain ⟨j, hj, hℓj⟩ := exists_lt_mem_Icc_add_mul hh hN ⟨hℓ.1, by linarith [hℓ.2]⟩
  have hAe (i : ℕ) : A i =ᶠ[𝓝 r] χ (t i) := (hAb i).filter_mono (nhds_le_nhdsSet hr)
  -- Near `r`, the stand-ins climb by more than `δ` up to the `j`-th one.
  have hup : ∀ᶠ r' in 𝓝 r, ∀ i < j, A i r' + δ ≤ A (i + 1) r' := by
    have h : ∀ᶠ r' in 𝓝 r, ∀ i ∈ Iio j, A i r' + δ < A (i + 1) r' :=
      (finite_Iio j).eventually_all.2 fun i hi ↦
        ((hA i).continuous.add continuous_const).continuousAt.eventually_lt
          (hA (i + 1)).continuous.continuousAt (by
            have hiN : i < N := lt_trans hi hj
            simp only [Pi.add_apply]
            rw [(hAe i).eq_of_nhds, (hAe (i + 1)).eq_of_nhds]
            have h₁ := hrate r hr (t i) (htI i hiN.le) (t (i + 1)) (htI _ hiN)
              (by linarith [hstep i hiN])
            rw [hstep i hiN] at h₁
            linarith)
    filter_upwards [h] with r' hr' i hi using (hr' i hi).le
  obtain ⟨e₀, e₁, e₂⟩ := abs_iteratedDeriv_shapeChain_sub_le hδ hh hη (hA j).contDiffAt
    (hA (j + 1)).contDiffAt
    hJ hup hQδ hj hℓj (fun k ↦ iteratedDeriv k (χ ℓ) r)
  rw [(hAe j).eq_of_nhds, (hAe (j + 1)).eq_of_nhds] at e₀
  rw [(hAe j).deriv_eq, (hAe (j + 1)).deriv_eq] at e₁ e₂
  rw [(hAe j).iteratedDeriv_eq 2, (hAe (j + 1)).iteratedDeriv_eq 2] at e₂
  -- The ends `t j` and `t (j + 1)` of the interval of the mesh that contains `ℓ` are within `h`
  -- of `ℓ`.
  have hjh : ((j : ℝ) + 1) * h = j * h + h := by ring
  have hj₁ : |t j - ℓ| ≤ h := by
    rw [ht j hj.le, abs_le]
    constructor <;> linarith [hℓj.1, hℓj.2, hjh]
  have hj₂ : |t (j + 1) - ℓ| ≤ h := by
    rw [ht (j + 1) hj, abs_le]
    push_cast
    constructor <;> linarith [hℓj.1, hℓj.2, hjh]
  have a₁ := hu k hk r hr ℓ hℓ (t j) (htI j hj.le) hj₁
  have a₂ := hu k hk r hr ℓ hℓ (t (j + 1)) (htI _ hj) hj₂
  simp only [iteratedDeriv_zero] at e₀
  simp only [iteratedDeriv_one] at e₁
  interval_cases k
  · simp only [iteratedDeriv_zero] at a₁ a₂ ⊢
    linarith [max_lt a₁ a₂]
  · simp only [iteratedDeriv_one] at a₁ a₂ ⊢
    linarith [max_lt a₁ a₂]
  · -- The curvature term is at most `τ / 2`.
    have hd := hL r hr (t (j + 1)) (htI _ hj) (t j) (htI j hj.le)
    rw [abs_sub_comm (t j), hstep j hj, abs_of_pos hh] at hd
    have hd2 : (deriv (χ (t j)) r - deriv (χ (t (j + 1))) r) ^ 2 ≤ (L * h) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hLh : Q * (L * h) ^ 2 = Q * L ^ 2 * h ^ 2 := by ring
    have hkey : Q * (deriv (χ (t j)) r - deriv (χ (t (j + 1))) r) ^ 2 / (2 * δ) ≤ τ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hd2 hQ, hLh]
    linarith [max_lt a₁ a₂]

/-- **A lower bound in value for the chain of paths.** For `δ, h > 0` and `η ≥ 0`, let
`t i = a + i h`, `i ≤ N`, be a mesh of `[a, b]`, `a + N h = b`, and let the joints match
at `r`: `A (i + 1) r - η + δ ≤ M i r` for `i < N`, with `M = smoothedMaxChain δ A`. Let each
`A i r` be at least `χ (t i) r - θ`, and let `χ · r` vary by less than `ε₀` over steps of at
most `h` in `[a, b]`. Then for `ℓ ∈ [a, b]` and `ℓ' ∈ [a, ℓ - h]`, the member at `ℓ` of the
chain of paths between smoothed maxima is at least `χ ℓ' r - (θ + ε₀)` at `r`. -/
theorem sub_le_shapeChain_of_mem_Icc_sub {A : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {N : ℕ}
    {a b δ η h θ ε₀ ℓ ℓ' r : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hη : 0 ≤ η)
    (hNh : a + N * h = b) (ht : ∀ i ≤ N, t i = a + i * h)
    (hJ : ∀ i < N, A (i + 1) r - η + δ ≤ smoothedMaxChain δ A i r)
    (hAθ : ∀ i ≤ N, χ (t i) r - θ ≤ A i r)
    (hu : ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b, |ℓ' - ℓ| ≤ h → |χ ℓ' r - χ ℓ r| < ε₀)
    (hℓ : ℓ ∈ Icc a b) (hℓ' : ℓ' ∈ Icc a (ℓ - h)) :
    χ ℓ' r - (θ + ε₀) ≤ shapeChain δ η a h A N ℓ r := by
  subst hNh
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- With `N = 0`, `ℓ = a`, so no `ℓ' ≤ ℓ - h` is at least `a`.
    have := hℓ.2
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    linarith [hℓ'.1, hℓ'.2]
  obtain ⟨j, hj, hℓj⟩ := exists_lt_mem_Icc_add_mul hh hN hℓ
  have hℓ'b : ℓ' ∈ Icc a (a + N * h) := ⟨hℓ'.1, by linarith [hℓ'.2, hℓ.2]⟩
  obtain ⟨i, hi, hℓ'i⟩ := exists_lt_mem_Icc_add_mul hh hN hℓ'b
  have hij : i ≤ j := by
    have : (i : ℝ) * h ≤ j * h := by nlinarith [hℓ'.2, hℓ'i.1, hℓj.2]
    exact_mod_cast le_of_mul_le_mul_right this hh
  have hti : t i ∈ Icc a (a + N * h) := by
    have : (i : ℝ) ≤ N := by exact_mod_cast hi.le
    rw [ht i hi.le]
    exact ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩
  have h₁ := (abs_lt.1 (hu ℓ' hℓ'b (t i) hti (by
    rw [ht i hi.le, abs_le]
    constructor <;> nlinarith [hℓ'i.1, hℓ'i.2]))).1
  linarith [hAθ i hi.le, le_smoothedMaxChain_of_le hδ A hij r,
    smoothedMaxChain_le_shapeChain hδ hh hη hJ hj.le hℓj.1]

/-- **A lower bound in slope for the chain of paths.** For `δ, h > 0`, let `t i = a + i h`,
`i ≤ N`, be a mesh of `[a, b]`, `a + N h = b`, with `0 < N`, let the `A i`, `i ≤ N`,
be differentiable at `r`, and let the joints match near `r`: `A (i + 1) - η + δ ≤ M i` for
`i < N`, with `M = smoothedMaxChain δ A`. If the slope of each `A i` at `r` is at least that of
`χ (t i)` less `θ`, then for `ℓ ∈ [a, b]` the slope at `r` of the member at `ℓ` of the chain of
paths between smoothed maxima is at least that of some `χ ℓ'`, `ℓ' ∈ [a, min b (ℓ + h)]`, less
`θ`. -/
theorem exists_sub_le_deriv_shapeChain {A : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {N : ℕ}
    {a b δ η h θ ℓ r : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hN : 0 < N) (hNh : a + N * h = b)
    (ht : ∀ i ≤ N, t i = a + i * h) (hA : ∀ i ≤ N, DifferentiableAt ℝ (A i) r)
    (hJ : ∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r')
    (hAθ : ∀ i ≤ N, deriv (χ (t i)) r - θ ≤ deriv (A i) r) (hℓ : ℓ ∈ Icc a b) :
    ∃ ℓ' ∈ Icc a (min b (ℓ + h)), deriv (χ ℓ') r - θ ≤ deriv (shapeChain δ η a h A N ℓ) r := by
  subst hNh
  obtain ⟨j, hj, hℓj⟩ := exists_lt_mem_Icc_add_mul hh hN hℓ
  obtain ⟨i, hi, hd⟩ := exists_deriv_le_deriv_shapeChain hδ hh
    (fun i hi ↦ hA i (hi.trans hj)) hJ hj hℓj
  have hiN : i ≤ N := hi.trans hj
  have hi' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hi
  have hiN' : (i : ℝ) ≤ N := by exact_mod_cast hiN
  refine ⟨t i, ?_, by linarith [hAθ i hiN]⟩
  rw [ht i hiN]
  exact ⟨le_add_of_nonneg_right (by positivity),
    le_min (by nlinarith) (by nlinarith [hℓj.1])⟩

/-- **The chain of smooth stand-ins on a given mesh.** Let `χ ℓ`, `ℓ ∈ [a, b]`, be `C²` on
`[r₁, r₂]` and smooth on an open set `U` that contains `{a} × [r₁, r₂]` and the band
`[a, b] × [r₃, r₂]`, `r₁ ≤ r₃`. On the band let `χ` climb in `ℓ` at rate at least `m`, and let
`∂χ/∂r` be `L`-Lipschitz in `ℓ`; let `Q / δ`, `Q ≥ 0`, bound the curvature of `smoothedAbs δ`.
Let `P g r` hold whenever `g` is within `η₁` in value and first two derivatives at `r` of some
`χ ℓ` with `(ℓ, r) ∈ [a, b] × [r₁, r₂]`, and let `|∂χ/∂r| + θ ≤ G` there. Let `t i = a + i h`,
`i ≤ N`, `0 < N`, be a mesh of `[a, b]`, `a + N h = b`, with every `t i` in `[a, b]`, and let the
value and first two `r`-derivatives of `χ` vary by less than `θ > 0` over steps in `ℓ` of at most
`h`. If `δ, h, η > 0` satisfy `θ + η < η₁`, `3 θ + δ ≤ η`, `δ < m h`, `Q L² h² ≤ τ δ`,
`θ, η, δ ≤ τ / 4`, `h ≤ ε`, `2 θ ≤ ε`, `N δ / 2 + θ ≤ ε` and `θ ≤ κ`, then there are smooth `A i`
such that, at each `r ∈ [r₁, r₂]`, the joints match near `r`, `P · r` holds for each `A i` and
each `A i - η`, and each `A i` has slope at most `G` in absolute value and is within `κ` of some
`χ ℓ` at `r`; and such that `shapeChain δ η a h A N` is constant in `ℓ` near `a` and near `b`,
equal to `χ a` near `[r₁, r₂]` at `a`, at `b` at most `ε` above some `χ ℓ r` and more than
`χ b r - ε` at each `r ∈ [r₁, r₂]`, and within `τ` of `χ` in value and first two `r`-derivatives
on the band; and such that, for `ℓ ∈ [a, b]` and `r ∈ [r₁, r₂]`, its member at `ℓ` is at least
`χ ℓ' r - ε` for every `ℓ' ∈ [a, ℓ - ε]`, and its slope at `r` is at least `deriv (χ ℓ') r - ε`
for some `ℓ' ∈ [a, min b (ℓ + ε)]`. -/
theorem exists_shapeChain_of_mesh {P : (ℝ → ℝ) → ℝ → Prop} {t : ℕ → ℝ} {N : ℕ}
    {a b r₃ τ ε κ η₁ δ η h θ m L Q G : ℝ} {U : Set (ℝ × ℝ)} (hr₁₃ : r₁ ≤ r₃)
    (hC2 : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ContDiffAt ℝ 2 (χ x.1) x.2)
    (hU : IsOpen U) (hEU : {a} ×ˢ Icc r₁ r₂ ∪ Icc a b ×ˢ Icc r₃ r₂ ⊆ U)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry χ) U)
    (hrate : ∀ r ∈ Icc r₃ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b, ℓ ≤ ℓ' →
      m * (ℓ' - ℓ) ≤ χ ℓ' r - χ ℓ r)
    (hL : ∀ r ∈ Icc r₃ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b,
      |deriv (χ ℓ') r - deriv (χ ℓ) r| ≤ L * |ℓ' - ℓ|)
    (hQ : 0 ≤ Q) (hQδ : ∀ s, iteratedDeriv 2 (smoothedAbs δ) s ≤ Q / δ)
    (hstab : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ∀ g : ℝ → ℝ,
      (∀ k ≤ 2, |iteratedDeriv k g x.2 - iteratedDeriv k (χ x.1) x.2| < η₁) → P g x.2)
    (hG : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, |deriv (χ x.1) x.2| + θ ≤ G)
    (hN : 0 < N) (hNh : a + N * h = b) (ht : ∀ i ≤ N, t i = a + i * h)
    (htI : ∀ i, t i ∈ Icc a b)
    (hu : ∀ k ≤ 2, ∀ r ∈ Icc r₁ r₂, ∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a b, |ℓ' - ℓ| ≤ h →
      |iteratedDeriv k (χ ℓ') r - iteratedDeriv k (χ ℓ) r| < θ)
    (hδ : 0 < δ) (hh : 0 < h) (hη : 0 < η) (hθ : 0 < θ) (hθη₁ : θ + η < η₁)
    (hθη : 3 * θ + δ ≤ η) (hδm : δ < m * h) (hQL : Q * L ^ 2 * h ^ 2 ≤ τ * δ)
    (hθτ : θ ≤ τ / 4) (hητ : η ≤ τ / 4) (hδτ : δ ≤ τ / 4) (hhε : h ≤ ε) (hθε : 2 * θ ≤ ε)
    (hNδ : N * δ / 2 + θ ≤ ε) (hθκ : θ ≤ κ) :
    ∃ A : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (A i)) ∧
      (∀ r ∈ Icc r₁ r₂,
        (∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r') ∧
        ∀ i, P (A i) r ∧ P (fun r ↦ A i r - η) r ∧ |deriv (A i) r| ≤ G ∧
          ∃ ℓ ∈ Icc a b, |A i r - χ ℓ r| < κ) ∧
      ((∀ᶠ ℓ in 𝓝 a, shapeChain δ η a h A N ℓ = shapeChain δ η a h A N a) ∧
        shapeChain δ η a h A N a =ᶠ[𝓝ˢ (Icc r₁ r₂)] χ a) ∧
      (∀ᶠ ℓ in 𝓝 b, shapeChain δ η a h A N ℓ = shapeChain δ η a h A N b) ∧
      (∀ r ∈ Icc r₁ r₂, ∃ ℓ ∈ Icc a b, shapeChain δ η a h A N b r ≤ χ ℓ r + ε) ∧
      (∀ r ∈ Icc r₁ r₂, χ b r - ε < shapeChain δ η a h A N b r) ∧
      (∀ x ∈ Icc a b ×ˢ Icc r₃ r₂, ∀ k ≤ 2,
        |iteratedDeriv k (shapeChain δ η a h A N x.1) x.2 - iteratedDeriv k (χ x.1) x.2| < τ) ∧
      (∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a (ℓ - ε), ∀ r ∈ Icc r₁ r₂,
        χ ℓ' r - ε ≤ shapeChain δ η a h A N ℓ r) ∧
      ∀ ℓ ∈ Icc a b, ∀ r ∈ Icc r₁ r₂, ∃ ℓ' ∈ Icc a (min b (ℓ + ε)),
        deriv (χ ℓ') r - ε ≤ deriv (shapeChain δ η a h A N ℓ) r := by
  have hsub : Icc r₃ r₂ ⊆ Icc r₁ r₂ := Icc_subset_Icc_left hr₁₃
  -- The smooth stand-ins `A i` for the members `χ (t i)`.
  choose A hAs hAθ hAb hAa using fun i ↦
    exists_contDiff_abs_iteratedDeriv_sub_lt_of_mem_Icc hC2 hU hEU hsmooth (htI i) hθ
  have hA0 (i : ℕ) (r : ℝ) (hr : r ∈ Icc r₁ r₂) : |A i r - χ (t i) r| < θ := by
    simpa only [iteratedDeriv_zero] using hAθ i 0 (by norm_num) r hr
  have hA1 (i : ℕ) (r : ℝ) (hr : r ∈ Icc r₁ r₂) : |deriv (A i) r - deriv (χ (t i)) r| < θ := by
    simpa only [iteratedDeriv_one] using hAθ i 1 (by norm_num) r hr
  have hu0 (r : ℝ) (hr : r ∈ Icc r₁ r₂) (ℓ : ℝ) (hℓ : ℓ ∈ Icc a b) (ℓ' : ℝ) (hℓ' : ℓ' ∈ Icc a b)
      (hl : |ℓ' - ℓ| ≤ h) : |χ ℓ' r - χ ℓ r| < θ := by
    simpa only [iteratedDeriv_zero] using hu 0 (by norm_num) r hr ℓ hℓ ℓ' hℓ' hl
  -- On `[r₁, r₂]` the joints match, near each point, and the stand-ins and their lowerings by
  -- `η` satisfy `P`.
  have hjc (r : ℝ) (hr : r ∈ Icc r₁ r₂) :=
    sub_add_lt_and_forall_of_abs_iteratedDeriv_sub_lt (P := (P · r)) (A := A) (N := N)
      (δ := δ) (fun i g hg ↦ hstab (t i, r) ⟨htI i, hr⟩ g hg) (fun i k hk ↦ hAθ i k hk r hr)
      (fun i hi ↦ by
        simpa only [iteratedDeriv_zero] using hu0 r hr _ (htI i) _ (htI (i + 1)) (by
          rw [ht _ hi, ht _ hi.le, abs_le]
          push_cast
          constructor <;> linarith))
      hη (by linarith) (by linarith)
  have hJ (r : ℝ) (hr : r ∈ Icc r₁ r₂) :=
    eventually_forall_sub_add_le_smoothedMaxChain hδ (fun i _ ↦ (hAs i).continuous.continuousAt)
      (hjc r hr).1
  have hJr (r : ℝ) (hr : r ∈ Icc r₁ r₂) (i : ℕ) (hi : i < N) :=
    ((hjc r hr).1 i hi).le.trans (le_smoothedMaxChain hδ A i r)
  -- The last member is the last smoothed maximum of the stand-ins.
  have hCb (r : ℝ) (hr : r ∈ Icc r₁ r₂) := shapeChain_eq_smoothedMaxChain (a := a) hδ hh
    (hJr r hr) hNh.le
  have htN : t N = b := by rw [ht N le_rfl, hNh]
  refine ⟨A, hAs, fun r hr ↦ ⟨hJ r hr, fun i ↦ ⟨(hjc r hr).2.1 i, (hjc r hr).2.2 i, ?_, t i,
    htI i, (hA0 i r hr).trans_le hθκ⟩⟩, ⟨eventually_shapeChain_eq_left hh, ?_⟩,
    hNh ▸ eventually_shapeChain_eq_right hh, fun r hr ↦ ?_, fun r hr ↦ ?_, fun x hx k hk ↦ ?_,
    fun ℓ hℓ ℓ' hℓ' r hr ↦ ?_, fun ℓ hℓ r hr ↦ ?_⟩
  · linarith [abs_sub_abs_le_abs_sub (deriv (A i) r) (deriv (χ (t i)) r), hA1 i r hr,
      hG (t i, r) ⟨htI i, hr⟩]
  · rw [shapeChain_of_le hh (by linarith)]
    exact hAa 0 (by simp [ht 0 N.zero_le])
  · -- The last member lies at most `ε` above some member of `χ`.
    obtain ⟨j, -, hj⟩ := exists_smoothedMaxChain_le_add hδ A N r
    exact ⟨t j, htI j, by linarith [hCb r hr, (abs_lt.1 (hA0 j r hr)).2]⟩
  · -- The last member lies above `A N`, which is within `θ < ε` of `χ b`.
    linarith [hCb r hr, htN ▸ (abs_lt.1 (hA0 N r hr)).1, le_smoothedMaxChain hδ A N r]
  · -- On the band, the chain follows `χ`.
    exact abs_iteratedDeriv_shapeChain_sub_lt_of_mem_band hδ hh hη.le hN hNh ht
      (fun i ↦ (hAs i).of_le (by norm_cast)) hAb (hJ x.2 (hsub hx.2)) hrate hδm hL hQ hQδ hQL
      (fun k hk r hr ↦ hu k hk r (hsub hr)) hθτ hητ hδτ hx.1 hx.2 hk
  · linarith [sub_le_shapeChain_of_mem_Icc_sub (θ := θ) hδ hh hη.le hNh ht (hJr r hr)
      (fun i _ ↦ by linarith [(abs_lt.1 (hA0 i r hr)).1]) (hu0 r hr) hℓ
      ⟨hℓ'.1, by linarith [hℓ'.2]⟩]
  · obtain ⟨ℓ', hℓ', hd⟩ := exists_sub_le_deriv_shapeChain (θ := θ) hδ hh hN hNh ht
      (fun i _ ↦ ((hAs i).differentiable (by simp)).differentiableAt) (hJ r hr)
      (fun i _ ↦ by linarith [(abs_lt.1 (hA1 i r hr)).1]) hℓ
    exact ⟨ℓ', ⟨hℓ'.1, hℓ'.2.trans (min_le_min_left b (by linarith))⟩, by linarith⟩

/-- **The chain of smooth stand-ins of a family increasing in `ℓ`.** Let `χ ℓ`, `ℓ ∈ [a, b]`, be
`C²` on `[r₁, r₂]`, `r₁ > 0`, with value and first two derivatives continuous in `(ℓ, r)`, and
let the family be smooth on an open set `U` that contains `{a} × [r₁, r₂]` and the band
`[a, b] × [r₃, r₂]`, `r₁ ≤ r₃`, with `∂χ/∂ℓ > 0` on the band. Let `P g r` hold whenever `g` is
within `η₁ > 0` in value and first two derivatives at `r` of some `χ ℓ` with `(ℓ, r)` in
`[a, b] × [r₁, r₂]`. Then for all `τ, ε, κ > 0` there are `δ, η, h > 0`, `N`, `G` and smooth
`A i` with `δ G ≤ r₁` and `N δ + δ ≤ κ` such that, at each `r ∈ [r₁, r₂]`, the joints of the
chain match near `r`, `P · r` holds for each `A i` and each `A i - η`, and each `A i` has slope
at most `G` in absolute value and is within `κ` of some `χ ℓ` at `r`; and such that
`shapeChain δ η a h A N` is constant in `ℓ` near `a` and near `b`, equal to `χ a` near
`[r₁, r₂]` at `a`, at `b` at most `ε` above some `χ ℓ r` and more than `χ b r - ε` at each
`r ∈ [r₁, r₂]`, and within `τ` of `χ` in value and first two `r`-derivatives on the band; and
such that, for `ℓ ∈ [a, b]` and `r ∈ [r₁, r₂]`, its member at `ℓ` is at least `χ ℓ' r - ε` for
every `ℓ' ∈ [a, ℓ - ε]`, and its slope at `r` is at least `deriv (χ ℓ') r - ε` for some
`ℓ' ∈ [a, min b (ℓ + ε)]`.

`exists_monotone_shapeChain` adds the convexity of the members to these conclusions. -/
theorem exists_shapeChain_of_deriv_pos {P : (ℝ → ℝ) → ℝ → Prop} {a b r₃ τ ε κ η₁ : ℝ}
    {U : Set (ℝ × ℝ)} (hr₁ : 0 < r₁) (hab : a < b) (hr₁₃ : r₁ ≤ r₃)
    (hC2 : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ContDiffAt ℝ 2 (χ x.1) x.2)
    (hcont : ∀ k ≤ 2, ContinuousOn (fun x : ℝ × ℝ ↦ iteratedDeriv k (χ x.1) x.2)
      (Icc a b ×ˢ Icc r₁ r₂))
    (hU : IsOpen U) (hEU : {a} ×ˢ Icc r₁ r₂ ∪ Icc a b ×ˢ Icc r₃ r₂ ⊆ U)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry χ) U)
    (hmono : ∀ x ∈ Icc a b ×ˢ Icc r₃ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' x.2) x.1) (hη₁ : 0 < η₁)
    (hstab : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ∀ g : ℝ → ℝ,
      (∀ k ≤ 2, |iteratedDeriv k g x.2 - iteratedDeriv k (χ x.1) x.2| < η₁) → P g x.2)
    (hτ : 0 < τ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ δ > 0, ∃ η > 0, ∃ h > 0, ∃ N : ℕ, ∃ A : ℕ → ℝ → ℝ, ∃ G : ℝ,
      (∀ i, ContDiff ℝ ∞ (A i)) ∧ δ * G ≤ r₁ ∧ N * δ + δ ≤ κ ∧
      (∀ r ∈ Icc r₁ r₂,
        (∀ᶠ r' in 𝓝 r, ∀ i < N, A (i + 1) r' - η + δ ≤ smoothedMaxChain δ A i r') ∧
        ∀ i, P (A i) r ∧ P (fun r ↦ A i r - η) r ∧ |deriv (A i) r| ≤ G ∧
          ∃ ℓ ∈ Icc a b, |A i r - χ ℓ r| < κ) ∧
      ((∀ᶠ ℓ in 𝓝 a, shapeChain δ η a h A N ℓ = shapeChain δ η a h A N a) ∧
        shapeChain δ η a h A N a =ᶠ[𝓝ˢ (Icc r₁ r₂)] χ a) ∧
      (∀ᶠ ℓ in 𝓝 b, shapeChain δ η a h A N ℓ = shapeChain δ η a h A N b) ∧
      (∀ r ∈ Icc r₁ r₂, ∃ ℓ ∈ Icc a b, shapeChain δ η a h A N b r ≤ χ ℓ r + ε) ∧
      (∀ r ∈ Icc r₁ r₂, χ b r - ε < shapeChain δ η a h A N b r) ∧
      (∀ x ∈ Icc a b ×ˢ Icc r₃ r₂, ∀ k ≤ 2,
        |iteratedDeriv k (shapeChain δ η a h A N x.1) x.2 - iteratedDeriv k (χ x.1) x.2| < τ) ∧
      (∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a (ℓ - ε), ∀ r ∈ Icc r₁ r₂,
        χ ℓ' r - ε ≤ shapeChain δ η a h A N ℓ r) ∧
      ∀ ℓ ∈ Icc a b, ∀ r ∈ Icc r₁ r₂, ∃ ℓ' ∈ Icc a (min b (ℓ + ε)),
        deriv (χ ℓ') r - ε ≤ deriv (shapeChain δ η a h A N ℓ) r := by
  have hband : Icc a b ×ˢ Icc r₃ r₂ ⊆ U := fun x hx ↦ hEU (Or.inr hx)
  -- A bound `G₀` for the slopes of the `χ ℓ` on the rectangle, and on the band a rate `m` of
  -- increase in `ℓ` and a Lipschitz bound `L` in `ℓ` for the slopes; last, a bound `C₀ / δ` for
  -- the curvature of `smoothedAbs δ`.
  obtain ⟨G₀, hG₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (ContinuousOn.deriv_of_iteratedDeriv hcont one_le_two)
  obtain ⟨m, hm, hrate⟩ := isCompact_Icc.exists_pos_mul_sub_le_sub_of_deriv_pos hU hband
    (hsmooth.of_le (by norm_cast)) hmono
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_abs_deriv_sub_le_mul hU hband
    (hsmooth.of_le (by norm_cast))
  obtain ⟨C₀, hC₀⟩ := exists_forall_iteratedDeriv_two_smoothedAbs_le
  have hba : 0 < b - a := sub_pos.2 hab
  have hG : 0 < |G₀| + 1 := by positivity
  -- The constants: the lowering `η`; the error `θ` of the smooth stand-ins, which also bounds the
  -- variation of `χ` over steps in `ℓ` of at most `w`; the ratio `c` of the width `δ = c h` to
  -- the mesh `h`; and a bound `h₀` for the mesh.
  obtain ⟨η, hη, hηη₁, hητ⟩ : ∃ η > 0, η ≤ η₁ / 2 ∧ η ≤ τ / 4 :=
    ⟨min (η₁ / 2) (τ / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ, hθ, hθε, hθη, hθ1, hθκ⟩ : ∃ θ > 0, θ ≤ ε / 2 ∧ θ ≤ η / 8 ∧ θ ≤ 1 ∧ θ ≤ κ / 2 :=
    ⟨min (min (ε / 2) (η / 8)) (min 1 (κ / 2)), by positivity, by simp⟩
  obtain ⟨c, hc0, hcm, hcε, hcG, hcη, hcκ, hcκ'⟩ : ∃ c > 0, c ≤ m / 2 ∧ c ≤ ε / (b - a) ∧
      c ≤ r₁ / (|G₀| + 1) ∧ c ≤ η / 4 ∧ c ≤ κ / (2 * (b - a)) ∧ c ≤ κ / 2 :=
    ⟨min (min (min (m / 2) (ε / (b - a))) (min (r₁ / (|G₀| + 1)) (η / 4)))
      (min (κ / (2 * (b - a))) (κ / 2)), by positivity, by simp⟩
  obtain ⟨w, hw, hu⟩ :=
    isCompact_Icc.exists_pos_abs_iteratedDeriv_sub_lt_of_continuousOn (n := 2) hcont hθ
  obtain ⟨h₀, hh₀, hh₀w, hh₀1, hh₀τ, hh₀ε⟩ :
      ∃ h₀ > 0, h₀ ≤ w ∧ h₀ ≤ 1 ∧ h₀ ≤ τ * c / (max C₀ 0 * L ^ 2 + 1) ∧ h₀ ≤ ε :=
    ⟨min (min w 1) (min (τ * c / (max C₀ 0 * L ^ 2 + 1)) ε), by positivity, by simp⟩
  -- The mesh `t i = a + i h`, `i ≤ N`, of size `h = (b - a) / N < h₀`, and the width `δ = c h`.
  obtain ⟨N, hN0, h, hh, hhh₀, hNh, t, ht, htI⟩ := exists_mesh_Icc hab hh₀
  have hδ : 0 < c * h := mul_pos hc0 hh
  have hδc : c * h ≤ c := mul_le_of_le_one_right hc0.le (hhh₀.le.trans hh₀1)
  have hX := (le_div_iff₀ (by positivity)).1 (hhh₀.le.trans hh₀τ)
  obtain ⟨A, hA⟩ := exists_shapeChain_of_mesh (δ := c * h) (θ := θ) (κ := κ) (G := |G₀| + 1)
    hr₁₃ hC2 hU hEU hsmooth hrate hL (le_max_right C₀ 0)
    (fun s ↦ (hC₀ _ hδ s).trans (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le)) hstab
    (fun x hx ↦ by linarith [(Real.norm_eq_abs _).symm.trans_le (hG₀ x hx), le_abs_self G₀])
    hN0 (by linarith) ht htI
    (fun k hk r hr ℓ hℓ ℓ' hℓ' hl ↦ hu k hk r hr ℓ hℓ ℓ' hℓ' (hl.trans (hhh₀.le.trans hh₀w)))
    hδ hh hη hθ (by linarith) (by linarith) (by nlinarith) (by nlinarith [sq_nonneg h])
    (by linarith) hητ (by linarith) (hhh₀.le.trans hh₀ε) (by linarith)
    (by rw [mul_left_comm, hNh]; linarith [(le_div_iff₀ hba).1 hcε]) (by linarith)
  exact ⟨c * h, hδ, η, hη, h, hh, N, A, |G₀| + 1, hA.1, by nlinarith [(le_div_iff₀ hG).1 hcG],
    by nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * (b - a))).1 hcκ], hA.2⟩

/-- **A smooth weakly increasing chain of `i`-convex shapes.** Let `χ ℓ`, `ℓ ∈ [a, b]`, be
`i`-convex shapes on `[r₁, r₂]`, `r₁ > 0`, `C²` there with value and first two derivatives
continuous in `(ℓ, r)`, and let the family be smooth on an open set `U` that contains
`{a} × [r₁, r₂]` and the band `[a, b] × [r₃, r₂]`, `r₁ ≤ r₃`, with `∂χ/∂ℓ > 0` on the band.
Then for all `τ, ε > 0` there is a family `C`, smooth on all of `ℝ²`, such that on
`[a, b] × [r₁, r₂]` each `C ℓ` is an `i`-convex shape and `∂C/∂ℓ ≥ 0`; `C` is constant in `ℓ`
near `a` and near `b`, and `C a` equals `χ a` near `[r₁, r₂]`; at each `r ∈ [r₁, r₂]`, `C b r`
is at most `ε` above some `χ ℓ r`, `ℓ ∈ [a, b]`, and more than `χ b r - ε`; on the band,
`C ℓ` is within `τ` of `χ ℓ` in value and first two derivatives; and for `ℓ ∈ [a, b]` and
`r ∈ [r₁, r₂]`, `C ℓ r ≥ χ ℓ' r - ε` for every `ℓ' ∈ [a, ℓ - ε]`, and
`deriv (C ℓ) r ≥ deriv (χ ℓ') r - ε` for some `ℓ' ∈ [a, min b (ℓ + ε)]`. -/
theorem exists_monotone_shapeChain {a b r₃ τ ε : ℝ} {U : Set (ℝ × ℝ)} (hr₁ : 0 < r₁)
    (hab : a < b) (hr₁₃ : r₁ ≤ r₃)
    (hC2 : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, ContDiffAt ℝ 2 (χ x.1) x.2)
    (hc : ∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, IsConvexShapeAt (χ x.1) x.2)
    (hcont : ∀ k ≤ 2, ContinuousOn (fun x : ℝ × ℝ ↦ iteratedDeriv k (χ x.1) x.2)
      (Icc a b ×ˢ Icc r₁ r₂))
    (hU : IsOpen U) (hEU : {a} ×ˢ Icc r₁ r₂ ∪ Icc a b ×ˢ Icc r₃ r₂ ⊆ U)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry χ) U)
    (hmono : ∀ x ∈ Icc a b ×ˢ Icc r₃ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' x.2) x.1)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ C : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry C) ∧
      (∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, IsConvexShapeAt (C x.1) x.2) ∧
      (∀ x ∈ Icc a b ×ˢ Icc r₁ r₂, 0 ≤ deriv (fun ℓ' ↦ C ℓ' x.2) x.1) ∧
      ((∀ᶠ ℓ in 𝓝 a, C ℓ = C a) ∧ C a =ᶠ[𝓝ˢ (Icc r₁ r₂)] χ a) ∧
      (∀ᶠ ℓ in 𝓝 b, C ℓ = C b) ∧
      (∀ r ∈ Icc r₁ r₂, ∃ ℓ ∈ Icc a b, C b r ≤ χ ℓ r + ε) ∧
      (∀ r ∈ Icc r₁ r₂, χ b r - ε < C b r) ∧
      (∀ x ∈ Icc a b ×ˢ Icc r₃ r₂, ∀ k ≤ 2,
        |iteratedDeriv k (C x.1) x.2 - iteratedDeriv k (χ x.1) x.2| < τ) ∧
      (∀ ℓ ∈ Icc a b, ∀ ℓ' ∈ Icc a (ℓ - ε), ∀ r ∈ Icc r₁ r₂, χ ℓ' r - ε ≤ C ℓ r) ∧
      ∀ ℓ ∈ Icc a b, ∀ r ∈ Icc r₁ r₂, ∃ ℓ' ∈ Icc a (min b (ℓ + ε)),
        deriv (χ ℓ') r - ε ≤ deriv (C ℓ) r := by
  -- The margin of stability of the convex shapes `χ ℓ` on the rectangle fixes the chain.
  obtain ⟨η₁, hη₁, hstab⟩ :=
    exists_forall_isConvexShapeAt_of_abs_sub_lt (isCompact_Icc.prod isCompact_Icc) hc hcont
  obtain ⟨δ, hδ, η, hη, h, hh, N, A, G, hA, hδG, -, hr, ha, hb, hlast, hlast', hband, hval,
      hslope⟩ :=
    exists_shapeChain_of_deriv_pos (P := IsConvexShapeAt) hr₁ hab hr₁₃ hC2 hcont hU hEU
      hsmooth hmono hη₁ (fun x hx g hg ↦ hstab g x hx hg) hτ hε one_pos
  refine ⟨shapeChain δ η a h A N, contDiff_shapeChain fun i _ ↦ hA i, fun x hx ↦ ?_,
    fun x _ ↦ (monotone_shapeChain hh hη.le x.2).deriv_nonneg, ha, hb, hlast, hlast', hband, hval,
    hslope⟩
  -- The members are convex shapes.
  obtain ⟨hJ, hAr⟩ := hr x.2 hx.2
  exact isConvexShapeAt_shapeChain hδ hh hη.le
    (fun i _ ↦ ((hA i).of_le (by norm_cast)).contDiffAt) hJ (fun i _ ↦ (hAr i).1)
    (fun i _ ↦ (hAr (i + 1)).2.1) (fun i _ ↦ (le_abs_self _).trans (hAr i).2.2.1)
    (hδG.trans hx.2.1) x.1

end SymplecticGeometry

end
