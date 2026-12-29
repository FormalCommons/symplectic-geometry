/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve

/-!
# Smooth maps into the smooth locus, from the base point and one cross ratio

A map `f` into the smooth locus `curveSmoothLocus L` of the universal curve
(`Smooth/UniversalCurve.lean`) is read in the product chart `fibreCoordChart` for the triple
`t = curveSmoothLocusTriple (f x)` of its value at `x`: the first coordinate is the base point
`proj (f y)`, the second the affine reading of the value of `f y` at the quadruple
`t.snocNone`. This file gives a criterion for `f` to be smooth within `s` at `x` that asks only
for these two functions, up to functions that agree with them near `x` within `s`:

* the base point agrees with a map `B` that is smooth within `s` at `x`;
* the value at `t.snocNone` agrees with a map `g` that is continuous within `s` at `x` and whose
  affine reading is smooth within `s` at `x`.

The continuity of `B` and of `g` keeps `f y` in the source of the chart for `y` near `x`
(`eventually_mem_uniqueCoordLocus_of_continuousWithinAt`, `StableCurve/ProjOpen.lean`), since
`g x` is finite, and then `contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart` applies.
The first step holds for any map into `Moduli (Option L)` and any triple `t`: it stays in the
source of `fibreCoordChart h t` near a point where it lies there, as soon as its base point and
its value at `t.snocNone` are continuous
(`eventually_mem_fibreCoordChart_source_of_continuousWithinAt`).

## Main results

* `SymplecticGeometry.StableCurve.eventually_mem_fibreCoordChart_source_of_continuousWithinAt`:
  a map stays in the source of a product chart near a point of it.
* `SymplecticGeometry.StableCurve.contMDiffWithinAt_curveSmoothLocus_of_proj_of_affineChart`:
  the criterion above.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

open scoped Moduli

/-- **A map stays in the source of the product chart near a point of it.** If `f x` lies in the
source of `fibreCoordChart h t`, and the projection `proj h ∘ f` and the value of `f` at the
quadruple `some (t 0), some (t 1), some (t 2), none` are continuous within `s` at `x`, then near
`x` within `s`, `f` takes its values in that source. -/
theorem eventually_mem_fibreCoordChart_source_of_continuousWithinAt {L : Type*} [Fintype L]
    (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) {X : Type*} [TopologicalSpace X]
    {f : X → Moduli (Option L)} {s : Set X} {x : X} (hx : f x ∈ (fibreCoordChart h t).source)
    (hp : ContinuousWithinAt (proj h ∘ f) s x)
    (hc : ContinuousWithinAt (fun y ↦ (f y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone) s x) :
    ∀ᶠ y in 𝓝[s] x, f y ∈ (fibreCoordChart h t).source := by
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff h t).1 hx
  filter_upwards [eventually_mem_uniqueCoordLocus_of_continuousWithinAt t h huniq hp hc,
    hc.eventually_ne hfin] with y hy1 hy2
  exact (mem_fibreCoordChart_source_iff h t).2 ⟨hy1, hy2⟩

variable {L : Type*} [Fintype L] [hL : Fact (3 ≤ Fintype.card L)]

/-- **Smoothness into the smooth locus from the base point and one cross ratio.** Let `f` map a
manifold `N` to `curveSmoothLocus L`, and let `x ∈ s`, with `t` the triple
`curveSmoothLocusTriple (f x)` of the chart at `f x`. Suppose that, near `x` within `s`, the base
point `proj (f y)` is `B y` and the value of `f y` at the quadruple `t.snocNone` is `g y`, where
`B` is `C^n` within `s` at `x`, `g` is continuous within `s` at `x`, and
`y ↦ OnePoint.affineChart (g y)` is `C^n` within `s` at `x`. Then `f` is `C^n` within `s` at `x`
in the product charts of the smooth locus. -/
theorem contMDiffWithinAt_curveSmoothLocus_of_proj_of_affineChart {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞} {f : N → curveSmoothLocus L} {s : Set N}
    {x : N} (hx : x ∈ s) {B : N → Moduli L} {g : N → OnePoint ℂ}
    (hpB : ∀ᶠ y in 𝓝[s] x, proj hL.out (f y : Moduli (Option L)) = B y)
    (hfg : ∀ᶠ y in 𝓝[s] x, ((f y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (curveSmoothLocusTriple (f x)).snocNone = g y)
    (hB : ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) n B s x)
    (hgc : ContinuousWithinAt g s x)
    (hg : ContMDiffWithinAt I 𝓘(ℝ, ℂ) n (fun y ↦ OnePoint.affineChart (g y)) s x) :
    ContMDiffWithinAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) n
      f s x := by
  set t := curveSmoothLocusTriple (f x)
  have hpB₀ := hpB.self_of_nhdsWithin hx
  have hfg₀ := hfg.self_of_nhdsWithin hx
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff hL.out t).1
    (mem_fibreCoordChart_curveSmoothLocusTriple_source (f x))
  -- The base point and the value at `t.snocNone` are continuous within `s` at `x`.
  have hp : ContinuousWithinAt (fun y ↦ proj hL.out (f y : Moduli (Option L))) s x :=
    hB.continuousWithinAt.congr_of_eventuallyEq hpB hpB₀
  have hc : ContinuousWithinAt (fun y ↦ ((f y : Moduli (Option L)) :
      (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone) s x :=
    hgc.congr_of_eventuallyEq hfg hfg₀
  -- Near `x` within `s`, `f` stays in the source of the chart for `t`.
  have hmem : ∀ᶠ y in 𝓝[s] x, (f y : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source := by
    filter_upwards [eventually_mem_uniqueCoordLocus_of_continuousWithinAt t hL.out huniq hp hc,
      hc.eventually_ne hfin] with y hy1 hy2
    exact (mem_fibreCoordChart_source_iff hL.out t).2 ⟨hy1, hy2⟩
  have hchart : ∀ᶠ y in 𝓝[s] x, fibreCoordChart hL.out t (f y) =
      (B y, OnePoint.affineChart (g y)) := by
    filter_upwards [hpB, hfg] with y hy1 hy2
    rw [fibreCoordChart_apply, hy1, hy2]
  have hchart₀ := hchart.self_of_nhdsWithin hx
  exact contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart hmem
    (hB.congr_of_eventuallyEq hpB hpB₀)
    (hg.congr_of_eventuallyEq (hchart.mono fun y hy ↦ by dsimp only; rw [hy])
      (by rw [hchart₀]))

end SymplecticGeometry.StableCurve

end
