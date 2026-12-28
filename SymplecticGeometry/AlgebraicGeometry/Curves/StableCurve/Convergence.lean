/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Topology.Separation.Hausdorff

/-!
# Convergence of trees of spheres through Möbius maps of the components

A criterion for a sequence of trees of spheres `C' n` to converge to a tree of spheres `C` in the
space of stable curves, in the form in which a bubbling analysis produces it. Each component `v`
of `C` is followed along the sequence by a component `f n v` of `C' n`, read in the coordinate of
`v` through a Möbius map `g n v` (in the notation of McDuff–Salamon, `g n v` is the inverse of the
reparametrization of the component `v` in the `n`-th curve). If, for every component `v` and every
label `i`, the projection of the mark `i` of `C' n` onto `f n v`, read through `g n v`, tends to
the projection of the mark `i` of `C` onto `v` (the mark itself when it lies on `v`, and otherwise
the flag point of `v` toward the component that carries it), then the cross ratios of `C' n` tend
to those of `C`. Indeed the cross ratio of a quadruple of labels is the extended cross ratio of
their projections onto a component of `C` where these are injective away from one position
(`TreeCurve.crossRatios_eq_crossRatioExtend`), which does not change under a Möbius map
(`OnePoint.crossRatioExtend_smul`) and is continuous at such a quadruple
(`OnePoint.continuousAt_crossRatioExtend`); eventually the projections onto `f n v` are injective
away from the same position too.

The form for points of the universal curve adds a point `x' n` of the glued curve of each `C' n`,
marked as `none` by `TreeCurve.addMark`, and a point `z` of a component `v` of `C` that is neither
a node point nor a mark, marked by `TreeCurve.markAt`. If, besides the marks, the projections of
`x' n` onto the components `f n w`, read through `g n w`, tend to those of `z`, the points of the
trees with the new mark converge too. When `x' n` is a point `z' n` of `f n v` and the components
`f n w` for `w ≠ v` eventually differ from `f n v`, it is enough that `g n v • z' n` tends to `z`
and that the flag points on `f n w` toward `f n v`, read through `g n w`, tend to the flag point
on `w` toward `v`.

Only the projections of the marks and of the new point enter: the convergence of the Möbius maps
of two components to each other, which McDuff–Salamon also ask for in Gromov convergence, is not
needed for the convergence of the cross ratios.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_crossRatios_of_tendsto_smul_pointToward`: the
  cross ratios converge when the projections of the marks converge up to Möbius maps.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_toModuli_of_tendsto_smul_pointToward`: the
  same for the points of stable trees of spheres in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_toModuli_addMark_of_tendsto_smul`:
  the form for points of the universal curve.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_toModuli_markAt_of_tendsto_smul`: its special
  case for points on the followed component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.5 and Appendix D.
-/

public section

open Filter Set Topology TauCeti NodalGluing
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve.TreeCurve

universe u

variable {L : Type u} {ι : Type*} {l : Filter ι}

/-- **Convergence of cross ratios through Möbius maps of the components.** Let `C` and `C' n` be
trees of spheres with marks labelled by `L`, `f n v` a component of `C' n` for each component `v`
of `C`, and `g n v` a Möbius map. If for every component `v` and label `i` the projection of the
mark `i` of `C' n` onto `f n v`, moved by `g n v`, tends to the projection of the mark `i` of `C`
onto `v`, then the cross ratios of `C' n` tend to those of `C`. -/
theorem tendsto_crossRatios_of_tendsto_smul_pointToward {C : TreeCurve L} {C' : ι → TreeCurve L}
    (f : ∀ n, C.V → (C' n).V) (g : ι → C.V → PGL(2, ℂ))
    (h : ∀ v i, Tendsto (fun n ↦ g n v • (C' n).pointToward (f n v) i) l
      (𝓝 (C.pointToward v i))) :
    Tendsto (fun n ↦ (C' n).crossRatios) l (𝓝 C.crossRatios) := by
  refine tendsto_pi_nhds.2 fun q ↦ ?_
  obtain ⟨v, hv⟩ : ∃ v, InjOn (fun m ↦ C.pointToward v (q m)) {3}ᶜ :=
    ⟨_, Fin.injOn_compl_singleton_three_iff.2
      (C.pairwise_ne_pointToward_crossRatioComponent q)⟩
  -- The projections onto `f n v`, moved by `g n v`, as a quadruple.
  have hq : Tendsto (fun n m ↦ g n v • (C' n).pointToward (f n v) (q m)) l
      (𝓝 fun m ↦ C.pointToward v (q m)) :=
    tendsto_pi_nhds.2 fun m ↦ h v (q m)
  rw [crossRatios_eq_crossRatioExtend hv.noThreeCoincide]
  refine ((OnePoint.continuousAt_crossRatioExtend hv).tendsto.comp hq).congr' ?_
  filter_upwards [hq.eventually (hv.eventually_injOn (toFinite _))] with n hn
  have hn' : InjOn (fun m ↦ (C' n).pointToward (f n v) (q m)) {3}ᶜ :=
    fun a ha b hb hab ↦ hn ha hb (congrArg (g n v • ·) hab)
  rw [Function.comp_apply, OnePoint.crossRatioExtend_smul,
    crossRatios_eq_crossRatioExtend hn'.noThreeCoincide]

variable [Fintype L]

/-- **Convergence of stable trees of spheres through Möbius maps of the components.** Let `C` and
`C' n` be stable trees of spheres with marks labelled by `L`, `f n v` a component of `C' n` for
each component `v` of `C`, and `g n v` a Möbius map. If for every component `v` and label `i` the
projection of the mark `i` of `C' n` onto `f n v`, moved by `g n v`, tends to the projection of
the mark `i` of `C` onto `v`, then the points of `C' n` in the space of stable curves tend to the
point of `C`. -/
theorem tendsto_toModuli_of_tendsto_smul_pointToward {C : TreeCurve L} (hC : C.IsStable)
    {C' : ι → TreeCurve L} (hC' : ∀ n, (C' n).IsStable)
    (f : ∀ n, C.V → (C' n).V) (g : ι → C.V → PGL(2, ℂ))
    (h : ∀ v i, Tendsto (fun n ↦ g n v • (C' n).pointToward (f n v) i) l
      (𝓝 (C.pointToward v i))) :
    Tendsto (fun n ↦ (C' n).toModuli (hC' n)) l (𝓝 (C.toModuli hC)) := by
  rw [tendsto_subtype_rng]
  simpa only [coe_toModuli] using tendsto_crossRatios_of_tendsto_smul_pointToward f g h

variable [DecidableEq L]

/-- **Convergence of points of the universal curve through Möbius maps of the components.** Let
`C` and `C' n` be stable trees of spheres with marks labelled by `L`, followed along the sequence
by components `f n v` of `C' n` and Möbius maps `g n v` such that the projections of the marks
converge, as in `tendsto_toModuli_of_tendsto_smul_pointToward`. Let `x' n` be a point of the
glued curve of `C' n`, and `z` a point of a component `v` of `C` that is neither a node point nor
a mark. If for every component `w` of `C` the projection of `x' n` onto `f n w`, moved by
`g n w`, tends to the projection of `z` onto `w`, then the points of the trees with the new mark
`none` at `x' n` tend to the point of the tree with the new mark `none` at `z`. -/
theorem tendsto_toModuli_addMark_of_tendsto_smul {C : TreeCurve L}
    (hC : C.IsStable) {C' : ι → TreeCurve L} (hC' : ∀ n, (C' n).IsStable)
    (f : ∀ n, C.V → (C' n).V) (g : ι → C.V → PGL(2, ℂ))
    (h : ∀ v i, Tendsto (fun n ↦ g n v • (C' n).pointToward (f n v) i) l
      (𝓝 (C.pointToward v i)))
    (x' : ∀ n, GluedCurve (C' n).data) {v : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v)
    (hx : ∀ w, Tendsto (fun n ↦ g n w • (C' n).pointTowardPoint (f n w) (x' n)) l
      (𝓝 (C.pointTowardPoint w (Quotient.mk _ ⟨v, z⟩)))) :
    Tendsto (fun n ↦ ((C' n).addMark (x' n)).toModuli ((hC' n).addMark (x' n))) l
      (𝓝 ((C.markAt v z hz).toModuli (hC.markAt v z hz))) := by
  choose e he using fun n ↦ (C' n).exists_pointToward_addMark (x' n)
  refine tendsto_toModuli_of_tendsto_smul_pointToward (hC.markAt v z hz) _
    (fun n w ↦ e n (f n w)) g fun w i ↦ ?_
  cases i with
  | none =>
    simpa only [(he _ _).1, pointToward_markAt_none] using hx w
  | some i =>
    simpa only [(he _ _).2, pointToward_markAt_some] using h w i

/-- **Convergence of points of the universal curve on a followed component.** In the setting of
`tendsto_toModuli_addMark_of_tendsto_smul`, let `z' n` be a point of the
component `f n v` of `C' n`, and suppose that for every component `w ≠ v` of `C` the component
`f n w` eventually differs from `f n v`, and the flag point on `f n w` toward `f n v`, moved by
`g n w`, tends to the flag point on `w` toward `v`. If `g n v • z' n` tends to `z`, then the points
of the trees with the new mark `none` at `z' n` tend to the point of the tree with the new mark
`none` at `z`. -/
theorem tendsto_toModuli_markAt_of_tendsto_smul {C : TreeCurve L}
    (hC : C.IsStable) {C' : ι → TreeCurve L} (hC' : ∀ n, (C' n).IsStable)
    (f : ∀ n, C.V → (C' n).V) (g : ι → C.V → PGL(2, ℂ))
    (h : ∀ v i, Tendsto (fun n ↦ g n v • (C' n).pointToward (f n v) i) l
      (𝓝 (C.pointToward v i)))
    {v : C.V} (hf : ∀ w, w ≠ v → ∀ᶠ n in l, f n w ≠ f n v)
    (hflag : ∀ w, w ≠ v → Tendsto (fun n ↦ g n w • (C' n).flagPointToward (f n w) (f n v)) l
      (𝓝 (C.flagPointToward w v)))
    {z' : ι → OnePoint ℂ} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (hz' : Tendsto (fun n ↦ g n v • z' n) l (𝓝 z)) :
    Tendsto (fun n ↦ ((C' n).addMark (Quotient.mk _ ⟨f n v, z' n⟩)).toModuli
      ((hC' n).addMark _)) l (𝓝 ((C.markAt v z hz).toModuli (hC.markAt v z hz))) := by
  refine tendsto_toModuli_addMark_of_tendsto_smul hC hC' f g h _ hz fun w ↦ ?_
  obtain rfl | hw := eq_or_ne w v
  · simpa only [pointTowardPoint_mk_self] using hz'
  · rw [pointTowardPoint_mk_of_ne C hw.symm]
    refine (hflag w hw).congr' ?_
    filter_upwards [hf w hw] with n hn
    rw [pointTowardPoint_mk_of_ne _ hn.symm]

end SymplecticGeometry.StableCurve.TreeCurve

end
