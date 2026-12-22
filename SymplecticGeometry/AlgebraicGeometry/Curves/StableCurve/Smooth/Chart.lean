/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Analysis.Calculus.Deriv.Slope
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FirstJet
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.Topology.Compactification.OnePoint.Division
import TauCeti.Topology.Constructions.Pi

/-!
# The labels and coordinates of the cross-ratio chart at a stable tree

Near the class of a stable tree of spheres `C`, the moduli space of stable curves is charted by
cross ratios of the marks, as in McDuff–Salamon [McDuffSalamon2012], Appendix D. This file
chooses the labels that these cross ratios are read from.

* For each component `v`, three labels whose marks project onto `v` at pairwise distinct points.
  They normalize the sphere of `v`, and the positions of the other special points of `v` in this
  normalization are the coordinates along the stratum of `C`.
* For each node `f`, four labels `a, b, c, d`: the marks of `a` and `b` project onto the first
  end `C.data.fst f` of `f` at two distinct points other than the point of `f`, and those of `c`
  and `d` project onto the second end `C.data.snd f` at two distinct points other than the point
  of `f`. So `f` is the only node that separates `{a, b}` from `{c, d}`, and the cross ratio of
  the four marks gives the gluing parameter of `f`. On the first end, the marks of `c` and `d` both
  project to the point of `f` (`TreeCurve.ChartLabels.pointToward_fst_quad_two`,
  `TreeCurve.ChartLabels.pointToward_fst_quad_three`), so that cross ratio vanishes at `C`.

All these labels are taken from one system of representatives `TreeCurve.ChartLabels.rep`: for
each component `v` and each special point `x` of `v`, a label whose mark projects onto `v` at `x`.
The system is consistent across each node: the representative of the flag point of one end
toward the other is also the representative, on the other end, of the point that its mark
projects to there (`TreeCurve.ChartLabels.rep_pointToward_snd_rep_fst`,
`TreeCurve.ChartLabels.rep_pointToward_fst_rep_snd`). The triple of `v` consists of
representatives on `v`. For a node `f`, `a` is the representative of the flag point of the second
end and `c` that of the flag point of the first end, so by consistency `a` is a representative on
the first end and `c` one on the second; `b` is a representative on the first end and `d` one on
the second. A stable tree has such a system: represent each special point by the least label, for
a fixed order on `L`, whose mark projects onto it.

The triples of the components already pin down the points of `Moduli L` near `C.toModuli hC`.
Any three labels see some component of `C` (`TreeCurve.median`), on which their normalized
coordinates with respect to the triple of that component are pairwise distinct at `C`, hence also
nearby. The change of normalizing triple of `NormalizedCoords.lean`
(`eq_of_forall_normalizedCoords_eq`) then shows that on a neighbourhood of `C.toModuli hC`, a
point is determined by its normalized coordinates with respect to these triples
(`TreeCurve.exists_mem_nhds_eq_of_forall_normalizedCoords_eq`).

The coordinates of the chart are indexed by `TreeCurve.ChartLabels.CoordIndex`. The special
points of `C` are named by the branches of its nodes and by its labels, as in
`TauCeti.NodalGluing.Marking.specialPoint`, the same names that the stratum parameters of the
plumbing in `Smooth/Plumbing.lean` use. On each component, three of them sit at the projections
of the marks of its triple: these are the triple points (`TreeCurve.ChartLabels.IsTriplePoint`),
three for each component (`TreeCurve.ChartLabels.triplePointEquiv`). The coordinates are the
other special points and the nodes. There are `2 #nodes + card L` special points and one more
component than nodes in a tree (Tau Ceti's `TauCeti.NodalGluing.natCard_add_one_of_isTree`), so
there are `card L - 3` coordinates.

Each coordinate reads a cross ratio at a quadruple of labels,
`TreeCurve.ChartLabels.coordQuad`. For a special point `p` that is not a triple point, it is the
triple of the component of `p` followed by the representative of `p`
(`TreeCurve.ChartLabels.StratumIndex.label`); at `C` its cross ratio is the position of `p` in
the coordinate of its component that sends the triple points to `0`, `1`, `∞`. For a node `f`
with quadruple `a, b, c, d`, it is `c, b, a, d`: in the convention of Tau Ceti's
`OnePoint.crossRatio`, its cross ratio is the image of the mark of `d` under the Möbius map that
sends those of `a`, `b`, `c` to `∞`, `1`, `0`, and it vanishes at `C`.

The cross-ratio chart `TreeCurve.crossRatioChart C hC : Moduli L → (Fin (card L - 3) → ℂ)` reads
these cross ratios in `ℂ` through Tau Ceti's affine chart `OnePoint.affineChart` of the Riemann
sphere, in the order that `TreeCurve.ChartLabels.coordIndexEquiv` gives. All of them are finite
at the class `C.toModuli hC` of `C`, so `C.toModuli hC` lies in the open set
`TreeCurve.crossRatioChartSource C hC` where they are finite, on which the chart is continuous.

At gluing parameters `0` the plumbing `TreeCurve.plumb C hC s 0` is the point of the
deformation of `C` along its stratum (`TreeCurve.plumb_eq_toModuli_stratumDeform`). When `s`
vanishes at the triple points, these stay in place, so the cross ratio of a stratum coordinate
`i` is the cross ratio of the fixed triple points of its component and of the moved special point
of `i` (`TreeCurve.ChartLabels.crossRatios_stratumDeform_coordQuad_stratum`): a Möbius
transformation of the position `stratumCoord C i.val + s i.val`, finite at `s = 0`. Read in the
affine chart, its derivative there is nonzero
(`OnePoint.deriv_affineChart_pgl_smul_coe_ne_zero`), so that coordinate depends only on `s i.val`,
with nonzero derivative at `0` (`TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_stratum`).
To compare the chart with the plumbing of `Smooth/Plumbing.lean`, a point `y` of the coordinate
space `Fin (card L - 3) → ℂ` gives parameters of the plumbing,
`TreeCurve.ChartLabels.plumbParams`: each stratum coordinate becomes the stratum parameter of
its special point, each triple point keeps the parameter `0`, and each node coordinate becomes
the gluing parameter of its node. The chart of the plumbing `TreeCurve.plumbChart C hC` sends
`y` to the cross-ratio chart of `TreeCurve.plumb C hC` at these parameters. Near `0` the cross
ratios of the plumbing are quotients of polynomials (`TreeCurve.eventually_coe_plumb`), so each
coordinate of the chart of the plumbing is a quotient of two polynomials in `y` whose denominator
does not vanish at `0`, where the cross ratio is finite. So the chart of the plumbing is analytic,
and in particular smooth, on a neighbourhood of `0`.

The coordinate of a node `f` stays `0` at the plumbing `TreeCurve.plumb C hC s t` near `(0, 0)`
wherever `t f = 0` (`TreeCurve.eventually_crossRatioChart_plumb_node_eq_zero`). Every component
lies on one side of `f` (`TreeCurve.ChartLabels.crosses_quad_or_crosses_quad`): seen from it,
the branch over `f` toward the other side lies on the paths to the marks of the two labels of the
quadruple of `f` on that side. Their vectors on the component are then dependent
(`TreeCurve.det_markVector_eq_zero_of_crosses`), so the numerator of the cross ratio of the
plumbing vanishes, while its denominator does not, since the cross ratio of `C` is finite.

Along the line of the plumbing `TreeCurve.plumb C hC 0 (Pi.single f τ)` of `Smooth/Plumbing.lean`
on which only the gluing parameter `τ` of a node `f` moves, the coordinate of `f` has a nonzero
derivative at `τ = 0` (`TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_node`). The plumbing
computes the cross ratio of the quadruple of `f` on its first end
(`TreeCurve.ChartLabels.plumbComponent_coordQuad_node`), since that is the only component onto which
the marks of the labels `c`, `b`, `a` project at pairwise distinct points
(`TreeCurve.eq_of_injective_pointToward`). The vectors of the marks of `a` and `b` on
the first end, and those of `c` and `d` on the second end, do not depend on `τ`, since the paths
to these marks do not cross `f` (`TreeCurve.markVector_congr_of_crosses`). On the first end the
vectors of `c` and `d` are their vectors on the second end moved by the plumbing matrix of the
branch `(f, false)`, of determinant `-τ`. So the numerator of the cross ratio is `τ` times a
nonzero constant, while its denominator does not vanish at `τ = 0`.

These facts make the derivative `D` of the chart of the plumbing at `0` injective
(`TreeCurve.injective_fderiv_plumbChart`). A node row of `D` is a nonzero multiple of its own
coordinate (`TreeCurve.exists_fderiv_plumbChart_node`): it vanishes on the vectors whose
coordinate of that node vanishes, since along them the node coordinate of the plumbing stays
`0`, and its diagonal entry is the derivative in the gluing parameter of the node. On the vectors
whose node coordinates all vanish, a stratum row of `D` is a nonzero multiple of its own
coordinate (`TreeCurve.exists_fderiv_plumbChart_stratum`). So a vector in the kernel of `D` has
node coordinates `0`, and then stratum coordinates `0`. In finite dimension `D` is then
invertible (`TreeCurve.plumbChartFDerivEquiv`), and it is a strict derivative since the chart is
smooth near `0`. Mathlib's inverse function theorem
`HasStrictFDerivAt.toOpenPartialHomeomorph` then makes the chart of the plumbing a homeomorphism
of an open neighbourhood of `0` onto an open neighbourhood of its value at `0`
(`TreeCurve.plumbChartOpenPartialHomeomorph`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels`: a choice of such triples and
  quadruples of labels for a tree of spheres, taken from a consistent system of
  representatives, with the properties above.
* `SymplecticGeometry.StableCurve.TreeCurve.chartLabels`: a fixed choice of chart labels for a
  stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.CoordIndex`: the indices of the
  coordinates of the chart, and
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.coordIndexEquiv`: their equivalence with
  `Fin (Fintype.card L - 3)`.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.coordQuad`: the quadruple of labels of
  each coordinate.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioChart`: the cross-ratio chart at a stable
  tree, and `SymplecticGeometry.StableCurve.TreeCurve.crossRatioChartSource`: the open set where
  the cross ratios that it reads are finite.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.plumbParams`: the parameters of the
  plumbing at a point of the coordinate space, and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbChart`: the cross-ratio chart of the plumbing
  at these parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbChartFDerivEquiv`: the derivative of the chart
  of the plumbing at `0`, as a continuous linear automorphism, and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbChartOpenPartialHomeomorph`: the chart of the
  plumbing as a homeomorphism near `0`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_chartLabels`: a stable tree has chart labels.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.rep_pointToward_fst_quad_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.rep_pointToward_snd_quad_two`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.StratumIndex.rep_pointToward_label`: the
  labels of a node and of a stratum coordinate are representatives on their components.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_mem_nhds_eq_of_forall_normalizedCoords_eq`:
  near the point of a stable tree, a point of `Moduli L` is determined by its normalized
  coordinates with respect to triples of labels that see the components of the tree.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.natCard_coordIndex`: the chart has
  `Fintype.card L - 3` coordinates.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.crossRatios_coordQuad_ne_infty`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.crossRatios_coordQuad_node`: at `C` every
  chosen cross ratio is finite, and that of a node vanishes.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_mem_crossRatioChartSource`,
  `SymplecticGeometry.StableCurve.TreeCurve.isOpen_crossRatioChartSource`,
  `SymplecticGeometry.StableCurve.TreeCurve.continuousOn_crossRatioChart`: the chart is
  continuous on an open neighbourhood of the class of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_stratum`: at
  gluing parameters `0` and stratum parameters that fix the triple points, a stratum coordinate
  of the plumbing is a function of its own parameter with nonzero derivative at `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_plumb_plumbParams`: the
  plumbing at these parameters is continuous near `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_plumbChart_coordIndexEquiv_eq_div`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_analyticAt_plumbChart`,
  `SymplecticGeometry.StableCurve.TreeCurve.contDiffAt_plumbChart`: near `0` the chart of the
  plumbing is a quotient of polynomials with nonvanishing denominators, so it is analytic and
  smooth there.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_plumb_coordQuad_node_eq_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_crossRatioChart_plumb_node_eq_zero`: near
  `(0, 0)`, the cross ratio and the coordinate of a node at the plumbing vanish wherever its
  gluing parameter does.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_node`: the
  coordinate of a node, along the plumbing in its gluing parameter alone, has a nonzero derivative
  at `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.injective_fderiv_plumbChart`,
  `SymplecticGeometry.StableCurve.TreeCurve.hasStrictFDerivAt_plumbChart`: the derivative of the
  chart of the plumbing at `0` is injective, and invertible as a strict derivative.
* `SymplecticGeometry.StableCurve.TreeCurve.zero_mem_plumbChartOpenPartialHomeomorph_source`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_plumbChartOpenPartialHomeomorph`: the chart of
  the plumbing is a homeomorphism of a neighbourhood of `0` onto an open set.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Filter Function OnePoint Set Topology
open scoped MatrixGroups

variable {L : Type*} {C : TreeCurve L}

variable (C) in
/-- **The labels of the cross-ratio chart at a tree of spheres.** For each component `v`, three
labels `triple v` whose marks project onto `v` at pairwise distinct points; for each node `f`,
four labels `quad f` such that the marks of `quad f 0` and `quad f 1` project onto the first end
`C.data.fst f` at distinct points other than the flag point of `f`, and those of `quad f 2` and
`quad f 3` project onto the second end `C.data.snd f` at distinct points other than the flag
point of `f`; and a representative `rep v x` for each special point `x` of each component `v`,
consistent across each node, from which these labels are taken: `quad f 0` and `quad f 2`
represent the flag points of `f`, and the other labels are representatives on their ends. A
stable tree has such labels (`nonempty_chartLabels`). -/
structure ChartLabels where
  /-- The three labels that normalize the sphere of a component. -/
  triple : C.V → Fin 3 ↪ L
  /-- The marks of the three labels of `v` project onto `v` at pairwise distinct points. -/
  injective_pointToward_triple (v : C.V) : Injective fun k ↦ C.pointToward v (triple v k)
  /-- The four labels whose cross ratio is the gluing parameter of a node. -/
  quad : C.Flag → Fin 4 ↪ L
  /-- The marks of the first two labels of `f` project to distinct points of the first end. -/
  pointToward_fst_quad_zero_ne_one (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 0) ≠ C.pointToward (C.data.fst f) (quad f 1)
  /-- The mark of the second label of `f` does not project onto the first end at the flag point
  of `f`. -/
  pointToward_fst_quad_one_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 1) ≠ C.flagPointToward (C.data.fst f) (C.data.snd f)
  /-- The marks of the last two labels of `f` project to distinct points of the second end. -/
  pointToward_snd_quad_two_ne_three (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 2) ≠ C.pointToward (C.data.snd f) (quad f 3)
  /-- The mark of the fourth label of `f` does not project onto the second end at the flag point
  of `f`. -/
  pointToward_snd_quad_three_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 3) ≠ C.flagPointToward (C.data.snd f) (C.data.fst f)
  /-- The representative of a point of a component: a label whose mark projects onto the
  component at that point, when the point is special. -/
  rep : C.V → OnePoint ℂ → L
  /-- The mark of the representative of a special point of `v` projects onto `v` at that
  point. -/
  pointToward_rep (v : C.V) {x : OnePoint ℂ} (hx : x ∈ C.marking.specialPoints v) :
    C.pointToward v (rep v x) = x
  /-- The representative of the flag point of the first end of a node toward the second end is
  also the representative, on the second end, of the point that its mark projects to there. -/
  rep_pointToward_snd_rep_fst (f : C.Flag) :
    rep (C.data.snd f) (C.pointToward (C.data.snd f)
        (rep (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f)))) =
      rep (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f))
  /-- The representative of the flag point of the second end of a node toward the first end is
  also the representative, on the first end, of the point that its mark projects to there. -/
  rep_pointToward_fst_rep_snd (f : C.Flag) :
    rep (C.data.fst f) (C.pointToward (C.data.fst f)
        (rep (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f)))) =
      rep (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f))
  /-- The labels of the triple of `v` are representatives on `v`. -/
  rep_pointToward_triple (v : C.V) (k : Fin 3) :
    rep v (C.pointToward v (triple v k)) = triple v k
  /-- The first label of a node is the representative of the flag point of its second end. -/
  quad_zero_eq_rep (f : C.Flag) :
    quad f 0 = rep (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f))
  /-- The second label of a node is a representative on its first end. -/
  rep_pointToward_fst_quad_one (f : C.Flag) :
    rep (C.data.fst f) (C.pointToward (C.data.fst f) (quad f 1)) = quad f 1
  /-- The third label of a node is the representative of the flag point of its first end. -/
  quad_two_eq_rep (f : C.Flag) :
    quad f 2 = rep (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f))
  /-- The fourth label of a node is a representative on its second end. -/
  rep_pointToward_snd_quad_three (f : C.Flag) :
    rep (C.data.snd f) (C.pointToward (C.data.snd f) (quad f 3)) = quad f 3

namespace ChartLabels

variable (l : C.ChartLabels) (f : C.Flag)

/-- The mark of the first label of a node does not project onto the first end at the flag point
of the node. -/
theorem pointToward_fst_quad_zero_ne_flagPointToward :
    C.pointToward (C.data.fst f) (l.quad f 0) ≠
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
  fun h ↦ not_pointToward_fst_eq_and_pointToward_snd_eq f _ ⟨h, by
    rw [l.quad_zero_eq_rep]
    exact l.pointToward_rep _ (flagPointToward_mem_specialPoints (data_fst_ne_data_snd f))⟩

/-- The mark of the third label of a node does not project onto the second end at the flag point
of the node. -/
theorem pointToward_snd_quad_two_ne_flagPointToward :
    C.pointToward (C.data.snd f) (l.quad f 2) ≠
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
  fun h ↦ not_pointToward_fst_eq_and_pointToward_snd_eq f _ ⟨by
    rw [l.quad_two_eq_rep]
    exact l.pointToward_rep _ (flagPointToward_mem_specialPoints (data_fst_ne_data_snd f).symm), h⟩

/-- The mark of the third label of a node projects onto the first end at the flag point of the
node. -/
theorem pointToward_fst_quad_two :
    C.pointToward (C.data.fst f) (l.quad f 2) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (l.pointToward_snd_quad_two_ne_flagPointToward f)

/-- The mark of the fourth label of a node projects onto the first end at the flag point of the
node. -/
theorem pointToward_fst_quad_three :
    C.pointToward (C.data.fst f) (l.quad f 3) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (l.pointToward_snd_quad_three_ne_flagPointToward f)

/-- The mark of the first label of a node projects onto the second end at the flag point of the
node. -/
theorem pointToward_snd_quad_zero :
    C.pointToward (C.data.snd f) (l.quad f 0) =
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f)
    (l.pointToward_fst_quad_zero_ne_flagPointToward f)

/-- The mark of the second label of a node projects onto the second end at the flag point of the
node. -/
theorem pointToward_snd_quad_one :
    C.pointToward (C.data.snd f) (l.quad f 1) =
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f)
    (l.pointToward_fst_quad_one_ne_flagPointToward f)

/-- The first label of a node is a representative on its first end. -/
theorem rep_pointToward_fst_quad_zero :
    l.rep (C.data.fst f) (C.pointToward (C.data.fst f) (l.quad f 0)) = l.quad f 0 := by
  rw [l.quad_zero_eq_rep, l.rep_pointToward_fst_rep_snd]

/-- The first label of a node is a representative on its second end, of the flag point of the
node. -/
theorem rep_pointToward_snd_quad_zero :
    l.rep (C.data.snd f) (C.pointToward (C.data.snd f) (l.quad f 0)) = l.quad f 0 := by
  rw [l.pointToward_snd_quad_zero, l.quad_zero_eq_rep]

/-- The third label of a node is a representative on its second end. -/
theorem rep_pointToward_snd_quad_two :
    l.rep (C.data.snd f) (C.pointToward (C.data.snd f) (l.quad f 2)) = l.quad f 2 := by
  rw [l.quad_two_eq_rep, l.rep_pointToward_snd_rep_fst]

/-- The third label of a node is a representative on its first end, of the flag point of the
node. -/
theorem rep_pointToward_fst_quad_two :
    l.rep (C.data.fst f) (C.pointToward (C.data.fst f) (l.quad f 2)) = l.quad f 2 := by
  rw [l.pointToward_fst_quad_two, l.quad_two_eq_rep]

end ChartLabels

/-- **A stable tree has consistent representatives.** Each special point of each component has a
label whose mark projects onto it, and these can be chosen so that the representative of the
flag point of one end of a node toward the other is also the representative, on the other end, of
the point that its mark projects to there. -/
private theorem exists_rep [Fintype L] (hC : C.IsStable) :
    ∃ ρ : C.V → OnePoint ℂ → L,
      (∀ v {x}, x ∈ C.marking.specialPoints v → C.pointToward v (ρ v x) = x) ∧
      (∀ f : C.Flag, ρ (C.data.snd f) (C.pointToward (C.data.snd f)
          (ρ (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f)))) =
        ρ (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f))) ∧
      ∀ f : C.Flag, ρ (C.data.fst f) (C.pointToward (C.data.fst f)
          (ρ (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f)))) =
        ρ (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f)) := by
  classical
  -- Take the least such label for an order on `L`. The labels that project, on the other end,
  -- to the point of the representative all lie behind the flag point, and the least element of a
  -- set is the least element of every subset that contains it.
  let : LinearOrder L := LinearOrder.lift' _ (Fintype.equivFin L).injective
  choose t _ using exists_embedding_injective_pointToward hC
  -- The least label whose mark projects onto the point.
  obtain ⟨ρ, hmem, hle⟩ : ∃ ρ : C.V → OnePoint ℂ → L,
      (∀ v a, C.pointToward v (ρ v (C.pointToward v a)) = C.pointToward v a) ∧
        ∀ v x b, C.pointToward v b = x → ρ v x ≤ b := by
    refine ⟨fun v x ↦ if h : (Finset.univ.filter fun a ↦ C.pointToward v a = x).Nonempty then
      (Finset.univ.filter fun a ↦ C.pointToward v a = x).min' h else t v 0, fun v a ↦ ?_,
      fun v x b hb ↦ ?_⟩
    · have h : (Finset.univ.filter fun b ↦ C.pointToward v b = C.pointToward v a).Nonempty :=
        ⟨a, by simp⟩
      simpa [h] using Finset.min'_mem _ h
    · have h : (Finset.univ.filter fun a ↦ C.pointToward v a = x).Nonempty := ⟨b, by simp [hb]⟩
      simp only [h, ↓reduceDIte]
      exact Finset.min'_le _ _ (by simp [hb])
  have hρ v {x} (hx : x ∈ C.marking.specialPoints v) : C.pointToward v (ρ v x) = x := by
    obtain ⟨a, rfl⟩ := exists_pointToward_eq hC hx
    exact hmem v a
  -- For components `u ≠ v` such that no mark projects onto both at their flag points toward each
  -- other, the representative of the flag point of `v` toward `u` is a representative on `u`.
  have hcons (v u : C.V) (huv : u ≠ v) (hside : ∀ c, C.pointToward v c = C.flagPointToward v u →
      C.pointToward u c ≠ C.flagPointToward u v) :
      ρ u (C.pointToward u (ρ v (C.flagPointToward v u))) = ρ v (C.flagPointToward v u) := by
    have hm := hρ v (flagPointToward_mem_specialPoints huv)
    refine le_antisymm (hle _ _ _ rfl) (hle _ _ _ ?_)
    refine pointToward_eq_flagPointToward_of_pointToward_ne huv ?_
    obtain ⟨b, hb⟩ := exists_pointToward_eq hC (flagPointToward_mem_specialPoints huv)
    rw [← hb] at hm ⊢
    rw [hmem]
    exact hside _ (hm.trans hb)
  exact ⟨ρ, hρ, fun f ↦ hcons _ _ (data_fst_ne_data_snd f).symm fun c h h' ↦
      not_pointToward_fst_eq_and_pointToward_snd_eq f c ⟨h, h'⟩,
    fun f ↦ hcons _ _ (data_fst_ne_data_snd f) fun c h h' ↦
      not_pointToward_fst_eq_and_pointToward_snd_eq f c ⟨h', h⟩⟩

/-- **A stable tree has chart labels.** -/
theorem nonempty_chartLabels [Fintype L] (hC : C.IsStable) : Nonempty C.ChartLabels := by
  -- The triples are the representatives of three distinct special points. For a node, the first
  -- and third labels are the representatives of its two flag points, and the second and fourth
  -- those of a further special point on each end.
  obtain ⟨ρ, hρ, hcons₁, hcons₂⟩ := exists_rep hC
  have hmem v a : C.pointToward v (ρ v (C.pointToward v a)) = C.pointToward v a :=
    hρ v (C.pointToward_mem_specialPoints v a)
  have hidem v a : ρ v (C.pointToward v (ρ v (C.pointToward v a))) = ρ v (C.pointToward v a) :=
    by rw [hmem]
  have hne (f : C.Flag) : C.data.fst f ≠ C.data.snd f := data_fst_ne_data_snd f
  -- The triples.
  choose t ht using exists_embedding_injective_pointToward hC
  have htinj v : Injective fun k ↦ C.pointToward v (ρ v (C.pointToward v (t v k))) := by
    simpa only [hmem] using ht v
  -- The quadruples.
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : C.Flag → L,
      ∀ f, q₀ f = ρ (C.data.snd f) (C.flagPointToward (C.data.snd f) (C.data.fst f)) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : C.Flag → L,
      ∀ f, q₂ f = ρ (C.data.fst f) (C.flagPointToward (C.data.fst f) (C.data.snd f)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hq₀s f : C.pointToward (C.data.snd f) (q₀ f) =
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
    hq₀ f ▸ hρ _ (flagPointToward_mem_specialPoints (hne f))
  have hq₂f f : C.pointToward (C.data.fst f) (q₂ f) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
    hq₂ f ▸ hρ _ (flagPointToward_mem_specialPoints (hne f).symm)
  have hq₀f f (h : C.pointToward (C.data.fst f) (q₀ f) =
      C.flagPointToward (C.data.fst f) (C.data.snd f)) : False :=
    not_pointToward_fst_eq_and_pointToward_snd_eq f _ ⟨h, hq₀s f⟩
  choose b₁ hb₁ hb₁' using fun f : C.Flag ↦ exists_pointToward_ne_and_ne hC (C.data.fst f)
    (C.flagPointToward (C.data.fst f) (C.data.snd f)) (C.pointToward (C.data.fst f) (q₀ f))
  choose b₃ hb₃ hb₃' using fun f : C.Flag ↦ exists_pointToward_ne_and_ne hC (C.data.snd f)
    (C.flagPointToward (C.data.snd f) (C.data.fst f)) (C.pointToward (C.data.snd f) (q₂ f))
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : C.Flag → L,
      ∀ f, q₁ f = ρ (C.data.fst f) (C.pointToward (C.data.fst f) (b₁ f)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ q₃ : C.Flag → L,
      ∀ f, q₃ f = ρ (C.data.snd f) (C.pointToward (C.data.snd f) (b₃ f)) := ⟨_, fun _ ↦ rfl⟩
  have hq₁f f : C.pointToward (C.data.fst f) (q₁ f) = C.pointToward (C.data.fst f) (b₁ f) := by
    rw [hq₁, hmem]
  have hq₃s f : C.pointToward (C.data.snd f) (q₃ f) = C.pointToward (C.data.snd f) (b₃ f) := by
    rw [hq₃, hmem]
  have hq₃f f : C.pointToward (C.data.fst f) (q₃ f) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
    pointToward_eq_flagPointToward_of_pointToward_ne (hne f).symm ((hq₃s f).trans_ne (hb₃ f))
  have hq f : Injective ![q₀ f, q₁ f, q₂ f, q₃ f] := by
    have h01 : q₀ f ≠ q₁ f := fun h ↦ hb₁' f (by rw [← hq₁f, h])
    have h02 : q₀ f ≠ q₂ f := fun h ↦ hq₀f f (h ▸ hq₂f f)
    have h03 : q₀ f ≠ q₃ f := fun h ↦ hq₀f f (h ▸ hq₃f f)
    have h12 : q₁ f ≠ q₂ f := fun h ↦ hb₁ f (by rw [← hq₁f, h, hq₂f])
    have h13 : q₁ f ≠ q₃ f := fun h ↦ hb₁ f (by rw [← hq₁f, h, hq₃f])
    have h23 : q₂ f ≠ q₃ f := fun h ↦ hb₃' f (by rw [← hq₃s, h])
    exact Fin.injective_four_iff.2 (by simp [h01, h02, h03, h12, h13, h23])
  exact ⟨{
    triple v := ⟨fun k ↦ ρ v (C.pointToward v (t v k)), (htinj v).of_comp⟩
    injective_pointToward_triple := htinj
    quad f := ⟨_, hq f⟩
    pointToward_fst_quad_zero_ne_one f := by simpa [hq₁f] using (hb₁' f).symm
    pointToward_fst_quad_one_ne_flagPointToward f := by simpa [hq₁f] using hb₁ f
    pointToward_snd_quad_two_ne_three f := by simpa [hq₃s] using (hb₃' f).symm
    pointToward_snd_quad_three_ne_flagPointToward f := by simpa [hq₃s] using hb₃ f
    rep := ρ
    pointToward_rep := hρ
    rep_pointToward_snd_rep_fst := hcons₁
    rep_pointToward_fst_rep_snd := hcons₂
    rep_pointToward_triple v k := hidem v (t v k)
    quad_zero_eq_rep := hq₀
    rep_pointToward_fst_quad_one f := by simpa [hq₁] using hidem _ (b₁ f)
    quad_two_eq_rep := hq₂
    rep_pointToward_snd_quad_three f := by simpa [hq₃] using hidem _ (b₃ f) }⟩

variable (C) in
/-- **The chart labels of a stable tree.** A fixed choice of the triples and quadruples of labels
that the cross-ratio chart at the stable tree `C` reads its coordinates from. -/
noncomputable def chartLabels [Fintype L] (hC : C.IsStable) : C.ChartLabels :=
  Classical.choice (nonempty_chartLabels hC)

/-! ### Points near a stable tree -/

/-- **Near a stable tree, a point of `Moduli L` is determined by its normalized coordinates on
the components.** Let `t v` be, for each component `v` of a stable tree `C`, three labels whose
marks project onto `v` at pairwise distinct points. Then on some neighbourhood of
`C.toModuli hC`, two points with the same normalized coordinates with respect to every `t v` are
equal. -/
theorem exists_mem_nhds_eq_of_forall_normalizedCoords_eq [Fintype L] (hC : C.IsStable)
    {t : C.V → Fin 3 ↪ L} (ht : ∀ v, Injective fun k ↦ C.pointToward v (t v k)) :
    ∃ U ∈ 𝓝 (C.toModuli hC), ∀ w ∈ U, ∀ w' ∈ U,
      (∀ v, normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t v) = normalizedCoords w' (t v)) →
        w = w' := by
  -- Every triple `q` has distinct normalized coordinates with respect to the triple of the
  -- component that it sees, at `C` and hence nearby.
  have hU : ∀ᶠ w : Moduli L in 𝓝 (C.toModuli hC), ∀ q : Fin 3 ↪ L,
      Injective fun k ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t (C.median q)) (q k) := by
    refine eventually_all.2 fun q ↦ ?_
    have h := (injective_pointToward_iff_injective_normalizedCoords (ht (C.median q)) q).1
      (injective_pointToward_median q)
    rw [← coe_toModuli C hC] at h
    have hc : Continuous fun (w : Moduli L) (k : Fin 3) ↦
        normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t (C.median q)) (q k) := by
      fun_prop
    exact hc.continuousAt.preimage_mem_nhds (TauCeti.isOpen_setOf_injective.mem_nhds h)
  exact ⟨_, hU, fun w hw w' _ h ↦ Subtype.ext
    (eq_of_forall_normalizedCoords_eq w.property w'.property (fun q ↦ ⟨_, hw q⟩) h)⟩

namespace ChartLabels

open TauCeti NodalGluing

variable (l : C.ChartLabels)

/-- A special point of `C`, named by a branch of a node or by a label as in
`TauCeti.NodalGluing.Marking.specialPoint`, is a **triple point** of the chart labels `l` when
its position is the projection, onto its component, of the mark of one of the three labels of
that component. -/
def IsTriplePoint (p : C.Flag × Bool ⊕ L) : Prop :=
  ∃ k, C.pointToward (C.marking.specialPoint p).1 (l.triple (C.marking.specialPoint p).1 k) =
    (C.marking.specialPoint p).2

/-- The definition of a triple point. -/
theorem isTriplePoint_def (p : C.Flag × Bool ⊕ L) :
    l.IsTriplePoint p ↔ ∃ k, C.pointToward (C.marking.specialPoint p).1
      (l.triple (C.marking.specialPoint p).1 k) = (C.marking.specialPoint p).2 :=
  .rfl

/-- **The triple points are the components with an index of their triple.** Sending a triple
point to its component and to the index of the label of the triple of that component whose mark
projects onto it is a bijection onto `C.V × Fin 3`. -/
noncomputable def triplePointEquiv : {p // l.IsTriplePoint p} ≃ C.V × Fin 3 :=
  Equiv.ofBijective (fun p ↦ ((C.marking.specialPoint p.val).1, p.property.choose)) <| by
    refine ⟨fun p q h ↦ Subtype.ext (C.marking.eq_of_specialPoint_snd_eq (congrArg Prod.fst h)
      (p.property.choose_spec.symm.trans ((congrArg (fun x : C.V × Fin 3 ↦
        C.pointToward x.1 (l.triple x.1 x.2)) h).trans q.property.choose_spec))),
      fun ⟨v, k⟩ ↦ ?_⟩
    have h := C.pointToward_mem_specialPoints v (l.triple v k)
    rw [Marking.specialPoints_eq_image] at h
    obtain ⟨p, rfl, hp⟩ := h
    have hp' : l.IsTriplePoint p := ⟨k, hp.symm⟩
    exact ⟨⟨p, hp'⟩, Prod.ext rfl (l.injective_pointToward_triple _ (hp'.choose_spec.trans hp))⟩

/-- `triplePointEquiv` sends a triple point to its component. -/
@[simp]
theorem triplePointEquiv_apply_fst (p : {p // l.IsTriplePoint p}) :
    (l.triplePointEquiv p).1 = (C.marking.specialPoint p.val).1 :=
  (rfl)

/-- A triple point is the projection, onto its component, of the mark of the label of the triple
of that component whose index `triplePointEquiv` gives. -/
theorem pointToward_triple_triplePointEquiv_snd (p : {p // l.IsTriplePoint p}) :
    C.pointToward (C.marking.specialPoint p.val).1
        (l.triple (C.marking.specialPoint p.val).1 (l.triplePointEquiv p).2) =
      (C.marking.specialPoint p.val).2 :=
  -- The second component of `triplePointEquiv p` is, by its definition, the chosen index.
  ((l.isTriplePoint_def _).1 p.property).choose_spec

/-- The triple point that `triplePointEquiv` gives for a component `v` and an index `k` is the
special point on `v` at the projection of the mark of the label `l.triple v k`. -/
@[simp]
theorem specialPoint_triplePointEquiv_symm (x : C.V × Fin 3) :
    C.marking.specialPoint (l.triplePointEquiv.symm x).val =
      ⟨x.1, C.pointToward x.1 (l.triple x.1 x.2)⟩ := by
  obtain ⟨p, rfl⟩ := l.triplePointEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  refine Sigma.ext (l.triplePointEquiv_apply_fst p).symm (heq_of_eq ?_)
  rw [← l.pointToward_triple_triplePointEquiv_snd p, triplePointEquiv_apply_fst]

/-- The indices of the coordinates of the cross-ratio chart along the stratum of `C`: the special
points of `C`, named by branches of nodes and labels, that are not triple points. On each
component `v` they name the special points of `v` other than the three projections of the marks
of the triple of `v` (`TauCeti.NodalGluing.Marking.specialPoints_eq_image`). -/
@[expose] def StratumIndex : Type _ :=
  {p : C.Flag × Bool ⊕ L // ¬ l.IsTriplePoint p}

namespace StratumIndex

variable {l}

/-- The stratum index of a special point that is not a triple point. -/
def mk (p : C.Flag × Bool ⊕ L) (hp : ¬ l.IsTriplePoint p) : l.StratumIndex :=
  ⟨p, hp⟩

/-- The special point that a stratum index names. -/
protected def val (i : l.StratumIndex) : C.Flag × Bool ⊕ L :=
  Subtype.val (p := fun p ↦ ¬ l.IsTriplePoint p) i

/-- The underlying point of `i` as an element of the subtype is `i.val`. -/
@[simp]
theorem subtype_val_eq_val (i : l.StratumIndex) :
    Subtype.val (p := fun p ↦ ¬ l.IsTriplePoint p) i = i.val :=
  (rfl)

/-- The special point that a stratum index names is not a triple point. -/
theorem not_isTriplePoint (i : l.StratumIndex) : ¬ l.IsTriplePoint i.val :=
  Subtype.property (p := fun p ↦ ¬ l.IsTriplePoint p) i

@[simp]
theorem val_mk (p : C.Flag × Bool ⊕ L) (hp : ¬ l.IsTriplePoint p) : (mk p hp).val = p :=
  (rfl)

@[simp]
theorem mk_val (i : l.StratumIndex) : mk i.val i.not_isTriplePoint = i :=
  (rfl)

/-- Two stratum indices are equal when they name the same special point. -/
@[ext]
theorem ext {i j : l.StratumIndex} (h : i.val = j.val) : i = j :=
  Subtype.ext (p := fun p ↦ ¬ l.IsTriplePoint p) h

end StratumIndex

/-- **The indices of the coordinates of the cross-ratio chart**: the special points of `C` other
than the triple points, which move along the stratum of `C`, and the nodes, whose gluing
parameters are read from the quadruples `l.quad`. Built by `CoordIndex.stratum` and
`CoordIndex.node`, and identified with `l.StratumIndex ⊕ C.Flag` by `CoordIndex.equivSum`. -/
@[expose] def CoordIndex : Type _ :=
  l.StratumIndex ⊕ C.Flag

namespace CoordIndex

/-- The coordinate along the stratum of `C` given by a special point that is not a triple
point. -/
def stratum {l : C.ChartLabels} (i : l.StratumIndex) : l.CoordIndex :=
  Sum.inl i

/-- The coordinate of a node: its gluing parameter. -/
def node (f : C.Flag) : l.CoordIndex :=
  Sum.inr f

/-- The coordinates are the stratum coordinates and the nodes. -/
def equivSum : l.CoordIndex ≃ l.StratumIndex ⊕ C.Flag :=
  Equiv.refl _

variable {l}

@[simp]
theorem equivSum_stratum (i : l.StratumIndex) : equivSum l (stratum i) = .inl i :=
  (rfl)

@[simp]
theorem equivSum_node (f : C.Flag) : equivSum l (node l f) = .inr f :=
  (rfl)

@[simp]
theorem equivSum_symm_inl (i : l.StratumIndex) : (equivSum l).symm (.inl i) = stratum i :=
  (rfl)

@[simp]
theorem equivSum_symm_inr (f : C.Flag) : (equivSum l).symm (.inr f) = node l f :=
  (rfl)

/-- **Cases on a coordinate**: a coordinate is a stratum coordinate or a node. The motive may be
a type, so that data can be defined by cases on a coordinate. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
def ind {motive : l.CoordIndex → Sort*} (stratum : ∀ i, motive (stratum i))
    (node : ∀ f, motive (node l f)) (x : l.CoordIndex) : motive x :=
  Sum.rec stratum node x

@[simp]
theorem ind_stratum {motive : l.CoordIndex → Sort*} (s : ∀ i, motive (stratum i))
    (n : ∀ f, motive (node l f)) (i : l.StratumIndex) :
    ind (motive := motive) s n (stratum i) = s i :=
  (rfl)

@[simp]
theorem ind_node {motive : l.CoordIndex → Sort*} (s : ∀ i, motive (stratum i))
    (n : ∀ f, motive (node l f)) (f : C.Flag) : ind (motive := motive) s n (node l f) = n f :=
  (rfl)

theorem stratum_injective : Injective (stratum : l.StratumIndex → l.CoordIndex) :=
  Sum.inl_injective

theorem node_injective : Injective (node l) :=
  Sum.inr_injective

@[simp]
theorem stratum_inj {i j : l.StratumIndex} : stratum i = stratum j ↔ i = j :=
  stratum_injective.eq_iff

@[simp]
theorem node_inj {f g : C.Flag} : node l f = node l g ↔ f = g :=
  node_injective.eq_iff

@[simp]
theorem stratum_ne_node (i : l.StratumIndex) (f : C.Flag) : stratum i ≠ node l f :=
  Sum.inl_ne_inr

@[simp]
theorem node_ne_stratum (i : l.StratumIndex) (f : C.Flag) : node l f ≠ stratum i :=
  Sum.inr_ne_inl

end CoordIndex

instance [Finite L] : Finite l.StratumIndex :=
  inferInstanceAs (Finite {p : C.Flag × Bool ⊕ L // ¬ l.IsTriplePoint p})

instance [Finite L] : Finite l.CoordIndex :=
  .of_equiv _ (CoordIndex.equivSum l).symm

/-- **The cross-ratio chart has `card L - 3` coordinates.** The special points of `C` are the two
branches of each node and the marks, and three of them on each component are triple points; a
tree has one more component than nodes, so there are
`(2 #nodes + card L - 3 (#nodes + 1)) + #nodes = card L - 3` coordinates. -/
theorem natCard_coordIndex [Fintype L] : Nat.card l.CoordIndex = Fintype.card L - 3 := by
  classical
  have hsplit := Nat.card_congr (Equiv.sumCompl l.IsTriplePoint)
  have htree := natCard_add_one_of_isTree C.isTree
  rw [Nat.card_sum, Nat.card_congr l.triplePointEquiv] at hsplit
  rw [Nat.card_congr (CoordIndex.equivSum l), Nat.card_sum, StratumIndex]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool] at hsplit htree ⊢
  omega

/-- **The coordinates of the cross-ratio chart, counted**: an equivalence of the index type of
the coordinates with `Fin (Fintype.card L - 3)`. -/
noncomputable def coordIndexEquiv [Fintype L] : l.CoordIndex ≃ Fin (Fintype.card L - 3) :=
  Finite.equivFinOfCardEq l.natCard_coordIndex

/-! ### The two sides of a node -/

/-- The branch `(f, false)`, from the first end of the node `f` to its second end, lies on the
path in the tree from the first end to the mark of the third label of `f`. -/
theorem crosses_fst_quad_two (f : C.Flag) :
    (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point (l.quad f 2)).1 (f, false) := by
  rw [← pointToward_eq_flagPoint_iff (serreGraph_src_false f), l.pointToward_fst_quad_two,
    flagPointToward_data_fst_data_snd, flagPoint_false]

/-- The branch `(f, false)`, from the first end of the node `f` to its second end, lies on the
path in the tree from the first end to the mark of the fourth label of `f`. -/
theorem crosses_fst_quad_three (f : C.Flag) :
    (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point (l.quad f 3)).1 (f, false) := by
  rw [← pointToward_eq_flagPoint_iff (serreGraph_src_false f), l.pointToward_fst_quad_three,
    flagPointToward_data_fst_data_snd, flagPoint_false]

/-- The branch `(f, true)`, from the second end of the node `f` to its first end, lies on the
path in the tree from the second end to the mark of the first label of `f`. -/
theorem crosses_snd_quad_zero (f : C.Flag) :
    (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point (l.quad f 0)).1 (f, true) := by
  rw [← pointToward_eq_flagPoint_iff (serreGraph_src_true f), l.pointToward_snd_quad_zero,
    flagPointToward_data_snd_data_fst, flagPoint_true]

/-- The branch `(f, true)`, from the second end of the node `f` to its first end, lies on the
path in the tree from the second end to the mark of the second label of `f`. -/
theorem crosses_snd_quad_one (f : C.Flag) :
    (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point (l.quad f 1)).1 (f, true) := by
  rw [← pointToward_eq_flagPoint_iff (serreGraph_src_true f), l.pointToward_snd_quad_one,
    flagPointToward_data_snd_data_fst, flagPoint_true]

/-- **Every component lies on one side of a node.** For each component `w`, either the branch
`(f, false)` lies on the paths in the tree from `w` to the marks of the last two labels of `f`,
or the branch `(f, true)` lies on the paths from `w` to the marks of the first two. -/
theorem crosses_quad_or_crosses_quad (f : C.Flag) (w : C.V) :
    (serreGraph C.data).Crosses w (C.marking.point (l.quad f 2)).1 (f, false) ∧
        (serreGraph C.data).Crosses w (C.marking.point (l.quad f 3)).1 (f, false) ∨
      (serreGraph C.data).Crosses w (C.marking.point (l.quad f 0)).1 (f, true) ∧
        (serreGraph C.data).Crosses w (C.marking.point (l.quad f 1)).1 (f, true) := by
  have hpath := C.isTree.nonempty_path
  have hac := C.isTree.isAcyclic
  by_cases hw : (serreGraph C.data).Crosses (C.data.fst f) w (f, false)
  · -- Then `w` lies beyond the node seen from its first end, so the path from the second end to
    -- `w` does not cross the node.
    have hw' : ¬(serreGraph C.data).Crosses (C.data.snd f) w (f, true) := fun h ↦
      hw.not_crosses_right ((SerreGraph.crosses_rev (Γ := serreGraph C.data) (a := w)
        (b := C.data.snd f) (e := (f, false))).1 h)
    exact .inr ⟨(hac.crosses_or_crosses (l.crosses_snd_quad_zero f) (hpath _ w)).resolve_left hw',
      (hac.crosses_or_crosses (l.crosses_snd_quad_one f) (hpath _ w)).resolve_left hw'⟩
  · exact .inl ⟨(hac.crosses_or_crosses (l.crosses_fst_quad_two f) (hpath _ w)).resolve_left hw,
      (hac.crosses_or_crosses (l.crosses_fst_quad_three f) (hpath _ w)).resolve_left hw⟩

/-! ### The quadruples of labels of the coordinates -/

namespace StratumIndex

variable {l}

/-- The label of a stratum index: the representative `l.rep` of the special point that it
names, a label whose mark projects onto the component of that point at that point
(`pointToward_label`). -/
def label (i : l.StratumIndex) : L :=
  l.rep (C.marking.specialPoint i.val).1 (C.marking.specialPoint i.val).2

/-- The definition of the label of a stratum index. -/
theorem label_def (i : l.StratumIndex) :
    i.label = l.rep (C.marking.specialPoint i.val).1 (C.marking.specialPoint i.val).2 :=
  (rfl)

/-- The mark of `i.label` projects onto the component of the special point that `i` names at
that point. -/
theorem pointToward_label (i : l.StratumIndex) :
    C.pointToward (C.marking.specialPoint i.val).1 i.label =
      (C.marking.specialPoint i.val).2 := by
  rw [label_def]
  exact l.pointToward_rep _ (C.marking.specialPoint_snd_mem_specialPoints i.val)

/-- The label of a stratum index is a representative on the component of its special point. -/
theorem rep_pointToward_label (i : l.StratumIndex) :
    l.rep (C.marking.specialPoint i.val).1
        (C.pointToward (C.marking.specialPoint i.val).1 i.label) = i.label := by
  rw [pointToward_label, label_def]

/-- The label of a stratum index is none of the three labels of the triple of its component,
since the special point that it names is not a triple point. -/
theorem label_notMem_range_triple (i : l.StratumIndex) :
    i.label ∉ range (l.triple (C.marking.specialPoint i.val).1) := by
  rintro ⟨k, hk⟩
  exact i.not_isTriplePoint ⟨k, by rw [hk, pointToward_label]⟩

end StratumIndex

/-- **The quadruple of labels of a coordinate** of the cross-ratio chart. For a stratum
coordinate `i`, the triple of labels of its component followed by `i.label`; for a node `f`
with `l.quad f = a, b, c, d`, the quadruple `c, b, a, d`, whose cross ratio is the image of the
mark of `d` under the Möbius map that sends those of `a`, `b`, `c` to `∞`, `1`, `0`. -/
noncomputable def coordQuad (x : l.CoordIndex) : Fin 4 ↪ L :=
  CoordIndex.ind (motive := fun _ ↦ Fin 4 ↪ L)
    (fun i : l.StratumIndex ↦ Fin.Embedding.snoc (l.triple _) (i.label_notMem_range_triple))
    (fun f ↦ (Equiv.swap 0 2).toEmbedding.trans (l.quad f)) x

theorem coordQuad_stratum (i : l.StratumIndex) :
    l.coordQuad (.stratum i) =
      Fin.Embedding.snoc (l.triple _) (i.label_notMem_range_triple) :=
  CoordIndex.ind_stratum (motive := fun _ ↦ Fin 4 ↪ L) _ _ i

theorem coordQuad_node (f : C.Flag) :
    l.coordQuad (.node l f) = (Equiv.swap 0 2).toEmbedding.trans (l.quad f) :=
  CoordIndex.ind_node (motive := fun _ ↦ Fin 4 ↪ L) _ _ f

/-- The quadruple of a node `f` is `l.quad f` with its first and third labels swapped. -/
@[simp]
theorem coe_coordQuad_node (f : C.Flag) :
    ⇑(l.coordQuad (.node l f)) = ![l.quad f 2, l.quad f 1, l.quad f 0, l.quad f 3] := by
  ext k
  fin_cases k <;> simp [coordQuad_node, Equiv.swap_apply_of_ne_of_ne]

/-- The quadruple of a stratum coordinate `i` is the triple of labels of its component followed
by `i.label`. -/
@[simp]
theorem coe_coordQuad_stratum (i : l.StratumIndex) :
    ⇑(l.coordQuad (.stratum i)) =
      ![l.triple (C.marking.specialPoint i.val).1 0, l.triple (C.marking.specialPoint i.val).1 1,
        l.triple (C.marking.specialPoint i.val).1 2, i.label] := by
  rw [coordQuad_stratum, Fin.Embedding.coe_snoc_three]

/-- **The cross ratio of a stratum coordinate at `C`**: the image of the special point that it
names under the Möbius map that sends the projections of the marks of the triple of its
component to `0`, `1`, `∞`. -/
theorem crossRatios_coordQuad_stratum (i : l.StratumIndex) :
    C.crossRatios (l.coordQuad (.stratum i)) =
      OnePoint.crossRatio (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 0))
        (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 1))
        (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 2))
        (C.marking.specialPoint i.val).2 := by
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1
    (l.injective_pointToward_triple (C.marking.specialPoint i.val).1)
  rw [crossRatios_eq_crossRatio (v := (C.marking.specialPoint i.val).1)] <;>
    simp [StratumIndex.pointToward_label, h01, h02, h12]

/-- **The cross ratio of a node at `C` vanishes**: on the first end of the node `f`, the marks of
the first and the last label of its quadruple both project to the flag point of `f`, and those
of the other two elsewhere. -/
theorem crossRatios_coordQuad_node (f : C.Flag) :
    C.crossRatios (l.coordQuad (.node l f)) = (0 : ℂ) := by
  refine (crossRatios_eq_zero_iff_of_pairwise_ne (v := C.data.fst f) ?_ ?_ ?_).2 ?_ <;>
    simp only [coe_coordQuad_node, Matrix.cons_val, l.pointToward_fst_quad_two,
      l.pointToward_fst_quad_three]
  · exact (l.pointToward_fst_quad_one_ne_flagPointToward f).symm
  · exact (l.pointToward_fst_quad_zero_ne_flagPointToward f).symm
  · exact (l.pointToward_fst_quad_zero_ne_one f).symm

/-- **Every chosen cross ratio is finite at `C`.** -/
theorem crossRatios_coordQuad_ne_infty (x : l.CoordIndex) :
    C.crossRatios (l.coordQuad x) ≠ ∞ := by
  cases x with
  | stratum i =>
    obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1
      (l.injective_pointToward_triple (C.marking.specialPoint i.val).1)
    rw [Ne, crossRatios_eq_infty_iff_of_pairwise_ne (v := (C.marking.specialPoint i.val).1)] <;>
      simp only [coe_coordQuad_stratum, Matrix.cons_val, StratumIndex.pointToward_label, ne_eq,
        h01, h02, h12, not_false_eq_true]
    exact fun h2 ↦ i.not_isTriplePoint ⟨2, h2.symm⟩
  | node f =>
    rw [crossRatios_coordQuad_node]
    exact coe_ne_infty 0

/-- **The cross ratio of a stratum coordinate along the stratum.** For a parameter `s` along the
stratum that vanishes at every triple point, the cross ratio of the deformation
`C.stratumDeform s hs` at the quadruple of the stratum coordinate `i` is the cross ratio of the
projections of the marks of the triple of its component in `C`, which do not move, and of the
moved special point `C.stratumPoint s i.val`. -/
theorem crossRatios_stratumDeform_coordQuad_stratum [Finite L] (i : l.StratumIndex)
    {s : C.Flag × Bool ⊕ L → ℂ} (hs : s ∈ C.stratumParams)
    (h0 : ∀ p, l.IsTriplePoint p → s p = 0) :
    (C.stratumDeform s hs).crossRatios (l.coordQuad (.stratum i)) =
      OnePoint.crossRatio (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 0))
        (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 1))
        (C.pointToward (C.marking.specialPoint i.val).1
          (l.triple (C.marking.specialPoint i.val).1 2))
        (C.stratumPoint s i.val) := by
  set v := (C.marking.specialPoint i.val).1
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 (l.injective_pointToward_triple v)
  -- The triple points do not move, and the special point of `i` moves to `stratumPoint s i.val`.
  have hpt (k : Fin 3) :
      (C.stratumDeform s hs).pointToward v (l.triple v k) = C.pointToward v (l.triple v k) := by
    have hp := l.specialPoint_triplePointEquiv_symm (v, k)
    rw [pointToward_stratumDeform s hs hp,
      C.stratumPoint_of_eq_zero (h0 _ (l.triplePointEquiv.symm (v, k)).property), hp]
  have hlabel : (C.stratumDeform s hs).pointToward v (i.label) = C.stratumPoint s i.val :=
    pointToward_stratumDeform s hs
      (Sigma.ext rfl (heq_of_eq (StratumIndex.pointToward_label i).symm))
  rw [crossRatios_eq_crossRatio (C := C.stratumDeform s hs) (v := v)] <;>
    simp [hpt, hlabel, h01, h02, h12, v]

/-! ### The node coordinates where the gluing parameter vanishes -/

variable [Fintype L]

/-- **The numerator of the cross ratio of a node vanishes with its gluing parameter.** At
parameters `(s, t)` with `t f = 0`, the numerator `TreeCurve.plumbNum` of the cross ratio of the
quadruple of the node `f` vanishes: on whichever component that cross ratio is computed, two
labels of the quadruple lie beyond the node, and their marks have dependent vectors. -/
theorem eval_plumbNum_coordQuad_node_eq_zero (f : C.Flag) {s : C.Flag × Bool ⊕ L → ℂ}
    {t : C.Flag → ℂ} (ht : t f = 0) :
    MvPolynomial.eval (Sum.elim s t) (C.plumbNum (l.coordQuad (.node l f))) = 0 := by
  rw [plumbNum_def, map_mul, eval_det_plumbVector, eval_det_plumbVector]
  simp only [coe_coordQuad_node, Matrix.cons_val]
  rcases l.crosses_quad_or_crosses_quad f (C.plumbComponent (l.coordQuad (.node l f))) with
    ⟨h2, h3⟩ | ⟨h0, h1⟩
  · exact mul_eq_zero_of_right _ (C.det_markVector_eq_zero_of_crosses _ ht h2 h3)
  · exact mul_eq_zero_of_left (C.det_markVector_eq_zero_of_crosses _ ht h0 h1) _

end ChartLabels

/-! ### The chart map -/

variable [Fintype L]

variable (C) in
/-- **The cross-ratio chart at a stable tree** `C`. Its coordinate of index
`(C.chartLabels hC).coordIndexEquiv x` at a point `w` of the space of stable curves is the
cross ratio of `w` at the quadruple `(C.chartLabels hC).coordQuad x`, read in `ℂ` by the
affine chart `OnePoint.affineChart`. It is continuous where these cross ratios are all finite,
on `crossRatioChartSource C hC` (`continuousOn_crossRatioChart`). -/
noncomputable def crossRatioChart (hC : C.IsStable) (w : Moduli L) :
    Fin (Fintype.card L - 3) → ℂ :=
  fun i ↦ OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ)
    ((C.chartLabels hC).coordQuad ((C.chartLabels hC).coordIndexEquiv.symm i)))

variable (hC : C.IsStable)

theorem crossRatioChart_def :
    C.crossRatioChart hC = fun (w : Moduli L) i ↦
      OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ)
        ((C.chartLabels hC).coordQuad ((C.chartLabels hC).coordIndexEquiv.symm i))) :=
  (rfl)

theorem crossRatioChart_apply (w : Moduli L) (i : Fin (Fintype.card L - 3)) :
    C.crossRatioChart hC w i = OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ)
      ((C.chartLabels hC).coordQuad ((C.chartLabels hC).coordIndexEquiv.symm i))) :=
  (rfl)

/-- The coordinate of the cross-ratio chart of index `coordIndexEquiv x` is the cross ratio at
the quadruple `coordQuad x`, read in `ℂ`. -/
@[simp]
theorem crossRatioChart_coordIndexEquiv (w : Moduli L) (x : (C.chartLabels hC).CoordIndex) :
    C.crossRatioChart hC w ((C.chartLabels hC).coordIndexEquiv x) =
      OnePoint.affineChart
        ((w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).coordQuad x)) := by
  rw [crossRatioChart_apply, Equiv.symm_apply_apply]

variable (C) in
/-- The points of the space of stable curves at which every cross ratio that the cross-ratio
chart at `C` reads is finite. -/
def crossRatioChartSource : Set (Moduli L) :=
  {w | ∀ x, (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).coordQuad x) ≠ ∞}

theorem mem_crossRatioChartSource_iff {w : Moduli L} :
    w ∈ C.crossRatioChartSource hC ↔
      ∀ x, (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).coordQuad x) ≠ ∞ :=
  .rfl

theorem isOpen_crossRatioChartSource : IsOpen (C.crossRatioChartSource hC) := by
  simp only [crossRatioChartSource, ofPred_forall]
  exact isOpen_iInter_of_finite fun x ↦
    isOpen_ne_fun (Moduli.continuous_coe_apply _) continuous_const

/-- The class of `C` lies in the domain of its cross-ratio chart. -/
theorem toModuli_mem_crossRatioChartSource : C.toModuli hC ∈ C.crossRatioChartSource hC :=
  fun x ↦ by
    rw [coe_toModuli]
    exact (C.chartLabels hC).crossRatios_coordQuad_ne_infty x

/-- The cross-ratio chart is continuous where every cross ratio that it reads is finite. -/
theorem continuousOn_crossRatioChart :
    ContinuousOn (C.crossRatioChart hC) (C.crossRatioChartSource hC) := by
  refine continuousOn_pi.2 fun i ↦ OnePoint.affineChart.continuousOn.comp
    (Moduli.continuous_coe_apply _).continuousOn fun w hw ↦ ?_
  rw [OnePoint.affineChart_source]
  exact hw _

/-- **The values of the cross-ratio chart at `C`**: each coordinate is the cross ratio of `C`
at the quadruple of its index, which is finite. -/
theorem coe_crossRatioChart_toModuli (x : (C.chartLabels hC).CoordIndex) :
    (C.crossRatioChart hC (C.toModuli hC) ((C.chartLabels hC).coordIndexEquiv x) :
      OnePoint ℂ) = C.crossRatios ((C.chartLabels hC).coordQuad x) := by
  rw [crossRatioChart_coordIndexEquiv, coe_toModuli]
  exact OnePoint.coe_affineChart_of_ne_infty
    ((C.chartLabels hC).crossRatios_coordQuad_ne_infty x)

/-- **The coordinate of a node vanishes at `C`.** -/
theorem crossRatioChart_toModuli_node (f : C.Flag) :
    C.crossRatioChart hC (C.toModuli hC)
      ((C.chartLabels hC).coordIndexEquiv (.node _ f)) = 0 := by
  rw [crossRatioChart_coordIndexEquiv, coe_toModuli,
    (C.chartLabels hC).crossRatios_coordQuad_node f, OnePoint.affineChart_coe]

/-- **A stratum coordinate of the plumbing at gluing parameters `0`.** For a stratum coordinate
`i` of the cross-ratio chart at a stable tree `C`, there are a function `g : ℂ → ℂ` and a
nonzero `d` with `HasDerivAt g d 0` such that, for every parameter `s` along the stratum that
vanishes at every triple point, the coordinate of index `i` of the plumbing `C.plumb hC s 0` is
`g (s i.val)`. So along these parameters this coordinate depends only on the parameter of the
special point of `i`, with nonzero derivative at `0`: it is a Möbius transformation of the
position `stratumCoord C i.val + s i.val`, finite at `s = 0`. -/
theorem exists_hasDerivAt_crossRatioChart_plumb_stratum (i : (C.chartLabels hC).StratumIndex) :
    ∃ g : ℂ → ℂ, ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt g d 0 ∧
      ∀ s ∈ C.stratumParams, (∀ p, (C.chartLabels hC).IsTriplePoint p → s p = 0) →
        C.crossRatioChart hC (C.plumb hC s 0)
          ((C.chartLabels hC).coordIndexEquiv (.stratum i)) = g (s i.val) := by
  set v := (C.marking.specialPoint i.val).1
  set a : Fin 3 → OnePoint ℂ := fun k ↦ C.pointToward v ((C.chartLabels hC).triple v k)
  obtain ⟨h01, h02, h12⟩ :=
    Fin.injective_three_iff.1 ((C.chartLabels hC).injective_pointToward_triple v)
  obtain ⟨k, hk0, hk1, hk2⟩ := exists_pgl_smul_eq_zero_one_infty h01 h02 h12
  -- The cross ratio with the triple points of `v`, in the coordinate of `v`, is a Möbius
  -- transformation `G`.
  set G : PGL(2, ℂ) := k * Matrix.ProjectiveSpecialLinearGroup.toPGL (C.stratumChart v)⁻¹
  have hG (z : ℂ) : OnePoint.crossRatio (a 0) (a 1) (a 2)
      ((C.stratumChart v)⁻¹ • (z : OnePoint ℂ)) = G • (z : OnePoint ℂ) := by
    rw [crossRatio_eq_smul _ hk0 hk1 hk2, mul_smul,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]
  -- At `s = 0` it is the cross ratio of `C` at the quadruple of `i`, which is finite.
  have hfin : G • (C.stratumCoord i.val : OnePoint ℂ) ≠ ∞ := by
    rw [← hG, coe_stratumCoord, inv_smul_smul,
      ← (C.chartLabels hC).crossRatios_coordQuad_stratum i]
    exact (C.chartLabels hC).crossRatios_coordQuad_ne_infty _
  have hd := deriv_affineChart_pgl_smul_coe_ne_zero G hfin
  refine ⟨fun z ↦ OnePoint.affineChart (G • ((C.stratumCoord i.val + z : ℂ) : OnePoint ℂ)), _, hd,
    ?_, fun s hs h0 ↦ ?_⟩
  · have h : HasDerivAt (fun w : ℂ ↦ OnePoint.affineChart (G • (w : OnePoint ℂ)))
        (deriv (fun w : ℂ ↦ OnePoint.affineChart (G • (w : OnePoint ℂ))) (C.stratumCoord i.val))
        (C.stratumCoord i.val + 0) := by
      rw [add_zero]
      exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
    exact h.comp_const_add (C.stratumCoord i.val) 0
  · rw [crossRatioChart_coordIndexEquiv, C.plumb_eq_toModuli_stratumDeform hC s hs, coe_toModuli,
      (C.chartLabels hC).crossRatios_stratumDeform_coordQuad_stratum i hs h0,
      stratumPoint_def, hG]

/-- **The cross ratio of a node vanishes with its gluing parameter.** Near `(0, 0)`, at the
parameters `(s, t)` with `t f = 0`, the cross ratio of the plumbing at the quadruple of the node
`f` is `0`. -/
theorem eventually_plumb_coordQuad_node_eq_zero (f : C.Flag) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0, st.2 f = 0 →
      (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ)
        ((C.chartLabels hC).coordQuad (.node _ f)) = (0 : ℂ) := by
  filter_upwards [C.eventually_coe_plumb hC, C.eventually_eval_plumbDen_ne_zero
    ((C.chartLabels hC).crossRatios_coordQuad_ne_infty (.node _ f))] with st hcoe hden ht
  rw [hcoe, plumbCrossRatios_def,
    (C.chartLabels hC).eval_plumbNum_coordQuad_node_eq_zero f ht, coe_projDiv_coe _ hden,
    zero_div]

/-- **The coordinate of a node vanishes with its gluing parameter.** Near `(0, 0)`, at the
parameters `(s, t)` with `t f = 0`, the coordinate of the node `f` of the cross-ratio chart at
the plumbing is `0`. -/
theorem eventually_crossRatioChart_plumb_node_eq_zero (f : C.Flag) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0, st.2 f = 0 →
      C.crossRatioChart hC (C.plumb hC st.1 st.2)
        ((C.chartLabels hC).coordIndexEquiv (.node _ f)) = 0 := by
  filter_upwards [C.eventually_plumb_coordQuad_node_eq_zero hC f] with st h ht
  rw [crossRatioChart_coordIndexEquiv, h ht, OnePoint.affineChart_coe]

/-! ### The cross-ratio chart of the plumbing -/

namespace ChartLabels

variable (l : C.ChartLabels)

open scoped Classical in
/-- **The plumbing parameters of a point of the coordinate space** of the chart labels `l`, a
continuous linear map. A vector `y` indexed by the coordinates, through `coordIndexEquiv`, gives
the stratum parameter `y (coordIndexEquiv (stratum i))` to the special point that a stratum index
`i` names, the stratum parameter `0` to each triple point, and the gluing parameter
`y (coordIndexEquiv (node f))` to each node `f`. -/
noncomputable def plumbParams :
    (Fin (Fintype.card L - 3) → ℂ) →L[ℂ] (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) :=
  (ContinuousLinearMap.pi fun p ↦ if hp : l.IsTriplePoint p then 0
      else ContinuousLinearMap.proj (l.coordIndexEquiv (.stratum (.mk p hp)))).prod
    (ContinuousLinearMap.pi fun f ↦ ContinuousLinearMap.proj (l.coordIndexEquiv (.node l f)))

/-- The plumbing parameters keep each triple point in place. -/
@[simp]
theorem plumbParams_fst_of_isTriplePoint (y : Fin (Fintype.card L - 3) → ℂ)
    {p : C.Flag × Bool ⊕ L} (hp : l.IsTriplePoint p) : (l.plumbParams y).1 p = 0 := by
  simp [plumbParams, hp]

/-- The stratum parameter of a special point that is not a triple point is the coordinate of its
stratum index. -/
theorem plumbParams_fst_of_not_isTriplePoint (y : Fin (Fintype.card L - 3) → ℂ)
    {p : C.Flag × Bool ⊕ L} (hp : ¬ l.IsTriplePoint p) :
    (l.plumbParams y).1 p = y (l.coordIndexEquiv (.stratum (.mk p hp))) := by
  simp [plumbParams, hp]

/-- The stratum parameter of the special point that a stratum index names is the coordinate of
that index. -/
@[simp]
theorem plumbParams_fst_val (y : Fin (Fintype.card L - 3) → ℂ) (i : l.StratumIndex) :
    (l.plumbParams y).1 i.val = y (l.coordIndexEquiv (.stratum i)) := by
  rw [l.plumbParams_fst_of_not_isTriplePoint y i.not_isTriplePoint, StratumIndex.mk_val]

/-- The gluing parameter of a node is the coordinate of that node. -/
@[simp]
theorem plumbParams_snd (y : Fin (Fintype.card L - 3) → ℂ) (f : C.Flag) :
    (l.plumbParams y).2 f = y (l.coordIndexEquiv (.node l f)) := by
  simp [plumbParams]

/-- **The plumbing parameters along the axis of a node.** On the coordinate axis of the node `f`,
the plumbing parameters are the stratum parameters `0` and the gluing parameters that vanish away
from `f`. -/
theorem plumbParams_single_node (f : C.Flag) (τ : ℂ) :
    l.plumbParams (Pi.single (l.coordIndexEquiv (.node l f)) τ) = (0, Pi.single f τ) := by
  ext p <;> dsimp only
  · by_cases hp : l.IsTriplePoint p
    · rw [l.plumbParams_fst_of_isTriplePoint _ hp, Pi.zero_apply]
    · rw [l.plumbParams_fst_of_not_isTriplePoint _ hp, Pi.zero_apply,
        Pi.single_eq_of_ne (l.coordIndexEquiv.injective.ne (CoordIndex.stratum_ne_node _ f))]
  · simp only [plumbParams_snd, Pi.single_apply, l.coordIndexEquiv.injective.eq_iff,
      CoordIndex.node_inj]

end ChartLabels

variable (C) in
/-- **The cross-ratio chart of the plumbing** of a stable tree `C`: the cross-ratio chart at `C`
of the plumbing of `C` at the parameters `plumbParams` of a point `y` of the coordinate space.
Near `0` each of its coordinates is a quotient of polynomials in `y` whose denominator does not
vanish (`eventually_plumbChart_coordIndexEquiv_eq_div`), so it is analytic there
(`eventually_analyticAt_plumbChart`). -/
noncomputable def plumbChart (y : Fin (Fintype.card L - 3) → ℂ) : Fin (Fintype.card L - 3) → ℂ :=
  C.crossRatioChart hC
    (C.plumb hC ((C.chartLabels hC).plumbParams y).1 ((C.chartLabels hC).plumbParams y).2)

theorem plumbChart_def (y : Fin (Fintype.card L - 3) → ℂ) :
    C.plumbChart hC y = C.crossRatioChart hC
      (C.plumb hC ((C.chartLabels hC).plumbParams y).1 ((C.chartLabels hC).plumbParams y).2) :=
  (rfl)

/-- At `0` the chart of the plumbing is the cross-ratio chart at the class of `C`. -/
theorem plumbChart_zero : C.plumbChart hC 0 = C.crossRatioChart hC (C.toModuli hC) := by
  rw [plumbChart_def, map_zero, Prod.fst_zero, Prod.snd_zero, plumb_zero]

/-- **The plumbing at the parameters of the chart is continuous near `0`.** -/
theorem eventually_continuousAt_plumb_plumbParams :
    ∀ᶠ y in 𝓝 (0 : Fin (Fintype.card L - 3) → ℂ),
      ContinuousAt (fun y ↦ C.plumb hC ((C.chartLabels hC).plumbParams y).1
        ((C.chartLabels hC).plumbParams y).2) y := by
  have h := (C.chartLabels hC).plumbParams.continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [h.eventually (C.eventually_continuousAt_plumb hC)] with y hy
  exact hy.comp (C.chartLabels hC).plumbParams.continuous.continuousAt

open MvPolynomial in
/-- A polynomial in the parameters of the plumbing, evaluated at the parameters `plumbParams y`,
is analytic in `y`. -/
theorem analyticAt_eval_plumbParams (p : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ)
    (y : Fin (Fintype.card L - 3) → ℂ) :
    AnalyticAt ℂ (fun y ↦ eval (Sum.elim ((C.chartLabels hC).plumbParams y).1
      ((C.chartLabels hC).plumbParams y).2) p) y := by
  -- The inverse of `sumPiEquivProdPi` sends a pair of tuples to their `Sum.elim`, by definition.
  exact AnalyticOnNhd.eval_continuousLinearMap
    ((ContinuousLinearEquiv.sumPiEquivProdPi ℂ _ _ _).symm.toContinuousLinearMap.comp
      (C.chartLabels hC).plumbParams) p y trivial

open MvPolynomial in
/-- **Near `0` the chart of the plumbing is rational.** On a neighbourhood of `0`, the coordinate
of index `coordIndexEquiv x` of the chart of the plumbing at `y` is the quotient of the
numerator `plumbNum` by the denominator `plumbDen` of the plumbing cross ratio at the quadruple
`coordQuad x`, evaluated at the parameters `plumbParams y`, and the denominator does not
vanish. -/
theorem eventually_plumbChart_coordIndexEquiv_eq_div :
    ∀ᶠ y in 𝓝 (0 : Fin (Fintype.card L - 3) → ℂ), ∀ x : (C.chartLabels hC).CoordIndex,
      eval (Sum.elim ((C.chartLabels hC).plumbParams y).1 ((C.chartLabels hC).plumbParams y).2)
          (C.plumbDen ((C.chartLabels hC).coordQuad x)) ≠ 0 ∧
        C.plumbChart hC y ((C.chartLabels hC).coordIndexEquiv x) =
          eval (Sum.elim ((C.chartLabels hC).plumbParams y).1
              ((C.chartLabels hC).plumbParams y).2)
              (C.plumbNum ((C.chartLabels hC).coordQuad x)) /
            eval (Sum.elim ((C.chartLabels hC).plumbParams y).1
              ((C.chartLabels hC).plumbParams y).2)
              (C.plumbDen ((C.chartLabels hC).coordQuad x)) := by
  set P := (C.chartLabels hC).plumbParams
  have hP := P.continuous.tendsto' 0 0 (map_zero _)
  -- Near `0` the denominators do not vanish, since the cross ratios of `C` are finite.
  have hden (x : (C.chartLabels hC).CoordIndex) : ∀ᶠ y in 𝓝 0,
      eval (Sum.elim (P y).1 (P y).2) (C.plumbDen ((C.chartLabels hC).coordQuad x)) ≠ 0 :=
    hP.eventually (C.eventually_eval_plumbDen_ne_zero
      ((C.chartLabels hC).crossRatios_coordQuad_ne_infty x))
  filter_upwards [hP.eventually (C.eventually_coe_plumb hC), eventually_all.2 hden]
    with y hy hd x
  refine ⟨hd x, ?_⟩
  rw [plumbChart_def, crossRatioChart_coordIndexEquiv, hy, plumbCrossRatios_def,
    coe_projDiv_coe _ (hd x), affineChart_coe]

/-- **The chart of the plumbing is analytic near `0`**: near `0` its coordinates are quotients of
polynomials in the coordinates with denominators that do not vanish. -/
theorem eventually_analyticAt_plumbChart :
    ∀ᶠ y in 𝓝 (0 : Fin (Fintype.card L - 3) → ℂ), AnalyticAt ℂ (C.plumbChart hC) y := by
  filter_upwards [(C.eventually_plumbChart_coordIndexEquiv_eq_div hC).eventually_nhds] with y hy
  refine analyticAt_pi_iff.2 fun i ↦ ?_
  obtain ⟨x, rfl⟩ := (C.chartLabels hC).coordIndexEquiv.surjective i
  set q := (C.chartLabels hC).coordQuad x
  refine ((C.analyticAt_eval_plumbParams hC (C.plumbNum q) y).div
    (C.analyticAt_eval_plumbParams hC (C.plumbDen q) y) (hy.self_of_nhds x).1).congr ?_
  filter_upwards [hy] with y' hy'
  rw [(hy' x).2, Pi.div_apply]

/-- **The chart of the plumbing is smooth near `0`**, of every order. -/
theorem eventually_contDiffAt_plumbChart (n : WithTop ℕ∞) :
    ∀ᶠ y in 𝓝 (0 : Fin (Fintype.card L - 3) → ℂ), ContDiffAt ℂ n (C.plumbChart hC) y :=
  (C.eventually_analyticAt_plumbChart hC).mono fun _ h ↦ h.contDiffAt

/-- **The chart of the plumbing is smooth at `0`**, of every order. -/
theorem contDiffAt_plumbChart (n : WithTop ℕ∞) : ContDiffAt ℂ n (C.plumbChart hC) 0 :=
  (C.eventually_contDiffAt_plumbChart hC n).self_of_nhds

/-! ### The derivative of a node coordinate in its gluing parameter -/

section NodeDeriv

open Filter Topology MvPolynomial TauCeti NodalGluing

namespace ChartLabels

variable (l : C.ChartLabels)

omit [Fintype L] in
/-- **The cross ratio of a node is computed on its first end**: the component
`TreeCurve.plumbComponent` that the plumbing chooses for the quadruple of the node `f` is the first
end of `f`. -/
theorem plumbComponent_coordQuad_node (f : C.Flag) :
    C.plumbComponent (l.coordQuad (.node l f)) = C.data.fst f := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent (l.coordQuad (.node l f))
  simp only [coe_coordQuad_node, Matrix.cons_val] at h01 h02 h12
  -- The first end also sees the marks of `c`, `b`, `a` at pairwise distinct points, and no other
  -- component does.
  refine C.eq_of_injective_pointToward (q := ![l.quad f 2, l.quad f 0, l.quad f 1])
    (Fin.injective_three_iff.2 ⟨h02, h01, h12.symm⟩)
    (Fin.injective_three_iff.2 ⟨?_, ?_, l.pointToward_fst_quad_zero_ne_one f⟩)
  · simpa [l.pointToward_fst_quad_two] using
      (l.pointToward_fst_quad_zero_ne_flagPointToward f).symm
  · simpa [l.pointToward_fst_quad_two] using
      (l.pointToward_fst_quad_one_ne_flagPointToward f).symm

end ChartLabels

variable {hC}

omit [Fintype L] in
/-- With only the gluing parameter of `f` nonzero, the vector of a mark on the source of a branch
`e₀` over `f` is the one at gluing parameters `0`, when the mark does not project onto that source
at the flag point of `e₀`. -/
private theorem markVector_single_eq [Finite L] {f : C.Flag} {e₀ : (serreGraph C.data).E}
    (hf : e₀.1 = f) {i : L}
    (hi : C.pointToward ((serreGraph C.data).src e₀) i ≠ (flagPoint C.data e₀).2) (τ : ℂ) :
    C.markVector C.stratumCoord (Pi.single f τ) ((serreGraph C.data).src e₀) i =
      C.markVector C.stratumCoord 0 ((serreGraph C.data).src e₀) i :=
  C.markVector_congr_of_crosses _ fun e he ↦ by
    rw [Pi.single_eq_of_ne (fun h ↦ not_crosses_of_pointToward_ne_flagPoint hi (h.trans hf.symm)
      he), Pi.zero_apply]

/-- **The numerator of the cross ratio of a node is linear in its gluing parameter.** With all
stratum parameters `0` and only the gluing parameter `τ` of `f` nonzero, the numerator
`TreeCurve.plumbNum` of the quadruple of `f` is `τ` times a nonzero constant: its first factor
does not depend on `τ`, and its second is the determinant `-τ` of the plumbing matrix of the
branch `(f, false)` times a nonzero determinant on the second end. -/
private theorem exists_eval_plumbNum_coordQuad_node (l : C.ChartLabels) (f : C.Flag) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ τ : ℂ,
      eval (Sum.elim 0 (Pi.single f τ)) (C.plumbNum (l.coordQuad (.node l f))) = τ * K := by
  obtain ⟨e₀, he₀⟩ : ∃ e : (serreGraph C.data).E, e = (f, false) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e : (serreGraph C.data).E, e = (f, true) := ⟨_, rfl⟩
  have hf₀ : e₀.1 = f := by rw [he₀]
  have hf₁ : e₁.1 = f := by rw [he₁]
  have hsrc : (serreGraph C.data).src e₀ = C.data.fst f := by
    rw [he₀]
    exact serreGraph_src_false f
  have hsnd : (serreGraph C.data).src e₁ = C.data.snd f := by
    rw [he₁]
    exact serreGraph_src_true f
  have htgt : (serreGraph C.data).tgt e₀ = (serreGraph C.data).src e₁ := by
    rw [hsnd, he₀]
    exact serreGraph_tgt_false f
  have hfp₀ : (flagPoint C.data e₀).2 = C.flagPointToward (C.data.fst f) (C.data.snd f) := by
    rw [he₀, flagPointToward_data_fst_data_snd]
    exact congrArg Sigma.snd (flagPoint_false C.data f)
  have hfp₁ : (flagPoint C.data e₁).2 = C.flagPointToward (C.data.snd f) (C.data.fst f) := by
    rw [he₁, flagPointToward_data_snd_data_fst]
    exact congrArg Sigma.snd (flagPoint_true C.data f)
  -- The branch `e₀ = (f, false)` starts the paths from the first end to the marks of the last two
  -- labels.
  have hcross {i : L} (hi : C.pointToward (C.data.fst f) i =
      C.flagPointToward (C.data.fst f) (C.data.snd f)) :
      (serreGraph C.data).Crosses ((serreGraph C.data).src e₀) (C.marking.point i).1 e₀ :=
    (pointToward_eq_flagPoint_iff rfl).1 (by rwa [hsrc, hfp₀])
  have hA := C.det_markVector_stratumCoord_zero_ne_zero (v := (serreGraph C.data).src e₀)
    (i := l.quad f 0) (j := l.quad f 1) (by rw [hsrc]; exact l.pointToward_fst_quad_zero_ne_one f)
  have hB := C.det_markVector_stratumCoord_zero_ne_zero (v := (serreGraph C.data).src e₁)
    (i := l.quad f 2) (j := l.quad f 3) (by rw [hsnd]; exact l.pointToward_snd_quad_two_ne_three f)
  refine ⟨_, neg_ne_zero.2 (mul_ne_zero hA hB), fun τ ↦ ?_⟩
  rw [plumbNum_def, map_mul, eval_det_plumbVector, eval_det_plumbVector,
    l.plumbComponent_coordQuad_node, ← hsrc]
  simp only [ChartLabels.coe_coordQuad_node, Matrix.cons_val, Pi.zero_apply, add_zero]
  have hne {k : Fin 4} (h : C.pointToward (C.data.fst f) (l.quad f k) ≠
      C.flagPointToward (C.data.fst f) (C.data.snd f)) :
      C.pointToward ((serreGraph C.data).src e₀) (l.quad f k) ≠ (flagPoint C.data e₀).2 := by
    rwa [hsrc, hfp₀]
  have hne' {k : Fin 4} (h : C.pointToward (C.data.snd f) (l.quad f k) ≠
      C.flagPointToward (C.data.snd f) (C.data.fst f)) :
      C.pointToward ((serreGraph C.data).src e₁) (l.quad f k) ≠ (flagPoint C.data e₁).2 := by
    rwa [hsnd, hfp₁]
  rw [markVector_single_eq hf₀ (hne (l.pointToward_fst_quad_zero_ne_flagPointToward f)),
    markVector_single_eq hf₀ (hne (l.pointToward_fst_quad_one_ne_flagPointToward f)),
    C.markVector_eq_mulVec_of_crosses _ _ (hcross (l.pointToward_fst_quad_two f)),
    C.markVector_eq_mulVec_of_crosses _ _ (hcross (l.pointToward_fst_quad_three f)),
    Matrix.det_of_mulVec_mulVec, det_plumbingMatrix, hf₀, Pi.single_eq_same, htgt,
    markVector_single_eq hf₁ (hne' (l.pointToward_snd_quad_two_ne_flagPointToward f)),
    markVector_single_eq hf₁ (hne' (l.pointToward_snd_quad_three_ne_flagPointToward f))]
  ring

variable (hC) in
/-- **The derivative of a node coordinate in its gluing parameter.** Along the line of the
plumbing of a stable tree `C` where only the gluing parameter `τ` of the node `f` moves, the
coordinate of the cross-ratio chart at `C` that reads the gluing parameter of `f` has a nonzero
derivative at `τ = 0`. -/
theorem exists_hasDerivAt_crossRatioChart_plumb_node (f : C.Flag) :
    ∃ d ≠ 0, HasDerivAt (fun τ : ℂ ↦ C.crossRatioChart hC (C.plumb hC 0 (Pi.single f τ))
      ((C.chartLabels hC).coordIndexEquiv (.node _ f))) d 0 := by
  set l := C.chartLabels hC
  set i := l.coordIndexEquiv (.node l f)
  set q := l.coordQuad (.node l f)
  set P := l.plumbParams
  obtain ⟨K, hK, hN⟩ := exists_eval_plumbNum_coordQuad_node l f
  -- This line of the plumbing is the chart of the plumbing along the axis of `f`.
  have hline (τ : ℂ) : C.crossRatioChart hC (C.plumb hC 0 (Pi.single f τ)) i =
      C.plumbChart hC (Pi.single i τ) i := by
    rw [plumbChart_def, l.plumbParams_single_node]
  have hN' (τ : ℂ) :
      eval (Sum.elim (P (Pi.single i τ)).1 (P (Pi.single i τ)).2) (C.plumbNum q) = τ * K := by
    rw [l.plumbParams_single_node]
    exact hN τ
  set D := fun τ : ℂ ↦ eval (Sum.elim (P (Pi.single i τ)).1 (P (Pi.single i τ)).2) (C.plumbDen q)
  have hs : Tendsto (fun τ : ℂ ↦ (Pi.single i τ : Fin (Fintype.card L - 3) → ℂ)) (𝓝 0) (𝓝 0) :=
    (continuous_single i).tendsto' 0 0 (Pi.single_zero i)
  -- Near `0` the chart of the plumbing is a quotient with a nonvanishing, continuous denominator.
  have hdiv := hs.eventually (C.eventually_plumbChart_coordIndexEquiv_eq_div hC)
  have hD0 : D 0 ≠ 0 := (hdiv.self_of_nhds (.node l f)).1
  have hD : ContinuousAt D 0 :=
    (C.analyticAt_eval_plumbParams hC (C.plumbDen q) _).continuousAt.comp
      (continuous_single i).continuousAt
  refine ⟨K / D 0, div_ne_zero hK hD0, ?_⟩
  -- Near `0` the coordinate is `τ` times the continuous function `K / D τ`.
  refine (hasDerivAt_sub_smul_of_continuousAt
    (continuousAt_const.div hD hD0)).congr_of_eventuallyEq ?_
  filter_upwards [hdiv] with τ hτ
  rw [hline, (hτ (.node l f)).2, hN', mul_div_assoc, sub_zero, smul_eq_mul, Pi.div_apply]

end NodeDeriv

/-! ### The derivative of the chart of the plumbing at `0` -/

section FDeriv

/-- **The chart of the plumbing along a line through `0`.** The coordinate `x` of the chart of
the plumbing at `τ • w` has derivative `fderiv ℂ (plumbChart C hC) 0 w x` at `τ = 0`. -/
theorem hasDerivAt_plumbChart_smul (w : Fin (Fintype.card L - 3) → ℂ)
    (x : Fin (Fintype.card L - 3)) :
    HasDerivAt (fun τ : ℂ ↦ C.plumbChart hC (τ • w) x)
      (fderiv ℂ (C.plumbChart hC) 0 w x) 0 := by
  simpa using hasDerivAt_pi.1
    (((C.contDiffAt_plumbChart hC 1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt w) x

/-- **The node rows of the derivative of the chart of the plumbing.** The coordinate of a node
`f` of the derivative at `0` of the chart of the plumbing of a stable tree is a nonzero multiple
of the coordinate of `f` of the vector. -/
theorem exists_fderiv_plumbChart_node (f : C.Flag) :
    ∃ c ≠ 0, ∀ v, fderiv ℂ (C.plumbChart hC) 0 v
        ((C.chartLabels hC).coordIndexEquiv (.node _ f)) =
      c * v ((C.chartLabels hC).coordIndexEquiv (.node _ f)) := by
  set D := fderiv ℂ (C.plumbChart hC) 0
  set P := (C.chartLabels hC).plumbParams with hP_def
  obtain ⟨c, hc, hder⟩ := C.exists_hasDerivAt_crossRatioChart_plumb_node hC f
  set x := (C.chartLabels hC).coordIndexEquiv (.node _ f) with hx
  refine ⟨c, hc, fun v ↦ ?_⟩
  set w₀ : Fin (Fintype.card L - 3) → ℂ := Pi.single x 1
  -- On the line through `w₀`, only the gluing parameter of `f` moves.
  have hP (τ : ℂ) : P (τ • w₀) = (0, Pi.single f τ) := by
    refine Prod.ext (funext fun p ↦ ?_) (funext fun g ↦ ?_)
    · by_cases hp : (C.chartLabels hC).IsTriplePoint p
      · simp [P, hp]
      · simp [P, (C.chartLabels hC).plumbParams_fst_of_not_isTriplePoint _ hp, w₀, hx]
    · simp [P, w₀, hx, Pi.single_apply]
  have hw₀ : D w₀ x = c := by
    refine (C.hasDerivAt_plumbChart_smul hC w₀ x).unique ?_
    simpa only [plumbChart_def, ← hP_def, hP] using hder
  -- The row vanishes on the vectors whose coordinate of `f` vanishes, since there the node
  -- coordinate of the plumbing stays `0`.
  have hu : D (v - v x • w₀) x = 0 := by
    set u := v - v x • w₀
    have hu0 : u x = 0 := by simp [u, w₀]
    refine (C.hasDerivAt_plumbChart_smul hC u x).unique
      ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hγ : Tendsto (fun τ : ℂ ↦ P (τ • u)) (𝓝 0) (𝓝 0) :=
      (P.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 0 (by simp)
    filter_upwards [hγ.eventually (C.eventually_crossRatioChart_plumb_node_eq_zero hC f)]
      with τ hτ
    exact hτ (by simp [P, ← hx, hu0])
  simp only [map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw₀] at hu
  linear_combination hu

/-- **The stratum rows of the derivative of the chart of the plumbing.** On the vectors whose
node coordinates vanish, the stratum coordinate `i` of the derivative at `0` of the chart of the
plumbing of a stable tree is a nonzero multiple of the coordinate `i` of the vector. -/
theorem exists_fderiv_plumbChart_stratum (i : (C.chartLabels hC).StratumIndex) :
    ∃ d ≠ 0, ∀ v : Fin (Fintype.card L - 3) → ℂ,
      (∀ f, v ((C.chartLabels hC).coordIndexEquiv (.node _ f)) = 0) →
        fderiv ℂ (C.plumbChart hC) 0 v ((C.chartLabels hC).coordIndexEquiv (.stratum i)) =
          d * v ((C.chartLabels hC).coordIndexEquiv (.stratum i)) := by
  obtain ⟨g, d, hd, hg, hgeq⟩ := C.exists_hasDerivAt_crossRatioChart_plumb_stratum hC i
  refine ⟨d, hd, fun v hv ↦ ?_⟩
  set a := v ((C.chartLabels hC).coordIndexEquiv (.stratum i))
  -- On the line through `v` the gluing parameters stay `0`.
  have hP₂ (τ : ℂ) : ((C.chartLabels hC).plumbParams (τ • v)).2 = 0 :=
    funext fun f ↦ by simp [hv]
  have hγ : Tendsto (fun τ : ℂ ↦ ((C.chartLabels hC).plumbParams (τ • v)).1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp ((C.chartLabels hC).plumbParams.continuous.comp
      (continuous_id.smul continuous_const))).tendsto' 0 0 (by simp)
  have hga : HasDerivAt (fun τ : ℂ ↦ g (τ * a)) (d * a) 0 :=
    hg.comp_of_eq 0 (hasDerivAt_mul_const a) (zero_mul a).symm
  refine (C.hasDerivAt_plumbChart_smul hC v _).unique (hga.congr_of_eventuallyEq ?_)
  filter_upwards [hγ.eventually C.stratumParams_mem_nhds] with τ hτ
  rw [plumbChart_def, hP₂, hgeq _ hτ fun p hp ↦ by simp [hp],
    (C.chartLabels hC).plumbParams_fst_val]
  simp [a]

/-- **The derivative of the chart of the plumbing at `0` is injective.** In the order of
`CoordIndex.equivSum`, stratum coordinates then nodes, it is block triangular: each node row is a
nonzero multiple of its own coordinate (`exists_fderiv_plumbChart_node`), and on the vectors
whose node coordinates vanish, each stratum row is a nonzero multiple of its own coordinate
(`exists_fderiv_plumbChart_stratum`). -/
theorem injective_fderiv_plumbChart : Injective (fderiv ℂ (C.plumbChart hC) 0) := by
  set e := (C.chartLabels hC).coordIndexEquiv
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hnode (f : C.Flag) : v (e (.node _ f)) = 0 := by
    obtain ⟨c, hc, h⟩ := C.exists_fderiv_plumbChart_node hC f
    simpa [hv, hc] using (h v).symm
  have hstratum (i : (C.chartLabels hC).StratumIndex) : v (e (.stratum i)) = 0 := by
    obtain ⟨d, hd, h⟩ := C.exists_fderiv_plumbChart_stratum hC i
    simpa [hv, hd] using (h v hnode).symm
  funext k
  obtain ⟨x, rfl⟩ := e.surjective k
  cases x with
  | stratum i => exact hstratum i
  | node f => exact hnode f

variable (C) in
/-- **The derivative of the chart of the plumbing at `0`**, as a continuous linear automorphism
of the coordinate space: it is injective (`injective_fderiv_plumbChart`), hence invertible in
finite dimension. -/
noncomputable def plumbChartFDerivEquiv :
    (Fin (Fintype.card L - 3) → ℂ) ≃L[ℂ] (Fin (Fintype.card L - 3) → ℂ) :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℂ (C.plumbChart hC) 0).toLinearMap
    (C.injective_fderiv_plumbChart hC)).toContinuousLinearEquiv

@[simp]
theorem coe_plumbChartFDerivEquiv :
    (C.plumbChartFDerivEquiv hC : (Fin (Fintype.card L - 3) → ℂ) →L[ℂ] _) =
      fderiv ℂ (C.plumbChart hC) 0 :=
  ContinuousLinearMap.ext fun v ↦ by simp [plumbChartFDerivEquiv]

@[simp]
theorem plumbChartFDerivEquiv_apply (v : Fin (Fintype.card L - 3) → ℂ) :
    C.plumbChartFDerivEquiv hC v = fderiv ℂ (C.plumbChart hC) 0 v :=
  congr($(C.coe_plumbChartFDerivEquiv hC) v)

/-- **The chart of the plumbing has an invertible strict derivative at `0`.** -/
theorem hasStrictFDerivAt_plumbChart :
    HasStrictFDerivAt (C.plumbChart hC)
      (C.plumbChartFDerivEquiv hC : (Fin (Fintype.card L - 3) → ℂ) →L[ℂ] _) 0 := by
  rw [coe_plumbChartFDerivEquiv]
  exact (C.contDiffAt_plumbChart hC 1).hasStrictFDerivAt_fderiv one_ne_zero

variable (C) in
/-- **The chart of the plumbing as a local homeomorphism at `0`**: by the inverse function
theorem, the chart of the plumbing of a stable tree restricts to a homeomorphism of an open
neighbourhood of `0` (`zero_mem_plumbChartOpenPartialHomeomorph_source`) onto an open
neighbourhood of its value at `0` (`plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target`).
-/
noncomputable def plumbChartOpenPartialHomeomorph :
    OpenPartialHomeomorph (Fin (Fintype.card L - 3) → ℂ) (Fin (Fintype.card L - 3) → ℂ) :=
  (C.hasStrictFDerivAt_plumbChart hC).toOpenPartialHomeomorph _

@[simp]
theorem coe_plumbChartOpenPartialHomeomorph :
    ⇑(C.plumbChartOpenPartialHomeomorph hC) = C.plumbChart hC :=
  (C.hasStrictFDerivAt_plumbChart hC).toOpenPartialHomeomorph_coe

theorem zero_mem_plumbChartOpenPartialHomeomorph_source :
    0 ∈ (C.plumbChartOpenPartialHomeomorph hC).source :=
  (C.hasStrictFDerivAt_plumbChart hC).mem_toOpenPartialHomeomorph_source

theorem plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target :
    C.plumbChart hC 0 ∈ (C.plumbChartOpenPartialHomeomorph hC).target :=
  (C.hasStrictFDerivAt_plumbChart hC).image_mem_toOpenPartialHomeomorph_target

end FDeriv

end TreeCurve

end StableCurve

end SymplecticGeometry

end
