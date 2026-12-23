/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodeChart
import Mathlib.Analysis.Calculus.Deriv.Inv
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# The node coordinates of the universal curve

Let `C` be a stable tree of spheres with chart labels `l` (`Smooth/Chart/Basic.lean`), and `f`
a node of `C`, with labels `l.quad f = a, b, c, d`: the marks of `a`, `b` project onto the first
end of `f` at distinct points other than the point of `f`, and those of `c`, `d` onto the second
end. The gluing parameter `t_f` of the cross-ratio chart at `C` is the cross ratio at
`l.coordQuad (.node l f) = c, b, a, d`: the image of the mark of `d` under the Möbius map that
sends the marks of `a`, `b`, `c` to `∞`, `1`, `0`.

On the universal curve `Moduli (Option L)`, whose moving point is the mark `none`, this file
defines two functions with values in the Riemann sphere:

* `l.nodeCoordFst f`, the cross ratio at `some c, some b, some a, none`, that is the image of the
  moving point under the Möbius map sending the marks of `a`, `b`, `c` to `∞`, `1`, `0`;
* `l.nodeCoordSnd f`, the cross ratio at `some a, some d, some c, none`, the image of the moving
  point under the Möbius map sending the marks of `c`, `d`, `a` to `∞`, `1`, `0`.

In the plumbing of a node these are the coordinates `z` of the disc on the first end and `w` of
the disc on the second end, glued along `z w = t_f`. Both vanish at the point of the universal
curve over the class of `C` that the node of `f` gives
(`TreeCurve.ChartLabels.nodeCoordFst_fiberHomeomorph_nodeOfFlag`,
`TreeCurve.ChartLabels.nodeCoordSnd_fiberHomeomorph_nodeOfFlag`). This point lies in the node
locus `nodeLocus L` (`TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`), and every point of
`nodeLocus L` over the class of `C` is of this form for some node
(`TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`). In the tree `C.addMark` of that point, the
mark `none` projects onto each end of `f` at the point of `f`, as do the marks of `c` and `d` on
the first end and those of `a` and `b` on the second; so each cross ratio is read on one end
(`TreeCurve.crossRatios_addMark_snocNone`), where its fourth point is its first.

Wherever both are finite, their product is the cross ratio of the base point at
`c, b, a, d`, by the identity of cross ratios of five marks `apply_eq_coe_mul` of
`NormalizedCoords.lean` and the symmetry `apply_eq_apply_of_coe_eq_swap_pairs`
(`TreeCurve.ChartLabels.proj_coordQuad_node_eq_coe_mul`). As both functions are continuous and
vanish at the node, they are finite near it, and there `z w = t_f ∘ proj`, read in `ℂ` through
the affine chart of the Riemann sphere
(`TreeCurve.eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd`).

Near the node, the points where both coordinates vanish lie in the node locus
(`TreeCurve.ChartLabels.eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero`).
At the node each label lies on one side of `f`, which the normalized coordinates of the base point
in the frames `c, b, a` and `a, d, c` detect by open conditions. Wherever these hold and both
coordinates vanish, a stable tree of the point has, on the component of the moving point, only the
moving point and two flag points as projections of marks, one for each side
(`TreeCurve.ChartLabels.mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero`). This is
the local model of a node used by Robbin–Salamon [RobbinSalamon2006] in the proof of their
Theorem 5.6, for the cross-ratio coordinates of McDuff–Salamon [McDuffSalamon2012],
Appendix D.

Conversely, over every base point at which the cross ratio at `c, b, a, d` is `0`, some point
of the fibre has both node coordinates `0`
(`TreeCurve.ChartLabels.exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero`). In a
stable tree of the base point, the marks of `c` and `d` project to the same point of the
component seen by `c, b, a`; that point is the flag point toward the component seen by
`a, d, c`, and the point of the fibre that it gives projects onto the latter where `a` does.
Near the node the gluing parameter is finite, so this holds wherever its value in `ℂ` is `0`
(`eventually_exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero`, in the namespace
`TreeCurve.ChartLabels`).

Near the node, a point at which `l.nodeCoordFst f` is not `0` lies in the source of the product
chart `fibreCoordChart h (l.nodeTripleFst f)` of `Smooth/UniversalCurve.lean`, and the same holds
for the second end
(`TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleFst`,
`TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleSnd`). This is the
criterion `StableCurve.eventually_mem_uniqueCoordLocus` of `ProjOpen.lean`, whose hypothesis
on labels holds at the node since no mark projects to the point of `f` on both ends
(`TreeCurve.ChartLabels.normalizedCoords_nodeTripleFst_ne_zero_or_ne_infty`,
`TreeCurve.ChartLabels.normalizedCoords_nodeTripleSnd_ne_zero_or_ne_infty`). With the
previous paragraph, this puts every point near the node and off the node locus in one of the two
product charts, where the node coordinate of that end is not `0`
(`TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus`).

Conversely, every point `(b, z, w)` of the model `z w = t_f b` near `(proj h x₀, 0, 0)`, where
`x₀` is the node, with `z ≠ 0` or `w ≠ 0`, is the base point and the pair of node coordinates of
a point of the universal curve. In each fibre the fibre coordinate of a triple takes every value
(`StableCurve.exists_proj_eq_apply_snocNone_eq` of `ProjOpen.lean`), so some point over `b` has
first node coordinate `z`. Where the first node coordinate is a finite `z ≠ 0` and `t_f b` is
finite, the second is `t_f b / z`, by `apply_eq_coe_mul` at `a, d, c, b, none` and the inversion
of a cross ratio under the exchange of its first and third labels
(`TreeCurve.ChartLabels.nodeCoordSnd_eq_coe_div`, and
`TreeCurve.ChartLabels.nodeCoordFst_eq_coe_div` with the ends exchanged). So every point of the
model with `t_f b` finite and `z ≠ 0`, or `w ≠ 0`, is reached
(`exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero`,
`exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero`, in the namespace `TreeCurve.ChartLabels`).
Near the class of `C`, `t_f` is finite, as it vanishes there
(`TreeCurve.ChartLabels.eventually_apply_coordQuad_node_ne_infty`), which gives the statements
near the node (`eventually_exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero`,
`eventually_exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero`, in the namespace
`TreeCurve.ChartLabels`).

In the fibre of the node, the node is the only point at which both coordinates vanish: such a
point comes from a point of the glued curve of `C` that projects onto each end of `f` at the
point of `f`, and the node is the only such point
(`TreeCurve.eq_nodeOfFlag_of_pointTowardPoint_eq` of `Tree.lean`,
`eq_fiberHomeomorph_nodeOfFlag_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero` in the namespace
`TreeCurve.ChartLabels`).
As `Moduli (Option L)` is compact, the points whose base point and node coordinates are near
those of the node are then near the node
(`TreeCurve.ChartLabels.eventually_nhds_proj_nodeCoordFst_nodeCoordSnd_mem`).
With the two previous paragraphs, for every neighbourhood `N` of the node, every point of the
model `z w = t_f b` near `(proj h x₀, 0, 0)` is the base point and the pair of node coordinates of
a point of `N` (`TreeCurve.ChartLabels.eventually_exists_mem_proj_eq_and_nodeCoords_eq`).


Through the product charts, the node coordinates are smooth on the smooth locus near the node. In
the product chart of the first end, the first one is the fibre coordinate, smooth by
`contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus`, and the second is the gluing parameter
of the base point divided by the first, where both are finite and the first is not `0`; in the
product chart of the second end the roles are exchanged
(`TreeCurve.ChartLabels.exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd`).

Their differential is complex linear on the vertical tangent spaces, for the complex structure
`curveSmoothLocusVerticalStructure` of the fibres. Read in the product chart at a point of the
smooth locus and restricted to the fibre, the fibre coordinate of either end is a cross ratio of
the fibre coordinate of the chart, with coefficients that depend only on the base point, so a
holomorphic function of it
(`eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio`); the other node
coordinate is the gluing parameter, constant along the fibre, divided by it. The derivative along
the fibre is computed in the chart by
`MDifferentiableAt.mfderiv_apply_eq_smul_deriv_of_eventuallyEq_slice`
(`exists_mem_nhds_isComplexLinear_mfderiv_affineChart_nodeCoordFst_nodeCoordSnd`, in the namespace
`TreeCurve.ChartLabels`).
The argument is that of `exists_tangentCoordChange_curveSmoothLocus_zero_prod` in
`Smooth/UniversalCurve.lean`, for the changes of product chart.

Near the node, a point of the universal curve is determined by its base point and its two node
coordinates (`eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq`, in the
namespace `TreeCurve.ChartLabels`). Where one of them is not `0`, it is the fibre coordinate of
the product chart of its end, which is injective on the fibre. Where both vanish, write the base
point as the point of a stable tree `D`: on the components of `D` seen by `c, b, a` and by
`a, d, c`, the new mark projects where the marks of `c` and of `a` do
(`TreeCurve.crossRatios_addMark_snocNone_eq_zero_iff`), and near the node no label projects to
both of these points, so the new mark is determined
(`TreeCurve.eq_of_pointTowardPoint_eq_of_pointTowardPoint_eq`).

These pieces give the node chart of the universal curve at the node
(`TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`), in the form `IsNodeChart` of
`StableMap/NodeChart.lean` that `NodalCurveFamily.exists_nodeChart` asks for. Choose a closed
neighbourhood `K` of the node on which the node coordinates `z`, `w` are finite, smooth and
holomorphic on the fibres off the nodes, vanish together exactly at the nodes, and determine a
point together with its base point. The map `y ↦ (proj y, z y, w y)` is continuous and injective
on the compact set `K`, so an embedding there. Then pick `ε > 0` and an open set `V` of the base
such that every point `(b, z, w)` of the model `z w = t_f b` with `b ∈ V`, `‖z‖ < ε` and
`‖w‖ < ε` is reached from the interior of `K`. Rescaling by `ε`, the map
`φ y = (proj y, ε⁻¹ z y, ε⁻¹ w y)` sends the points of the interior of `K` over `V` with
`‖z‖ < ε` and `‖w‖ < ε` onto `nodeModel V (ε⁻² t_f)`. As every point of the node locus is the
node of a flag of a stable tree of its base point, this gives a node chart at every point of
`nodeLocus L` (`StableCurve.exists_isNodeChart_of_mem_nodeLocus`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordFst`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordSnd`: the two coordinates of
  the universal curve at a node.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordFst_fiberHomeomorph_nodeOfFlag`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordSnd_fiberHomeomorph_nodeOfFlag`:
  both vanish at the node.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.proj_coordQuad_node_eq_coe_mul`: where
  both are finite, their product is the cross ratio of the base point that gives the gluing
  parameter.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.eventually_nodeCoordFst_ne_infty`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.eventually_nodeCoordSnd_ne_infty`:
  near the node both are finite.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd`:
  near the node, the product of their values in `ℂ` is the gluing parameter of the base point.
* `eventually_mem_fibreCoordChart_source_nodeTripleFst` and
  `eventually_mem_fibreCoordChart_source_nodeTripleSnd`, in the namespace
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels` (the full names are longer than a line):
  near the node, a point at which one node coordinate is not `0` lies in the source of the
  product chart of that end.
* `TreeCurve.ChartLabels.eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero`:
  near the node, a point where both vanish lies in the node locus.
* `exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero` and
  `eventually_exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero`, in the namespace
  `TreeCurve.ChartLabels`: over a base point where the gluing parameter of the node vanishes
  (near the node, for the second), some point of the fibre has both coordinates `0`.
* `TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus`: near the
  node, a point off the node locus lies in the source of the product chart of one of the two
  ends, where the node coordinate of that end is not `0`.
* `eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq`, in the namespace
  `TreeCurve.ChartLabels`: near the node, a point is determined by its base point and its two node
  coordinates.
* `TreeCurve.ChartLabels.nodeCoordSnd_eq_coe_div`, `TreeCurve.ChartLabels.nodeCoordFst_eq_coe_div`:
  where one node coordinate is finite and not `0`, and the gluing parameter of the base point is
  finite, the other is their quotient.
* `exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero` and
  `exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero`, in the namespace `TreeCurve.ChartLabels`:
  over a base point whose gluing parameter is finite, every point of the model `z w = t_f` with
  `z ≠ 0`, or with `w ≠ 0`, is the pair of node coordinates of a point of the universal curve.
* `eventually_exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero` and
  `eventually_exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero`, in the namespace
  `TreeCurve.ChartLabels`: near the node, every point of the model `z w = t_f` with `z ≠ 0`, or
  with `w ≠ 0`, is the base point and the pair of node coordinates of a point of the universal
  curve.
* `eq_fiberHomeomorph_nodeOfFlag_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero`, in the
  namespace `TreeCurve.ChartLabels`: in its fibre, the node is the only point where both vanish.
* `TreeCurve.ChartLabels.eventually_nhds_proj_nodeCoordFst_nodeCoordSnd_mem`: a point whose base
  point and node coordinates are near those of the node lies in a given neighbourhood of it.
* `TreeCurve.ChartLabels.eventually_exists_mem_proj_eq_and_nodeCoords_eq`: every point of the
  model `z w = t_f` near `(proj h x₀, 0, 0)` is the base point and the pair of node coordinates of
  a point in a given neighbourhood of the node.
* `TreeCurve.ChartLabels.exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd`: on
  a neighbourhood of the node where both are finite, their values in `ℂ` form a smooth map on the
  smooth locus.
* `exists_mem_nhds_isComplexLinear_mfderiv_affineChart_nodeCoordFst_nodeCoordSnd`, in the
  namespace `TreeCurve.ChartLabels`: on a neighbourhood of the node, the differential of their
  values in `ℂ` on the smooth locus is complex linear on the vertical tangent spaces.
* `TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`: the rescaled node coordinates form
  a node chart of the universal curve at the node, onto the model `z w = ε⁻² t_f`.
* `SymplecticGeometry.StableCurve.exists_isNodeChart_of_mem_nodeLocus`: the universal curve has a
  node chart at every point of the node locus.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], proof of Theorem 5.6.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

namespace ChartLabels

open Filter Function OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} (l : C.ChartLabels) (f : C.Flag)

/-! ### The two triples of labels -/

/-- The labels `c, b, a` of a node `f` with `l.quad f = a, b, c, d`, which normalize the first
end of `f`. -/
def nodeTripleFst : Fin 3 ↪ L :=
  (⟨![2, 1, 0], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)

/-- The labels `a, d, c` of a node `f` with `l.quad f = a, b, c, d`, which normalize the second
end of `f`. -/
def nodeTripleSnd : Fin 3 ↪ L :=
  (⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)

/-- The triple of the first end of `f` is `l.quad f 2, l.quad f 1, l.quad f 0`. -/
@[simp]
theorem coe_nodeTripleFst : ⇑(l.nodeTripleFst f) = ![l.quad f 2, l.quad f 1, l.quad f 0] := by
  ext i
  fin_cases i <;> rfl

/-- The triple of the second end of `f` is `l.quad f 0, l.quad f 3, l.quad f 2`. -/
@[simp]
theorem coe_nodeTripleSnd : ⇑(l.nodeTripleSnd f) = ![l.quad f 0, l.quad f 3, l.quad f 2] := by
  ext i
  fin_cases i <;> rfl

/-- The marks of the triple `c, b, a` of the first end of `f` project onto that end at
pairwise distinct points. -/
theorem injective_pointToward_nodeTripleFst :
    Injective fun k ↦ C.pointToward (C.data.fst f) (l.nodeTripleFst f k) := by
  refine Fin.injective_three_iff.2 ?_
  simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two]
  exact ⟨(l.pointToward_fst_quad_one_ne_fstPoint f).symm,
    (l.pointToward_fst_quad_zero_ne_fstPoint f).symm, (l.pointToward_fst_quad_zero_ne_one f).symm⟩

/-- The marks of the triple `a, d, c` of the second end of `f` project onto that end at
pairwise distinct points. -/
theorem injective_pointToward_nodeTripleSnd :
    Injective fun k ↦ C.pointToward (C.data.snd f) (l.nodeTripleSnd f k) := by
  refine Fin.injective_three_iff.2 ?_
  simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero]
  exact ⟨(l.pointToward_snd_quad_three_ne_sndPoint f).symm,
    (l.pointToward_snd_quad_two_ne_sndPoint f).symm, (l.pointToward_snd_quad_two_ne_three f).symm⟩

/-- The marks of the labels `a, b, c`, the triple of the first end of `f` in reverse order,
project onto that end at pairwise distinct points. -/
theorem injective_pointToward_fst_of_coe_eq {t : Fin 3 ↪ L}
    (ht : ⇑t = ![l.quad f 0, l.quad f 1, l.quad f 2]) :
    Injective fun k ↦ C.pointToward (C.data.fst f) (t k) := by
  refine Fin.injective_three_iff.2 ?_
  simp only [ht, Matrix.cons_val, l.pointToward_fst_quad_two]
  exact ⟨l.pointToward_fst_quad_zero_ne_one f, l.pointToward_fst_quad_zero_ne_fstPoint f,
    l.pointToward_fst_quad_one_ne_fstPoint f⟩

/-- The marks of the labels `c, d, a`, the triple of the second end of `f` in reverse order,
project onto that end at pairwise distinct points. -/
theorem injective_pointToward_snd_of_coe_eq {t : Fin 3 ↪ L}
    (ht : ⇑t = ![l.quad f 2, l.quad f 3, l.quad f 0]) :
    Injective fun k ↦ C.pointToward (C.data.snd f) (t k) := by
  refine Fin.injective_three_iff.2 ?_
  simp only [ht, Matrix.cons_val, l.pointToward_snd_quad_zero]
  exact ⟨l.pointToward_snd_quad_two_ne_three f, l.pointToward_snd_quad_two_ne_sndPoint f,
    l.pointToward_snd_quad_three_ne_sndPoint f⟩

/-! ### The node coordinates -/

variable [Fintype L]

/-- **The coordinate of the universal curve on the first end of a node.** For a node `f` with
`l.quad f = a, b, c, d`, the cross ratio of a point of `Moduli (Option L)` at the quadruple
`some c, some b, some a, none`: the image of the moving point `none` under the Möbius map that
sends the marks of `a`, `b`, `c` to `∞`, `1`, `0`. -/
noncomputable def nodeCoordFst (x : Moduli (Option L)) : OnePoint ℂ :=
  (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleFst f).snocNone

theorem nodeCoordFst_def (x : Moduli (Option L)) :
    l.nodeCoordFst f x = (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleFst f).snocNone :=
  (rfl)

/-- **The coordinate of the universal curve on the second end of a node.** For a node `f` with
`l.quad f = a, b, c, d`, the cross ratio of a point of `Moduli (Option L)` at the quadruple
`some a, some d, some c, none`: the image of the moving point `none` under the Möbius map that
sends the marks of `c`, `d`, `a` to `∞`, `1`, `0`. -/
noncomputable def nodeCoordSnd (x : Moduli (Option L)) : OnePoint ℂ :=
  (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleSnd f).snocNone

theorem nodeCoordSnd_def (x : Moduli (Option L)) :
    l.nodeCoordSnd f x = (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleSnd f).snocNone :=
  (rfl)

/-- The first node coordinate is continuous on the universal curve. -/
theorem continuous_nodeCoordFst : Continuous (l.nodeCoordFst f) :=
  Moduli.continuous_coe_apply _

/-- The second node coordinate is continuous on the universal curve. -/
theorem continuous_nodeCoordSnd : Continuous (l.nodeCoordSnd f) :=
  Moduli.continuous_coe_apply _

/-! ### The product of the node coordinates -/

/-- **The product of the node coordinates is the gluing parameter.** If the two node coordinates
of a point `x` of the universal curve at a node `f` are finite, `u` and `v`, then the cross
ratio of the base point `proj h x` at the quadruple `l.coordQuad (.node l f)` of the gluing
parameter of `f` is `u * v`. -/
theorem proj_coordQuad_node_eq_coe_mul (h : 3 ≤ Fintype.card L) {x : Moduli (Option L)}
    {u v : ℂ} (hu : l.nodeCoordFst f x = u) (hv : l.nodeCoordSnd f x = v) :
    (proj h x : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = (u * v : ℂ) := by
  rw [proj_apply]
  refine apply_eq_coe_mul_of_swap_pairs x.property (c := Option.some (l.quad f 2))
    (b := Option.some (l.quad f 1)) (a := Option.some (l.quad f 0)) (d := none)
    (e := Option.some (l.quad f 3)) ?_ ?_ ?_ hu hv
  all_goals
    ext i
    fin_cases i <;> simp

/-- **The second node coordinate from the first.** If the first node coordinate of a point `x` of
the universal curve at a node `f` is a finite value `z ≠ 0`, and the cross ratio of the base point
`proj h x` at the quadruple `l.coordQuad (.node l f)` of the gluing parameter is a finite value
`τ`, then the second node coordinate of `x` is `τ / z`. -/
theorem nodeCoordSnd_eq_coe_div (h : 3 ≤ Fintype.card L) {x : Moduli (Option L)} {z τ : ℂ}
    (hz : l.nodeCoordFst f x = z) (hz0 : z ≠ 0)
    (hτ : (proj h x : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = τ) :
    l.nodeCoordSnd f x = (τ / z : ℂ) := by
  rw [proj_apply] at hτ
  rw [nodeCoordFst_def] at hz
  rw [div_eq_mul_inv, nodeCoordSnd_def]
  -- The value at `a, d, c, none` is the product of those at `a, d, c, b` and at `a, b, c, none`.
  refine apply_eq_coe_mul x.property (c := Option.some (l.quad f 0))
    (b := Option.some (l.quad f 3)) (a := Option.some (l.quad f 2))
    (d := Option.some (l.quad f 1)) (e := none)
    (q₁ := (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans
      ((l.coordQuad (.node l f)).trans .some))
    (q₂ := (Equiv.swap (0 : Fin 4) 2).toEmbedding.trans (l.nodeTripleFst f).snocNone) ?_ ?_ ?_
    ((apply_eq_apply_of_coe_eq_swap_pairs x.property ?_).trans hτ)
    ((apply_eq_inversion_smul_of_coe_eq_swap_first_third x.property ?_).trans
      (by rw [hz, inversion_smul_coe hz0]))
  all_goals
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- **The first node coordinate from the second.** If the second node coordinate of a point `x`
of the universal curve at a node `f` is a finite value `w ≠ 0`, and the cross ratio of the base
point `proj h x` at the quadruple `l.coordQuad (.node l f)` of the gluing parameter is a finite
value `τ`, then the first node coordinate of `x` is `τ / w`. -/
theorem nodeCoordFst_eq_coe_div (h : 3 ≤ Fintype.card L) {x : Moduli (Option L)} {w τ : ℂ}
    (hw : l.nodeCoordSnd f x = w) (hw0 : w ≠ 0)
    (hτ : (proj h x : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = τ) :
    l.nodeCoordFst f x = (τ / w : ℂ) := by
  rw [proj_apply] at hτ
  rw [nodeCoordSnd_def] at hw
  rw [div_eq_mul_inv, nodeCoordFst_def]
  -- The value at `c, b, a, none` is the product of those at `c, b, a, d` and at `c, d, a, none`.
  refine apply_eq_coe_mul x.property (c := Option.some (l.quad f 2))
    (b := Option.some (l.quad f 1)) (a := Option.some (l.quad f 0))
    (d := Option.some (l.quad f 3)) (e := none) (q₁ := (l.coordQuad (.node l f)).trans .some)
    (q₂ := (Equiv.swap (0 : Fin 4) 2).toEmbedding.trans (l.nodeTripleSnd f).snocNone) ?_ ?_ ?_ hτ
    ((apply_eq_inversion_smul_of_coe_eq_swap_first_third x.property ?_).trans
      (by rw [hw, inversion_smul_coe hw0]))
  all_goals
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- **A point of the model `z w = t_f` with `z ≠ 0` is reached by the node coordinates.** If the
cross ratio of `b : Moduli L` at the quadruple `l.coordQuad (.node l f)` of the gluing parameter
is a finite value `τ`, and `z w = τ` with `z ≠ 0`, then some point `y` of the universal curve lies
over `b` and has node coordinates `z` and `w`.

In the fibre over `b` the first node coordinate takes every value
(`exists_proj_eq_apply_snocNone_eq`), and where it is `z` the second one is `τ / z`
(`nodeCoordSnd_eq_coe_div`). -/
theorem exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero (h : 3 ≤ Fintype.card L)
    {b : Moduli L} {z w τ : ℂ}
    (hτ : (b : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = τ) (hzw : z * w = τ)
    (hz0 : z ≠ 0) :
    ∃ y : Moduli (Option L), proj h y = b ∧ l.nodeCoordFst f y = z ∧ l.nodeCoordSnd f y = w := by
  obtain ⟨y, hy, hz⟩ := exists_proj_eq_apply_snocNone_eq h (l.nodeTripleFst f) b z
  rw [← nodeCoordFst_def] at hz
  refine ⟨y, hy, hz, ?_⟩
  rw [l.nodeCoordSnd_eq_coe_div f h hz hz0 (by rw [hy]; exact hτ), ← hzw,
    mul_div_cancel_left₀ _ hz0]

/-- **A point of the model `z w = t_f` with `w ≠ 0` is reached by the node coordinates.** If the
cross ratio of `b : Moduli L` at the quadruple `l.coordQuad (.node l f)` of the gluing parameter
is a finite value `τ`, and `z w = τ` with `w ≠ 0`, then some point `y` of the universal curve lies
over `b` and has node coordinates `z` and `w`.

In the fibre over `b` the second node coordinate takes every value
(`exists_proj_eq_apply_snocNone_eq`), and where it is `w` the first one is `τ / w`
(`nodeCoordFst_eq_coe_div`). -/
theorem exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero (h : 3 ≤ Fintype.card L)
    {b : Moduli L} {z w τ : ℂ}
    (hτ : (b : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = τ) (hzw : z * w = τ)
    (hw0 : w ≠ 0) :
    ∃ y : Moduli (Option L), proj h y = b ∧ l.nodeCoordFst f y = z ∧ l.nodeCoordSnd f y = w := by
  obtain ⟨y, hy, hw⟩ := exists_proj_eq_apply_snocNone_eq h (l.nodeTripleSnd f) b w
  rw [← nodeCoordSnd_def] at hw
  refine ⟨y, hy, ?_, hw⟩
  rw [l.nodeCoordFst_eq_coe_div f h hw hw0 (by rw [hy]; exact hτ), ← hzw,
    mul_div_cancel_right₀ _ hw0]

/-! ### At the node -/

variable [DecidableEq L] (hC : C.IsStable)

/-- **The first node coordinate vanishes at the node.** At the point of the universal curve over
the class of `C` given by the node of `f`, `l.nodeCoordFst f` is `0`: on the first end of `f`,
the moving point and the mark of `c` both project to the point of `f`. -/
theorem nodeCoordFst_fiberHomeomorph_nodeOfFlag :
    l.nodeCoordFst f (fiberHomeomorph hC (nodeOfFlag C.data f)) = (0 : ℂ) := by
  have h01 := (l.pointToward_fst_quad_one_ne_fstPoint f).symm
  have h02 := (l.pointToward_fst_quad_zero_ne_fstPoint f).symm
  have h12 := l.pointToward_fst_quad_zero_ne_one f
  rw [nodeCoordFst_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (v := C.data.fst f)]
  · simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two,
      pointTowardPoint_nodeOfFlag_fst]
    exact OnePoint.crossRatio_fourth_eq_first h01 h02 h12.symm
  · exact l.injective_pointToward_nodeTripleFst f

/-- **The second node coordinate vanishes at the node.** At the point of the universal curve over
the class of `C` given by the node of `f`, `l.nodeCoordSnd f` is `0`: on the second end of `f`,
the moving point and the mark of `a` both project to the point of `f`. -/
theorem nodeCoordSnd_fiberHomeomorph_nodeOfFlag :
    l.nodeCoordSnd f (fiberHomeomorph hC (nodeOfFlag C.data f)) = (0 : ℂ) := by
  have h01 := (l.pointToward_snd_quad_three_ne_sndPoint f).symm
  have h02 := (l.pointToward_snd_quad_two_ne_sndPoint f).symm
  have h12 := l.pointToward_snd_quad_two_ne_three f
  rw [nodeCoordSnd_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (v := C.data.snd f)]
  · simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero,
      pointTowardPoint_nodeOfFlag_snd]
    exact OnePoint.crossRatio_fourth_eq_first h01 h02 h12.symm
  · exact l.injective_pointToward_nodeTripleSnd f

/-- **The node coordinates are finite near the node** (first coordinate). -/
theorem eventually_nodeCoordFst_ne_infty :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordFst f y ≠ ∞ :=
  (l.continuous_nodeCoordFst f).continuousAt.eventually_ne <| by
    rw [l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC]
    exact coe_ne_infty _

/-- **The node coordinates are finite near the node** (second coordinate). -/
theorem eventually_nodeCoordSnd_ne_infty :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordSnd f y ≠ ∞ :=
  (l.continuous_nodeCoordSnd f).continuousAt.eventually_ne <| by
    rw [l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC]
    exact coe_ne_infty _

/-- **At the node, every label is away from the point of `f` on one end.** At the point of the
universal curve over the class of `C` given by the node of `f`, with `l.quad f = a, b, c, d`,
every label `i` has a normalized coordinate other than `0` with respect to
`some c, some b, some a`, or one other than `∞` with respect to `some c, some d, some a`, given
as any triple `t'` of labels `c, d, a`. -/
theorem normalizedCoords_nodeTripleFst_ne_zero_or_ne_infty {t' : Fin 3 ↪ L}
    (ht' : ⇑t' = ![l.quad f 2, l.quad f 3, l.quad f 0]) (i : L) :
    normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) ((l.nodeTripleFst f).trans Embedding.some)
        (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some) (Option.some i) ≠ ∞ := by
  have h := C.three_le_card_of_isStable hC
  rw [← normalizedCoords_proj h, ← normalizedCoords_proj h, proj_fiberHomeomorph, coe_toModuli]
  refine (not_and_or.1 (C.not_pointToward_fst_eq_and_pointToward_snd_eq f i)).imp
    (fun h₁ h₀ ↦ h₁ ?_) (fun h₂ h₀ ↦ h₂ ?_)
  · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq
      (l.injective_pointToward_nodeTripleFst f) i (l.nodeTripleFst f 0)).2
      (by rw [h₀, normalizedCoords_apply_self]; rfl)]
    simp [l.pointToward_fst_quad_two]
  · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq
      (l.injective_pointToward_snd_of_coe_eq f ht') i (t' 2)).2
      (by rw [h₀, normalizedCoords_apply_self]; rfl)]
    simp [ht', l.pointToward_snd_quad_zero]

/-- **At the node, every label is away from the point of `f` on one end** (the second end first).
At the point of the universal curve over the class of `C` given by the node of `f`, with
`l.quad f = a, b, c, d`, every label `i` has a normalized coordinate other than `0` with respect
to `some a, some d, some c`, or one other than `∞` with respect to `some a, some b, some c`,
given as any triple `t'` of labels `a, b, c`. -/
theorem normalizedCoords_nodeTripleSnd_ne_zero_or_ne_infty {t' : Fin 3 ↪ L}
    (ht' : ⇑t' = ![l.quad f 0, l.quad f 1, l.quad f 2]) (i : L) :
    normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) ((l.nodeTripleSnd f).trans Embedding.some)
        (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some) (Option.some i) ≠ ∞ := by
  have h := C.three_le_card_of_isStable hC
  rw [← normalizedCoords_proj h, ← normalizedCoords_proj h, proj_fiberHomeomorph, coe_toModuli]
  refine (not_and_or.1 (C.not_pointToward_fst_eq_and_pointToward_snd_eq f i)).symm.imp
    (fun h₂ h₀ ↦ h₂ ?_) (fun h₁ h₀ ↦ h₁ ?_)
  · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq
      (l.injective_pointToward_nodeTripleSnd f) i (l.nodeTripleSnd f 0)).2
      (by rw [h₀, normalizedCoords_apply_self]; rfl)]
    simp [l.pointToward_snd_quad_zero]
  · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq
      (l.injective_pointToward_fst_of_coe_eq f ht') i (t' 2)).2
      (by rw [h₀, normalizedCoords_apply_self]; rfl)]
    simp [ht', l.pointToward_fst_quad_two]

/-- **Near the node, off the zero of the first node coordinate, the product chart of the first
end applies.** Near the point of the universal curve over the class of `C` given by the node of
`f`, every point at which `l.nodeCoordFst f` is not `0` lies in the source of the product chart
`fibreCoordChart h (l.nodeTripleFst f)`. -/
theorem eventually_mem_fibreCoordChart_source_nodeTripleFst (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordFst f y ≠ (0 : ℂ) → y ∈ (fibreCoordChart h (l.nodeTripleFst f)).source := by
  -- The labels `c, d, a`, which normalize the second end of `f`.
  set t' : Fin 3 ↪ L := (⟨![2, 3, 0], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)
  have ht' : ⇑t' = ![l.quad f 2, l.quad f 3, l.quad f 0] := by
    ext k
    fin_cases k <;> rfl
  filter_upwards [eventually_mem_uniqueCoordLocus (t' := t') (d := l.quad f 3)
      (q := (l.nodeTripleSnd f).snocNone) (by simp [(l.quad f).injective.ne_iff]) (by simp [ht'])
      (by ext k; fin_cases k <;> simp)
      ((l.nodeCoordFst_def f _).symm.trans (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC))
      ((l.nodeCoordSnd_def f _).symm.trans (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC))
      (l.normalizedCoords_nodeTripleFst_ne_zero_or_ne_infty f hC ht'),
    l.eventually_nodeCoordFst_ne_infty f hC] with y hy hinf hy0
  exact (mem_fibreCoordChart_source_iff h _).2 ⟨hy hy0, hinf⟩

/-- **Near the node, off the zero of the second node coordinate, the product chart of the second
end applies.** Near the point of the universal curve over the class of `C` given by the node of
`f`, every point at which `l.nodeCoordSnd f` is not `0` lies in the source of the product chart
`fibreCoordChart h (l.nodeTripleSnd f)`. -/
theorem eventually_mem_fibreCoordChart_source_nodeTripleSnd (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordSnd f y ≠ (0 : ℂ) → y ∈ (fibreCoordChart h (l.nodeTripleSnd f)).source := by
  -- The labels `a, b, c`, which normalize the first end of `f`.
  set t' : Fin 3 ↪ L := (⟨![0, 1, 2], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)
  have ht' : ⇑t' = ![l.quad f 0, l.quad f 1, l.quad f 2] := by
    ext k
    fin_cases k <;> rfl
  filter_upwards [eventually_mem_uniqueCoordLocus (t' := t') (d := l.quad f 1)
      (q := (l.nodeTripleFst f).snocNone) (by simp [(l.quad f).injective.ne_iff]) (by simp [ht'])
      (by ext k; fin_cases k <;> simp)
      ((l.nodeCoordSnd_def f _).symm.trans (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC))
      ((l.nodeCoordFst_def f _).symm.trans (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC))
      (l.normalizedCoords_nodeTripleSnd_ne_zero_or_ne_infty f hC ht'),
    l.eventually_nodeCoordSnd_ne_infty f hC] with y hy hinf hy0
  exact (mem_fibreCoordChart_source_iff h _).2 ⟨hy hy0, hinf⟩

/-! ### Where both node coordinates vanish -/

omit [DecidableEq L] in
/-- **Where both node coordinates vanish, the point is in the node locus**, under a condition on
the base point that holds near the node. Let `l.quad f = a, b, c, d`, and let `y` be a point of
the universal curve at which both node coordinates are `0`. Suppose that every label `e` has, on
the base point `proj h y`, a normalized coordinate other than that of `c` with respect to
`c, b, a`, or other than that of `a` with respect to `a, d, c`. Then `y ∈ nodeLocus L`.

In a stable tree of `y`, let `v` be the component of the moving point. The first coordinate
vanishes, so on the component seen by `some c, some b, some a` the moving point projects where
`some c` does; this component is not `v`, and every label whose mark projects there elsewhere
projects onto `v` at the flag point toward it. The same holds for the second coordinate, and by
the condition every label is of one of the two kinds. So on `v` the marks project to the point of
the moving point and to two flag points, which split the labels as the node locus asks. -/
theorem mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero
    (h : 3 ≤ Fintype.card L) {y : Moduli (Option L)}
    (hz : l.nodeCoordFst f y = (0 : ℂ)) (hw : l.nodeCoordSnd f y = (0 : ℂ))
    (hy : ∀ e : L,
      normalizedCoords (proj h y) (l.nodeTripleFst f) e ≠
          normalizedCoords (proj h y) (l.nodeTripleFst f) (l.quad f 2) ∨
        normalizedCoords (proj h y) (l.nodeTripleSnd f) e ≠
          normalizedCoords (proj h y) (l.nodeTripleSnd f) (l.quad f 0)) :
    y ∈ nodeLocus L := by
  obtain ⟨D, hD, rfl⟩ := TreeCurve.exists_toModuli_eq y
  -- The component of the moving point.
  set v := (D.marking.point none).1
  -- The marks of the other labels project onto `v` away from the moving point.
  have hm (e : L) : D.pointToward v (Option.some e) ≠ D.pointToward v none :=
    (TreeCurve.fst_marking_point_eq_iff hD).1 rfl _ (Option.some_ne_none e)
  rw [nodeCoordFst_def, TreeCurve.coe_toModuli] at hz
  rw [nodeCoordSnd_def, TreeCurve.coe_toModuli] at hw
  obtain ⟨u₁, -, hu₁⟩ :=
    TreeCurve.exists_pointToward_eq_flagPointToward_of_crossRatios_snocNone_eq_zero hz
  obtain ⟨u₂, -, hu₂⟩ :=
    TreeCurve.exists_pointToward_eq_flagPointToward_of_crossRatios_snocNone_eq_zero hw
  set P₁ := D.flagPointToward v u₁
  set P₂ := D.flagPointToward v u₂
  have hself (t : Fin 3 ↪ L) (k : Fin 3) :
      normalizedCoords D.crossRatios (t.trans .some) (Option.some (t k)) =
        ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] k := by
    simpa using normalizedCoords_apply_self D.crossRatios (t.trans .some) k
  -- `a`, `b` project onto `v` at `P₁`, and `c`, `d` at `P₂`.
  have hP₁ (k : Fin 3) (hk : k ≠ 0) :
      D.pointToward v (Option.some (l.nodeTripleFst f k)) = P₁ :=
    hu₁ _ <| by
      rw [hself, hself]
      fin_cases k <;> simp at hk ⊢
  have hP₂ (k : Fin 3) (hk : k ≠ 0) :
      D.pointToward v (Option.some (l.nodeTripleSnd f k)) = P₂ :=
    hu₂ _ <| by
      rw [hself, hself]
      fin_cases k <;> simp at hk ⊢
  simp only [coe_nodeTripleFst, coe_nodeTripleSnd] at hP₁ hP₂
  have ha := hP₁ 2 (by decide)
  have hb := hP₁ 1 (by decide)
  have hc := hP₂ 2 (by decide)
  have hd := hP₂ 1 (by decide)
  simp only [Matrix.cons_val] at ha hb hc hd
  -- By the condition on the base point, every label projects onto `v` at `P₁` or at `P₂`.
  simp only [normalizedCoords_proj, TreeCurve.coe_toModuli] at hy
  rw [show l.nodeTripleFst f 0 = l.quad f 2 by simp] at hu₁
  rw [show l.nodeTripleSnd f 0 = l.quad f 0 by simp] at hu₂
  have hP (e : L) :
      D.pointToward v (Option.some e) = P₁ ∨ D.pointToward v (Option.some e) = P₂ :=
    (hy e).imp (hu₁ e) (hu₂ e)
  -- The two flag points differ: otherwise the marks would project onto `v` at two points only.
  have hP₁₂ : P₁ ≠ P₂ := by
    intro hPP
    obtain ⟨i, hi, hi'⟩ := TreeCurve.exists_pointToward_ne_and_ne hD v (D.pointToward v none) P₁
    cases i with
    | none => exact hi rfl
    | some i => exact hi' ((hP i).elim id (·.trans hPP.symm))
  exact TreeCurve.toModuli_mem_nodeLocus_of_pointToward hD (v := v)
    (A := {e | D.pointToward v (Option.some e) = P₁}) hP₁₂ (fun h' ↦ hm _ (ha.trans h'.symm))
    (fun h' ↦ hm _ (hc.trans h'.symm)) (fun _ he ↦ he) (fun e he ↦ (hP e).resolve_left he)
    ⟨l.quad f 0, ha, l.quad f 1, hb, (l.quad f).injective.ne (by decide)⟩
    ⟨l.quad f 2, fun h' ↦ hP₁₂ (h'.symm.trans hc), l.quad f 3, fun h' ↦ hP₁₂ (h'.symm.trans hd),
      (l.quad f).injective.ne (by decide)⟩

/-- **Near the node, every label lies on one side of `f`, read on the base point.** Let
`l.quad f = a, b, c, d`. Near the point of the universal curve over the class of a stable tree
`C` given by the node of `f`, every label `e` has, on the base point, a normalized coordinate
other than that of `c` with respect to `c, b, a`, or one other than that of `a` with respect to
`a, d, c`. At the node this says that the mark of `e` projects onto the first end of `f` away
from the point of `f`, or onto the second end away from it; these conditions are open. -/
theorem eventually_forall_normalizedCoords_proj_ne_or_ne (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)), ∀ e : L,
      normalizedCoords (proj h y) (l.nodeTripleFst f) e ≠
          normalizedCoords (proj h y) (l.nodeTripleFst f) (l.quad f 2) ∨
        normalizedCoords (proj h y) (l.nodeTripleSnd f) e ≠
          normalizedCoords (proj h y) (l.nodeTripleSnd f) (l.quad f 0) := by
  have hx : proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)) =
      C.toModuli hC := proj_fiberHomeomorph hC _
  have hcont (t : Fin 3 ↪ L) (e : L) :
      Continuous fun y : Moduli (Option L) ↦ normalizedCoords (proj h y) t e := by
    fun_prop
  refine eventually_all.2 fun e ↦ ?_
  have he := C.not_pointToward_fst_eq_and_pointToward_snd_eq f e
  rw [← l.pointToward_fst_quad_two f, ← l.pointToward_snd_quad_zero f, not_and_or] at he
  rcases he with he | he
  · refine Filter.mem_of_superset ((isOpen_ne_fun (hcont _ e) (hcont _ _)).mem_nhds ?_)
      fun _ ↦ Or.inl
    rwa [Set.mem_ofPred_eq, hx, TreeCurve.coe_toModuli, Ne,
      ← C.pointToward_eq_pointToward_iff_normalizedCoords_eq
        (l.injective_pointToward_nodeTripleFst f)]
  · refine Filter.mem_of_superset ((isOpen_ne_fun (hcont _ e) (hcont _ _)).mem_nhds ?_)
      fun _ ↦ Or.inr
    rwa [Set.mem_ofPred_eq, hx, TreeCurve.coe_toModuli, Ne,
      ← C.pointToward_eq_pointToward_iff_normalizedCoords_eq
        (l.injective_pointToward_nodeTripleSnd f)]

/-- **Near the node, where both node coordinates vanish, the point is in the node locus.** Near
the point of the universal curve over the class of a stable tree `C` given by the node of `f`,
the condition on the base point of `mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero`
holds (`eventually_forall_normalizedCoords_proj_ne_or_ne`), so that lemma applies. -/
theorem eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordFst f y = (0 : ℂ) → l.nodeCoordSnd f y = (0 : ℂ) → y ∈ nodeLocus L := by
  set h := C.three_le_card_of_isStable hC
  filter_upwards [l.eventually_forall_normalizedCoords_proj_ne_or_ne f hC h] with y hy hz hw
  exact l.mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero f h hz hw hy

omit [DecidableEq L] in
/-- **Where the gluing parameter vanishes, both node coordinates vanish at some point of the
fibre.** Let `l.quad f = a, b, c, d`, and let `b₀` be a point of `Moduli L` whose cross ratio at
`l.coordQuad (.node l f) = c, b, a, d` is `0`. Then some point `y` of the universal curve over
`b₀` has both node coordinates `0`.

Let `D` be a stable tree of `b₀`, `v` the component seen by `c, b, a` and `w` the one seen by
`a, d, c`. On `v` the marks of `c` and `d` project to the same point, so `v ≠ w`, and the flag
point on `v` toward `w` is that point: otherwise `c` and `d` would project onto `w` at the flag
point toward `v`. The mark of `a` projects onto `v` elsewhere, so it projects onto `w` at the flag
point toward `v`. Take for `y` the point of the fibre given by the flag point on `v` toward `w`:
on `v` it projects where `c` does, and on `w` where `a` does. -/
theorem exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero
    (h : 3 ≤ Fintype.card L) {b₀ : Moduli L}
    (hb : (b₀ : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = (0 : ℂ)) :
    ∃ y : Moduli (Option L), proj h y = b₀ ∧ l.nodeCoordFst f y = (0 : ℂ) ∧
      l.nodeCoordSnd f y = (0 : ℂ) := by
  obtain ⟨D, hD, rfl⟩ := TreeCurve.exists_toModuli_eq b₀
  have hv₀ := D.injective_pointToward_median (l.nodeTripleFst f)
  have hw₀ := D.injective_pointToward_median (l.nodeTripleSnd f)
  have hv := Fin.injective_three_iff.1 hv₀
  have hw := Fin.injective_three_iff.1 hw₀
  simp only [coe_nodeTripleFst, coe_nodeTripleSnd, Matrix.cons_val] at hv hw
  set v := D.median (l.nodeTripleFst f)
  set w := D.median (l.nodeTripleSnd f)
  -- On `v`, the mark of `d` projects where that of `c` does.
  rw [TreeCurve.coe_toModuli, crossRatios_eq_zero_iff_of_pairwise_ne (v := v)
    (by simpa only [coe_coordQuad_node, Matrix.cons_val] using hv.1)
    (by simpa only [coe_coordQuad_node, Matrix.cons_val] using hv.2.1)
    (by simpa only [coe_coordQuad_node, Matrix.cons_val] using hv.2.2)] at hb
  simp only [coe_coordQuad_node, Matrix.cons_val] at hb
  classical
  have hvw : v ≠ w := fun hvw ↦ hw.2.2 (hvw ▸ hb)
  have hc : D.flagPointToward v w = D.pointToward v (l.quad f 2) := by
    simpa using (pointToward_eq_flagPointToward_of_injective_pointToward hw₀ hvw (k := 2)
      (l := 1) (by decide) (by simpa using hb.symm)).symm
  have ha : D.pointToward w (l.quad f 0) = D.flagPointToward w v :=
    pointToward_eq_flagPointToward_of_pointToward_ne hvw (hc ▸ hv.2.1.symm)
  set x : GluedCurve D.data := Quotient.mk _ ⟨v, D.flagPointToward v w⟩
  refine ⟨fiberHomeomorph hD x, proj_fiberHomeomorph hD x, ?_, ?_⟩
  · rw [nodeCoordFst_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
      D.crossRatios_addMark_snocNone x hv₀]
    simp only [coe_nodeTripleFst, Matrix.cons_val, x, pointTowardPoint_mk_self, hc]
    exact OnePoint.crossRatio_fourth_eq_first hv.1 hv.2.1 hv.2.2
  · rw [nodeCoordSnd_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
      D.crossRatios_addMark_snocNone x hw₀]
    simp only [coe_nodeTripleSnd, Matrix.cons_val, x, pointTowardPoint_mk_of_ne _ hvw, ← ha]
    exact OnePoint.crossRatio_fourth_eq_first hw.1 hw.2.1 hw.2.2

/-- **Near the node, where the gluing parameter vanishes, both node coordinates vanish at some
point of the fibre.** Near the base point of the point of the universal curve over the class of
`C` given by the node of `f`, every point `b₀` of `Moduli L` at which the gluing parameter of `f`,
read in `ℂ` through the affine chart of the Riemann sphere, is `0` is the base point of a point at
which both node coordinates are `0`. Near the class of `C` that parameter is finite
(`crossRatios_coordQuad_node`), so it is `0` as a cross ratio, and
`exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero` applies. -/
theorem eventually_exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero
    (h : 3 ≤ Fintype.card L) :
    ∀ᶠ b₀ : Moduli L in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L))),
      affineChart ((b₀ : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f))) = 0 →
        ∃ y : Moduli (Option L), proj h y = b₀ ∧ l.nodeCoordFst f y = (0 : ℂ) ∧
          l.nodeCoordSnd f y = (0 : ℂ) := by
  have h₀ : ((proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)) :
      Moduli L) : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) ≠ ∞ := by
    rw [proj_fiberHomeomorph, coe_toModuli, l.crossRatios_coordQuad_node f]
    exact coe_ne_infty _
  filter_upwards [(Moduli.continuous_coe_apply _).continuousAt.eventually_ne h₀] with b₀ hb₀ ht
  refine l.exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero f h ?_
  rw [← coe_affineChart_of_ne_infty hb₀, ht]

/-- **Near the node, off the node locus, one of the two product charts applies.** Near the
point of the universal curve over the class of `C` given by the node of `f`, every point `y`
outside `nodeLocus L` lies in the source of the product chart
`fibreCoordChart h (l.nodeTripleFst f)` with `l.nodeCoordFst f y ≠ 0`, or in the source of
`fibreCoordChart h (l.nodeTripleSnd f)` with `l.nodeCoordSnd f y ≠ 0`. -/
theorem eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      y ∉ nodeLocus L →
        (y ∈ (fibreCoordChart h (l.nodeTripleFst f)).source ∧
            l.nodeCoordFst f y ≠ (0 : ℂ)) ∨
          (y ∈ (fibreCoordChart h (l.nodeTripleSnd f)).source ∧
            l.nodeCoordSnd f y ≠ (0 : ℂ)) := by
  filter_upwards [l.eventually_mem_fibreCoordChart_source_nodeTripleFst f hC h,
    l.eventually_mem_fibreCoordChart_source_nodeTripleSnd f hC h,
    l.eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero f hC]
    with y h₁ h₂ hN hy
  by_cases hz : l.nodeCoordFst f y = (0 : ℂ)
  · have hw : l.nodeCoordSnd f y ≠ (0 : ℂ) := fun hw ↦ hy (hN hz hw)
    exact .inr ⟨h₂ hw, hw⟩
  · exact .inl ⟨h₁ hz, hz⟩

/-! ### A point near the node is determined by its base point and node coordinates -/

/-- **Near the node, a point of the universal curve is determined by its base point and its two
node coordinates.** Near the point of the universal curve over the class of `C` given by the node
of `f`, every point `y` is the only point `y'` of `Moduli (Option L)` with the same image under
`proj h` and the same two node coordinates.

Where a node coordinate of `y` is not `0`, the point `y` lies in the source of the product chart
of that end (`eventually_mem_fibreCoordChart_source_nodeTripleFst`), whose fibre coordinate is
that node coordinate and separates the points of the fibre (`eq_of_proj_eq_of_apply_snocNone_eq`).
Where both vanish, write the base point as the point of a stable tree `D`, and `y`, `y'` as new
marks at points `x`, `x'` of its glued curve. On the components of `D` seen by the two triples of
`f`, the points `x` and `x'` project where the marks of `c` and of `a` do, and near the node no
label projects there on both (`eventually_forall_normalizedCoords_proj_ne_or_ne`); so `x = x'`
(`TreeCurve.eq_of_pointTowardPoint_eq_of_pointTowardPoint_eq`). -/
theorem eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq
    (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      ∀ y' : Moduli (Option L), proj h y' = proj h y → l.nodeCoordFst f y' = l.nodeCoordFst f y →
        l.nodeCoordSnd f y' = l.nodeCoordSnd f y → y' = y := by
  filter_upwards [l.eventually_mem_fibreCoordChart_source_nodeTripleFst f hC h,
    l.eventually_mem_fibreCoordChart_source_nodeTripleSnd f hC h,
    l.eventually_forall_normalizedCoords_proj_ne_or_ne f hC h] with y h₁ h₂ hy y' hp hz hw
  -- Off the zero of a node coordinate, the fibre coordinate of the product chart of its end.
  by_cases hz₀ : l.nodeCoordFst f y ≠ (0 : ℂ)
  · exact eq_of_proj_eq_of_apply_snocNone_eq _ h ((mem_fibreCoordChart_source_iff h _).1 (h₁ hz₀)).1
      hp (by rw [← nodeCoordFst_def, ← nodeCoordFst_def, hz])
  by_cases hw₀ : l.nodeCoordSnd f y ≠ (0 : ℂ)
  · exact eq_of_proj_eq_of_apply_snocNone_eq _ h ((mem_fibreCoordChart_source_iff h _).1 (h₂ hw₀)).1
      hp (by rw [← nodeCoordSnd_def, ← nodeCoordSnd_def, hw])
  rw [not_not] at hz₀ hw₀
  -- Both node coordinates vanish: the base point is the point of a stable tree `D`, and `y`,
  -- `y'` are its new marks at points `x`, `x'`.
  obtain ⟨D, hD, hDy⟩ := TreeCurve.exists_toModuli_eq (proj h y)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hD hDy.symm
  obtain ⟨x', rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hD (hp.trans hDy.symm)
  rw [← hDy, TreeCurve.coe_toModuli] at hy
  rw [hz₀, nodeCoordFst_def, TreeCurve.coe_toModuli] at hz
  rw [hw₀, nodeCoordSnd_def, TreeCurve.coe_toModuli] at hw
  rw [nodeCoordFst_def, TreeCurve.coe_toModuli] at hz₀
  rw [nodeCoordSnd_def, TreeCurve.coe_toModuli] at hw₀
  -- On the components seen by the triples of the two ends, `x` and `x'` project where the marks
  -- of `c` and of `a` do.
  obtain ⟨v₁, hv₁⟩ := D.exists_injective_pointToward (l.nodeTripleFst f)
  obtain ⟨v₂, hv₂⟩ := D.exists_injective_pointToward (l.nodeTripleSnd f)
  have hx₁ := (D.crossRatios_addMark_snocNone_eq_zero_iff x hv₁).1 hz₀
  have hx₂ := (D.crossRatios_addMark_snocNone_eq_zero_iff x hv₂).1 hw₀
  have hx₁' := (D.crossRatios_addMark_snocNone_eq_zero_iff x' hv₁).1 hz
  have hx₂' := (D.crossRatios_addMark_snocNone_eq_zero_iff x' hv₂).1 hw
  simp only [coe_nodeTripleFst, coe_nodeTripleSnd, Matrix.cons_val] at hx₁ hx₂ hx₁' hx₂'
  obtain rfl : x = x' := TreeCurve.eq_of_pointTowardPoint_eq_of_pointTowardPoint_eq hD
    (hx₁.trans hx₁'.symm) (hx₂.trans hx₂'.symm) fun e ↦ by
      rw [hx₁, hx₂, Ne, Ne, D.pointToward_eq_pointToward_iff_normalizedCoords_eq hv₁,
        D.pointToward_eq_pointToward_iff_normalizedCoords_eq hv₂]
      exact hy e
  rfl

/-! ### The points of the model off the zeros of the node coordinates -/

/-- Near the class of `C`, the cross ratio at the quadruple `l.coordQuad (.node l f)` of the
gluing parameter of `f` is finite: it vanishes at the class of `C`. -/
theorem eventually_apply_coordQuad_node_ne_infty (h : 3 ≤ Fintype.card L) :
    ∀ᶠ b : Moduli L in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L))),
      (b : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) ≠ ∞ :=
  (Moduli.continuous_coe_apply _).continuousAt.eventually_ne <| by
    rw [l.proj_coordQuad_node_eq_coe_mul f h (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC)
      (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC)]
    exact coe_ne_infty _

/-- **Near the node, a point of the model `z w = t_f` with `z ≠ 0` is reached by the node
coordinates.** Let `t_f b` be the cross ratio of `b : Moduli L` at the quadruple
`l.coordQuad (.node l f)`, read in `ℂ`. For every `(b, z, w)` near `(proj h x₀, 0, 0)`, where `x₀`
is the point of the universal curve over the class of `C` given by the node of `f`, with
`z w = t_f b` and `z ≠ 0`, some point `y` of the universal curve lies over `b` and has node
coordinates `z` and `w`.

Near the class of `C`, `t_f b` is finite (`eventually_apply_coordQuad_node_ne_infty`), and
`exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero` applies. -/
theorem eventually_exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero (h : 3 ≤ Fintype.card L) :
    ∀ᶠ q in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
        (0 : ℂ), (0 : ℂ)),
      q.2.1 * q.2.2 = affineChart ((q.1 : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f))) →
        q.2.1 ≠ 0 → ∃ y : Moduli (Option L),
          proj h y = q.1 ∧ l.nodeCoordFst f y = q.2.1 ∧ l.nodeCoordSnd f y = q.2.2 := by
  filter_upwards [(continuous_fst.tendsto _).eventually
    (l.eventually_apply_coordQuad_node_ne_infty f hC h)] with q hq hzw hz0
  obtain ⟨τ, hτ⟩ := ne_infty_iff_exists.1 hq
  rw [← hτ, affineChart_coe] at hzw
  exact l.exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero f h hτ.symm hzw hz0

/-- **Near the node, a point of the model `z w = t_f` with `w ≠ 0` is reached by the node
coordinates.** Let `t_f b` be the cross ratio of `b : Moduli L` at the quadruple
`l.coordQuad (.node l f)`, read in `ℂ`. For every `(b, z, w)` near `(proj h x₀, 0, 0)`, where `x₀`
is the point of the universal curve over the class of `C` given by the node of `f`, with
`z w = t_f b` and `w ≠ 0`, some point `y` of the universal curve lies over `b` and has node
coordinates `z` and `w`.

Near the class of `C`, `t_f b` is finite (`eventually_apply_coordQuad_node_ne_infty`), and
`exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero` applies. -/
theorem eventually_exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero (h : 3 ≤ Fintype.card L) :
    ∀ᶠ q in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
        (0 : ℂ), (0 : ℂ)),
      q.2.1 * q.2.2 = affineChart ((q.1 : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f))) →
        q.2.2 ≠ 0 → ∃ y : Moduli (Option L),
          proj h y = q.1 ∧ l.nodeCoordFst f y = q.2.1 ∧ l.nodeCoordSnd f y = q.2.2 := by
  filter_upwards [(continuous_fst.tendsto _).eventually
    (l.eventually_apply_coordQuad_node_ne_infty f hC h)] with q hq hzw hw0
  obtain ⟨τ, hτ⟩ := ne_infty_iff_exists.1 hq
  rw [← hτ, affineChart_coe] at hzw
  exact l.exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero f h hτ.symm hzw hw0

/-! ### The node in its fibre -/

/-- On the fibre of `proj` over a stable tree `C`, a zero of the first node coordinate projects
onto the first end of `f` at the point of `f`: the cross ratio of the projections of the marks
of `c, b, a` with that of the moving point vanishes only where the latter is that of `c`. -/
theorem pointTowardPoint_fst_eq_of_nodeCoordFst_eq_zero {p : GluedCurve C.data}
    (hz : l.nodeCoordFst f (fiberHomeomorph hC p) = (0 : ℂ)) :
    C.pointTowardPoint (C.data.fst f) p = (fstPoint C.data f).2 := by
  rw [nodeCoordFst_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (l.injective_pointToward_nodeTripleFst f)] at hz
  simpa only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two] using
    (OnePoint.crossRatio_eq_zero_iff.1 hz).2

/-- On the fibre of `proj` over a stable tree `C`, a zero of the second node coordinate
projects onto the second end of `f` at the point of `f`. -/
theorem pointTowardPoint_snd_eq_of_nodeCoordSnd_eq_zero {p : GluedCurve C.data}
    (hw : l.nodeCoordSnd f (fiberHomeomorph hC p) = (0 : ℂ)) :
    C.pointTowardPoint (C.data.snd f) p = (sndPoint C.data f).2 := by
  rw [nodeCoordSnd_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (l.injective_pointToward_nodeTripleSnd f)] at hw
  simpa only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero] using
    (OnePoint.crossRatio_eq_zero_iff.1 hw).2

/-- **In its fibre, the node is the only common zero of the node coordinates.** A point `y` of the
universal curve over the same point of the space of stable curves as the point given by the node
of `f`, at which both node coordinates vanish, is that point. -/
theorem eq_fiberHomeomorph_nodeOfFlag_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero
    (h : 3 ≤ Fintype.card L) {y : Moduli (Option L)}
    (hy : proj h y = proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)))
    (hz : l.nodeCoordFst f y = (0 : ℂ)) (hw : l.nodeCoordSnd f y = (0 : ℂ)) :
    y = fiberHomeomorph hC (nodeOfFlag C.data f) := by
  have hy' : y ∈ proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC} :=
    hy.trans (proj_fiberHomeomorph hC _)
  -- `y` comes from a point `p` of the glued curve, which projects onto both ends of `f` at the
  -- point of `f`, so it is the node.
  obtain ⟨p, hp⟩ := (fiberHomeomorph hC).surjective ⟨y, hy'⟩
  obtain rfl : (fiberHomeomorph hC p : Moduli (Option L)) = y := congrArg Subtype.val hp
  rw [eq_nodeOfFlag_of_pointTowardPoint_eq
    (l.pointTowardPoint_fst_eq_of_nodeCoordFst_eq_zero f hC hz)
    (l.pointTowardPoint_snd_eq_of_nodeCoordSnd_eq_zero f hC hw)]

/-- **Points with base point and node coordinates near those of the node are near it.** For every
neighbourhood `N` of the point of the universal curve given by the node of `f`, every point `y`
whose base point and two node coordinates are close enough to the base point of the node and to
`0`, `0` lies in `N`. -/
theorem eventually_nhds_proj_nodeCoordFst_nodeCoordSnd_mem (h : 3 ≤ Fintype.card L)
    {N : Set (Moduli (Option L))}
    (hN : N ∈ 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L))) :
    ∀ᶠ q in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
        ((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)),
      ∀ y, proj h y = q.1 → l.nodeCoordFst f y = q.2.1 → l.nodeCoordSnd f y = q.2.2 → y ∈ N := by
  -- The map `y ↦ (proj h y, l.nodeCoordFst f y, l.nodeCoordSnd f y)` is continuous on a compact
  -- space, so closed, and its fibre at the value of the node is the node.
  have hF : Continuous fun y ↦ (proj h y, l.nodeCoordFst f y, l.nodeCoordSnd f y) :=
    (continuous_proj h).prodMk ((l.continuous_nodeCoordFst f).prodMk (l.continuous_nodeCoordSnd f))
  filter_upwards [hF.isClosedMap.eventually_nhds_fiber _ fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rwa [l.eq_fiberHomeomorph_nodeOfFlag_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero f hC h
      hy.1 hy.2.1 hy.2.2]] with q hq y h₁ h₂ h₃
  exact hq y (by simp [h₁, h₂, h₃])

/-- **Near the node, every point of the model `z w = t_f` is reached from near the node.**
Let `x₀` be the point of the universal curve over the class of `C` given by the node of `f`, and
`t_f b` the cross ratio of `b : Moduli L` at the quadruple `l.coordQuad (.node l f)`, read in
`ℂ`. For every neighbourhood `N` of `x₀`, every `(b, z, w)`
near `(proj h x₀, 0, 0)` with `z w = t_f b` is the base point and the pair of node coordinates of
a point `y ∈ N`.

Where `z ≠ 0` or `w ≠ 0` this is `eventually_exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero` or
`eventually_exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero`; where `z = w = 0`, `t_f b = 0` and
it is `eventually_exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero`. The point
lies in `N` by `eventually_nhds_proj_nodeCoordFst_nodeCoordSnd_mem`. -/
theorem eventually_exists_mem_proj_eq_and_nodeCoords_eq (h : 3 ≤ Fintype.card L)
    {N : Set (Moduli (Option L))}
    (hN : N ∈ 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L))) :
    ∀ᶠ q in 𝓝 (proj h (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
        (0 : ℂ), (0 : ℂ)),
      q.2.1 * q.2.2 = affineChart ((q.1 : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f))) →
        ∃ y ∈ N, proj h y = q.1 ∧ l.nodeCoordFst f y = q.2.1 ∧ l.nodeCoordSnd f y = q.2.2 := by
  filter_upwards [l.eventually_exists_proj_eq_and_nodeCoords_eq_of_fst_ne_zero f hC h,
    l.eventually_exists_proj_eq_and_nodeCoords_eq_of_snd_ne_zero f hC h,
    (continuous_fst.tendsto _).eventually
      (l.eventually_exists_proj_eq_and_nodeCoordFst_eq_zero_and_nodeCoordSnd_eq_zero f hC h),
    ((continuous_id.prodMap (continuous_coe.prodMap continuous_coe)).tendsto _).eventually
      (l.eventually_nhds_proj_nodeCoordFst_nodeCoordSnd_mem f hC h hN)]
    with q hz hw h₀ hmem hzw
  obtain ⟨y, h₁, h₂, h₃⟩ : ∃ y : Moduli (Option L),
      proj h y = q.1 ∧ l.nodeCoordFst f y = q.2.1 ∧ l.nodeCoordSnd f y = q.2.2 := by
    by_cases hz0 : q.2.1 = 0
    · by_cases hw0 : q.2.2 = 0
      · rw [hz0, hw0]
        exact h₀ (by rw [← hzw, hz0, zero_mul])
      · exact hw hzw hw0
    · exact hz hzw hz0
  exact ⟨y, hmem y h₁ h₂ h₃, h₁, h₂, h₃⟩

/-! ### Smoothness of the node coordinates off the nodes -/

open scoped Manifold Moduli in
/-- **The node coordinates are smooth off the nodes.** The point of the universal curve over the
class of `C` given by the node of `f` has a neighbourhood `U` on which both node coordinates are
finite, and such that on the points of the smooth locus `curveSmoothLocus L` in `U` the pair of
their values in `ℂ`, read through the affine chart of the Riemann sphere, is a smooth map to
`ℂ × ℂ`.

At a point where `l.nodeCoordFst f` is not `0`, that coordinate is the fibre coordinate of the
product chart `fibreCoordChart h (l.nodeTripleFst f)`, which is smooth
(`contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus`), and the second one is the gluing
parameter of the base point divided by it (`proj_coordQuad_node_eq_coe_mul`); at the other points
of the smooth locus the two ends exchange their roles
(`eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus`). -/
theorem exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd
    [hL : Fact (3 ≤ Fintype.card L)] :
    ∃ U ∈ 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      (∀ y ∈ U, l.nodeCoordFst f y ≠ OnePoint.infty ∧ l.nodeCoordSnd f y ≠ OnePoint.infty) ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞)
        (fun y : curveSmoothLocus L ↦
          (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y)))
        (Subtype.val ⁻¹' U) := by
  set h := hL.out
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  obtain ⟨U, hUP, hUo, hxU⟩ := mem_nhds_iff.1
    ((l.eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus f hC h).and
      ((l.eventually_nodeCoordFst_ne_infty f hC).and (l.eventually_nodeCoordSnd_ne_infty f hC)))
  refine ⟨U, hUo.mem_nhds hxU, fun y hy ↦ (hUP hy).2, fun y hy ↦ ?_⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  -- The two coordinates in `ℂ`, and the gluing parameter of the base point.
  set Z : curveSmoothLocus L → ℂ := fun y ↦ affineChart (l.nodeCoordFst f y)
  set W : curveSmoothLocus L → ℂ := fun y ↦ affineChart (l.nodeCoordSnd f y)
  set G : curveSmoothLocus L → ℂ := fun y ↦
    affineChart ((proj h y : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)))
  have hZW : ∀ᶠ y' in 𝓝 y, Z y' * W y' = G y' := by
    filter_upwards [(hUo.preimage continuous_subtypeVal).mem_nhds hy] with y' hy'
    obtain ⟨-, hz, hw⟩ := hUP hy'
    simp only [Z, W, G, l.proj_coordQuad_node_eq_coe_mul f h (coe_affineChart_of_ne_infty hz).symm
      (coe_affineChart_of_ne_infty hw).symm, affineChart_coe]
  have hG : ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) G y := by
    obtain ⟨-, hz, hw⟩ := hUP hy
    refine (Moduli.contMDiffAt_affineChart_coe ?_).comp y
      ((isSubmersion_proj_curveSmoothLocus L).contMDiff y)
    rw [l.proj_coordQuad_node_eq_coe_mul f h (coe_affineChart_of_ne_infty hz).symm
      (coe_affineChart_of_ne_infty hw).symm]
    exact coe_ne_infty _
  -- A factor of the gluing parameter is smooth where the other factor is smooth and not `0`.
  have hdiv {A B : curveSmoothLocus L → ℂ} (hA : ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) A y) (hA0 : A y ≠ 0)
      (hAB : ∀ᶠ y' in 𝓝 y, A y' * B y' = G y') : ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) B y :=
    (ContMDiffAt.div₀ hG hA hA0).congr_of_eventuallyEq <| by
      filter_upwards [hAB, hA.continuousAt.eventually_ne hA0] with y' h₁ h₂
      simp [← h₁, h₂]
  obtain ⟨hch, hz, hw⟩ := hUP hy
  rcases hch y.property with ⟨hs, h0⟩ | ⟨hs, h0⟩
  · have hZ : ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Z y := by
      refine ((contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus
        (l.nodeTripleFst f)).contMDiffAt
        ((isOpen_setOf_mem_fibreCoordChart_source h _).mem_nhds hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ ?_)
      simp only [Z, nodeCoordFst_def]
    exact hZ.prodMk_space (hdiv hZ (OnePoint.affineChart_ne_zero hz h0) hZW)
  · have hW : ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) W y := by
      refine ((contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus
        (l.nodeTripleSnd f)).contMDiffAt
        ((isOpen_setOf_mem_fibreCoordChart_source h _).mem_nhds hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ ?_)
      simp only [W, nodeCoordSnd_def]
    exact (hdiv hW (OnePoint.affineChart_ne_zero hw h0)
      (hZW.mono fun _ h' ↦ (mul_comm _ _).trans h')).prodMk_space hW

/-! ### Complex linearity of the node coordinates on the vertical spaces -/

open scoped Manifold Moduli in
/-- **The node coordinates are holomorphic on the fibres.** The point of the universal curve over
the class of `C` given by the node of `f` has a neighbourhood `U` such that, at every point `y` of
the smooth locus `curveSmoothLocus L` in `U`, the differential of the pair of the values in `ℂ` of
the two node coordinates, restricted to the vertical tangent space at `y` (the kernel of the
differential of the projection), intertwines the complex structure of the fibre
`curveSmoothLocusVerticalStructure y` with multiplication by `i` on `ℂ × ℂ`.

In the product chart at `y`, the fibre coordinate of either end is, along the fibre, a cross ratio
of the fibre coordinate of the chart whose coefficients depend only on the base point
(`coe_snd_fibreCoordChart_eq_crossRatio`), so a holomorphic function of it. Where the first node
coordinate is not `0`, it is that function for the first end, and the second is the gluing
parameter of the base point, constant along the fibre, divided by it
(`proj_coordQuad_node_eq_coe_mul`); elsewhere the ends exchange their roles. So the derivative of
the pair along the fibre is multiplication by a vector of `ℂ × ℂ`, while the complex structure of
the fibre is multiplication by `i` on the fibre coordinate
(`curveSmoothLocusVerticalStructure_apply`). -/
theorem exists_mem_nhds_isComplexLinear_mfderiv_affineChart_nodeCoordFst_nodeCoordSnd
    [hL : Fact (3 ≤ Fintype.card L)] :
    ∃ U ∈ 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      ∀ y ∈ Subtype.val ⁻¹' U, IsComplexLinear (curveSmoothLocusVerticalStructure y).toLinearMap
        (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I)
        ((mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, ℂ × ℂ) (fun y : curveSmoothLocus L ↦
            (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))) y).toLinearMap ∘ₗ
          (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker.subtype) := by
  set h := hL.out
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  obtain ⟨U₀, hU₀, -, hsmooth⟩ :=
    l.exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd f hC
  obtain ⟨U, hUP, hUo, hxU⟩ := mem_nhds_iff.1
    (((l.eventually_mem_fibreCoordChart_source_of_notMem_nodeLocus f hC h).and
      ((l.eventually_nodeCoordFst_ne_infty f hC).and
        (l.eventually_nodeCoordSnd_ne_infty f hC))).and hU₀)
  refine ⟨U, hUo.mem_nhds hxU, fun y hy ↦ ?_⟩
  set F : curveSmoothLocus L → ℂ × ℂ := fun y ↦
    (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))
  have hUo' : IsOpen (Subtype.val ⁻¹' U : Set (curveSmoothLocus L)) :=
    hUo.preimage continuous_subtypeVal
  have hF : MDifferentiableAt I 𝓘(ℝ, ℂ × ℂ) F y :=
    ((hsmooth.mono fun y' hy' ↦ (hUP hy').2).contMDiffAt (hUo'.mem_nhds hy)).mdifferentiableAt
      (by simp)
  set e := extChartAt I y
  set p : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ := e y
  set s := curveSmoothLocusTriple y
  -- The points of the fibre of `y` near `y`, read in the chart at `y`.
  set yζ : ℂ → curveSmoothLocus L := fun ζ ↦ e.symm (p.1, ζ)
  have hy0 : yζ p.2 = y := extChartAt_to_inv y
  -- Along the fibre, the fibre coordinate of a triple `t` is a cross ratio of the chart's.
  have hcr (t : Fin 3 ↪ L) (ht : (y : Moduli (Option L)) ∈ (fibreCoordChart h t).source) :
      DifferentiableAt ℂ (fun ζ : ℂ ↦ affineChart (crossRatio (normalizedCoords (proj h y) s (t 0))
        (normalizedCoords (proj h y) s (t 1)) (normalizedCoords (proj h y) s (t 2)) ζ)) p.2 ∧
      ∀ᶠ ζ in 𝓝 p.2, affineChart (((yζ ζ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
        t.snocNone) = affineChart (crossRatio (normalizedCoords (proj h y) s (t 0))
          (normalizedCoords (proj h y) s (t 1)) (normalizedCoords (proj h y) s (t 2)) ζ) := by
    have hev := eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio y ht
    obtain ⟨-, h1, h2⟩ := hev.self_of_nhds
    exact ⟨differentiableAt_affineChart_crossRatio (h1 ▸ h2),
      hev.mono fun _ h' ↦ congrArg affineChart h'.2.1⟩
  -- The gluing parameter is constant along the fibre.
  set g₀ : ℂ := affineChart ((proj h y : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)))
  have hZW : ∀ᶠ ζ in 𝓝 p.2, affineChart (l.nodeCoordFst f (yζ ζ)) *
      affineChart (l.nodeCoordSnd f (yζ ζ)) = g₀ := by
    filter_upwards [eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio y
      (mem_fibreCoordChart_curveSmoothLocusTriple_source y),
      (continuousAt_extChartAt_symm_slice (J := I) y).preimage_mem_nhds
        (hUo'.mem_nhds (by rw [Prod.mk.eta, extChartAt_to_inv]; exact hy))]
      with ζ ⟨hp1, _⟩ hζU
    obtain ⟨-, hz, hw⟩ := (hUP hζU).1
    rw [← affineChart_coe (_ * _), ← l.proj_coordQuad_node_eq_coe_mul f h
      (coe_affineChart_of_ne_infty hz).symm (coe_affineChart_of_ne_infty hw).symm, hp1]
  obtain ⟨-, hz, hw⟩ := (hUP hy).1
  obtain ⟨m, hm, heq⟩ : ∃ m : ℂ → ℂ × ℂ, DifferentiableAt ℂ m p.2 ∧
      (fun ζ ↦ F (yζ ζ)) =ᶠ[𝓝 p.2] m := by
    rcases (hUP hy).1.1 y.property with ⟨hs, h0⟩ | ⟨hs, h0⟩
    · -- The first coordinate is a cross ratio of the fibre coordinate, the second is `g₀` over it.
      obtain ⟨hd, hev⟩ := hcr _ hs
      have hy' := hev.self_of_nhds
      rw [hy0, ← nodeCoordFst_def] at hy'
      have hm0 := fun h' ↦ OnePoint.affineChart_ne_zero hz h0 (hy'.trans h')
      refine ⟨_, hd.prodMk ((differentiableAt_const g₀).div hd hm0), ?_⟩
      filter_upwards [hev, hZW, hd.continuousAt.eventually_ne hm0] with ζ h1 h2 h3
      rw [← nodeCoordFst_def] at h1
      rw [h1] at h2
      exact Prod.ext h1 (eq_div_of_mul_eq h3 ((mul_comm _ _).trans h2))
    · -- The second coordinate is a cross ratio of the fibre coordinate, the first is `g₀` over it.
      obtain ⟨hd, hev⟩ := hcr _ hs
      have hy' := hev.self_of_nhds
      rw [hy0, ← nodeCoordSnd_def] at hy'
      have hm0 := fun h' ↦ OnePoint.affineChart_ne_zero hw h0 (hy'.trans h')
      refine ⟨_, ((differentiableAt_const g₀).div hd hm0).prodMk hd, ?_⟩
      filter_upwards [hev, hZW, hd.continuousAt.eventually_ne hm0] with ζ h1 h2 h3
      rw [← nodeCoordSnd_def] at h1
      rw [h1] at h2
      exact Prod.ext (eq_div_of_mul_eq h3 h2) h1
  -- On vertical vectors, the differential of `F` is `v ↦ v.2 • deriv m p.2`.
  refine isComplexLinear_iff.2 (LinearMap.ext fun v ↦ ?_)
  have hv := mem_ker_mfderiv_proj_curveSmoothLocus_iff.1 v.property
  have hJv := curveSmoothLocusVerticalStructure_apply y v
  have h1 := hF.mfderiv_apply_eq_smul_deriv_of_eventuallyEq_slice hm heq _
    (by rw [hJv] : ((curveSmoothLocusVerticalStructure y v : TangentSpace I y) :
      EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).1 = 0)
  conv_rhs at h1 => rw [hJv, mul_smul,
    ← hF.mfderiv_apply_eq_smul_deriv_of_eventuallyEq_slice hm heq _ hv]
  -- The goal is `h1`, with the composites of linear maps applied and the inclusion of the kernel
  -- unfolded; `rw` cannot rewrite it there, as the target of the differential is a tangent space.
  exact h1

end ChartLabels

open Filter OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} [Fintype L] [DecidableEq L]

/-- **The local model of the universal curve at a node.** Near the point of the universal curve
over the class of a stable tree `C` given by the node of `f`, the product of the values in `ℂ` of
the two node coordinates, read through the affine chart of the Riemann sphere, is the coordinate
of the base point in the cross-ratio chart at `C` that is the gluing parameter of `f`. That the
two coordinates are finite there is `ChartLabels.eventually_nodeCoordFst_ne_infty` and
`ChartLabels.eventually_nodeCoordSnd_ne_infty`. -/
theorem eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd (hC : C.IsStable) (f : C.Flag) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      affineChart ((C.chartLabels hC).nodeCoordFst f y) *
          affineChart ((C.chartLabels hC).nodeCoordSnd f y) =
        C.crossRatioChart hC (proj (C.three_le_card_of_isStable hC) y)
          ((C.chartLabels hC).coordIndexEquiv (.node _ f)) := by
  filter_upwards [(C.chartLabels hC).eventually_nodeCoordFst_ne_infty f hC,
    (C.chartLabels hC).eventually_nodeCoordSnd_ne_infty f hC] with y h₁ h₂
  rw [crossRatioChart_coordIndexEquiv, (C.chartLabels hC).proj_coordQuad_node_eq_coe_mul f _
    (coe_affineChart_of_ne_infty h₁).symm (coe_affineChart_of_ne_infty h₂).symm,
    affineChart_coe]

/-! ### The node chart -/

open scoped Manifold Moduli ContDiff in
/-- **The node chart of the universal curve at a node.** Let `x₀` be the point of the universal
curve over the class of a stable tree `C` given by the node of `f`, `z`, `w` the values in `ℂ`
of its two node coordinates and `t_f` the gluing parameter of `f`, the value in `ℂ` of the cross
ratio of the base point at `l.coordQuad (.node l f)`. For some `ε > 0`, the map
`φ y = (proj y, ε⁻¹ z y, ε⁻¹ w y)` is a node chart of the universal curve at `x₀`, onto the model
`z w = ε⁻² t_f` over an open neighbourhood `V` of the base point of `x₀`.

The radius `ε` is chosen so that, on the points near `x₀` with `‖z‖ < ε` and `‖w‖ < ε`, a point
is determined by its base point and node coordinates
(`ChartLabels.eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq`) and every
point of the model is reached (`ChartLabels.eventually_exists_mem_proj_eq_and_nodeCoords_eq`).
These points lie in a closed, so compact, neighbourhood of `x₀` on which the base point and node
coordinates are injective, hence an embedding. The nodes among them are those where both
coordinates vanish (`fibreCoordChart_source_subset_compl_nodeLocus` and
`eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero` in the namespace
`ChartLabels`). -/
theorem exists_isNodeChart_fiberHomeomorph_nodeOfFlag [hL : Fact (3 ≤ Fintype.card L)]
    (hC : C.IsStable) (f : C.Flag) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set (Moduli (Option L))) (V : Set (Moduli L)),
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus L → Moduli (Option L)) curveSmoothLocusVerticalStructure
        (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)) U V
        (fun b ↦ ((ε : ℂ) ^ 2)⁻¹ * affineChart ((b : (Fin 4 ↪ L) → OnePoint ℂ)
          ((C.chartLabels hC).coordQuad (.node _ f))))
        (fun y ↦ (proj hL.out y, ε⁻¹ • (affineChart ((C.chartLabels hC).nodeCoordFst f y),
          affineChart ((C.chartLabels hC).nodeCoordSnd f y)))) := by
  set h := hL.out
  set l := C.chartLabels hC
  set x₀ : Moduli (Option L) := (fiberHomeomorph hC (nodeOfFlag C.data f)).val
  set Z : Moduli (Option L) → ℂ := fun y ↦ affineChart (l.nodeCoordFst f y)
  set W : Moduli (Option L) → ℂ := fun y ↦ affineChart (l.nodeCoordSnd f y)
  obtain ⟨U₁, hU₁, -, hsm⟩ :=
    l.exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd f hC
  obtain ⟨U₂, hU₂, hlin⟩ :=
    l.exists_mem_nhds_isComplexLinear_mfderiv_affineChart_nodeCoordFst_nodeCoordSnd f hC
  -- A closed neighbourhood `K` of the node on which the local properties hold.
  obtain ⟨K, hK, hKc, hKP⟩ := exists_mem_nhds_isClosed_subset
    (((eventually_mem_set.2 hU₁).and (eventually_mem_set.2 hU₂)).and
      (((l.eventually_nodeCoordFst_ne_infty f hC).and
      (l.eventually_nodeCoordSnd_ne_infty f hC)).and
      (((l.eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero f hC).and
        ((l.eventually_mem_fibreCoordChart_source_nodeTripleFst f hC h).and
          (l.eventually_mem_fibreCoordChart_source_nodeTripleSnd f hC h))).and
        (l.eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq f hC h))))
  set N := interior K
  have hNo : IsOpen N := isOpen_interior
  have hN : N ∈ 𝓝 x₀ := interior_mem_nhds.2 hK
  have hNK : N ⊆ K := interior_subset
  have hfin₁ : ∀ y ∈ K, (Z y : OnePoint ℂ) = l.nodeCoordFst f y := fun y hy ↦
    coe_affineChart_of_ne_infty (hKP hy).2.1.1
  have hfin₂ : ∀ y ∈ K, (W y : OnePoint ℂ) = l.nodeCoordSnd f y := fun y hy ↦
    coe_affineChart_of_ne_infty (hKP hy).2.1.2
  -- The base point and the node coordinates form an embedding on `K`.
  set Φ : Moduli (Option L) → Moduli L × OnePoint ℂ × OnePoint ℂ :=
    fun y ↦ (proj h y, l.nodeCoordFst f y, l.nodeCoordSnd f y)
  have hΦ : Continuous Φ :=
    (continuous_proj h).prodMk ((l.continuous_nodeCoordFst f).prodMk (l.continuous_nodeCoordSnd f))
  have hΦK : IsEmbedding (K.domRestrict Φ) := by
    have := isCompact_iff_compactSpace.1 hKc.isCompact
    refine ((hΦ.comp continuous_subtypeVal).isClosedEmbedding ?_).isEmbedding
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy'
    simp only [Function.comp_apply, Φ, Prod.mk.injEq] at hyy'
    exact Subtype.ext ((hKP hy).2.2.2 y' hyy'.1.symm hyy'.2.1.symm hyy'.2.2.symm).symm
  -- The radius `ε` and the open set `V` of the base.
  obtain ⟨V₀, P, hV₀o, hbV₀, hPo, h0P, hVP⟩ := mem_nhds_prod_iff'.1
    ((l.eventually_exists_mem_proj_eq_and_nodeCoords_eq f hC h hN).and
      ((continuous_fst.tendsto _).eventually (l.eventually_apply_coordQuad_node_ne_infty f hC h)))
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hPo _ h0P
  refine ⟨ε, hε, ?_⟩
  set U := N ∩ proj h ⁻¹' V₀ ∩ {y | ‖Z y‖ < ε ∧ ‖W y‖ < ε}
  have hUN : U ⊆ N := fun y hy ↦ hy.1.1
  have hUK : U ⊆ K := hUN.trans hNK
  have hZc : ContinuousOn Z K := affineChart.continuousOn.comp
    (l.continuous_nodeCoordFst f).continuousOn fun y hy ↦ by
      simpa [affineChart_source] using (hKP hy).2.1.1
  have hWc : ContinuousOn W K := affineChart.continuousOn.comp
    (l.continuous_nodeCoordSnd f).continuousOn fun y hy ↦ by
      simpa [affineChart_source] using (hKP hy).2.1.2
  have hUo : IsOpen U := by
    have := ((hZc.mono hNK).prodMk (hWc.mono hNK)).isOpen_inter_preimage hNo
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) :
          IsOpen ({p : ℂ × ℂ | ‖p.1‖ < ε} ∩ {p : ℂ × ℂ | ‖p.2‖ < ε}))
    convert this.inter (hV₀o.preimage (continuous_proj h)) using 1
    ext y
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hZ₀ : Z x₀ = 0 :=
    (congrArg affineChart (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC)).trans
      (affineChart_coe 0)
  have hW₀ : W x₀ = 0 :=
    (congrArg affineChart (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC)).trans
      (affineChart_coe 0)
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  refine ⟨U, V₀,
    { isOpen_source := hUo
      mem_source := ⟨⟨mem_of_mem_nhds hN, hbV₀⟩, by simp [hZ₀, hW₀, hε]⟩
      isOpen_base := hV₀o
      contMDiffOn_gluingParam := ?_
      isEmbedding := ?_
      image_eq := ?_
      fst_apply := fun _ _ ↦ rfl
      apply_self := by
        -- Fold the node coordinates back into `Z` and `W`, to rewrite with `hZ₀` and `hW₀`.
        change (_, ε⁻¹ • (Z x₀, W x₀)) = _
        rw [hZ₀, hW₀, Prod.mk_zero_zero, smul_zero]
      notMem_range_iff := ?_
      contMDiffOn_snd := ?_
      isComplexLinear := ?_ }⟩
  · exact contMDiffOn_const.mul ((Moduli.contMDiffOn_affineChart_coe _).mono fun b hb ↦
      (hVP (Set.mk_mem_prod hb h0P)).2)
  · -- On `U`, the chart is the embedding `Φ` followed by a continuous map.
    have hΦU : IsEmbedding (U.domRestrict Φ) := hΦK.comp (IsEmbedding.inclusion hUK)
    have hφc : Continuous (U.domRestrict fun y ↦ (proj h y, ε⁻¹ • (Z y, W y))) :=
      ((continuous_proj h).comp continuous_subtypeVal).prodMk
        ((((hZc.mono hUK).prodMk (hWc.mono hUK)).domRestrict).const_smul (ε⁻¹ : ℝ))
    refine IsEmbedding.of_comp hφc (g := fun p : Moduli L × ℂ × ℂ ↦
      (p.1, (((ε : ℂ) * p.2.1 : ℂ) : OnePoint ℂ), (((ε : ℂ) * p.2.2 : ℂ) : OnePoint ℂ)))
      (continuous_fst.prodMk
        ((continuous_coe.comp (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
          (continuous_coe.comp (continuous_const.mul (continuous_snd.comp continuous_snd))))) ?_
    convert hΦU using 1
    funext ⟨y, hy⟩
    simp only [Function.comp_apply, Set.domRestrict_apply, Φ, Prod.smul_mk, Prod.mk.injEq,
      true_and, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
    exact ⟨hfin₁ y (hUK hy), hfin₂ y (hUK hy)⟩
  · ext ⟨b, z, w⟩
    simp only [Set.mem_image, mem_nodeModel_iff]
    constructor
    · rintro ⟨y, ⟨⟨hyN, hyV⟩, hZy, hWy⟩, hy⟩
      simp only [Prod.smul_mk, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      have hyK : y ∈ K := hUK ⟨⟨hyN, hyV⟩, hZy, hWy⟩
      refine ⟨hyV, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
        exact (inv_mul_lt_one₀ hε).2 hZy
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
        exact (inv_mul_lt_one₀ hε).2 hWy
      · rw [l.proj_coordQuad_node_eq_coe_mul f h (hfin₁ y hyK).symm (hfin₂ y hyK).symm,
          affineChart_coe, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
    · rintro ⟨hb, hz, hw, hzw⟩
      have hq : (b, (ε : ℂ) * z, (ε : ℂ) * w) ∈ V₀ ×ˢ P := by
        refine Set.mk_mem_prod hb (hεP ?_)
        simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hε.le, max_lt_iff]
        exact ⟨mul_lt_of_lt_one_right hε hz, mul_lt_of_lt_one_right hε hw⟩
      obtain ⟨y, hyN, rfl, h₁, h₂⟩ := (hVP hq).1 (by
        rw [mul_mul_mul_comm, hzw, ← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hεC),
          one_mul])
      have hZy : Z y = ε * z := by simp only [Z, h₁, affineChart_coe]
      have hWy : W y = ε * w := by simp only [W, h₂, affineChart_coe]
      refine ⟨y, ⟨⟨hyN, hb⟩, ?_, ?_⟩, ?_⟩
      · rw [hZy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε hz
      · rw [hWy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε hw
      · -- Fold the node coordinates back into `Z` and `W`, to rewrite with `hZy` and `hWy`.
        change (proj h y, ε⁻¹ • (Z y, W y)) = _
        rw [hZy, hWy, Prod.smul_mk, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← mul_assoc,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul, one_mul]
  · -- The nodes in `U` are the points where both node coordinates vanish.
    intro y hy
    have hyK := hUK hy
    obtain ⟨hnl, hs₁, hs₂⟩ := (hKP hyK).2.2.1
    rw [Subtype.range_coe, Set.mem_compl_iff, not_not, Prod.smul_mk, Prod.mk_eq_zero,
      smul_eq_zero, smul_eq_zero]
    simp only [inv_eq_zero, hε.ne', false_or]
    constructor
    · intro hyN
      refine ⟨by_contra fun hz ↦ ?_, by_contra fun hw ↦ ?_⟩
      · exact fibreCoordChart_source_subset_compl_nodeLocus h _
          (hs₁ fun h' ↦ hz (coe_injective ((hfin₁ y hyK).trans h'))) hyN
      · exact fibreCoordChart_source_subset_compl_nodeLocus h _
          (hs₂ fun h' ↦ hw (coe_injective ((hfin₂ y hyK).trans h'))) hyN
    · rintro ⟨hz, hw⟩
      exact hnl ((hfin₁ y hyK).symm.trans (congrArg _ hz))
        ((hfin₂ y hyK).symm.trans (congrArg _ hw))
  · exact (contDiff_const_smul (𝕜 := ℝ) (F := ℂ × ℂ) (ε⁻¹ : ℝ)).contMDiff.comp_contMDiffOn
      (hsm.mono fun y hy ↦ (hKP (hUK hy)).1.1)
  · intro y hy
    have hd : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y : curveSmoothLocus L ↦
          (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))) y :=
      (((hsm.mono fun y hy ↦ (hKP (hUK hy)).1.1) y hy).contMDiffAt
        ((hUo.preimage continuous_subtypeVal).mem_nhds hy)).mdifferentiableAt (by simp)
    have := hlin y (hKP (hUK hy)).1.2
    -- The coordinates of the chart are a constant multiple of the pair of node coordinates.
    change IsComplexLinear _ _ ((mfderiv _ _ (ε⁻¹ • fun y : curveSmoothLocus L ↦
      (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))) y).toLinearMap ∘ₗ _)
    rw [const_smul_mfderiv hd]
    exact this.smul ε⁻¹


end TreeCurve

open OnePoint TauCeti NodalGluing in
open scoped Manifold Moduli in
/-- **The universal curve has a node chart at every point of the node locus.** For every point
`x` of `nodeLocus L`, some map `φ : Moduli (Option L) → Moduli L × ℂ × ℂ` over the base is a node
chart at `x` of the universal curve, with projection `proj`, smooth locus `curveSmoothLocus L`
and the complex structures `curveSmoothLocusVerticalStructure` of its fibres: it sends an open
neighbourhood `U` of `x` homeomorphically onto `nodeModel V t` for an open set `V` of the base and
a smooth function `t`.

The point `x` is the node of a flag `f` of a stable tree `C` of its base point
(`TreeCurve.exists_toModuli_eq`, `TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`), and the chart
is that of `TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`, made of the node coordinates
of `f`, with `t` a constant multiple of the gluing parameter of `f`. -/
theorem exists_isNodeChart_of_mem_nodeLocus {L : Type*} [Fintype L]
    [hL : Fact (3 ≤ Fintype.card L)] {x : Moduli (Option L)} (hx : x ∈ nodeLocus L) :
    ∃ (U : Set (Moduli (Option L))) (V : Set (Moduli L)) (t : Moduli L → ℂ)
      (φ : Moduli (Option L) → Moduli L × ℂ × ℂ),
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus L → Moduli (Option L)) curveSmoothLocusVerticalStructure
        x U V t φ := by
  classical
  obtain ⟨C, hC, hCx⟩ := TreeCurve.exists_toModuli_eq (proj hL.out x)
  obtain ⟨p, hp⟩ := (TreeCurve.fiberHomeomorph hC).surjective ⟨x, hCx.symm⟩
  have hpN : p ∈ Set.range (nodeOfFlag C.data) := by
    rw [← nodeSet_eq_range_nodeOfFlag, ← TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff hC, hp]
    exact hx
  obtain ⟨f, rfl⟩ := hpN
  obtain ⟨ε, -, U, V, hφ⟩ := TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag hC f
  rw [hp] at hφ
  exact ⟨U, V, _, _, hφ⟩

end StableCurve

end SymplecticGeometry

end
