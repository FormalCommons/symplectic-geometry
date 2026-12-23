/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.Data.Fin.Tuple.Injective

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
(`TreeCurve.eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd`). This is the
local model of a node used by Robbin–Salamon [RobbinSalamon2006] in the proof of their
Theorem 5.6, for the cross-ratio coordinates of McDuff–Salamon [McDuffSalamon2012],
Appendix D.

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
  -- The quadruple `some c, none, some a, some d`, whose two pairs give `nodeCoordSnd`.
  set q : Fin 4 ↪ Option L :=
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans (l.nodeTripleSnd f).snocNone
  have hq : ⇑q =
      ![Option.some (l.quad f 2), none, Option.some (l.quad f 0), Option.some (l.quad f 3)] := by
    ext i
    fin_cases i <;> simp [q, Equiv.swap_apply_of_ne_of_ne]
  have hv' : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) q = v := by
    rw [← hv, nodeCoordSnd_def]
    refine apply_eq_apply_of_coe_eq_swap_pairs x.property ?_
    ext i
    fin_cases i <;> simp [hq]
  rw [proj_apply]
  refine apply_eq_coe_mul x.property (c := Option.some (l.quad f 2)) (b := Option.some (l.quad f 1))
    (a := Option.some (l.quad f 0)) (d := none) (e := Option.some (l.quad f 3)) ?_ hq ?_ hu hv'
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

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
  · refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two]
    exact ⟨h01, h02, h12.symm⟩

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
  · refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero]
    exact ⟨h01, h02, h12.symm⟩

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

end TreeCurve

end StableCurve

end SymplecticGeometry

end
