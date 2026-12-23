/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Logic.Embedding.Option
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf
import SymplecticGeometry.Data.Fin.Tuple.Injective
import TauCeti.Geometry.Manifold.Instances.OnePoint.BiholomorphismGroup
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Reconstruction of a tree of spheres from its cross ratios

The cross ratios of a tree of spheres `C : TreeCurve L` determine it up to isomorphism, when it is
stable (`TreeCurve.nonempty_iso_iff_crossRatios_eq`). This file reads off the tree from the
cross ratios that take one of the three values `0`, `1`, `∞`, and the positions of the special
points on each component from the others.

Let `q : Fin 4 ↪ L` be a quadruple of distinct labels, and `v` a component onto which the marks
of `q 0`, `q 1`, `q 2` project to pairwise distinct points; the median of the components of these
three marks in the tree is one (`TreeCurve.exists_pairwise_ne_pointToward`). There
`C.crossRatios q` is the cross ratio `OnePoint.crossRatio x₀ x₁ x₂ x₃` of the four projections
(`TreeCurve.crossRatios_eq_crossRatio`). In Tau Ceti's normalization this sends `x₀`, `x₁`, `x₂`
to `0`, `1`, `∞` and is injective in `x₃`, so:

* `C.crossRatios q = 0` exactly when the mark of `q 3` projects onto `v` where that of `q 0` does;
* `C.crossRatios q = 1` exactly when it projects where that of `q 1` does;
* `C.crossRatios q = ∞` exactly when it projects where that of `q 2` does;
* the cross ratio takes none of these values exactly when the four projections onto `v` are
  pairwise distinct.

Each holds on every such component, and also in the form "on some component on which the first
three projections are pairwise distinct". Since a projection onto `v` is a mark on `v` or the
flag point of a branch out of `v` (`TreeCurve.pointToward_eq_flagPoint_iff`), and two marks are
distinct points, a coincidence of two projections onto `v` means that the two marks lie beyond
the same branch out of `v`.

In a stable tree every special point of a component is the projection of some mark
(`TreeCurve.exists_pointToward_eq`): beyond each branch of the tree lie the marks of at least two
labels (`TreeCurve.exists_ne_crosses`), because a component beyond the branch that is farthest
from its source has only one branch, and so carries two marks. Hence every component `v` is seen
by three labels `q`, in the sense that their marks project onto `v` to pairwise distinct points
(`TreeCurve.exists_embedding_injective_pointToward`), and three labels see at most one component
(`TreeCurve.eq_of_injective_pointToward`). On that component the projection of a mark is read off
from the cross ratios: the normalized coordinate `normalizedCoords C.crossRatios q i` is
`C.crossRatios` of `q 0, q 1, q 2, i` when `i` is not among the labels of `q`, and `0`, `1`, `∞`
when it is `q 0`, `q 1`, `q 2`; it is the cross ratio of the four projections onto `v`, so two
marks project to the same point of `v` exactly when these values agree. Finally, the mark of `i`
lies on `v` exactly when no other mark projects onto `v` where it does
(`TreeCurve.fst_marking_point_eq_iff`). In the same way, a point of the glued curve is the
image of a point of `v` that is not a flag point exactly when at most one mark projects onto `v`
where it does (`TreeCurve.subsingleton_setOf_pointToward_eq_iff`).

Write `C.median q` for the component seen by three labels `q`; it lies between the components of
any two of their marks (`TreeCurve.isBetween_median`). If `C'` has the same cross ratios as `C`,
the projections onto `C.median q` and onto `C'.median q` have the same coincidences, since both
are read off from the same cross ratios. So a second triple sees `C.median q` exactly when it sees
`C'.median q`, and for stable `C` and `C'` the map that sends `C.median q` to `C'.median q` is a
well defined bijection `TreeCurve.componentEquiv : C.V ≃ C'.V`. It preserves coincidences of
projections and, by the description of the component of a mark above, the components of the marks.

The bijection of components also preserves betweenness in the trees
(`TreeCurve.isBetween_componentEquiv_iff`). If three labels see `a` and `x ≠ a`, two of their
marks project to the same point of `x`, and that point is the flag point on `x` toward `a`: a
mark that projects elsewhere on `x` projects onto `a` at the flag point toward `x`, and two marks
cannot do so. A component `x` other than `a` and `b` lies between them exactly when the flag
points on `x` toward `a` and toward `b` differ (`TreeCurve.isBetween_iff_flagPointToward_ne`), so
betweenness is read off from coincidences of projections, which the bijection preserves. A
bijection between the vertices of acyclic Serre graphs that preserves betweenness extends to an
isomorphism of the graphs (`TauCeti.SerreGraph.Iso.ofIsBetween`); here this gives
`TreeCurve.serreGraphIso`, which therefore preserves the darts crossed between two components.

Finally, on each component `v` the element of `PSL(2, ℂ)` that carries the projections of three
labels that see `v` to their projections onto the corresponding component of `C'` carries the
projection of every mark to the corresponding projection, since a Möbius map preserves cross ratios
and the cross ratios with the three labels agree
(`TreeCurve.exists_diffeomorph_pointToward_componentEquiv`). Every special point of `v` is such a
projection, so these Möbius maps, over the bijection of components and the map of darts of
`TreeCurve.serreGraphIso`, form an isomorphism of the trees
(`TauCeti.NodalGluing.Iso.ofBranchEquiv`) that fixes every label.

The proof of `TreeCurve.exists_ne_crosses` adapts that of Tau Ceti's
`TauCeti.NodalGluing.Marking.exists_ne_apply_eq_of_isTree` to the set of components beyond a
branch: a farthest component of the set has one branch
(`TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`), so stability puts two marks on it.

This is the reconstruction in McDuff–Salamon, Appendix D. Their cross ratio is normalized
differently: their `w_{ijkl}` is `OnePoint.crossRatio z_i z_k z_j z_l`, so a statement there about
the values `0`, `1`, `∞` translates into one here by exchanging the second and third of the four
points.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.median`: the component seen by three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.componentEquiv`: the bijection of components of
  stable trees with the same cross ratios.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraphIso`: the isomorphism of the Serre graphs of
  stable trees with the same cross ratios.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_iff_of_pairwise_ne`,
  `crossRatios_eq_one_iff_of_pairwise_ne`, `crossRatios_eq_infty_iff_of_pairwise_ne`: on a
  component on which the first three projections are pairwise distinct, the cross ratio is `0`,
  `1` or `∞` exactly when the fourth projection is the first, second or third.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_ne_zero_one_infty_iff_of_pairwise_ne`: on
  such a component, the cross ratio takes none of these values exactly when the four projections
  are pairwise distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_iff`, `crossRatios_eq_one_iff`,
  `crossRatios_eq_infty_iff`, `crossRatios_ne_zero_one_infty_iff`: the same, with the component
  quantified existentially.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_ne_crosses`: beyond each branch of a stable
  tree lie two marks.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_embedding_injective_pointToward`: every
  component of a stable tree is seen by three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_ne_ne`: on a component of a
  stable tree, two marks project to distinct points other than a given point.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_forall_exists_injective_pointToward`: a
  tree is stable exactly when every component is seen by three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_injective_pointToward`: three labels see at most
  one component.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_pointToward_iff_normalizedCoords_eq`:
  on the component seen by three labels, two marks project to the same point exactly when their
  normalized coordinates with respect to the three labels agree.
* `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_eq_iff`: in a stable tree, a mark
  lies on a component exactly when no other mark projects onto it at the same point.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_median_iff`, `isBetween_median`: the component
  seen by three labels is the only one, and it is the median of the components of their marks.
* `SymplecticGeometry.StableCurve.TreeCurve.median_eq_median_iff_of_crossRatios_eq`: trees with
  the same cross ratios have the same coincidences of medians.
* `SymplecticGeometry.StableCurve.TreeCurve.componentEquiv_median`,
  `injective_pointToward_componentEquiv_iff`, `pointToward_componentEquiv_eq_iff`,
  `componentEquiv_fst_marking_point`: the bijection of components matches medians, the triples
  that see a component, coincidences of projections, and the components of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.isBetween_componentEquiv_iff`: the bijection of
  components preserves betweenness.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraphIso_equivV`,
  `crosses_serreGraphIso_iff`: the isomorphism of Serre graphs extends the bijection of components
  and preserves the darts crossed between two components.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_diffeomorph_pointToward_componentEquiv`: a
  Möbius map on each component matches the projections of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_iso_iff_crossRatios_eq`: two stable trees
  are isomorphic exactly when they have the same cross ratios.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Function

namespace SymplecticGeometry.StableCurve.TreeCurve

universe u

variable {L : Type u} {C : TreeCurve L} {q : Fin 4 ↪ L} {v : C.V}

/-! ### The values `0`, `1` and `∞` on a given component -/

/-- **The cross ratio is `0` where the fourth mark projects onto the first.** On a component `v`
onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = 0` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 0`. -/
theorem crossRatios_eq_zero_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = (0 : ℂ) ↔ C.pointToward v (q 3) = C.pointToward v (q 0) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_zero_iff]
  exact and_iff_right ⟨h01, h02, h12⟩

/-- **The cross ratio is `1` where the fourth mark projects onto the second.** On a component
`v` onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = 1` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 1`. -/
theorem crossRatios_eq_one_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = (1 : ℂ) ↔ C.pointToward v (q 3) = C.pointToward v (q 1) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_one_iff]
  exact and_iff_right ⟨h01, h02, h12⟩

/-- **The cross ratio is `∞` where the fourth mark projects onto the third.** On a component
`v` onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = ∞` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 2`. -/
theorem crossRatios_eq_infty_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = OnePoint.infty ↔ C.pointToward v (q 3) = C.pointToward v (q 2) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_infty_iff]
  exact or_iff_right (not_not_intro ⟨h01, h02, h12⟩)

/-- **The cross ratio takes none of the values `0`, `1`, `∞` where the four marks project to
distinct points.** On a component `v` onto which the marks of `q 0`, `q 1`, `q 2` project to
pairwise distinct points, `C.crossRatios q` is none of `0`, `1`, `∞` exactly when the
projections of the four marks onto `v` are pairwise distinct. -/
theorem crossRatios_ne_zero_one_infty_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    (C.crossRatios q ≠ (0 : ℂ) ∧ C.crossRatios q ≠ (1 : ℂ) ∧ C.crossRatios q ≠ OnePoint.infty) ↔
      Injective fun k ↦ C.pointToward v (q k) := by
  rw [Ne, Ne, Ne, crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12,
    crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12,
    crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12]
  refine ⟨fun h k l hkl ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · fin_cases k <;> fin_cases l <;> simp_all [eq_comm]
  all_goals exact fun h' ↦ absurd (h h') (by decide)

/-! ### The values `0`, `1` and `∞` on some component -/

/-- **When the cross ratio is `0`.** `C.crossRatios q = 0` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 0` does. -/
theorem crossRatios_eq_zero_iff :
    C.crossRatios q = (0 : ℂ) ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, h01, h02, h12⟩ := C.exists_pairwise_ne_pointToward q
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio is `1`.** `C.crossRatios q = 1` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 1` does. -/
theorem crossRatios_eq_one_iff :
    C.crossRatios q = (1 : ℂ) ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, h01, h02, h12⟩ := C.exists_pairwise_ne_pointToward q
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio is `∞`.** `C.crossRatios q = ∞` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 2` does. -/
theorem crossRatios_eq_infty_iff :
    C.crossRatios q = OnePoint.infty ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 2) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, h01, h02, h12⟩ := C.exists_pairwise_ne_pointToward q
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio takes none of the values `0`, `1`, `∞`.** This happens exactly when
on some component the marks of the four labels of `q` project to pairwise distinct points. -/
theorem crossRatios_ne_zero_one_infty_iff :
    (C.crossRatios q ≠ (0 : ℂ) ∧ C.crossRatios q ≠ (1 : ℂ) ∧ C.crossRatios q ≠ OnePoint.infty) ↔
      ∃ v, Injective fun k ↦ C.pointToward v (q k) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨v, h01, h02, h12⟩ := C.exists_pairwise_ne_pointToward q
    exact ⟨v, (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩
  · obtain ⟨h01, h02, h12⟩ := Fin.injOn_compl_singleton_three_iff.1 hv.injOn
    exact (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne h01 h02 h12).2 hv

/-! ### Branches, special points and the components seen by three labels -/

section Stable

open Set TauCeti NodalGluing

/-- **Two marks lie beyond each branch of a stable tree.** For every branch `e` of a stable tree
of spheres, the path in the tree from the source of `e` to the components of the marks of two
distinct labels crosses `e`: a component beyond `e` farthest from the source of `e` meets no other
branch, so it carries at least two marks. -/
theorem exists_ne_crosses [Fintype L] (hC : C.IsStable) (e : (serreGraph C.data).E) :
    ∃ i j, i ≠ j ∧ (serreGraph C.data).Crosses ((serreGraph C.data).src e)
      (C.marking.point i).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point j).1 e := by
  obtain ⟨w, hw, hdeg⟩ := C.isTree.exists_crosses_and_degree_eq_one e
  -- `w` has one branch, so it carries at least two marks.
  have hmarks : 1 < {l | (C.marking.point l).1 = w}.encard := by
    by_contra hle
    have h := ((C.isStable_iff_forall_two_lt_encard.1 hC w).trans_le
      (C.marking.encard_specialPoints_le_degree_add w)).trans_le
      (add_le_add hdeg.le (not_lt.1 hle))
    exact absurd h (by decide)
  obtain ⟨i, j, hi, hj, hij⟩ := Set.one_lt_encard_iff.1 hmarks
  rw [Set.mem_ofPred] at hi hj
  exact ⟨i, j, hij, hi ▸ hw, hj ▸ hw⟩

/-- **Every special point of a component of a stable tree is a projection.** On a stable tree of
spheres, each special point of a component `v`, a mark on `v` or the flag point of a branch out of
`v`, is the projection onto `v` of the mark of some label. -/
theorem exists_pointToward_eq [Fintype L] (hC : C.IsStable) {v : C.V} {x : OnePoint ℂ}
    (hx : x ∈ C.marking.specialPoints v) : ∃ i, C.pointToward v i = x := by
  rcases exists_flagPointToward_eq_or_exists_pointToward_eq hx with ⟨w, hwv, rfl⟩ | h
  · obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hwv.symm
    obtain ⟨i, -, -, hi, -⟩ := exists_ne_crosses hC e
    exact ⟨i, by rw [pointToward_eq_flagPoint hes (hes ▸ hi), flagPointToward_eq_flagPoint hes he]⟩
  · exact h

/-- **A point projects alone onto a component exactly when it lies there at no flag point.** On a
stable tree, at most one mark projects onto a component `v` at the projection of a point `x` of
the glued curve exactly when `x` is the image of a point `z` of `v` that is not a flag point. When
`x` lies elsewhere, or at a node, its projection is the flag point of a branch out of `v`, and two
marks lie beyond each branch (`exists_ne_crosses`). -/
theorem subsingleton_setOf_pointToward_eq_iff [Fintype L] (hC : C.IsStable) (v : C.V)
    (x : GluedCurve C.data) :
    {i | C.pointToward v i = C.pointTowardPoint v x}.Subsingleton ↔
      ∃ z : OnePoint ℂ, (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data ∧
        x = Quotient.mk _ ⟨v, z⟩ := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · by_contra! hne
    -- The projection of `x` onto `v` is the flag point of a branch `e` out of `v`.
    have hz : (⟨v, C.pointTowardPoint v x⟩ : Σ _ : C.V, OnePoint ℂ) ∈ flagPointSet C.data :=
      not_not.1 fun hz ↦ hne _ hz (eq_mk_of_pointTowardPoint_eq hz rfl)
    rw [flagPointSet_eq_range] at hz
    obtain ⟨e, he⟩ := hz
    have hes : (serreGraph C.data).src e = v := (serreGraph_src e).trans (congrArg Sigma.fst he)
    replace he : (flagPoint C.data e).2 = C.pointTowardPoint v x := congrArg Sigma.snd he
    -- Two distinct marks lie beyond `e`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC e
    rw [hes] at hi hj
    exact hij (hs ((pointToward_eq_flagPoint hes hi).trans he)
      ((pointToward_eq_flagPoint hes hj).trans he))
  · rintro ⟨z, hz, rfl⟩ i hi j hj
    rw [mem_ofPred_eq, pointTowardPoint_mk_self, ← pointTowardPoint_mk_marking_point] at hi hj
    exact C.marking.point_injective ((C.marking.mk_eq_mk_point_iff j _).1
      ((eq_mk_of_pointTowardPoint_eq hz hi).trans (eq_mk_of_pointTowardPoint_eq hz hj).symm))

/-- **Every component of a stable tree is seen by three labels.** For each component `v` of a
stable tree of spheres there are three distinct labels whose marks project onto `v` to pairwise
distinct points. -/
theorem exists_embedding_injective_pointToward [Fintype L] (hC : C.IsStable) (v : C.V) :
    ∃ q : Fin 3 ↪ L, Injective fun k ↦ C.pointToward v (q k) := by
  obtain ⟨p, hp, hpinj⟩ := (Set.le_encard_iff_exists_fin_injective _ 3).1
    (Order.add_one_le_of_lt (C.isStable_iff_forall_two_lt_encard.1 hC v))
  choose q hq using fun k ↦ exists_pointToward_eq hC (hp k)
  have hinj : Injective fun k ↦ C.pointToward v (q k) := by simpa only [hq] using hpinj
  exact ⟨⟨q, hinj.of_comp⟩, hinj⟩

/-- **Two marks away from a point of a component.** On a component `u` of a stable tree and for
any point `x` of the sphere, there are two labels whose marks project onto `u` at distinct points,
neither of which is `x`. -/
theorem exists_pointToward_ne_ne [Fintype L] (hC : C.IsStable) (u : C.V) (x : OnePoint ℂ) :
    ∃ i j : L, C.pointToward u i ≠ C.pointToward u j ∧ C.pointToward u i ≠ x ∧
      C.pointToward u j ≠ x := by
  set s := C.marking.specialPoints u
  have h3 : 2 < s.encard := C.isStable_iff_forall_two_lt_encard.1 hC u
  have h2 : 1 < (s \ {x}).encard := by
    have := h3.trans_le (Set.encard_le_encard_sdiff_add_encard s {x})
    rw [Set.encard_singleton, ← one_add_one_eq_two] at this
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 this
  obtain ⟨y, z, hy, hz, hyz⟩ := Set.one_lt_encard_iff.1 h2
  obtain ⟨i, hi⟩ := exists_pointToward_eq hC hy.1
  obtain ⟨j, hj⟩ := exists_pointToward_eq hC hz.1
  exact ⟨i, j, hi ▸ hj ▸ hyz, hi ▸ hy.2, hj ▸ hz.2⟩

/-- **A mark away from two points of a component.** On a component `u` of a stable tree and for
any two points `x` and `y` of the sphere, the mark of some label projects onto `u` at a point
that is neither `x` nor `y`. -/
theorem exists_pointToward_ne_and_ne [Fintype L] (hC : C.IsStable) (u : C.V) (x y : OnePoint ℂ) :
    ∃ i : L, C.pointToward u i ≠ x ∧ C.pointToward u i ≠ y := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pointToward_ne_ne hC u x
  by_cases h : C.pointToward u i = y
  · exact ⟨j, hj, fun h' ↦ hij (h.trans h'.symm)⟩
  · exact ⟨i, hi, h⟩

/-- **A point is determined by its projections onto two components where no mark meets both.**
On a stable tree, let `x` and `y` be points of the glued curve with the same projections onto
the components `v₁` and `v₂`, and suppose that no mark projects onto `v₁` at the projection of
`x` and onto `v₂` at the projection of `x`. Then `x = y`. On every other component `v`, both
points project to the flag point toward `v₁`, or both to the flag point toward `v₂`: otherwise a
mark that projects onto `v` away from these two flag points would project onto `v₁` and `v₂` as
excluded. -/
theorem eq_of_pointTowardPoint_eq_of_pointTowardPoint_eq [Fintype L] (hC : C.IsStable)
    {v₁ v₂ : C.V} {x y : GluedCurve C.data} (h₁ : C.pointTowardPoint v₁ x = C.pointTowardPoint v₁ y)
    (h₂ : C.pointTowardPoint v₂ x = C.pointTowardPoint v₂ y)
    (hx : ∀ i, C.pointToward v₁ i ≠ C.pointTowardPoint v₁ x ∨
      C.pointToward v₂ i ≠ C.pointTowardPoint v₂ x) :
    x = y := by
  refine eq_of_forall_pointTowardPoint_eq fun v ↦ ?_
  by_cases hv₁ : v = v₁
  · rw [hv₁, h₁]
  by_cases hv₂ : v = v₂
  · rw [hv₂, h₂]
  by_cases hf₁ : C.flagPointToward v₁ v = C.pointTowardPoint v₁ x
  · by_cases hf₂ : C.flagPointToward v₂ v = C.pointTowardPoint v₂ x
    · -- A mark projecting onto `v` away from the flag points toward `v₁` and `v₂` is excluded.
      obtain ⟨i, hi₁, hi₂⟩ := exists_pointToward_ne_and_ne hC v (C.flagPointToward v v₁)
        (C.flagPointToward v v₂)
      exact ((hx i).elim (· ((pointToward_eq_flagPointToward_of_pointToward_ne hv₁ hi₁).trans hf₁))
        (· ((pointToward_eq_flagPointToward_of_pointToward_ne hv₂ hi₂).trans hf₂))).elim
    · rw [pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne (Ne.symm hv₂) (Ne.symm hf₂),
        pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne (Ne.symm hv₂)
          (by rw [← h₂]; exact Ne.symm hf₂)]
  · rw [pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne (Ne.symm hv₁) (Ne.symm hf₁),
      pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne (Ne.symm hv₁)
        (by rw [← h₁]; exact Ne.symm hf₁)]

/-- **A tree is stable exactly when every component is seen by three labels.** A tree of spheres
is stable exactly when, for each component `v`, the marks of three distinct labels project onto
`v` to pairwise distinct points. -/
theorem isStable_iff_forall_exists_injective_pointToward [Fintype L] :
    C.IsStable ↔ ∀ v : C.V, ∃ q : Fin 3 ↪ L, Injective fun k ↦ C.pointToward v (q k) := by
  refine ⟨exists_embedding_injective_pointToward, fun h ↦ ?_⟩
  refine C.isStable_iff_forall_two_lt_encard.2 fun v ↦ ?_
  obtain ⟨q, hq⟩ := h v
  exact (by decide : (2 : ℕ∞) < 3).trans_le
    (three_le_encard_specialPoints_of_injective_pointToward hq)

/-- **Three labels see at most one component.** If the marks of three labels project to pairwise
distinct points on the components `v` and `w`, then `v = w`: for `v ≠ w`, each mark
projects onto `v` at the flag point of the branch towards `w` or onto `w` at the flag point of the
branch towards `v`, and two of the three marks would do the same. Together with
`exists_injective_pointToward`, the component is the median of the components of the three
marks. -/
theorem eq_of_injective_pointToward {q : Fin 3 → L} {v w : C.V}
    (hv : Injective fun k ↦ C.pointToward v (q k))
    (hw : Injective fun k ↦ C.pointToward w (q k)) : v = w := by
  by_contra hvw
  have hpath := C.isTree.nonempty_path
  obtain ⟨e, he, hes⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (hpath v w)) hvw
  obtain ⟨f, hf, hfs⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (hpath w v)) (Ne.symm hvw)
  have h := fun k ↦ pointToward_eq_flagPoint_or he hes hf hfs (q k)
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  all_goals first
    | exact absurd (hv (h0.trans h1.symm)) (by decide)
    | exact absurd (hv (h0.trans h2.symm)) (by decide)
    | exact absurd (hv (h1.trans h2.symm)) (by decide)
    | exact absurd (hw (h0.trans h1.symm)) (by decide)
    | exact absurd (hw (h0.trans h2.symm)) (by decide)
    | exact absurd (hw (h1.trans h2.symm)) (by decide)

/-- **Two marks of a triple coincide away from the component it sees.** If three labels `q` see
`a`, then on every other component `x` the marks of two of them project to the same point. -/
theorem exists_pointToward_eq_of_injective_pointToward {q : Fin 3 → L} {a x : C.V}
    (hq : Injective fun k ↦ C.pointToward a (q k)) (hxa : x ≠ a) :
    ∃ k l, C.pointToward x (q k) = C.pointToward x (q l) ∧ k ≠ l :=
  not_injective_iff.1 fun hx ↦ hxa (eq_of_injective_pointToward hx hq)

/-- **The flag point toward the component seen by a triple.** If three labels `q` see `a`, and
the marks of two of them project to the same point of another component `x`, then that point is
the flag point on `x` toward `a`. -/
theorem pointToward_eq_flagPointToward_of_injective_pointToward {q : Fin 3 → L} {a x : C.V}
    (hq : Injective fun k ↦ C.pointToward a (q k)) (hxa : x ≠ a) {k l : Fin 3} (hkl : k ≠ l)
    (h : C.pointToward x (q k) = C.pointToward x (q l)) :
    C.pointToward x (q k) = C.flagPointToward x a := by
  by_contra hne
  -- Otherwise both marks would project onto `a` at the flag point toward `x`.
  exact hkl (hq ((pointToward_eq_flagPointToward_of_pointToward_ne hxa hne).trans
    (pointToward_eq_flagPointToward_of_pointToward_ne hxa (h ▸ hne)).symm))

/-- **The component of a mark is seen by the projections.** On a stable tree of spheres, the mark
of `i` lies on the component `v` exactly when the mark of every other label projects onto `v` to a
point other than the projection of the mark of `i`. -/
theorem fst_marking_point_eq_iff [Fintype L] (hC : C.IsStable) {v : C.V} {i : L} :
    (C.marking.point i).1 = v ↔ ∀ j, j ≠ i → C.pointToward v j ≠ C.pointToward v i := by
  refine ⟨fun hi j hji ↦ pointToward_ne_of_isBetween hji
    (hi ▸ SerreGraph.isBetween_right (C.isTree.nonempty_path _ _)), fun h ↦ ?_⟩
  by_contra hi
  -- Otherwise the mark of `i` lies beyond a branch `e` out of `v`, and so does another mark.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_fst_ne hi
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_ne_crosses hC e
  rw [hes] at hj hk
  have hi' := pointToward_eq_flagPoint hes he
  obtain hji | hji := ne_or_eq j i
  · exact h j hji ((pointToward_eq_flagPoint hes hj).trans hi'.symm)
  · exact h k (hji ▸ hjk.symm) ((pointToward_eq_flagPoint hes hk).trans hi'.symm)

end Stable

/-! ### Projections onto the component seen by three labels -/

section NormalizedCoords

/-- **The normalized coordinates on the component seen by three labels.** If the marks of `q`
project onto `v` to pairwise distinct points, the normalized coordinate
`normalizedCoords C.crossRatios q i` is the cross ratio of the projections of the marks of `q 0`,
`q 1`, `q 2`, `i` onto `v`. -/
theorem normalizedCoords_crossRatios_eq_crossRatio {q : Fin 3 ↪ L} {v : C.V}
    (hv : Injective fun k ↦ C.pointToward v (q k)) (i : L) :
    normalizedCoords C.crossRatios q i = OnePoint.crossRatio (C.pointToward v (q 0))
      (C.pointToward v (q 1)) (C.pointToward v (q 2)) (C.pointToward v i) :=
  let ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 hv
  normalizedCoords_eq_crossRatio (f := C.pointToward v) hv (fun _ hi ↦
    crossRatios_eq_crossRatio (q := Fin.Embedding.snoc q hi) h01 h02 h12) i

/-- **Projections onto the component seen by three labels are read off from the cross ratios.**
If the marks of `q` project onto `v` to pairwise distinct points, the marks of `i` and `j` project
onto `v` to the same point exactly when their normalized coordinates with respect to `q` agree. -/
theorem pointToward_eq_pointToward_iff_normalizedCoords_eq {q : Fin 3 ↪ L} {v : C.V}
    (hv : Injective fun k ↦ C.pointToward v (q k)) (i j : L) :
    C.pointToward v i = C.pointToward v j ↔
      normalizedCoords C.crossRatios q i = normalizedCoords C.crossRatios q j := by
  rw [normalizedCoords_crossRatios_eq_crossRatio hv, normalizedCoords_crossRatios_eq_crossRatio hv]
  exact ((OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hv)).injective.eq_iff).symm

/-- **Families with distinct projections onto the component seen by three labels are read off
from the cross ratios.** If the marks of `q` project onto `v` to pairwise distinct points, the
marks of a family `p` of labels project onto `v` to pairwise distinct points exactly when their
normalized coordinates with respect to `q` are pairwise distinct. -/
theorem injective_pointToward_iff_injective_normalizedCoords {ι : Type*} {q : Fin 3 ↪ L}
    {v : C.V} (hv : Injective fun k ↦ C.pointToward v (q k)) (p : ι → L) :
    (Injective fun k ↦ C.pointToward v (p k)) ↔
      Injective fun k ↦ normalizedCoords C.crossRatios q (p k) := by
  simp only [Injective, pointToward_eq_pointToward_iff_normalizedCoords_eq hv]

/-- **A vanishing cross ratio with the mark `none` places the other marks.** Let `D` be a tree
with labels `Option L`, `v` the component of the mark `none`, and `t` three labels such that
the cross ratio of `D` at `(some (t 0), some (t 1), some (t 2), none)` is `0`. Then there is a
component `u ≠ v` such that the mark of every label whose normalized coordinate in the frame
`t` differs from that of `t 0` projects onto `v` at the flag point toward `u`: on the component `u`
where the marks of `t` project to distinct points, `none` projects where `t 0` does. -/
theorem exists_pointToward_eq_flagPointToward_of_crossRatios_snocNone_eq_zero
    {D : TreeCurve (Option L)} {t : Fin 3 ↪ L}
    (ht : D.crossRatios t.snocNone = (0 : ℂ)) :
    ∃ u, u ≠ (D.marking.point none).1 ∧ ∀ e : L,
      normalizedCoords D.crossRatios (t.trans .some) (some e) ≠
          normalizedCoords D.crossRatios (t.trans .some) (some (t 0)) →
        D.pointToward (D.marking.point none).1 (some e) =
          D.flagPointToward (D.marking.point none).1 u := by
  obtain ⟨u, hu⟩ := D.exists_injective_pointToward (t.trans Function.Embedding.some)
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 hu
  simp only [Function.Embedding.trans_apply, Function.Embedding.some_apply] at h01 h02 h12
  rw [crossRatios_eq_zero_iff_of_pairwise_ne (v := u) (by simpa using h01) (by simpa using h02)
    (by simpa using h12)] at ht
  simp only [Function.Embedding.snocNone_three, Function.Embedding.snocNone_zero] at ht
  have huv : u ≠ (D.marking.point none).1 := by
    rintro rfl
    exact pointToward_ne_of_isBetween (Option.some_ne_none (t 0))
      (TauCeti.SerreGraph.isBetween_right (D.isTree.nonempty_path _ _)) ht.symm
  refine ⟨u, huv, fun e he ↦ pointToward_eq_flagPointToward_of_pointToward_ne huv ?_⟩
  rw [← pointToward_of_fst_ne (Ne.symm huv), ht]
  exact fun h' ↦ he ((pointToward_eq_pointToward_iff_normalizedCoords_eq hu _ _).1 h')

end NormalizedCoords

/-! ### The component seen by three labels -/

section Median

open TauCeti NodalGluing

variable (C)

/-- **The component seen by three labels.** For three distinct labels `q`, the component of the
tree onto which the marks of `q` project to pairwise distinct points. It is unique
(`eq_median_iff`), and it is the median of the components of the three marks. -/
def median (q : Fin 3 ↪ L) : C.V :=
  (C.exists_injective_pointToward q).choose

variable {C}

/-- The marks of three labels project onto the component they see to pairwise distinct points. -/
theorem injective_pointToward_median (q : Fin 3 ↪ L) :
    Injective fun k ↦ C.pointToward (C.median q) (q k) :=
  (C.exists_injective_pointToward q).choose_spec

/-- **The component seen by three labels is the only one.** A component is the one seen by `q`
exactly when the marks of `q` project onto it to pairwise distinct points. -/
theorem eq_median_iff {q : Fin 3 ↪ L} {v : C.V} :
    v = C.median q ↔ Injective fun k ↦ C.pointToward v (q k) :=
  ⟨fun h ↦ h ▸ injective_pointToward_median q,
    fun h ↦ eq_of_injective_pointToward h (injective_pointToward_median q)⟩

/-- **The component seen by three labels is their median.** A component that lies between the
components of the marks of any two of the labels of `q` is the component seen by `q`. -/
theorem median_eq_of_isBetween {q : Fin 3 ↪ L} {m : C.V}
    (h01 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 1)).1)
    (h12 : (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 m
      (C.marking.point (q 2)).1)
    (h02 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 2)).1) :
    C.median q = m :=
  (eq_median_iff.2 (injective_pointToward_of_isBetween h01 h12 h02)).symm

/-- **The component seen by three labels lies between their marks.** It lies between the
components of the marks of any two of the labels of `q`. -/
theorem isBetween_median (q : Fin 3 ↪ L) :
    (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 (C.median q)
        (C.marking.point (q 1)).1 ∧
      (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 (C.median q)
        (C.marking.point (q 2)).1 ∧
      (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 (C.median q)
        (C.marking.point (q 2)).1 := by
  obtain ⟨m, ⟨h01, h12, h02⟩, -⟩ := C.isTree.existsUnique_isBetween
    (C.marking.point (q 0)).1 (C.marking.point (q 1)).1 (C.marking.point (q 2)).1
  rw [median_eq_of_isBetween h01 h12 h02]
  exact ⟨h01, h12, h02⟩

/-- Every component of a stable tree is the component seen by some three labels. -/
theorem exists_median_eq [Fintype L] (hC : C.IsStable) (v : C.V) : ∃ q, C.median q = v :=
  ⟨_, (eq_median_iff.2 (exists_embedding_injective_pointToward hC v).choose_spec).symm⟩

end Median

/-! ### Trees with the same cross ratios -/

section SameCrossRatios

variable {C' : TreeCurve L}

/-- **Coincidences of projections in trees with the same cross ratios.** Let `C` and `C'` have
the same cross ratios, and let the marks of three labels `q` project to pairwise distinct points
onto the component `v` of `C` and onto the component `v'` of `C'`. Then the marks of `i` and `j`
project onto `v` to the same point exactly when they project onto `v'` to the same point. -/
theorem pointToward_eq_pointToward_iff_of_crossRatios_eq (h : C.crossRatios = C'.crossRatios)
    {q : Fin 3 ↪ L} {v : C.V} {v' : C'.V} (hv : Injective fun k ↦ C.pointToward v (q k))
    (hv' : Injective fun k ↦ C'.pointToward v' (q k)) (i j : L) :
    C.pointToward v i = C.pointToward v j ↔ C'.pointToward v' i = C'.pointToward v' j := by
  rw [pointToward_eq_pointToward_iff_normalizedCoords_eq hv,
    pointToward_eq_pointToward_iff_normalizedCoords_eq hv', h]

/-- **Trees with the same cross ratios see the same families on corresponding components.** Under
the hypotheses of `pointToward_eq_pointToward_iff_of_crossRatios_eq`, the marks of the labels of
`p` project onto `v` to pairwise distinct points exactly when they do so onto `v'`. -/
theorem injective_pointToward_iff_of_crossRatios_eq {ι : Type*}
    (h : C.crossRatios = C'.crossRatios) {q : Fin 3 ↪ L} {v : C.V} {v' : C'.V}
    (hv : Injective fun k ↦ C.pointToward v (q k))
    (hv' : Injective fun k ↦ C'.pointToward v' (q k)) (p : ι → L) :
    (Injective fun k ↦ C.pointToward v (p k)) ↔ Injective fun k ↦ C'.pointToward v' (p k) := by
  simp only [Injective, pointToward_eq_pointToward_iff_of_crossRatios_eq h hv hv']

/-- **Trees with the same cross ratios have the same coincidences of medians.** If `C` and `C'`
have the same cross ratios, two triples of labels see the same component of `C` exactly when they
see the same component of `C'`. -/
theorem median_eq_median_iff_of_crossRatios_eq (h : C.crossRatios = C'.crossRatios)
    (q q' : Fin 3 ↪ L) : C.median q = C.median q' ↔ C'.median q = C'.median q' := by
  rw [eq_median_iff, eq_median_iff, injective_pointToward_iff_of_crossRatios_eq h
    (injective_pointToward_median q) (injective_pointToward_median q)]

variable [Fintype L]

/-- The component of `C'` seen by a triple of labels chosen to see `C.median q` in `C` is
`C'.median q`. -/
private theorem median_choose_median (h : C.crossRatios = C'.crossRatios) (hC : C.IsStable)
    (q : Fin 3 ↪ L) :
    C'.median (exists_embedding_injective_pointToward hC (C.median q)).choose = C'.median q :=
  (median_eq_median_iff_of_crossRatios_eq h _ q).1
    (eq_median_iff.2 (exists_embedding_injective_pointToward hC (C.median q)).choose_spec).symm

/-- **The bijection of components of stable trees with the same cross ratios.** For stable trees
`C` and `C'` with the same cross ratios, the bijection `C.V ≃ C'.V` that sends the component seen
by three labels in `C` to the component seen by them in `C'` (`componentEquiv_median`). -/
def componentEquiv (hC : C.IsStable) (hC' : C'.IsStable) (h : C.crossRatios = C'.crossRatios) :
    C.V ≃ C'.V where
  toFun v := C'.median (exists_embedding_injective_pointToward hC v).choose
  invFun v' := C.median (exists_embedding_injective_pointToward hC' v').choose
  left_inv v := by
    obtain ⟨q, rfl⟩ := exists_median_eq hC v
    simp only [median_choose_median h hC, median_choose_median h.symm hC']
  right_inv v' := by
    obtain ⟨q, rfl⟩ := exists_median_eq hC' v'
    simp only [median_choose_median h hC, median_choose_median h.symm hC']

variable {hC : C.IsStable} {hC' : C'.IsStable} {h : C.crossRatios = C'.crossRatios}

/-- **The bijection of components matches medians.** It sends the component seen by three labels
in `C`, the median of the components of their marks, to the component seen by them in `C'`. -/
@[simp]
theorem componentEquiv_median (q : Fin 3 ↪ L) :
    componentEquiv hC hC' h (C.median q) = C'.median q :=
  median_choose_median h hC q

/-- The inverse of the bijection of components is the bijection the other way. -/
@[simp]
theorem componentEquiv_symm : (componentEquiv hC hC' h).symm = componentEquiv hC' hC h.symm :=
  Equiv.ext fun v' ↦ by
    obtain ⟨q, rfl⟩ := exists_median_eq hC' v'
    rw [Equiv.symm_apply_eq, componentEquiv_median, componentEquiv_median]

/-- The bijection of components followed by the bijection the other way is the identity. -/
@[simp]
theorem componentEquiv_componentEquiv {h' : C'.crossRatios = C.crossRatios} (v : C.V) :
    componentEquiv hC' hC h' (componentEquiv hC hC' h v) = v := by
  rw [← componentEquiv_symm]
  exact (componentEquiv hC hC' h).symm_apply_apply v

/-- **The bijection of components matches the triples that see a component.** The marks of three
labels project onto the image of `v` in `C'` to pairwise distinct points exactly when they project
onto `v` in `C` to pairwise distinct points. -/
@[simp]
theorem injective_pointToward_componentEquiv_iff {v : C.V} {q : Fin 3 ↪ L} :
    (Injective fun k ↦ C'.pointToward (componentEquiv hC hC' h v) (q k)) ↔
      Injective fun k ↦ C.pointToward v (q k) := by
  rw [← eq_median_iff, ← eq_median_iff, ← componentEquiv_median (hC := hC) (hC' := hC') (h := h),
    (componentEquiv hC hC' h).apply_eq_iff_eq]

/-- **The bijection of components matches coincidences of projections.** The marks of `i` and `j`
project onto the image of `v` in `C'` to the same point exactly when they project onto `v` in `C`
to the same point. -/
@[simp]
theorem pointToward_componentEquiv_eq_iff {v : C.V} {i j : L} :
    C'.pointToward (componentEquiv hC hC' h v) i = C'.pointToward (componentEquiv hC hC' h v) j ↔
      C.pointToward v i = C.pointToward v j := by
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward hC v
  exact (pointToward_eq_pointToward_iff_of_crossRatios_eq h hq
    (injective_pointToward_componentEquiv_iff.2 hq) i j).symm

/-- **The bijection of components matches the components of the marks.** It sends the component
that carries the mark of `i` in `C` to the component that carries the mark of `i` in `C'`. -/
@[simp]
theorem componentEquiv_fst_marking_point (i : L) :
    componentEquiv hC hC' h (C.marking.point i).1 = (C'.marking.point i).1 := by
  refine ((fst_marking_point_eq_iff hC').2 fun j hji ↦ ?_).symm
  rw [Ne, pointToward_componentEquiv_eq_iff]
  exact (fst_marking_point_eq_iff hC).1 rfl j hji

open TauCeti NodalGluing

/-- **The bijection of components preserves betweenness.** A component `x` lies between `a` and
`b` in `C` exactly when its image lies between the images of `a` and `b` in `C'`. -/
@[simp]
theorem isBetween_componentEquiv_iff {a x b : C.V} :
    (serreGraph C'.data).IsBetween (componentEquiv hC hC' h a) (componentEquiv hC hC' h x)
      (componentEquiv hC hC' h b) ↔ (serreGraph C.data).IsBetween a x b := by
  rcases eq_or_ne x a with rfl | hxa
  · exact iff_of_true (SerreGraph.isBetween_left (C'.isTree.nonempty_path _ _))
      (SerreGraph.isBetween_left (C.isTree.nonempty_path _ _))
  rcases eq_or_ne x b with rfl | hxb
  · exact iff_of_true (SerreGraph.isBetween_right (C'.isTree.nonempty_path _ _))
      (SerreGraph.isBetween_right (C.isTree.nonempty_path _ _))
  -- The flag points on `x` toward `a` and toward `b` are the common projections of two of the
  -- labels that see `a`, and of two of those that see `b`; both trees have these coincidences.
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward hC a
  obtain ⟨r, hr⟩ := exists_embedding_injective_pointToward hC b
  obtain ⟨k, l, hq', hkl⟩ := exists_pointToward_eq_of_injective_pointToward hq hxa
  obtain ⟨k', l', hr', hkl'⟩ := exists_pointToward_eq_of_injective_pointToward hr hxb
  have hφ := (componentEquiv hC hC' h).injective
  rw [isBetween_iff_flagPointToward_ne hxa hxb,
    isBetween_iff_flagPointToward_ne (hφ.ne hxa) (hφ.ne hxb),
    ← pointToward_eq_flagPointToward_of_injective_pointToward hq hxa hkl hq',
    ← pointToward_eq_flagPointToward_of_injective_pointToward hr hxb hkl' hr',
    ← pointToward_eq_flagPointToward_of_injective_pointToward
      (injective_pointToward_componentEquiv_iff.2 hq) (hφ.ne hxa) hkl
      (pointToward_componentEquiv_eq_iff.2 hq'),
    ← pointToward_eq_flagPointToward_of_injective_pointToward
      (injective_pointToward_componentEquiv_iff.2 hr) (hφ.ne hxb) hkl'
      (pointToward_componentEquiv_eq_iff.2 hr'),
    Ne, Ne, pointToward_componentEquiv_eq_iff]

variable (hC hC' h) in
/-- **The isomorphism of Serre graphs of stable trees with the same cross ratios.** For stable
trees `C` and `C'` with the same cross ratios, the isomorphism of their Serre graphs whose map of
components is `componentEquiv` (`serreGraphIso_equivV`): it preserves betweenness, so it sends
the two ends of each dart of `C` to the two ends of a dart of `C'`. -/
def serreGraphIso : (serreGraph C.data).Iso (serreGraph C'.data) :=
  SerreGraph.Iso.ofIsBetween C.isTree.isAcyclic C'.isTree.isAcyclic (componentEquiv hC hC' h)
    fun _ _ _ ↦ isBetween_componentEquiv_iff

/-- The map of components of `serreGraphIso` is the bijection of components. -/
@[simp]
theorem serreGraphIso_equivV : (serreGraphIso hC hC' h).equivV = componentEquiv hC hC' h :=
  SerreGraph.Iso.ofIsBetween_equivV _ _ _ _

/-- **The isomorphism of Serre graphs preserves crossings.** The image of a dart `e` under
`serreGraphIso` is crossed from the image of `a` to the image of `b` exactly when `e` is crossed
from `a` to `b`. -/
@[simp]
theorem crosses_serreGraphIso_iff {a b : C.V} {e : (serreGraph C.data).E} :
    (serreGraph C'.data).Crosses (componentEquiv hC hC' h a) (componentEquiv hC hC' h b)
      ((serreGraphIso hC hC' h).equivE e) ↔ (serreGraph C.data).Crosses a b e := by
  rw [← serreGraphIso_equivV]
  exact (serreGraphIso hC hC' h).crosses_equivV_iff

open scoped Manifold ContDiff

/-- **The Möbius map between corresponding components.** For stable trees `C` and `C'` with the
same cross ratios, each component `v` of `C` has a biholomorphism onto the corresponding component
of `C'` that sends the projection onto `v` of the mark of every label `i` to the projection of the
mark of `i` onto the image of `v`: the Möbius map that matches the projections of three labels
that see `v` matches all the others, since the cross ratios with these three labels agree. -/
theorem exists_diffeomorph_pointToward_componentEquiv (v : C.V) :
    ∃ g : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      ∀ i, g (C.pointToward v i) = C'.pointToward (componentEquiv hC hC' h v) i := by
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward hC v
  have hq' := injective_pointToward_componentEquiv_iff (hC := hC) (hC' := hC') (h := h) |>.2 hq
  obtain ⟨g, hg, -⟩ := OnePoint.existsUnique_psl_smul_eq_of_injective hq hq'
  have hk (k : Fin 3) :
      g • C.pointToward v (q k) = C'.pointToward (componentEquiv hC hC' h v) (q k) :=
    congrFun hg k
  refine ⟨OnePoint.pslContinuousMulEquivDiffeomorph (by simp) g, fun i ↦ ?_⟩
  rw [OnePoint.pslContinuousMulEquivDiffeomorph_apply_apply]
  refine (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hq')).injective ?_
  have hg' := OnePoint.crossRatio_psl_smul g (C.pointToward v (q 0)) (C.pointToward v (q 1))
    (C.pointToward v (q 2)) (C.pointToward v i)
  rw [hk, hk, hk] at hg'
  rw [hg', ← normalizedCoords_crossRatios_eq_crossRatio hq, h,
    normalizedCoords_crossRatios_eq_crossRatio hq']

/-- **Stable trees with the same cross ratios are isomorphic.** Two stable trees of spheres with
the same labels are isomorphic exactly when they have the same cross ratios. -/
theorem nonempty_iso_iff_crossRatios_eq (hC : C.IsStable) (hC' : C'.IsStable) :
    Nonempty (C.Iso C') ↔ C.crossRatios = C'.crossRatios := by
  refine ⟨fun ⟨e⟩ ↦ crossRatios_eq_of_iso e, fun h ↦ ?_⟩
  choose g hg using exists_diffeomorph_pointToward_componentEquiv (hC := hC) (hC' := hC') (h := h)
  have hrev (p : C.Flag × Bool) : (serreGraphIso hC hC' h).equivE (p.1, !p.2) =
      (((serreGraphIso hC hC' h).equivE p).1, !((serreGraphIso hC hC' h).equivE p).2) :=
    ((serreGraphIso hC hC' h).map_rev p).trans (serreGraph_rev _)
  refine ⟨TreeCurve.Iso.mk' (NodalGluing.Iso.ofBranchEquiv (componentEquiv hC hC' h) g
    (serreGraphIso hC hC' h).equivE hrev fun p ↦ ?_) fun l ↦ ?_⟩
  · -- The flag point of `p` is the projection of a mark beyond `p`, and so is its image.
    obtain ⟨i, -, -, hi, -⟩ := exists_ne_crosses hC p
    have hsrc : (serreGraph C'.data).src ((serreGraphIso hC hC' h).equivE p) =
        componentEquiv hC hC' h ((serreGraph C.data).src p) := by
      have := (serreGraphIso hC hC' h).map_src p
      rwa [serreGraphIso_equivV] at this
    have hi' := (crosses_serreGraphIso_iff (hC := hC) (hC' := hC') (h := h)).2 hi
    rw [componentEquiv_fst_marking_point] at hi'
    rw [Diffeomorph.sigmaCongr_apply]
    have hsrc' : (flagPoint C'.data ((serreGraphIso hC hC' h).equivE p)).1 =
        componentEquiv hC hC' h (flagPoint C.data p).1 :=
      (serreGraph_src _).symm.trans (hsrc.trans (congrArg _ (serreGraph_src p)))
    exact Sigma.ext hsrc'.symm <| heq_of_eq <|
      (congrArg (g _) (pointToward_eq_flagPoint (serreGraph_src p) hi).symm).trans
        ((hg _ i).trans (pointToward_eq_flagPoint hsrc hi'))
  · refine (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans <|
      Sigma.ext (componentEquiv_fst_marking_point l) (heq_of_eq ?_)
    rw [← pointToward_fst, hg, componentEquiv_fst_marking_point, pointToward_fst]

end SameCrossRatios

end SymplecticGeometry.StableCurve.TreeCurve

end
