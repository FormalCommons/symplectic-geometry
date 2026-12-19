/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic

/-!
# Reconstruction of a tree of spheres from its cross ratios

The cross ratios of a tree of spheres `C : TreeCurve L` determine it up to isomorphism, when it is
stable. This file starts that reconstruction by reading off the tree from the cross ratios that
take one of the three values `0`, `1`, `∞`.

Let `q : Fin 4 ↪ L` be a quadruple of distinct labels, and `v` a component onto which the marks
of `q 0`, `q 1`, `q 2` project to pairwise distinct points; the median of the components of these
three marks in the tree is one (`TreeCurve.exists_injOn_pointToward`). There `C.crossRatios q` is
the cross ratio `OnePoint.crossRatio x₀ x₁ x₂ x₃` of the four projections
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
from the cross ratios: `TreeCurve.crossRatioWith q i` is `C.crossRatios` of `q 0, q 1, q 2, i`
when `i` is not among the labels of `q`, and `0`, `1`, `∞` when it is `q 0`, `q 1`, `q 2`; it is
the cross ratio of the four projections onto `v`, so two marks project to the same point of `v`
exactly when these values agree. Finally, the mark of `i` lies on `v` exactly when no other mark
projects onto `v` where it does (`TreeCurve.fst_marking_point_eq_iff`).

These are the first steps of the reconstruction in McDuff–Salamon, Appendix D. Their cross ratio
is normalized differently: their `w_{ijkl}` is `OnePoint.crossRatio z_i z_k z_j z_l`, so a
statement there about the values `0`, `1`, `∞` translates into one here by exchanging the second
and third of the four points.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioWith`: the cross ratio of three labels with
  a fourth.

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
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_injective_pointToward`: three labels see at most
  one component.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_pointToward_iff_crossRatioWith_eq`: on
  the component seen by three labels, two marks project to the same point exactly when their cross
  ratios with the three labels agree.
* `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_eq_iff`: in a stable tree, a mark
  lies on a component exactly when no other mark projects onto it at the same point.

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
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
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
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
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
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio takes none of the values `0`, `1`, `∞`.** This happens exactly when
on some component the marks of the four labels of `q` project to pairwise distinct points. -/
theorem crossRatios_ne_zero_one_infty_iff :
    (C.crossRatios q ≠ (0 : ℂ) ∧ C.crossRatios q ≠ (1 : ℂ) ∧ C.crossRatios q ≠ OnePoint.infty) ↔
      ∃ v, Injective fun k ↦ C.pointToward v (q k) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
    have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
    have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
    have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
    exact ⟨v, (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩
  · exact (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide))).2 hv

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
  have hpath := C.isTree.nonempty_path
  obtain ⟨w, hw, g, -, hg⟩ := C.isTree.exists_mem_forall_tgt_notMem
    (S := {w | (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e})
    (SerreGraph.not_crosses_self _ e) ⟨_, C.isTree.isAcyclic.crosses_src_tgt e⟩
  -- Only the branch `g` leaves `w`: another one would lead back towards the source of `e`.
  have hdeg : (serreGraph C.data).degree w ≤ 1 := by
    have hd : ∀ d, (serreGraph C.data).src d = w → d = g := fun d hd ↦ by
      by_contra hdg
      obtain ⟨hdv, hdS⟩ := hg d hd hdg
      refine (C.isTree.isAcyclic.crosses_or_crosses hw (hpath _ ((serreGraph C.data).tgt d))).elim
        hdS fun hc ↦ ?_
      have h1 : (serreGraph C.data).dist ((serreGraph C.data).tgt d) w ≤ 1 := by
        simpa [hd] using (serreGraph C.data).dist_src_tgt_le_one ((serreGraph C.data).rev d)
      refine (hc.isBetween_src.eq_or_eq_of_dist_le_one h1).elim (fun h ↦ hdv h.symm)
        fun h ↦ ?_
      exact SerreGraph.not_crosses_self _ e (h ▸ hw)
    exact SerreGraph.degree_le_one_iff.2 fun d d' h h' ↦ (hd d h).trans (hd d' h').symm
  -- So `w` carries at least two marks.
  have hmarks : 1 < {l | (C.marking.point l).1 = w}.encard := by
    by_contra hle
    have h := ((C.isStable_iff_forall_two_lt_encard.1 hC w).trans_le
      (C.marking.encard_specialPoints_le_degree_add w)).trans_le
      (add_le_add hdeg (not_lt.1 hle))
    exact absurd h (by decide)
  obtain ⟨i, j, hi, hj, hij⟩ := Set.one_lt_encard_iff.1 hmarks
  rw [Set.mem_ofPred] at hi hj
  exact ⟨i, j, hij, hi ▸ hw, hj ▸ hw⟩

/-- **Every special point of a component of a stable tree is a projection.** On a stable tree of
spheres, each special point of a component `v`, a mark on `v` or the flag point of a branch out of
`v`, is the projection onto `v` of the mark of some label. -/
theorem exists_pointToward_eq [Fintype L] (hC : C.IsStable) {v : C.V} {x : OnePoint ℂ}
    (hx : x ∈ C.marking.specialPoints v) : ∃ i, C.pointToward v i = x := by
  rcases Marking.mem_specialPoints_iff.1 hx with hx | ⟨i, hi⟩
  · rw [flagPointSet_eq_range] at hx
    obtain ⟨e, he⟩ := hx
    have hes : (serreGraph C.data).src e = v := (serreGraph_src e).trans (congrArg Sigma.fst he)
    obtain ⟨i, -, -, hi, -⟩ := exists_ne_crosses hC e
    refine ⟨i, ?_⟩
    rw [pointToward_eq_flagPoint hes (hes ▸ hi)]
    exact (Sigma.ext_iff.1 he).2.eq ▸ rfl
  · refine ⟨i, ?_⟩
    rw [pointToward_of_fst_eq (congrArg Sigma.fst hi), hi]

/-- **Every component of a stable tree is seen by three labels.** For each component `v` of a
stable tree of spheres there are three distinct labels whose marks project onto `v` to pairwise
distinct points. -/
theorem exists_embedding_injective_pointToward [Fintype L] (hC : C.IsStable) (v : C.V) :
    ∃ q : Fin 3 ↪ L, Injective fun k ↦ C.pointToward v (q k) := by
  have h3 : (3 : ℕ∞) ≤ (C.marking.specialPoints v).encard :=
    Order.add_one_le_of_lt (C.isStable_iff_forall_two_lt_encard.1 hC v)
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht
  obtain ⟨i, hi⟩ := exists_pointToward_eq hC (hts (by simp : x ∈ ({x, y, z} : Set _)))
  obtain ⟨j, hj⟩ := exists_pointToward_eq hC (hts (by simp : y ∈ ({x, y, z} : Set _)))
  obtain ⟨k, hk⟩ := exists_pointToward_eq hC (hts (by simp : z ∈ ({x, y, z} : Set _)))
  have hinj : Injective fun m ↦ C.pointToward v (![i, j, k] m) := by
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp_all [eq_comm]
  exact ⟨⟨![i, j, k], hinj.of_comp⟩, hinj⟩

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

/-- **The component of a mark is seen by the projections.** On a stable tree of spheres, the mark
of `i` lies on the component `v` exactly when the mark of every other label projects onto `v` to a
point other than the projection of the mark of `i`. -/
theorem fst_marking_point_eq_iff [Fintype L] (hC : C.IsStable) {v : C.V} {i : L} :
    (C.marking.point i).1 = v ↔ ∀ j, j ≠ i → C.pointToward v j ≠ C.pointToward v i := by
  refine ⟨fun hi j hji h ↦ ?_, fun h ↦ ?_⟩
  · rw [pointToward_of_fst_eq hi] at h
    by_cases hj : (C.marking.point j).1 = v
    · rw [pointToward_of_fst_eq hj] at h
      exact hji (C.marking.point_injective (Sigma.ext (hj.trans hi.symm) (heq_of_eq h)))
    · obtain ⟨e, hes, he⟩ := exists_crosses_of_fst_ne hj
      rw [pointToward_eq_flagPoint hes he] at h
      exact C.marking.point_notMem_flagPointSet i (flagPointSet_eq_range C.data ▸ ⟨e,
        Sigma.ext (hes.trans hi.symm) (heq_of_eq h)⟩)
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

section CrossRatioWith

open Set

variable (C)

open Classical in
/-- **The cross ratio of three labels with a fourth.** For three distinct labels `q` and a label
`i`, the cross ratio `C.crossRatios` of the quadruple `q 0, q 1, q 2, i` when `i` is none of the
`q k`, and `0`, `1` or `∞` when `i` is `q 0`, `q 1` or `q 2`. On the component onto which the
marks of `q` project to pairwise distinct points, it is the cross ratio of the four projections
(`crossRatioWith_eq_crossRatio`). -/
def crossRatioWith (q : Fin 3 ↪ L) (i : L) : OnePoint ℂ :=
  if h : i ∈ range q then
    ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), OnePoint.infty] (q.invOfMemRange ⟨i, h⟩)
  else C.crossRatios (Fin.Embedding.snoc q h)

open Classical in
/-- The definition of the cross ratio of three labels with a fourth. -/
theorem crossRatioWith_def (q : Fin 3 ↪ L) (i : L) : C.crossRatioWith q i =
    if h : i ∈ range q then
      ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), OnePoint.infty] (q.invOfMemRange ⟨i, h⟩)
    else C.crossRatios (Fin.Embedding.snoc q h) :=
  (rfl)

variable {C}

/-- The cross ratio of three labels with one of them is `0`, `1` or `∞`. -/
@[simp]
theorem crossRatioWith_apply_self (q : Fin 3 ↪ L) (k : Fin 3) :
    C.crossRatioWith q (q k) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), OnePoint.infty] k := by
  rw [crossRatioWith_def, dite_eq_left (mem_range_self k)]
  simp

/-- The cross ratio of three labels with a fourth label, distinct from them, is a cross ratio of
the tree. -/
theorem crossRatioWith_of_notMem {q : Fin 3 ↪ L} {i : L} (h : i ∉ range q) :
    C.crossRatioWith q i = C.crossRatios (Fin.Embedding.snoc q h) := by
  rw [crossRatioWith_def, dite_eq_right h]

/-- **The cross ratios with three labels are determined by the cross ratios of the tree.** -/
theorem crossRatioWith_eq_of_crossRatios_eq {C' : TreeCurve L}
    (h : C.crossRatios = C'.crossRatios) : C.crossRatioWith = C'.crossRatioWith := by
  ext q i
  simp only [crossRatioWith_def, h]

/-- **The cross ratio with three labels on the component they see.** If the marks of `q` project
onto `v` to pairwise distinct points, `C.crossRatioWith q i` is the cross ratio of the projections
of the marks of `q 0`, `q 1`, `q 2`, `i` onto `v`. -/
theorem crossRatioWith_eq_crossRatio {q : Fin 3 ↪ L} {v : C.V}
    (hv : Injective fun k ↦ C.pointToward v (q k)) (i : L) :
    C.crossRatioWith q i = OnePoint.crossRatio (C.pointToward v (q 0))
      (C.pointToward v (q 1)) (C.pointToward v (q 2)) (C.pointToward v i) := by
  have h01 := hv.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hv.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hv.ne (by decide : (1 : Fin 3) ≠ 2)
  by_cases hi : i ∈ range q
  · obtain ⟨k, rfl⟩ := hi
    rw [crossRatioWith_apply_self]
    fin_cases k
    · exact (OnePoint.crossRatio_fourth_eq_first h01 h02 h12).symm
    · exact (OnePoint.crossRatio_fourth_eq_second h01 h02 h12).symm
    · exact (OnePoint.crossRatio_fourth_eq_third _ _ _).symm
  · rw [crossRatioWith_of_notMem hi]
    exact crossRatios_eq_crossRatio (q := Fin.Embedding.snoc q hi) h01 h02 h12

/-- **Projections onto the component seen by three labels are read off from the cross ratios.**
If the marks of `q` project onto `v` to pairwise distinct points, the marks of `i` and `j` project
onto `v` to the same point exactly when their cross ratios with `q` agree. -/
theorem pointToward_eq_pointToward_iff_crossRatioWith_eq {q : Fin 3 ↪ L} {v : C.V}
    (hv : Injective fun k ↦ C.pointToward v (q k)) (i j : L) :
    C.pointToward v i = C.pointToward v j ↔ C.crossRatioWith q i = C.crossRatioWith q j := by
  rw [crossRatioWith_eq_crossRatio hv, crossRatioWith_eq_crossRatio hv]
  exact ((OnePoint.crossRatio_bijective ⟨hv.ne (by decide), hv.ne (by decide),
    hv.ne (by decide)⟩).injective.eq_iff).symm

end CrossRatioWith

end SymplecticGeometry.StableCurve.TreeCurve

end
