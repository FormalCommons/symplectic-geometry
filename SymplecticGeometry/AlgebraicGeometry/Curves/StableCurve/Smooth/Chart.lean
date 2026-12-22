/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount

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

The coordinates of the chart are indexed by `TreeCurve.ChartLabels.CoordIndex`. The special
points of `C` are named by the branches of its nodes and by its labels, as in
`TauCeti.NodalGluing.Marking.specialPoint`, the same names that the stratum parameters of the
plumbing in `Smooth/Plumbing.lean` use. On each component, three of them sit at the projections
of the marks of its triple: these are the triple points (`TreeCurve.ChartLabels.IsTriplePoint`),
three for each component (`TreeCurve.ChartLabels.triplePointEquiv`). The coordinates are the
other special points and the nodes. There are `2 #nodes + card L` special points and one more
component than nodes in a tree (Tau Ceti's `TauCeti.NodalGluing.natCard_add_one_of_isTree`), so
there are `card L - 3` coordinates.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels`: a choice of such triples and
  quadruples of labels for a tree of spheres, with the properties above.
* `SymplecticGeometry.StableCurve.TreeCurve.chartLabels`: a fixed choice of chart labels for a
  stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.CoordIndex`: the indices of the
  coordinates of the chart, and
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.coordIndexEquiv`: their equivalence with
  `Fin (Fintype.card L - 3)`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_chartLabels`: a stable tree has chart labels.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.natCard_coordIndex`: the chart has
  `Fintype.card L - 3` coordinates.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Function

variable {L : Type*} {C : TreeCurve L}

variable (C) in
/-- **The labels of the cross-ratio chart at a tree of spheres.** For each component `v`, three
labels `triple v` whose marks project onto `v` at pairwise distinct points; for each node `f`,
four labels `quad f` such that the marks of `quad f 0` and `quad f 1` project onto the first end
`C.data.fst f` at distinct points other than the flag point of `f`, and those of `quad f 2` and
`quad f 3` project onto the second end `C.data.snd f` at distinct points other than the flag
point of `f`. A stable tree has such labels (`nonempty_chartLabels`). -/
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
  /-- The mark of the first label of `f` does not project onto the first end at the flag point
  of `f`. -/
  pointToward_fst_quad_zero_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 0) ≠ C.flagPointToward (C.data.fst f) (C.data.snd f)
  /-- The mark of the second label of `f` does not project onto the first end at the flag point
  of `f`. -/
  pointToward_fst_quad_one_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 1) ≠ C.flagPointToward (C.data.fst f) (C.data.snd f)
  /-- The marks of the last two labels of `f` project to distinct points of the second end. -/
  pointToward_snd_quad_two_ne_three (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 2) ≠ C.pointToward (C.data.snd f) (quad f 3)
  /-- The mark of the third label of `f` does not project onto the second end at the flag point
  of `f`. -/
  pointToward_snd_quad_two_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 2) ≠ C.flagPointToward (C.data.snd f) (C.data.fst f)
  /-- The mark of the fourth label of `f` does not project onto the second end at the flag point
  of `f`. -/
  pointToward_snd_quad_three_ne_flagPointToward (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 3) ≠ C.flagPointToward (C.data.snd f) (C.data.fst f)

namespace ChartLabels

variable (l : C.ChartLabels) (f : C.Flag)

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

end ChartLabels

/-- **A stable tree has chart labels.** Each component of a stable tree is seen by three labels
(`exists_embedding_injective_pointToward`), and each end of a node has two special points other
than the point of the node, each the projection of a mark
(`exists_pointToward_ne_ne`). -/
theorem nonempty_chartLabels [Fintype L] (hC : C.IsStable) : Nonempty C.ChartLabels := by
  choose t ht using exists_embedding_injective_pointToward hC
  choose a b hab ha hb using fun f : C.Flag ↦
    exists_pointToward_ne_ne hC (C.data.fst f) (C.flagPointToward _ (C.data.snd f))
  choose c d hcd hc hd using fun f : C.Flag ↦
    exists_pointToward_ne_ne hC (C.data.snd f) (C.flagPointToward _ (C.data.fst f))
  -- A label whose mark projects onto the second end away from the node projects onto the first
  -- end at the flag point of the node, so it differs from `a f` and `b f`.
  have hc' f := pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (hc f)
  have hd' f := pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (hd f)
  have hq f : Injective ![a f, b f, c f, d f] := by
    have hab' : a f ≠ b f := fun h ↦ hab f (h ▸ rfl)
    have hac : a f ≠ c f := fun h ↦ ha f (h ▸ hc' f)
    have had : a f ≠ d f := fun h ↦ ha f (h ▸ hd' f)
    have hbc : b f ≠ c f := fun h ↦ hb f (h ▸ hc' f)
    have hbd : b f ≠ d f := fun h ↦ hb f (h ▸ hd' f)
    have hcd' : c f ≠ d f := fun h ↦ hcd f (h ▸ rfl)
    exact Fin.injective_four_iff.2 (by simp [hab', hac, had, hbc, hbd, hcd'])
  exact ⟨⟨t, ht, fun f ↦ ⟨_, hq f⟩, hab, ha, hb, hcd, hc, hd⟩⟩

variable (C) in
/-- **The chart labels of a stable tree.** A fixed choice of the triples and quadruples of labels
that the cross-ratio chart at the stable tree `C` reads its coordinates from. -/
noncomputable def chartLabels [Fintype L] (hC : C.IsStable) : C.ChartLabels :=
  Classical.choice (nonempty_chartLabels hC)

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
    let g (x : C.V × Fin 3) : Σ _ : C.V, OnePoint ℂ := ⟨x.1, C.pointToward x.1 (l.triple x.1 x.2)⟩
    have hg (p : {p // l.IsTriplePoint p}) :
        g ((C.marking.specialPoint p.val).1, p.property.choose) = C.marking.specialPoint p.val :=
      Sigma.ext rfl (heq_of_eq p.property.choose_spec)
    refine ⟨fun p q h ↦ Subtype.ext (C.marking.specialPoint_injective
      ((hg p).symm.trans ((congrArg g h).trans (hg q)))), fun ⟨v, k⟩ ↦ ?_⟩
    have h := C.pointToward_mem_specialPoints v (l.triple v k)
    rw [Marking.specialPoints_eq_preimage_range] at h
    obtain ⟨p, hp⟩ := h
    have hv : (C.marking.specialPoint p).1 = v := congrArg Sigma.fst hp
    subst hv
    have hp' : l.IsTriplePoint p := ⟨k, (congrArg Sigma.snd hp).symm⟩
    exact ⟨⟨p, hp'⟩, Prod.ext rfl (l.injective_pointToward_triple _
      (hp'.choose_spec.trans (congrArg Sigma.snd hp)))⟩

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
of the triple of `v` (`TauCeti.NodalGluing.Marking.specialPoints_eq_preimage_range`). -/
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

end ChartLabels

end TreeCurve

end StableCurve

end SymplecticGeometry

end
