/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.CrossRatios
public import SymplecticGeometry.Logic.Embedding.Option
public import TauCeti.Combinatorics.Graph.Serre.Subdivide
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Subdivide
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# A new component inserted at a node of a tree of spheres

For a tree of spheres `C : TreeCurve L` and a node `f : C.Flag`, `C.bubbleNode f` is the tree of
spheres with marks labelled by `Option L` obtained by inserting a new sphere at the node `f`, on
which the new mark `none` lies. Its components are `Option C.V`, the new one being `none`, and its
nodes are `Option C.Flag`:

* a node `some g` with `g ≠ f` is the node `g` of `C`, with the same points;
* the node `some f` joins the point of `f` on `C.data.fst f` to the point `0` of the new sphere;
* the node `none` joins the point `∞` of the new sphere to the point of `f` on `C.data.snd f`.

The mark `none` is the point `1` of the new sphere, and the mark `some j` is the mark `j` of `C`.

The Serre graph of `C.bubbleNode f` is the Serre graph of `C` with the edge of `f` subdivided
(`SymplecticGeometry.StableCurve.TreeCurve.serreGraphBubbleNodeIso`, onto Tau Ceti's
`TauCeti.SerreGraph.subdivide`), so it is a tree by `TauCeti.SerreGraph.IsTree.subdivide`. Each
component of `C` keeps its special points, and the new sphere has the three special points `0`,
`∞` and `1`, so `C.bubbleNode f` is stable exactly when `C` is
(`SymplecticGeometry.StableCurve.TreeCurve.isStable_bubbleNode_iff`).

Through this isomorphism, the darts crossed between vertices of a subdivided tree
(`TauCeti.SerreGraph.IsAcyclic.crosses_subdivide_some_some_iff` and its two companions) give the
branches of `C.bubbleNode f` crossed between its components. So the flag points and the
projections of the marks onto the old components do not change, except that the new mark `none`
projects onto them toward the node `f`; onto the new sphere, the marks on the side of
`C.data.fst f` project to `0`, those on the side of `C.data.snd f` to `∞`, and `none` to `1`.
In particular the cross ratios of the old marks do not change.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleNode`: the tree of spheres with a new sphere,
  carrying the new mark, inserted at a node.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraphBubbleNodeIso`: its Serre graph is the
  Serre graph of the tree with the edge of the node subdivided.
* `SymplecticGeometry.StableCurve.TreeCurve.extendBubbleNode`: a function on the branches of the
  tree extended to those of `C.bubbleNode f`, with given values at the two branches on the new
  sphere.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNodeMarking_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNodeMarking_none`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_reindex_bubbleNodeMarking_some`: the
  special points of the components, also once the new mark is forgotten.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_bubbleNode_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.IsStable.bubbleNode`: inserting the new sphere at a
  node keeps stability.
* `SymplecticGeometry.StableCurve.TreeCurve.crosses_bubbleNodeData_some_some_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.crosses_bubbleNodeData_some_none_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.crosses_bubbleNodeData_none_some_some_self_true_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.crosses_bubbleNodeData_none_some_none_false_iff`: the
  branches crossed between components.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_bubbleNode_some_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_some_some`: flag points and
  projections onto the old components.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_some_fst_none`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_some_snd_none`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_some_none_of_ne`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_some_none_of_ne_snd`: the
  projections of the new mark onto the old components.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_none_none`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_none_some_of_crosses_true`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_none_some_of_crosses_false`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleNode_none_some`: the projections
  onto the new sphere.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_ne_pointToward_bubbleNode_none_some`: for a
  stable `C`, two old marks project onto the new sphere at `0` and two at `∞`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_bubbleNode_trans_some`: inserting the new
  sphere keeps the cross ratios of the old marks.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} (C : TreeCurve L) (f : C.Flag)

/-! ### The gluing data -/

/-- The points of the spheres of `C` as points of the spheres of `C.bubbleNode f`. -/
def toOptionSigma (x : Σ _ : C.V, OnePoint ℂ) : Σ _ : Option C.V, OnePoint ℂ :=
  ⟨some x.1, x.2⟩

variable {C} in
/-- The point `z` of the sphere `v` of `C` is the point `z` of the sphere `some v`. -/
@[simp]
theorem toOptionSigma_mk (v : C.V) (z : OnePoint ℂ) : C.toOptionSigma ⟨v, z⟩ = ⟨some v, z⟩ :=
  (rfl)

/-- The point `C.toOptionSigma x` lies on the sphere `some x.1`. -/
@[simp]
theorem toOptionSigma_fst (x : Σ _ : C.V, OnePoint ℂ) : (C.toOptionSigma x).1 = some x.1 :=
  (rfl)

/-- The point `C.toOptionSigma x` has the position `x.2` on its sphere. -/
@[simp]
theorem toOptionSigma_snd (x : Σ _ : C.V, OnePoint ℂ) : (C.toOptionSigma x).2 = x.2 :=
  (rfl)

/-- Distinct points of the spheres of `C` stay distinct. -/
theorem toOptionSigma_injective : Function.Injective C.toOptionSigma := by
  rintro ⟨v, z⟩ ⟨w, y⟩ h
  simp only [toOptionSigma_mk, Sigma.mk.injEq, Option.some.injEq, heq_eq_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

variable {C} in
/-- No point of a sphere of `C` lies on the new sphere. -/
@[simp]
theorem toOptionSigma_ne_mk_none (x : Σ _ : C.V, OnePoint ℂ) (z : OnePoint ℂ) :
    C.toOptionSigma x ≠ ⟨none, z⟩ :=
  fun h ↦ Option.some_ne_none _ (congrArg Sigma.fst h)

/-- The flag points of `C.bubbleNode f`: the branch `(some f, true)` is the point `0` of the new
sphere and `(none, false)` its point `∞`; the branch `(none, true)` is the point of `f` on
`C.data.snd f`, and every other branch `(some g, b)` is the flag point `(g, b)` of `C`. -/
def bubbleNodeFlagPoint : Option C.Flag × Bool → Σ _ : Option C.V, OnePoint ℂ
  | (some g, b) => if g = f ∧ b = true then ⟨none, ((0 : ℂ) : OnePoint ℂ)⟩
      else C.toOptionSigma (flagPoint C.data (g, b))
  | (none, false) => ⟨none, OnePoint.infty⟩
  | (none, true) => C.toOptionSigma (flagPoint C.data (f, true))

/-- The flag points of `C.bubbleNode f` are pairwise distinct. -/
theorem bubbleNodeFlagPoint_injective : Function.Injective (C.bubbleNodeFlagPoint f) := by
  have hinj := @C.toOptionSigma_injective.eq_iff
  have hfp := @(flagPoint_injective C.data).eq_iff
  rintro ⟨_ | g₁, _ | _⟩ ⟨_ | g₂, _ | _⟩ h <;>
    simp only [bubbleNodeFlagPoint, Bool.false_eq_true, and_false, and_true, ite_false] at h ⊢
  all_goals
    (try split_ifs at h) <;> (try simp only [hinj, hfp, Prod.mk.injEq] at h) <;> clear hinj hfp <;>
    first
      | exact absurd h (toOptionSigma_ne_mk_none _ _)
      | exact absurd h.symm (toOptionSigma_ne_mk_none _ _)
      | simp_all [OnePoint.coe_ne_infty, OnePoint.infty_ne_coe]

/-- The gluing data of `C.bubbleNode f`, with flag points `C.bubbleNodeFlagPoint f`. -/
def bubbleNodeData : FlagPairData (Option C.V) (Option C.Flag) fun _ ↦ OnePoint ℂ where
  fst o := (C.bubbleNodeFlagPoint f (o, false)).1
  snd o := (C.bubbleNodeFlagPoint f (o, true)).1
  fstPt o := (C.bubbleNodeFlagPoint f (o, false)).2
  sndPt o := (C.bubbleNodeFlagPoint f (o, true)).2
  flagPointOf_injective' := by
    convert C.bubbleNodeFlagPoint_injective f using 1
    funext ⟨o, b⟩
    cases b
    · exact flagPointOf_false ..
    · exact flagPointOf_true ..

/-- The flag points of `C.bubbleNodeData f` are given by `C.bubbleNodeFlagPoint f`. -/
theorem flagPoint_bubbleNodeData (p : Option C.Flag × Bool) :
    flagPoint (C.bubbleNodeData f) p = C.bubbleNodeFlagPoint f p := by
  obtain ⟨o, _ | _⟩ := p
  · exact (flagPoint_false _ _).trans (fstPoint_def _ _)
  · exact (flagPoint_true _ _).trans (sndPoint_def _ _)

/-- A point of a sphere of `C` is a flag point of `C.bubbleNodeData f` exactly when it is a
flag point of `C`. -/
theorem mk_some_mem_flagPointSet_bubbleNodeData_iff (v : C.V) (z : OnePoint ℂ) :
    (⟨some v, z⟩ : Σ _ : Option C.V, OnePoint ℂ) ∈ flagPointSet (C.bubbleNodeData f) ↔
      (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∈ flagPointSet C.data := by
  rw [flagPointSet_eq_range, flagPointSet_eq_range, ← toOptionSigma_mk]
  constructor
  · rintro ⟨⟨_ | g, _ | _⟩, h⟩ <;>
      simp only [flagPoint_bubbleNodeData, bubbleNodeFlagPoint, Bool.false_eq_true, and_false,
        and_true, ite_false] at h
    · exact absurd h.symm (toOptionSigma_ne_mk_none _ _)
    · exact ⟨_, C.toOptionSigma_injective h⟩
    · exact ⟨_, C.toOptionSigma_injective h⟩
    · split_ifs at h
      · exact absurd h.symm (toOptionSigma_ne_mk_none _ _)
      · exact ⟨_, C.toOptionSigma_injective h⟩
  · rintro ⟨⟨g, b⟩, h⟩
    by_cases hgb : g = f ∧ b = true
    · obtain ⟨rfl, rfl⟩ := hgb
      exact ⟨(none, true), by rw [flagPoint_bubbleNodeData, bubbleNodeFlagPoint, h]⟩
    · exact ⟨(some g, b), by
        simp only [flagPoint_bubbleNodeData, bubbleNodeFlagPoint, hgb, ite_false, h]⟩

/-- The flag points of `C.bubbleNodeData f` on the new sphere are `0` and `∞`. -/
theorem mk_none_mem_flagPointSet_bubbleNodeData_iff (z : OnePoint ℂ) :
    (⟨none, z⟩ : Σ _ : Option C.V, OnePoint ℂ) ∈ flagPointSet (C.bubbleNodeData f) ↔
      z = ((0 : ℂ) : OnePoint ℂ) ∨ z = OnePoint.infty := by
  rw [flagPointSet_eq_range]
  constructor
  · rintro ⟨⟨_ | g, _ | _⟩, h⟩ <;>
      simp only [flagPoint_bubbleNodeData, bubbleNodeFlagPoint, Bool.false_eq_true, and_false,
        and_true, ite_false] at h
    · exact .inr (eq_of_heq (Sigma.mk.inj h).2).symm
    · exact absurd h (toOptionSigma_ne_mk_none _ _)
    · exact absurd h (toOptionSigma_ne_mk_none _ _)
    · split_ifs at h
      · exact .inl (eq_of_heq (Sigma.mk.inj h).2).symm
      · exact absurd h (toOptionSigma_ne_mk_none _ _)
  · rintro (rfl | rfl)
    · exact ⟨(some f, true), by
      simp only [flagPoint_bubbleNodeData, bubbleNodeFlagPoint, and_self, ite_true]⟩
    · exact ⟨(none, false), by rw [flagPoint_bubbleNodeData, bubbleNodeFlagPoint]⟩

/-! ### The marks -/

/-- The marks of `C.bubbleNode f`: the mark `none` is the point `1` of the new sphere, and the
mark `some j` is the mark `j` of `C`. -/
def bubbleNodeMarking : Marking (C.bubbleNodeData f) (Option L) where
  point o := o.elim ⟨none, ((1 : ℂ) : OnePoint ℂ)⟩ fun j ↦ C.toOptionSigma (C.marking.point j)
  point_injective := Option.injective_iff.2
    ⟨C.toOptionSigma_injective.comp C.marking.point_injective,
      fun ⟨_, h⟩ ↦ toOptionSigma_ne_mk_none _ _ h⟩
  point_notMem_flagPointSet := by
    rintro (_ | j)
    · simp only [Option.elim_none, mk_none_mem_flagPointSet_bubbleNodeData_iff, OnePoint.coe_eq_coe,
        one_ne_zero, OnePoint.coe_ne_infty, or_self, not_false_eq_true]
    · have hj := C.marking.point_notMem_flagPointSet j
      simp only [Option.elim_some]
      generalize C.marking.point j = x at hj
      obtain ⟨v, z⟩ := x
      rwa [toOptionSigma_mk, mk_some_mem_flagPointSet_bubbleNodeData_iff]

/-! ### The Serre graph -/

/-- The branches of `C.bubbleNode f` as the darts of the Serre graph of `C` with the edge of `f`
subdivided: the branch `(some f, true)` runs from the new sphere to `C.data.fst f`, the branch
`(none, false)` from the new sphere to `C.data.snd f`, the branch `(none, true)` is the half of
`(f, true)` that ends on the new sphere, and every other branch is the same branch of `C`.

The codomain `(serreGraph C.data).E ⊕ Bool` is the dart type of
`(serreGraph C.data).subdivide (f, false)` unfolded; in this form `simp` uses the lemmas below. -/
def bubbleNodeDartEquiv :
    (serreGraph (C.bubbleNodeData f)).E ≃ (serreGraph C.data).E ⊕ Bool where
  toFun
    | (some g, b) => if g = f ∧ b = true then .inr false else .inl (g, b)
    | (none, false) => .inr true
    | (none, true) => .inl (f, true)
  invFun
    | .inl (g, b) => if g = f ∧ b = true then (none, true) else (some g, b)
    | .inr true => (none, false)
    | .inr false => (some f, true)
  left_inv := by
    rintro ⟨_ | g, _ | b⟩
    · rfl
    · simp only [and_self, ↓reduceIte]
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    · by_cases hg : g = f
      · subst hg
        simp only [and_self, ↓reduceIte]
      · simp only [hg, false_and, ↓reduceIte]
  right_inv := by
    rintro (⟨g, _ | _⟩ | _ | _)
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    · by_cases hg : g = f
      · subst hg
        simp only [and_self, ↓reduceIte]
      · simp only [hg, and_true, ↓reduceIte]
    · simp only [and_self, ↓reduceIte]
    · rfl

variable {C f} in
/-- A branch `(some g, b)` with `g ≠ f` is the branch `(g, b)` of `C`. -/
theorem bubbleNodeDartEquiv_some_of_ne {g : C.Flag} (hg : g ≠ f) (b : Bool) :
    C.bubbleNodeDartEquiv f (some g, b) = .inl (g, b) := by
  simp [bubbleNodeDartEquiv, hg]

variable {C} in
/-- A branch `(some g, false)` is the branch `(g, false)` of `C`, or for `g = f` its half
that ends on the new sphere. -/
@[simp]
theorem bubbleNodeDartEquiv_some_false (g : C.Flag) :
    C.bubbleNodeDartEquiv f (some g, false) = .inl (g, false) := by
  simp [bubbleNodeDartEquiv]

/-- The branch `(some f, true)` runs from the new vertex to the source of `(f, false)`. -/
@[simp]
theorem bubbleNodeDartEquiv_some_self_true :
    C.bubbleNodeDartEquiv f (some f, true) = .inr false := by
  simp [bubbleNodeDartEquiv]

/-- The branch `(none, false)` runs from the new vertex to the target of `(f, false)`. -/
@[simp]
theorem bubbleNodeDartEquiv_none_false : C.bubbleNodeDartEquiv f (none, false) = .inr true :=
  (rfl)

/-- The branch `(none, true)` is the half of `(f, true)` that ends on the new vertex. -/
@[simp]
theorem bubbleNodeDartEquiv_none_true : C.bubbleNodeDartEquiv f (none, true) = .inl (f, true) :=
  (rfl)

/-- Every branch of `C.bubbleNode f` lies on a branch of `C` and starts where it starts, or is one
of the two branches `(some f, true)` and `(none, false)` on the new sphere. -/
theorem exists_eq_bubbleNodeDartEquiv_symm_inl_or (e : (serreGraph (C.bubbleNodeData f)).E) :
    (∃ p, e = (C.bubbleNodeDartEquiv f).symm (.inl p)) ∨ e = (some f, true) ∨
      e = (none, false) := by
  rcases h : C.bubbleNodeDartEquiv f e with p | _ | _
  · exact .inl ⟨p, ((Equiv.symm_apply_eq _).2 h.symm).symm⟩
  · exact .inr (.inl ((C.bubbleNodeDartEquiv f).injective
      (h.trans (bubbleNodeDartEquiv_some_self_true C f).symm)))
  · exact .inr (.inr ((C.bubbleNodeDartEquiv f).injective
      (h.trans (bubbleNodeDartEquiv_none_false C f).symm)))

/-- The branch of `C.bubbleNode f` that lies on the branch `(g, b)` of `C` and starts where it
starts is `(some g, b)`, unless `(g, b) = (f, true)`. -/
theorem bubbleNodeDartEquiv_symm_inl_of_ne (g : C.Flag) (b : Bool)
    (h : ((g, b) : C.Flag × Bool) ≠ (f, true)) :
    (C.bubbleNodeDartEquiv f).symm (.inl (g, b)) = (some g, b) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  by_cases hg : g = f
  · subst hg
    obtain rfl : b = false := by simpa using h
    exact (bubbleNodeDartEquiv_some_false _ _).symm
  · exact (bubbleNodeDartEquiv_some_of_ne hg b).symm

/-- The branch of `C.bubbleNode f` that lies on the branch `(f, true)` of `C` and starts where it
starts is `(none, true)`. -/
@[simp]
theorem bubbleNodeDartEquiv_symm_inl_self_true :
    (C.bubbleNodeDartEquiv f).symm (.inl (f, true)) = (none, true) :=
  (Equiv.symm_apply_eq _).2 (C.bubbleNodeDartEquiv_none_true f).symm

/-- **A function on the branches of `C` extended to those of `C.bubbleNode f`.** A branch of
`C.bubbleNode f` that comes from a branch `e` of `C` (`TreeCurve.bubbleNodeDartEquiv`) gets the
value `g e`; the branch `(some f, true)`, at the point `0` of the new sphere, gets `a`, and the
branch `(none, false)`, at its point `∞`, gets `b`. -/
def extendBubbleNode {α : Type*} (g : (serreGraph C.data).E → α) (a b : α)
    (e : (serreGraph (C.bubbleNodeData f)).E) : α :=
  Sum.elim g (fun t ↦ bif t then b else a) (C.bubbleNodeDartEquiv f e)

/-- The definition of the extension of a function on the branches to `C.bubbleNode f`. -/
theorem extendBubbleNode_def {α : Type*} (g : (serreGraph C.data).E → α) (a b : α)
    (e : (serreGraph (C.bubbleNodeData f)).E) :
    C.extendBubbleNode f g a b e =
      Sum.elim g (fun t ↦ bif t then b else a) (C.bubbleNodeDartEquiv f e) :=
  (rfl)

variable {C f} in
/-- A branch `(some g, t)` with `g ≠ f` gets the value at the branch `(g, t)` of `C`. -/
theorem extendBubbleNode_some_of_ne {α : Type*} {g : C.Flag} (hg : g ≠ f)
    (h : (serreGraph C.data).E → α) (a b : α) (t : Bool) :
    C.extendBubbleNode f h a b (some g, t) = h (g, t) := by
  unfold extendBubbleNode
  rw [bubbleNodeDartEquiv_some_of_ne hg]
  exact Sum.elim_inl _ _ _

variable {C} in
/-- A branch `(some g, false)` gets the value at the branch `(g, false)` of `C`. -/
@[simp]
theorem extendBubbleNode_some_false {α : Type*} (g : C.Flag) (h : (serreGraph C.data).E → α)
    (a b : α) : C.extendBubbleNode f h a b (some g, false) = h (g, false) := by
  unfold extendBubbleNode
  rw [bubbleNodeDartEquiv_some_false]
  exact Sum.elim_inl _ _ _

/-- The branch `(some f, true)`, at the point `0` of the new sphere, gets the value `a`. -/
@[simp]
theorem extendBubbleNode_some_self_true {α : Type*} (h : (serreGraph C.data).E → α) (a b : α) :
    C.extendBubbleNode f h a b (some f, true) = a := by
  unfold extendBubbleNode
  rw [bubbleNodeDartEquiv_some_self_true]
  rfl

/-- The branch `(none, false)`, at the point `∞` of the new sphere, gets the value `b`. -/
@[simp]
theorem extendBubbleNode_none_false {α : Type*} (h : (serreGraph C.data).E → α) (a b : α) :
    C.extendBubbleNode f h a b (none, false) = b := by
  unfold extendBubbleNode
  rw [bubbleNodeDartEquiv_none_false]
  rfl

/-- The branch `(none, true)`, at the point of `f` on `C.data.snd f`, gets the value at the branch
`(f, true)` of `C`. -/
@[simp]
theorem extendBubbleNode_none_true {α : Type*} (h : (serreGraph C.data).E → α) (a b : α) :
    C.extendBubbleNode f h a b (none, true) = h (f, true) := by
  unfold extendBubbleNode
  rw [bubbleNodeDartEquiv_none_true]
  exact Sum.elim_inl _ _ _

/-- A constant function on the branches of `C`, extended by the same constant at both branches on
the new sphere, is constant. -/
@[simp]
theorem extendBubbleNode_const {α : Type*} (a : α) :
    C.extendBubbleNode f (fun _ ↦ a) a a = fun _ ↦ a := by
  funext e
  rw [extendBubbleNode_def]
  rcases C.bubbleNodeDartEquiv f e with _ | _ | _ <;> rfl

/-- If every value of `g` and the values `a` and `b` lie in a set `s`, so does every value of the
extension of `g` by `a` and `b` to `C.bubbleNode f`. -/
theorem extendBubbleNode_mem {α : Type*} {s : Set α} {g : (serreGraph C.data).E → α}
    (hg : ∀ e, g e ∈ s) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (e : (serreGraph (C.bubbleNodeData f)).E) : C.extendBubbleNode f g a b e ∈ s := by
  rw [extendBubbleNode_def]
  rcases C.bubbleNodeDartEquiv f e with e | _ | _
  · simpa only [Sum.elim_inl] using hg e
  · simpa only [Sum.elim_inr, Bool.cond_false] using ha
  · simpa only [Sum.elim_inr, Bool.cond_true] using hb

/-- The zero function on the branches of `C`, extended by zero at both branches on the new
sphere, is zero. -/
@[simp]
theorem extendBubbleNode_zero {α : Type*} [Zero α] :
    C.extendBubbleNode f (0 : (serreGraph C.data).E → α) 0 0 = 0 :=
  C.extendBubbleNode_const f 0

/-- **The Serre graph of `C.bubbleNode f` is the Serre graph of `C` with the edge of `f`
subdivided**, the new sphere being the new vertex. -/
def serreGraphBubbleNodeIso :
    (serreGraph (C.bubbleNodeData f)).Iso ((serreGraph C.data).subdivide (f, false)) where
  equivV := Equiv.refl _
  equivE := C.bubbleNodeDartEquiv f
  map_src := by
    rintro ⟨_ | g, _ | _⟩ <;> simp only [serreGraph_src, flagPoint_bubbleNodeData]
    · rfl
    · rfl
    · rw [bubbleNodeDartEquiv_some_false]
      simp only [bubbleNodeFlagPoint, Bool.false_eq_true, and_false, ↓reduceIte]
      rfl
    · by_cases hg : g = f
      · subst hg
        rw [bubbleNodeDartEquiv_some_self_true]
        simp only [bubbleNodeFlagPoint, and_self, ↓reduceIte]
        rfl
      · rw [bubbleNodeDartEquiv_some_of_ne hg]
        simp only [bubbleNodeFlagPoint, hg, false_and, ↓reduceIte]
        rfl
  map_rev := by
    let Γ := serreGraph C.data
    have hrev : Γ.rev (f, false) = (f, true) := serreGraph_rev _
    have hne {g : C.Flag} {b c : Bool} (hg : g ≠ f) : ((g, b) : C.Flag × Bool) ≠ (f, c) :=
      fun h ↦ hg (congrArg Prod.fst h)
    rintro ⟨_ | g, _ | _⟩ <;> simp only [serreGraph_rev, Bool.not_false, Bool.not_true]
    · rw [bubbleNodeDartEquiv_none_true, bubbleNodeDartEquiv_none_false]
      exact (SerreGraph.subdivideRev_inr (Γ := Γ) (f, false) true).symm
    · rw [bubbleNodeDartEquiv_none_true, bubbleNodeDartEquiv_none_false]
      exact (SerreGraph.subdivideRev_inl_rev (Γ := Γ) (f, false)).symm
    · by_cases hg : g = f
      · subst hg
        rw [bubbleNodeDartEquiv_some_self_true, bubbleNodeDartEquiv_some_false]
        exact (SerreGraph.subdivideRev_inl_self (Γ := Γ) (g, false)).symm
      · rw [bubbleNodeDartEquiv_some_of_ne hg true, bubbleNodeDartEquiv_some_false]
        exact (SerreGraph.subdivideRev_inl_of_ne (Γ := Γ) (a := (f, false)) (e := (g, false))
          (hne hg) fun h ↦ hne hg (h.trans hrev)).symm
    · by_cases hg : g = f
      · subst hg
        rw [bubbleNodeDartEquiv_some_self_true, bubbleNodeDartEquiv_some_false]
        exact (SerreGraph.subdivideRev_inr (Γ := Γ) (g, false) false).symm
      · rw [bubbleNodeDartEquiv_some_false, bubbleNodeDartEquiv_some_of_ne hg true]
        exact (SerreGraph.subdivideRev_inl_of_ne (Γ := Γ) (a := (f, false)) (e := (g, true))
          (hne hg) fun h ↦ hne hg (h.trans hrev)).symm

/-- On vertices, `C.serreGraphBubbleNodeIso f` is the identity of `Option C.V`. It is not a
`simp` lemma: `simp` cannot finish from `(Equiv.refl _) v`, since the types of the two sides agree
only after unfolding `serreGraph`. -/
theorem serreGraphBubbleNodeIso_equivV : (C.serreGraphBubbleNodeIso f).equivV = Equiv.refl _ :=
  (rfl)

/-- On darts, `C.serreGraphBubbleNodeIso f` is `C.bubbleNodeDartEquiv f`. -/
@[simp]
theorem serreGraphBubbleNodeIso_equivE :
    (C.serreGraphBubbleNodeIso f).equivE = C.bubbleNodeDartEquiv f :=
  (rfl)

/-- The Serre graph of `C.bubbleNodeData f` is a tree. -/
theorem isTree_serreGraph_bubbleNodeData : (serreGraph (C.bubbleNodeData f)).IsTree :=
  (C.serreGraphBubbleNodeIso f).isTree_iff.2 (C.isTree.subdivide _)

/-! ### The tree with a new sphere at a node -/

/-- **A new sphere, carrying the new mark, inserted at a node.** The tree of spheres obtained from
`C` by inserting at the node `f` a new sphere `none` that carries the mark `none` at `1`: the
node `f` is replaced by the node `some f`, joining the point of `f` on `C.data.fst f` to the
point `0` of the new sphere, and the node `none`, joining the point `∞` of the new sphere to the
point of `f` on `C.data.snd f`. The other components, nodes and marks are those of `C`. It is
reducible so that its components are seen to be `Option C.V`, also by instances. -/
abbrev bubbleNode : TreeCurve (Option L) where
  V := Option C.V
  Flag := Option C.Flag
  data := C.bubbleNodeData f
  marking := C.bubbleNodeMarking f
  isTree := C.isTree_serreGraph_bubbleNodeData f

/-- The gluing data of `C.bubbleNode f`. -/
theorem bubbleNode_data : (C.bubbleNode f).data = C.bubbleNodeData f :=
  (rfl)

/-- The marks of `C.bubbleNode f`. -/
theorem bubbleNode_marking : (C.bubbleNode f).marking = C.bubbleNodeMarking f :=
  (rfl)

/-- The mark `some j` of `C.bubbleNode f` is the mark `j` of `C`, on the same component and
at the same position. -/
@[simp]
theorem bubbleNodeMarking_point_some (j : L) :
    (C.bubbleNodeMarking f).point (some j) = C.toOptionSigma (C.marking.point j) :=
  (rfl)

/-- The mark `none` of `C.bubbleNode f` is the point `1` of the new sphere. -/
@[simp]
theorem bubbleNodeMarking_point_none :
    (C.bubbleNodeMarking f).point none = ⟨none, ((1 : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

variable {C f} in
/-- A node `g ≠ f` of `C` is the node `some g` of `C.bubbleNode f`, with the same points. -/
theorem flagPoint_bubbleNodeData_some_of_ne {g : C.Flag} (hg : g ≠ f) (b : Bool) :
    flagPoint (C.bubbleNodeData f) (some g, b) = C.toOptionSigma (flagPoint C.data (g, b)) := by
  rw [flagPoint_bubbleNodeData]
  simp only [bubbleNodeFlagPoint, hg, false_and, ↓reduceIte]

/-- The first point of the node `some g` of `C.bubbleNode f` is the first point of the node `g`
of `C`; for `g = f`, this is the point of `f` on `C.data.fst f`. -/
@[simp]
theorem fstPoint_bubbleNodeData_some (g : C.Flag) :
    fstPoint (C.bubbleNodeData f) (some g) = C.toOptionSigma (fstPoint C.data g) := by
  rw [← flagPoint_false, ← flagPoint_false, flagPoint_bubbleNodeData]
  simp only [bubbleNodeFlagPoint, Bool.false_eq_true, and_false, ↓reduceIte]

variable {C f} in
/-- The second point of the node `some g` of `C.bubbleNode f`, for `g ≠ f`, is the second point
of the node `g` of `C`. -/
theorem sndPoint_bubbleNodeData_some_of_ne {g : C.Flag} (hg : g ≠ f) :
    sndPoint (C.bubbleNodeData f) (some g) = C.toOptionSigma (sndPoint C.data g) := by
  rw [← flagPoint_true, ← flagPoint_true, flagPoint_bubbleNodeData_some_of_ne hg]

/-- The second point of the node `some f` of `C.bubbleNode f` is the point `0` of the new
sphere. -/
@[simp]
theorem sndPoint_bubbleNodeData_some_self :
    sndPoint (C.bubbleNodeData f) (some f) = ⟨none, ((0 : ℂ) : OnePoint ℂ)⟩ := by
  rw [← flagPoint_true, flagPoint_bubbleNodeData]
  simp only [bubbleNodeFlagPoint, and_self, ↓reduceIte]

/-- The first point of the node `none` of `C.bubbleNode f` is the point `∞` of the new
sphere. -/
@[simp]
theorem fstPoint_bubbleNodeData_none :
    fstPoint (C.bubbleNodeData f) none = ⟨none, OnePoint.infty⟩ := by
  rw [← flagPoint_false, flagPoint_bubbleNodeData, bubbleNodeFlagPoint]

/-- The second point of the node `none` of `C.bubbleNode f` is the point of `f` on
`C.data.snd f`. -/
@[simp]
theorem sndPoint_bubbleNodeData_none :
    sndPoint (C.bubbleNodeData f) none = C.toOptionSigma (sndPoint C.data f) := by
  rw [← flagPoint_true, ← flagPoint_true, flagPoint_bubbleNodeData, bubbleNodeFlagPoint]

/-- The node `some g` of `C.bubbleNode f` starts on the component `some (C.data.fst g)`. -/
@[simp]
theorem bubbleNodeData_fst_some (g : C.Flag) :
    (C.bubbleNodeData f).fst (some g) = some (C.data.fst g) := by
  simpa only [fstPoint_def, toOptionSigma_fst] using
    congrArg Sigma.fst (C.fstPoint_bubbleNodeData_some f g)

variable {C f} in
/-- The node `some g` of `C.bubbleNode f`, for `g ≠ f`, ends on the component
`some (C.data.snd g)`. -/
theorem bubbleNodeData_snd_some_of_ne {g : C.Flag} (hg : g ≠ f) :
    (C.bubbleNodeData f).snd (some g) = some (C.data.snd g) := by
  simpa only [sndPoint_def, toOptionSigma_fst] using
    congrArg Sigma.fst (sndPoint_bubbleNodeData_some_of_ne hg)

/-- The node `some f` of `C.bubbleNode f` ends on the new sphere. -/
@[simp]
theorem bubbleNodeData_snd_some_self : (C.bubbleNodeData f).snd (some f) = none := by
  simpa only [sndPoint_def] using congrArg Sigma.fst (C.sndPoint_bubbleNodeData_some_self f)

/-- The node `none` of `C.bubbleNode f` starts on the new sphere. -/
@[simp]
theorem bubbleNodeData_fst_none : (C.bubbleNodeData f).fst none = none := by
  simpa only [fstPoint_def] using congrArg Sigma.fst (C.fstPoint_bubbleNodeData_none f)

/-- The node `none` of `C.bubbleNode f` ends on the component `some (C.data.snd f)`. -/
@[simp]
theorem bubbleNodeData_snd_none : (C.bubbleNodeData f).snd none = some (C.data.snd f) := by
  simpa only [sndPoint_def, toOptionSigma_fst] using
    congrArg Sigma.fst (C.sndPoint_bubbleNodeData_none f)

variable {C f} in
/-- A branch `(some g, b)` of `C.bubbleNode f` with `g ≠ f` starts on the component `some` of
the source of the branch `(g, b)` of `C`. -/
theorem serreGraph_src_bubbleNodeData_some_of_ne {g : C.Flag} (hg : g ≠ f) (b : Bool) :
    (serreGraph (C.bubbleNodeData f)).src (some g, b) = some ((serreGraph C.data).src (g, b)) := by
  cases b <;> simp only [serreGraph_src_false, serreGraph_src_true, bubbleNodeData_fst_some,
    bubbleNodeData_snd_some_of_ne hg]

variable {C f} in
/-- A branch `(some g, b)` of `C.bubbleNode f` with `g ≠ f` ends on the component `some` of the
target of the branch `(g, b)` of `C`. -/
theorem serreGraph_tgt_bubbleNodeData_some_of_ne {g : C.Flag} (hg : g ≠ f) (b : Bool) :
    (serreGraph (C.bubbleNodeData f)).tgt (some g, b) = some ((serreGraph C.data).tgt (g, b)) := by
  cases b <;> simp only [serreGraph_tgt_false, serreGraph_tgt_true, bubbleNodeData_fst_some,
    bubbleNodeData_snd_some_of_ne hg]

/-! The ends of the four branches of `C.bubbleNode f` that subdivide the edge of `f`: first those
on the new sphere, then those on the old components. They are not `@[simp]`, since `simp`
proves each of them: it rewrites the left side with `serreGraph_src` or `serreGraph_tgt` and the
lemmas above, and closes the goal that remains by the unification hint
`TauCeti.NodalGluing.serreGraph_V`. -/

/-- The branch `(some f, true)` of `C.bubbleNode f`, toward `C.data.fst f`, starts on the new
sphere. -/
theorem serreGraph_src_bubbleNodeData_some_self_true :
    (serreGraph (C.bubbleNodeData f)).src (some f, true) = none := by
  rw [serreGraph_src_true, bubbleNodeData_snd_some_self]

/-- The branch `(none, false)` of `C.bubbleNode f`, toward `C.data.snd f`, starts on the new
sphere. -/
theorem serreGraph_src_bubbleNodeData_none_false :
    (serreGraph (C.bubbleNodeData f)).src (none, false) = none := by
  rw [serreGraph_src_false, bubbleNodeData_fst_none]

/-- The branch `(some f, false)` of `C.bubbleNode f`, from `C.data.fst f`, ends on the new
sphere. -/
theorem serreGraph_tgt_bubbleNodeData_some_self_false :
    (serreGraph (C.bubbleNodeData f)).tgt (some f, false) = none := by
  rw [serreGraph_tgt_false, bubbleNodeData_snd_some_self]

/-- The branch `(none, true)` of `C.bubbleNode f`, from `C.data.snd f`, ends on the new sphere. -/
theorem serreGraph_tgt_bubbleNodeData_none_true :
    (serreGraph (C.bubbleNodeData f)).tgt (none, true) = none := by
  rw [serreGraph_tgt_true, bubbleNodeData_fst_none]

/-- The branch `(some f, false)` of `C.bubbleNode f`, toward the new sphere, starts on the
component `some (C.data.fst f)`. -/
theorem serreGraph_src_bubbleNodeData_some_self_false :
    (serreGraph (C.bubbleNodeData f)).src (some f, false) = some (C.data.fst f) := by
  rw [serreGraph_src_false, bubbleNodeData_fst_some]

/-- The branch `(some f, true)` of `C.bubbleNode f`, out of the new sphere, ends on the
component `some (C.data.fst f)`. -/
theorem serreGraph_tgt_bubbleNodeData_some_self_true :
    (serreGraph (C.bubbleNodeData f)).tgt (some f, true) = some (C.data.fst f) := by
  rw [serreGraph_tgt_true, bubbleNodeData_fst_some]

/-- The branch `(none, true)` of `C.bubbleNode f`, toward the new sphere, starts on the
component `some (C.data.snd f)`. -/
theorem serreGraph_src_bubbleNodeData_none_true :
    (serreGraph (C.bubbleNodeData f)).src (none, true) = some (C.data.snd f) := by
  rw [serreGraph_src_true, bubbleNodeData_snd_none]

/-- The branch `(none, false)` of `C.bubbleNode f`, out of the new sphere, ends on the
component `some (C.data.snd f)`. -/
theorem serreGraph_tgt_bubbleNodeData_none_false :
    (serreGraph (C.bubbleNodeData f)).tgt (none, false) = some (C.data.snd f) := by
  rw [serreGraph_tgt_false, bubbleNodeData_snd_none]

/-- The only branches of `C.bubbleNode f` on the new sphere are `(some f, true)`, at its point
`0`, and `(none, false)`, at its point `∞`. -/
theorem fst_flagPoint_bubbleNodeData_eq_none_iff (q : Option C.Flag × Bool) :
    (flagPoint (C.bubbleNodeData f) q).1 = none ↔ q = (some f, true) ∨ q = (none, false) := by
  rw [flagPoint_bubbleNodeData]
  obtain ⟨_ | g, _ | _⟩ := q
  · simp [bubbleNodeFlagPoint]
  · simp [bubbleNodeFlagPoint]
  · simp [bubbleNodeFlagPoint]
  · by_cases hg : g = f <;> simp [bubbleNodeFlagPoint, hg]

/-! ### Special points and stability -/

/-- **Each component of `C` keeps its special points in `C.bubbleNode f`.** -/
@[simp]
theorem specialPoints_bubbleNodeMarking_some (v : C.V) :
    (C.bubbleNodeMarking f).specialPoints (some v) = C.marking.specialPoints v := by
  ext z
  rw [Marking.mem_specialPoints_iff, Marking.mem_specialPoints_iff,
    mk_some_mem_flagPointSet_bubbleNodeData_iff, Option.exists, bubbleNodeMarking_point_none,
    ← toOptionSigma_mk]
  simp only [bubbleNodeMarking_point_some, C.toOptionSigma_injective.eq_iff]
  have : (⟨none, ((1 : ℂ) : OnePoint ℂ)⟩ : Σ _ : Option C.V, OnePoint ℂ) ≠ C.toOptionSigma ⟨v, z⟩ :=
    (toOptionSigma_ne_mk_none _ _).symm
  simp only [this, false_or]

/-- **The new sphere of `C.bubbleNode f` has the three special points `0`, `∞` and `1`.** -/
@[simp]
theorem specialPoints_bubbleNodeMarking_none :
    (C.bubbleNodeMarking f).specialPoints none =
      {((0 : ℂ) : OnePoint ℂ), OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)} := by
  ext z
  rw [Marking.mem_specialPoints_iff, mk_none_mem_flagPointSet_bubbleNodeData_iff,
    Option.exists, bubbleNodeMarking_point_none]
  simp only [bubbleNodeMarking_point_some, toOptionSigma_ne_mk_none, exists_false, or_false,
    Sigma.mk.injEq, heq_eq_eq, true_and, mem_insert_iff, mem_singleton_iff, or_assoc]
  tauto

/-- **Forgetting the new mark of a sphere inserted at a node keeps the special points of the old
components.** Once the mark `none` of `C.bubbleNode f` is forgotten, each component `some v` has
the special points of the component `v` of `C`. -/
@[simp]
theorem specialPoints_reindex_bubbleNodeMarking_some (v : C.V) :
    ((C.bubbleNodeMarking f).reindex Function.Embedding.some).specialPoints (some v) =
      C.marking.specialPoints v := by
  rw [← specialPoints_bubbleNodeMarking_some C f]
  refine Marking.specialPoints_reindex_of_forall_notMem_range _ _ fun l hl ↦ ?_
  obtain _ | l := l
  · rw [bubbleNodeMarking_point_none]
    exact (Option.some_ne_none v).symm
  · exact (hl ⟨l, congrFun Function.Embedding.some_apply l⟩).elim

/-- **Inserting a new sphere at a node keeps stability**, and `C` is stable exactly when
`C.bubbleNode f` is: the components of `C` keep their special points, and the new sphere has
three. -/
theorem isStable_bubbleNode_iff [Fintype L] : (C.bubbleNode f).IsStable ↔ C.IsStable := by
  have h3 : 2 < ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)} :
      Set (OnePoint ℂ)).encard := by
    rw [encard_insert_of_notMem (by simp [OnePoint.coe_ne_infty]),
      encard_pair (OnePoint.infty_ne_coe 1)]
    norm_num
  rw [isStable_iff_forall_two_lt_encard, isStable_iff_forall_two_lt_encard, Option.forall,
    specialPoints_bubbleNodeMarking_none]
  simp only [specialPoints_bubbleNodeMarking_some, h3, true_and]

/-- **A new sphere, carrying the new mark, inserted at a node of a stable tree of spheres gives a
stable tree of spheres.** -/
theorem IsStable.bubbleNode [Fintype L] (h : C.IsStable) : (C.bubbleNode f).IsStable :=
  (isStable_bubbleNode_iff C f).2 h

/-! ### Crossings, projections and cross ratios -/

section PointToward

variable {C f}

/-- **Crossings in `C.bubbleNode f`.** A branch of `C.bubbleNode f` is crossed between two
components exactly when its image under `C.bubbleNodeDartEquiv f` is crossed between them in the
Serre graph of `C` with the edge of `f` subdivided. -/
theorem crosses_serreGraph_bubbleNodeData_iff {a b : Option C.V}
    {x : (serreGraph (C.bubbleNodeData f)).E} :
    (serreGraph (C.bubbleNodeData f)).Crosses a b x ↔
      ((serreGraph C.data).subdivide (f, false)).Crosses a b (C.bubbleNodeDartEquiv f x) := by
  have h := (C.serreGraphBubbleNodeIso f).crosses_equivV_iff (a := a) (b := b) (e := x)
  rw [serreGraphBubbleNodeIso_equivV, serreGraphBubbleNodeIso_equivE] at h
  exact h.symm

variable (f) in
/-- The branch of `C.bubbleNode f` that lies on the branch `p` of `C` and starts where `p` starts
has the flag point of `p`. -/
@[simp]
theorem flagPoint_bubbleNodeDartEquiv_symm_inl (p : (serreGraph C.data).E) :
    flagPoint (C.bubbleNodeData f) ((C.bubbleNodeDartEquiv f).symm (.inl p)) =
      C.toOptionSigma (flagPoint C.data p) := by
  by_cases hp : p = (f, true)
  · subst hp
    rw [bubbleNodeDartEquiv_symm_inl_self_true, flagPoint_bubbleNodeData, bubbleNodeFlagPoint]
  · obtain ⟨g, b⟩ := p
    have hgb : ¬(g = f ∧ b = true) := fun h ↦ hp (Prod.ext h.1 h.2)
    rw [C.bubbleNodeDartEquiv_symm_inl_of_ne f g b hp, flagPoint_bubbleNodeData]
    simp only [bubbleNodeFlagPoint, hgb, ↓reduceIte]

variable (f) in
/-- The branch of `C.bubbleNode f` that lies on the branch `p` of `C` and starts where `p` starts
starts on the component `some` of the source of `p`. -/
theorem src_bubbleNodeDartEquiv_symm_inl (p : (serreGraph C.data).E) :
    (serreGraph (C.bubbleNodeData f)).src ((C.bubbleNodeDartEquiv f).symm (.inl p)) =
      some (flagPoint C.data p).1 :=
  (serreGraph_src _).trans (congrArg Sigma.fst (flagPoint_bubbleNodeDartEquiv_symm_inl f p))

/-! The components of the special points of `C.bubbleNode f`. They are stated for
`C.bubbleNodeMarking f`, since `simp` reduces `(C.bubbleNode f).marking` to it. None of them is
`@[simp]`: `simp` proves them from `Marking.specialPoint_inl`, `Marking.specialPoint_inr` and the
lemmas on the flag points and marks of `C.bubbleNode f`. -/

variable (f) in
/-- The branch of `C.bubbleNode f` that lies on the branch `p` of `C` and starts where `p` starts
has its special point on the component `some` of that of `p`. -/
theorem fst_specialPoint_bubbleNodeMarking_inl_bubbleNodeDartEquiv_symm_inl (p : C.Flag × Bool) :
    ((C.bubbleNodeMarking f).specialPoint (.inl ((C.bubbleNodeDartEquiv f).symm (.inl p)))).1 =
      some (C.marking.specialPoint (.inl p)).1 :=
  (congrArg Sigma.fst ((Marking.specialPoint_inl _ _).trans
    (flagPoint_bubbleNodeDartEquiv_symm_inl f p))).trans
    (by rw [Marking.specialPoint_inl, toOptionSigma_fst])

variable (f) in
/-- The mark `some l` of `C.bubbleNode f` lies on the component `some` of the mark `l` of `C`. -/
theorem fst_specialPoint_bubbleNodeMarking_inr_some (l : L) :
    ((C.bubbleNodeMarking f).specialPoint (.inr (some l))).1 =
      some (C.marking.specialPoint (.inr l)).1 := by
  rw [Marking.specialPoint_inr, Marking.specialPoint_inr, bubbleNodeMarking_point_some,
    toOptionSigma_fst]

variable (C f) in
/-- The branch `(some f, true)` of `C.bubbleNode f` has its special point on the new sphere. -/
theorem fst_specialPoint_bubbleNodeMarking_inl_some_self_true :
    ((C.bubbleNodeMarking f).specialPoint (.inl (some f, true))).1 = none := by
  rw [Marking.specialPoint_inl, flagPoint_true, sndPoint_bubbleNodeData_some_self]

variable (C f) in
/-- The branch `(none, false)` of `C.bubbleNode f` has its special point on the new sphere. -/
theorem fst_specialPoint_bubbleNodeMarking_inl_none_false :
    ((C.bubbleNodeMarking f).specialPoint (.inl (none, false))).1 = none := by
  rw [Marking.specialPoint_inl, flagPoint_false, fstPoint_bubbleNodeData_none]

variable (C f) in
/-- The new mark `none` of `C.bubbleNode f` lies on the new sphere. -/
theorem fst_specialPoint_bubbleNodeMarking_inr_none :
    ((C.bubbleNodeMarking f).specialPoint (.inr none)).1 = none := by
  rw [Marking.specialPoint_inr, bubbleNodeMarking_point_none]

/-- **Crossings between old components.** A branch `p` of `C` is crossed from `u` to `w` exactly
when the branch of `C.bubbleNode f` that lies on it and starts where it starts is crossed from
`some u` to `some w`. -/
theorem crosses_bubbleNodeData_some_some_iff {u w : C.V} {p : (serreGraph C.data).E} :
    (serreGraph (C.bubbleNodeData f)).Crosses (some u) (some w)
        ((C.bubbleNodeDartEquiv f).symm (.inl p)) ↔ (serreGraph C.data).Crosses u w p := by
  rw [crosses_serreGraph_bubbleNodeData_iff, Equiv.apply_symm_apply]
  exact C.isTree.isAcyclic.crosses_subdivide_some_some_iff _

/-- **Crossings from an old component to the new sphere.** The branch of `C.bubbleNode f` that
lies on the branch `p` of `C` and starts where `p` starts is crossed from `some u` to the new
sphere exactly when `p` is crossed from `u` to one of the two components joined by `f`. -/
theorem crosses_bubbleNodeData_some_none_iff {u : C.V} {p : (serreGraph C.data).E} :
    (serreGraph (C.bubbleNodeData f)).Crosses (some u) none
        ((C.bubbleNodeDartEquiv f).symm (.inl p)) ↔
      (serreGraph C.data).Crosses u (C.data.fst f) p ∨
        (serreGraph C.data).Crosses u (C.data.snd f) p := by
  refine crosses_serreGraph_bubbleNodeData_iff.trans ?_
  rw [Equiv.apply_symm_apply]
  exact (C.isTree.isAcyclic.crosses_subdivide_some_none_iff (f, false)).trans
    (by rw [serreGraph_src_false, serreGraph_tgt_false])

/-- **Crossings from the new sphere toward `C.data.fst f`.** The branch `(some f, true)`, from the
new sphere to `C.data.fst f`, is crossed from the new sphere to `some w` exactly when the branch
`(f, true)` of `C` is crossed from `C.data.snd f` to `w`. -/
theorem crosses_bubbleNodeData_none_some_some_self_true_iff {w : C.V} :
    (serreGraph (C.bubbleNodeData f)).Crosses none (some w) (some f, true) ↔
      (serreGraph C.data).Crosses (C.data.snd f) w (f, true) := by
  have ho : (serreGraph C.data).subdivideOrigin (f, false) (.inr false) = (f, true) :=
    (SerreGraph.subdivideOrigin_inr _ false).trans (serreGraph_rev _)
  refine crosses_serreGraph_bubbleNodeData_iff.trans ?_
  rw [bubbleNodeDartEquiv_some_self_true]
  have h := C.isTree.isAcyclic.crosses_subdivide_none_some_iff (Γ := serreGraph C.data)
    (f, false) (w := w) false
  rwa [ho, serreGraph_src_true] at h

/-- **Crossings from the new sphere toward `C.data.snd f`.** The branch `(none, false)`, from the
new sphere to `C.data.snd f`, is crossed from the new sphere to `some w` exactly when the branch
`(f, false)` of `C` is crossed from `C.data.fst f` to `w`. -/
theorem crosses_bubbleNodeData_none_some_none_false_iff {w : C.V} :
    (serreGraph (C.bubbleNodeData f)).Crosses none (some w) (none, false) ↔
      (serreGraph C.data).Crosses (C.data.fst f) w (f, false) := by
  have ho : (serreGraph C.data).subdivideOrigin (f, false) (.inr true) = (f, false) :=
    SerreGraph.subdivideOrigin_inr _ true
  refine crosses_serreGraph_bubbleNodeData_iff.trans ?_
  rw [bubbleNodeDartEquiv_none_false]
  have h := C.isTree.isAcyclic.crosses_subdivide_none_some_iff (Γ := serreGraph C.data)
    (f, false) (w := w) true
  rwa [ho, serreGraph_src_false] at h

variable (f)

/-- **Flag points between old components do not change.** The flag point on `some u` toward
`some w` in `C.bubbleNode f` is the flag point on `u` toward `w` in `C`. -/
@[simp]
theorem flagPointToward_bubbleNode_some_some (u w : C.V) :
    (C.bubbleNode f).flagPointToward (some u) (some w) = C.flagPointToward u w := by
  obtain rfl | huw := eq_or_ne u w
  · rw [flagPointToward_self, flagPointToward_self]
  refine (flagPointToward_eq_apply_flagPointToward (C' := C.bubbleNode f) huw
    (fun e ↦ (C.bubbleNodeDartEquiv f).symm (.inl e)) id (fun e hs _ ↦ ?_)
    (fun _ _ he ↦ crosses_bubbleNodeData_some_some_iff.2 he) (fun e _ _ ↦ ?_))
  · rw [bubbleNode_data, src_bubbleNodeDartEquiv_symm_inl]
    exact congrArg some ((serreGraph_src e).symm.trans hs)
  · rw [bubbleNode_data, flagPoint_bubbleNodeDartEquiv_symm_inl, toOptionSigma_snd, id_eq]

/-- **Projections onto old components do not change.** The projection of the mark `some j` onto
`some v` in `C.bubbleNode f` is the projection of the mark `j` onto `v` in `C`. -/
@[simp]
theorem pointToward_bubbleNode_some_some (v : C.V) (j : L) :
    (C.bubbleNode f).pointToward (some v) (some j) = C.pointToward v j := by
  have hj : (C.bubbleNode f).marking.point (some j) = C.toOptionSigma (C.marking.point j) := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_some]
  by_cases hv : (C.marking.point j).1 = v
  · rw [pointToward_of_fst_eq hv, pointToward_of_fst_eq (by rw [hj, toOptionSigma_fst, hv]), hj,
      toOptionSigma_snd]
  · rw [pointToward_of_fst_ne hv, pointToward_of_fst_ne (by rwa [hj, toOptionSigma_fst, Ne,
      Option.some_inj]), hj, toOptionSigma_fst, flagPointToward_bubbleNode_some_some]

/-- **Three marks seen apart on an old component keep being seen apart with the new sphere.** If
the marks of the labels `t 0`, `t 1`, `t 2` project onto the component `v` at pairwise distinct
points, so do the first three marks of the quadruple `t.snocNone` onto `some v` in
`C.bubbleNode f`. -/
theorem pairwise_ne_pointToward_bubbleNode_snocNone {v : C.V} {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k)) :
    (C.bubbleNode f).pointToward (some v) (t.snocNone 0) ≠
        (C.bubbleNode f).pointToward (some v) (t.snocNone 1) ∧
      (C.bubbleNode f).pointToward (some v) (t.snocNone 0) ≠
        (C.bubbleNode f).pointToward (some v) (t.snocNone 2) ∧
      (C.bubbleNode f).pointToward (some v) (t.snocNone 1) ≠
        (C.bubbleNode f).pointToward (some v) (t.snocNone 2) := by
  simpa only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
    Function.Embedding.snocNone_two, pointToward_bubbleNode_some_some] using
    Fin.injective_three_iff.1 ht

/-- The mark `none` of `C.bubbleNode f` lies on the new sphere, so it projects onto `some v` at
the flag point toward the new sphere. -/
theorem pointToward_bubbleNode_some_none_eq (v : C.V) :
    (C.bubbleNode f).pointToward (some v) none = (C.bubbleNode f).flagPointToward (some v) none :=
  pointToward_of_fst_ne (C := C.bubbleNode f) (by
    rw [bubbleNode_marking, bubbleNodeMarking_point_none]
    exact (Option.some_ne_none v).symm)

/-- **The new mark projects onto `C.data.fst f` at the point of `f`.** -/
@[simp]
theorem pointToward_bubbleNode_some_fst_none :
    (C.bubbleNode f).pointToward (some (C.data.fst f)) none = (fstPoint C.data f).2 := by
  -- The branch `(some f, false)` runs from `some (C.data.fst f)` to the new sphere.
  have h := (C.bubbleNode f).flagPointToward_src_tgt (some f, false)
  rw [bubbleNode_data, serreGraph_src_bubbleNodeData_some_self_false,
    serreGraph_tgt_bubbleNodeData_some_self_false] at h
  rw [pointToward_bubbleNode_some_none_eq, h, flagPoint_false,
    fstPoint_bubbleNodeData_some, toOptionSigma_snd]

/-- **The new mark projects onto `C.data.snd f` at the point of `f`.** -/
@[simp]
theorem pointToward_bubbleNode_some_snd_none :
    (C.bubbleNode f).pointToward (some (C.data.snd f)) none = (sndPoint C.data f).2 := by
  -- The branch `(none, true)` runs from `some (C.data.snd f)` to the new sphere.
  have h := (C.bubbleNode f).flagPointToward_src_tgt (none, true)
  rw [bubbleNode_data, serreGraph_src_bubbleNodeData_none_true,
    serreGraph_tgt_bubbleNodeData_none_true] at h
  rw [pointToward_bubbleNode_some_none_eq, h, flagPoint_true,
    sndPoint_bubbleNodeData_none, toOptionSigma_snd]

variable {f} in
/-- **The new mark projects onto another old component toward the node.** On a component `v` of
`C` other than `C.data.fst f`, the mark `none` of `C.bubbleNode f` projects to the flag point
on `v` toward `C.data.fst f`. For `v = C.data.snd f` this is the point of `f` on `v`, as in
`pointToward_bubbleNode_some_snd_none`; for `v` other than `C.data.snd f` too, it is also the
flag point on `v` toward `C.data.snd f` (`flagPointToward_data_snd_of_ne`). -/
theorem pointToward_bubbleNode_some_none_of_ne {v : C.V} (hfst : v ≠ C.data.fst f) :
    (C.bubbleNode f).pointToward (some v) none = C.flagPointToward v (C.data.fst f) := by
  have h := flagPointToward_data_snd_of_ne (C := C.bubbleNode f) (f := some f) (v := some v)
    (by rw [bubbleNode_data, bubbleNodeData_fst_some]; exact Option.some_injective _ |>.ne hfst)
    (by rw [bubbleNode_data, bubbleNodeData_snd_some_self]; exact Option.some_ne_none v)
  rw [bubbleNode_data, bubbleNodeData_fst_some, bubbleNodeData_snd_some_self,
    flagPointToward_bubbleNode_some_some] at h
  rw [pointToward_bubbleNode_some_none_eq]; exact h

variable {f} in
/-- **The new mark projects onto another old component toward the second end of the node.** On
a component `v` of `C` other than `C.data.snd f`, the mark `none` of `C.bubbleNode f` projects to
the flag point on `v` toward `C.data.snd f`. -/
theorem pointToward_bubbleNode_some_none_of_ne_snd {v : C.V} (hsnd : v ≠ C.data.snd f) :
    (C.bubbleNode f).pointToward (some v) none = C.flagPointToward v (C.data.snd f) := by
  obtain rfl | hfst := eq_or_ne v (C.data.fst f)
  · rw [pointToward_bubbleNode_some_fst_none, flagPointToward_data_fst_data_snd]
  · rw [pointToward_bubbleNode_some_none_of_ne hfst, flagPointToward_data_snd_of_ne hfst hsnd]

/-- **The new mark projects onto the new sphere at `1`.** -/
@[simp]
theorem pointToward_bubbleNode_none_none :
    (C.bubbleNode f).pointToward none none = ((1 : ℂ) : OnePoint ℂ) := by
  rw [pointToward_of_fst_eq (C := C.bubbleNode f) (by
    rw [bubbleNode_marking, bubbleNodeMarking_point_none]), bubbleNode_marking,
    bubbleNodeMarking_point_none]

/-- An old mark `some j` of `C.bubbleNode f` projects onto the new sphere at the flag point toward
the component of `j`. -/
theorem pointToward_bubbleNode_none_some_eq (j : L) :
    (C.bubbleNode f).pointToward none (some j) =
      (C.bubbleNode f).flagPointToward none (some (C.marking.point j).1) := by
  have hj : (C.bubbleNode f).marking.point (some j) = C.toOptionSigma (C.marking.point j) := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_some]
  rw [pointToward_of_fst_ne (C := C.bubbleNode f) (by
    rw [hj, toOptionSigma_fst]
    exact Option.some_ne_none _), hj, toOptionSigma_fst]

variable {f} in
/-- **Marks on the side of `C.data.fst f` project onto the new sphere at `0`.** If the path in
the tree from `C.data.snd f` to the component of the mark of `j` starts with the branch `(f, true)`
of `C`, the mark `some j` of `C.bubbleNode f` projects onto the new sphere at `0`. -/
theorem pointToward_bubbleNode_none_some_of_crosses_true {j : L}
    (h : (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point j).1 (f, true)) :
    (C.bubbleNode f).pointToward none (some j) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [pointToward_bubbleNode_none_some_eq, flagPointToward_eq_flagPoint
    (serreGraph_src_bubbleNodeData_some_self_true C f)
    (crosses_bubbleNodeData_none_some_some_self_true_iff.2 h), flagPoint_true, bubbleNode_data,
    sndPoint_bubbleNodeData_some_self]

variable {f} in
/-- **Marks on the side of `C.data.snd f` project onto the new sphere at `∞`.** If the path in
the tree from `C.data.fst f` to the component of the mark of `j` starts with the branch
`(f, false)` of `C`, the mark `some j` of `C.bubbleNode f` projects onto the new sphere at `∞`. -/
theorem pointToward_bubbleNode_none_some_of_crosses_false {j : L}
    (h : (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point j).1 (f, false)) :
    (C.bubbleNode f).pointToward none (some j) = OnePoint.infty := by
  rw [pointToward_bubbleNode_none_some_eq, flagPointToward_eq_flagPoint
    (serreGraph_src_bubbleNodeData_none_false C f)
    (crosses_bubbleNodeData_none_some_none_false_iff.2 h), flagPoint_false, bubbleNode_data,
    fstPoint_bubbleNodeData_none]

open Classical in
/-- **The projections of the old marks onto the new sphere.** In `C.bubbleNode f`, the mark
`some j` projects onto the new sphere at `0` when the mark of `j` projects onto `C.data.snd f` at
the point of `f` there, and at `∞` otherwise. -/
theorem pointToward_bubbleNode_none_some (j : L) :
    (C.bubbleNode f).pointToward none (some j) =
      if C.pointToward (C.data.snd f) j = (sndPoint C.data f).2 then ((0 : ℂ) : OnePoint ℂ)
      else OnePoint.infty := by
  split_ifs with h
  · refine pointToward_bubbleNode_none_some_of_crosses_true ?_
    exact (pointToward_data_snd_eq_sndPoint_iff f j).1 h
  · refine pointToward_bubbleNode_none_some_of_crosses_false
      ((pointToward_data_fst_eq_fstPoint_iff f j).1 ?_)
    exact pointToward_data_fst_eq_fstPoint_of_ne h

/-- **The old marks project onto the new sphere at `0` or `∞`.** -/
theorem pointToward_bubbleNode_none_some_eq_zero_or_eq_infty (j : L) :
    (C.bubbleNode f).pointToward none (some j) = ((0 : ℂ) : OnePoint ℂ) ∨
      (C.bubbleNode f).pointToward none (some j) = OnePoint.infty := by
  classical
  rw [pointToward_bubbleNode_none_some]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- **On a stable tree, each side of a node holds two marks.** If `C` is stable, two distinct old
marks of `C.bubbleNode f` project onto the new sphere at `0`, and two distinct old marks project
onto it at `∞`. -/
theorem exists_ne_pointToward_bubbleNode_none_some [Fintype L] (hC : C.IsStable) :
    (∃ i j, i ≠ j ∧ (C.bubbleNode f).pointToward none (some i) = ((0 : ℂ) : OnePoint ℂ) ∧
        (C.bubbleNode f).pointToward none (some j) = ((0 : ℂ) : OnePoint ℂ)) ∧
      ∃ i j, i ≠ j ∧ (C.bubbleNode f).pointToward none (some i) = OnePoint.infty ∧
        (C.bubbleNode f).pointToward none (some j) = OnePoint.infty := by
  constructor
  · obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, true)
    rw [serreGraph_src_true] at hi hj
    exact ⟨i, j, hij, pointToward_bubbleNode_none_some_of_crosses_true hi,
      pointToward_bubbleNode_none_some_of_crosses_true hj⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, false)
    rw [serreGraph_src_false] at hi hj
    exact ⟨i, j, hij, pointToward_bubbleNode_none_some_of_crosses_false hi,
      pointToward_bubbleNode_none_some_of_crosses_false hj⟩

/-- **On the new sphere, the new mark projects apart from every old mark**: at `1`, while the old
marks project at `0` or `∞`. -/
theorem pointToward_bubbleNode_none_none_ne_none_some (j : L) :
    (C.bubbleNode f).pointToward none none ≠ (C.bubbleNode f).pointToward none (some j) := by
  rw [pointToward_bubbleNode_none_none]
  rcases pointToward_bubbleNode_none_some_eq_zero_or_eq_infty f j with h | h <;> rw [h]
  · exact fun h ↦ one_ne_zero (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty 1

/-- **Inserting a new sphere at a node keeps the cross ratios** of the old marks: for a quadruple
`q` of distinct labels of `C`, the cross ratio of the quadruple of marks `some (q k)` of
`C.bubbleNode f` is the cross ratio of `q` in `C`. -/
@[simp]
theorem crossRatios_bubbleNode_trans_some (q : Fin 4 ↪ L) :
    (C.bubbleNode f).crossRatios (q.trans Function.Embedding.some) = C.crossRatios q :=
  C.crossRatios_eq_of_pointToward_eq (C' := C.bubbleNode f) some fun v k ↦ by
    rw [Function.Embedding.trans_apply, Function.Embedding.some_apply,
      pointToward_bubbleNode_some_some]

end PointToward

end TreeCurve

end SymplecticGeometry.StableCurve

end
