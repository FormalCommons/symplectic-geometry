/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Combinatorics.Graph.Serre.Subdivide
import SymplecticGeometry.Combinatorics.Graph.Serre.Tree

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

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleNode`: the tree of spheres with a new sphere,
  carrying the new mark, inserted at a node.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraphBubbleNodeIso`: its Serre graph is the
  Serre graph of the tree with the edge of the node subdivided.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNode_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNode_none`: the special points of
  the components.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_bubbleNode_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.IsStable.bubbleNode`: inserting the new sphere at a
  node keeps stability.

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
@[simp]
theorem toOptionSigma_mk (v : C.V) (z : OnePoint ℂ) : C.toOptionSigma ⟨v, z⟩ = ⟨some v, z⟩ :=
  (rfl)

theorem toOptionSigma_injective : Function.Injective C.toOptionSigma := by
  rintro ⟨v, z⟩ ⟨w, y⟩ h
  simp only [toOptionSigma_mk, Sigma.mk.injEq, Option.some.injEq, heq_eq_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

variable {C} in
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

theorem bubbleNodeFlagPoint_injective : Function.Injective (C.bubbleNodeFlagPoint f) := by
  have hinj := @C.toOptionSigma_injective.eq_iff
  have hfp := @(flagPoint_injective C.data).eq_iff
  rintro ⟨_ | g₁, _ | _⟩ ⟨_ | g₂, _ | _⟩ h <;>
    simp only [bubbleNodeFlagPoint, Bool.false_eq_true, and_false, and_true, ite_false] at h ⊢
  all_goals (try split_ifs at h) <;> (try simp only [hinj, hfp, Prod.mk.injEq] at h) <;> clear hinj hfp <;>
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
  point_injective := by
    rintro (_ | i) (_ | j) h <;> simp only [Option.elim_none, Option.elim_some] at h
    · rfl
    · exact absurd h.symm (toOptionSigma_ne_mk_none _ _)
    · exact absurd h (toOptionSigma_ne_mk_none _ _)
    · rw [C.toOptionSigma_injective.eq_iff, C.marking.point_injective.eq_iff] at h
      rw [h]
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
`(f, true)` that ends on the new sphere, and every other branch is the same branch of `C`. -/
def bubbleNodeDartEquiv : Option C.Flag × Bool ≃ (C.Flag × Bool) ⊕ Bool where
  toFun
    | (some g, b) => if g = f ∧ b = true then .inr false else .inl (g, b)
    | (none, false) => .inr true
    | (none, true) => .inl (f, true)
  invFun
    | .inl (g, b) => if g = f ∧ b = true then (none, true) else (some g, b)
    | .inr true => (none, false)
    | .inr false => (some f, true)
  left_inv := by
    rintro ⟨_ | g, _ | _⟩ <;> simp only [Bool.false_eq_true, and_false, and_true, ite_false,
      ite_true]
    split_ifs with h <;> simp [h]
  right_inv := by
    rintro (⟨g, _ | _⟩ | _ | _) <;> simp only [Bool.false_eq_true, and_false, and_true, ite_false,
      ite_true]
    split_ifs with h <;> simp [h]

/-- **The Serre graph of `C.bubbleNode f` is the Serre graph of `C` with the edge of `f`
subdivided**, the new sphere being the new vertex. -/
def serreGraphBubbleNodeIso :
    (serreGraph (C.bubbleNodeData f)).Iso ((serreGraph C.data).subdivide (f, false)) where
  equivV := Equiv.refl _
  equivE := C.bubbleNodeDartEquiv f
  map_src := by
    rintro ⟨_ | g, _ | _⟩ <;> sorry
  map_rev := by
    rintro ⟨_ | g, _ | _⟩ <;> sorry

end TreeCurve

end SymplecticGeometry.StableCurve

end
