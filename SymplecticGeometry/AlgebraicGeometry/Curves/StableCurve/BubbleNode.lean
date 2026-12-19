/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Combinatorics.Graph.Serre.Subdivide
import SymplecticGeometry.Combinatorics.Graph.Serre.Subdivide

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

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNodeMarking_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_bubbleNodeMarking_none`: the special
  points of the components.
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
      rfl
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      rfl
    · by_cases hg : g = f
      · subst hg
        simp only [and_self, ↓reduceIte]
        rfl
      · simp only [hg, false_and, ↓reduceIte]
        rfl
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

end TreeCurve

end SymplecticGeometry.StableCurve

end
