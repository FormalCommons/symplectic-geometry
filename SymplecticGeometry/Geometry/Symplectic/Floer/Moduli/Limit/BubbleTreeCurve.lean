/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The tree of spheres of a family of bubble-tree levels

A finite rooted tree of levels, given by a parent map `parent : ι → Option ι` whose only level
without a parent is `root` and whose relation "`i` is a child of `j`" is well founded, together
with the point `w i ∈ ℝ × ℝ` of its parent's plane at which each level is found, distinct for
distinct children of one level, defines a tree of spheres with one mark,
`SymplecticGeometry.Floer.bubbleTreeCurve`. Its components are the levels, each a copy of the
Riemann sphere `OnePoint ℂ`, the plane of a level being read in `ℂ` through
`Complex.equivRealProdCLM`; its nodes are the levels other than the root, the node of `i` gluing
the point `∞` of the sphere of `i` to the point `w i` of the sphere of its parent; and its mark,
labelled `none`, is the point `∞` of the root's sphere. This is how the spheres of the levels of
a bubble tree hang together in a limit of pseudoholomorphic curves: each child level is attached
at its point at infinity to its bubbling point on its parent.

Its Serre graph is a tree: it is connected, since every level is joined to the root by the chain
of its ancestors (`TauCeti.exists_isAncestor_parent_eq_none`,
`TauCeti.IsAncestor.nonempty_path`), and it has one node fewer than components, so
`TauCeti.NodalGluing.isTree_serreGraph_of_natCard_add_one` applies.

The library's families of levels `TauCeti.SmoothTwoForm.BubbleTreeLevels` give such data, so
each has its tree of spheres, `TauCeti.SmoothTwoForm.BubbleTreeLevels.treeCurve`, with one sphere
for each level.

## Main definitions

* `SymplecticGeometry.Floer.bubbleTreeData`: the nodes of the tree of spheres of a rooted tree of
  levels with bubbling points.
* `SymplecticGeometry.Floer.bubbleTreeCurve`: that tree of spheres, with its mark at `∞` of the
  root's sphere.
* `SymplecticGeometry.Floer.bubbleTreeLift`: the map on that tree of spheres given by maps on the
  spheres of the levels that agree at the nodes.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.treeCurve`: the tree of spheres of a family of
  bubble-tree levels.

## Main results

* `SymplecticGeometry.Floer.bubbleTreeData_fst_eq_iff`,
  `SymplecticGeometry.Floer.bubbleTreeData_fstPt`, `SymplecticGeometry.Floer.bubbleTreeData_snd`,
  `SymplecticGeometry.Floer.bubbleTreeData_sndPt`: the node of a level `i` with parent `j`
  joins the point `w i` of the sphere of `j` to the point `∞` of the sphere of `i`.
* `SymplecticGeometry.Floer.notMem_flagPointSet_bubbleTreeData`: the point `∞` of the root's
  sphere is not a node point.
* `SymplecticGeometry.Floer.isTree_serreGraph_bubbleTreeData`: the components and nodes form a
  tree.
* `SymplecticGeometry.Floer.bubbleTreeLift_mk`,
  `SymplecticGeometry.Floer.continuous_bubbleTreeLift`: that map reads as the given map on the
  sphere of each level, and is continuous when they are.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer

variable {ι : Type} (root : ι) (parent : ι → Option ι) (w : ι → ℝ × ℝ)
  (hroot : ∀ i, parent i = none ↔ i = root)

/-- **The nodes of the tree of spheres of a rooted tree of levels.** The components are the
levels, each a copy of `OnePoint ℂ`, and there is one node for each level `i` other than the
root: it glues the point `w i`, read in `ℂ` through `Complex.equivRealProdCLM`, of the sphere of
the parent of `i` (its first point) to the point `∞` of the sphere of `i` (its second point).
The flag points are distinct since distinct children of a level have distinct points `w`. -/
def bubbleTreeData (hw : ∀ j, InjOn w {i | parent i = some j}) :
    FlagPairData ι {i // i ≠ root} (fun _ ↦ OnePoint ℂ) where
  fst f := (parent f.val).get (Option.isSome_iff_ne_none.2 (mt (hroot f.val).1 f.property))
  snd f := f.val
  fstPt f := (equivRealProdCLM.symm (w f.val) : ℂ)
  sndPt _ := ∞
  flagPointOf_injective' := by
    rintro ⟨f, _ | _⟩ ⟨g, _ | _⟩ h <;>
      simp only [flagPointOf_false, flagPointOf_true, Sigma.mk.injEq, heq_eq_eq] at h
    · obtain ⟨hfg, hwfg⟩ := h
      have hf := (Option.some_get (Option.isSome_iff_ne_none.2 (mt (hroot _).1 f.property))).symm
      have hg := (Option.some_get (Option.isSome_iff_ne_none.2 (mt (hroot _).1 g.property))).symm
      rw [← hfg] at hg
      rw [Subtype.ext (hw _ hf hg (equivRealProdCLM.symm.injective (OnePoint.coe_injective hwfg)))]
    · exact absurd h.2 (OnePoint.coe_ne_infty _)
    · exact absurd h.2.symm (OnePoint.coe_ne_infty _)
    · rw [Subtype.ext h.1]

variable {root parent w hroot} {hw : ∀ j, InjOn w {i | parent i = some j}}

/-- The first component of the node of a level is `j` exactly when `j` is the parent of that
level. -/
theorem bubbleTreeData_fst_eq_iff {f : {i // i ≠ root}} {j : ι} :
    (bubbleTreeData root parent w hroot hw).fst f = j ↔ parent f.val = some j := by
  rw [← Option.some_inj]
  exact Eq.congr_left (Option.some_get _)

/-- The second component of the node of a level is that level. -/
@[simp]
theorem bubbleTreeData_snd (f : {i // i ≠ root}) :
    (bubbleTreeData root parent w hroot hw).snd f = f.val :=
  (rfl)

/-- The node of a level `i` sits at the point `w i` of the sphere of its parent. -/
@[simp]
theorem bubbleTreeData_fstPt (f : {i // i ≠ root}) :
    (bubbleTreeData root parent w hroot hw).fstPt f = (equivRealProdCLM.symm (w f.val) : ℂ) :=
  (rfl)

/-- The node of a level sits at the point `∞` of the sphere of that level. -/
@[simp]
theorem bubbleTreeData_sndPt (f : {i // i ≠ root}) :
    (bubbleTreeData root parent w hroot hw).sndPt f = ∞ :=
  (rfl)

/-- **The point `∞` of the root's sphere is not a node point.** -/
theorem notMem_flagPointSet_bubbleTreeData :
    (⟨root, ∞⟩ : Σ _ : ι, OnePoint ℂ) ∉ flagPointSet (bubbleTreeData root parent w hroot hw) := by
  rw [mem_flagPointSet]
  rintro ⟨f, h | h⟩
  · rw [fstPoint_def, Sigma.mk.injEq, bubbleTreeData_fstPt, heq_eq_eq] at h
    exact OnePoint.coe_ne_infty _ h.2.symm
  · rw [sndPoint_def, Sigma.mk.injEq, bubbleTreeData_snd] at h
    exact f.property h.1.symm

/-- **The components and nodes of the tree of spheres of a rooted tree of levels form a tree**,
when the relation "`i` is a child of `j`" is well founded and `ι` is finite. Every level is
joined to the root by the chain of its ancestors, so the Serre graph is connected, and there is
one node fewer than levels. -/
theorem isTree_serreGraph_bubbleTreeData [Finite ι]
    (hwf : WellFounded fun i j ↦ parent i = some j) :
    (serreGraph (bubbleTreeData root parent w hroot hw)).IsTree := by
  set d := bubbleTreeData root parent w hroot hw
  -- Every level is reached from the root along the darts from a parent to a child.
  have hpath (i : ι) : Nonempty ((serreGraph d).Path root i) := by
    obtain ⟨r, hr, hri⟩ := exists_isAncestor_parent_eq_none hwf i
    rw [(hroot r).1 hr] at hri
    refine hri.nonempty_path fun a b hab ↦ ?_
    have hb : b ≠ root := fun h ↦ by simp [h, (hroot root).2 rfl] at hab
    refine ⟨⟨(⟨b, hb⟩, false), ?_, ?_⟩⟩
    · rw [serreGraph_src_false]
      exact bubbleTreeData_fst_eq_iff.2 hab
    · rw [serreGraph_tgt_false]
      exact bubbleTreeData_snd _
  have hconn : (serreGraph d).Connected :=
    (serreGraph d).connected_iff.2
      ⟨⟨root⟩, (serreGraph d).preconnected_of_forall_nonempty_path root hpath⟩
  have := connectedSpace_gluedCurve_of_connected hconn
  have := Fintype.ofFinite ι
  classical
  refine isTree_serreGraph_of_natCard_add_one ?_
  have hcard : Fintype.card {i // i ≠ root} = Fintype.card ι - 1 := by simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
  have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨root⟩
  omega

section bubbleTreeLift

variable {M : Type*}

/-- **A map on the tree of spheres of a rooted tree of levels**, given one map `u a` on the
sphere of each level `a`, such that the sphere of each child takes at `∞` the value of its
parent's sphere at the point `w` of the child: the map `u a` on the component of `a`
(`bubbleTreeLift_mk`). It descends from the disjoint union of the spheres through
`TauCeti.NodalGluing.GluedCurve.lift`, since the maps agree at the two points of every node. -/
def bubbleTreeLift (u : ι → OnePoint ℂ → M)
    (hu : ∀ {a b}, parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (w a) : ℂ)) :
    GluedCurve (bubbleTreeData root parent w hroot hw) → M :=
  GluedCurve.lift _ (fun y ↦ u y.1 y.2) fun f ↦ by
    simp only [fstPoint_def, sndPoint_def, bubbleTreeData_fstPt, bubbleTreeData_snd,
      bubbleTreeData_sndPt]
    exact (hu (bubbleTreeData_fst_eq_iff.1 rfl)).symm

theorem bubbleTreeLift_def (u : ι → OnePoint ℂ → M)
    (hu : ∀ {a b}, parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (w a) : ℂ)) :
    bubbleTreeLift (root := root) (hroot := hroot) (hw := hw) u hu =
      GluedCurve.lift _ (fun y ↦ u y.1 y.2) fun f ↦ by
        simp only [fstPoint_def, sndPoint_def, bubbleTreeData_fstPt, bubbleTreeData_snd,
          bubbleTreeData_sndPt]
        exact (hu (bubbleTreeData_fst_eq_iff.1 rfl)).symm :=
  (rfl)

/-- **The map on a tree of spheres reads as `u a` on the sphere of the level `a`.** -/
@[simp]
theorem bubbleTreeLift_mk (u : ι → OnePoint ℂ → M)
    (hu : ∀ {a b}, parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (w a) : ℂ)) (a : ι)
    (z : OnePoint ℂ) :
    bubbleTreeLift (root := root) (hroot := hroot) (hw := hw) u hu (Quotient.mk _ ⟨a, z⟩) =
      u a z :=
  GluedCurve.lift_mk _ _ _ _

/-- **The map on a tree of spheres is continuous** when every `u a` is. -/
theorem continuous_bubbleTreeLift [TopologicalSpace M] {u : ι → OnePoint ℂ → M}
    (hu : ∀ {a b}, parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (w a) : ℂ))
    (hc : ∀ a, Continuous (u a)) :
    Continuous (bubbleTreeLift (root := root) (hroot := hroot) (hw := hw) u hu) :=
  GluedCurve.continuous_lift _ _ _ (continuous_sigma hc)

end bubbleTreeLift

variable (root parent w hroot) (hw : ∀ j, InjOn w {i | parent i = some j})

/-- **The tree of spheres of a rooted tree of levels.** For a finite type `ι` of levels with a
parent map whose only level without a parent is `root`, under which the relation "`i` is a child
of `j`" is well founded, and points `w i ∈ ℝ × ℝ`, distinct for distinct children of one level:
the tree of spheres with one sphere for each level, in which the sphere of each level `i` other
than the root is glued by its point `∞` to the point `w i` of the sphere of its parent
(`bubbleTreeData`), with one mark, labelled `none`, at the point `∞` of the root's sphere.

It is reducible, as `StableCurve.TreeCurve.clutch` is, so that its components are seen to be the
levels `ι` and its nodes the levels other than the root. -/
abbrev bubbleTreeCurve [Fintype ι] [DecidableEq ι]
    (hwf : WellFounded fun i j ↦ parent i = some j) : StableCurve.TreeCurve (Option Empty) where
  V := ι
  Flag := {i // i ≠ root}
  data := bubbleTreeData root parent w hroot hw
  marking :=
    { point := fun _ ↦ ⟨root, ∞⟩
      point_injective := fun a b _ ↦ Subsingleton.elim a b
      point_notMem_flagPointSet := fun _ ↦ notMem_flagPointSet_bubbleTreeData }
  isTree := isTree_serreGraph_bubbleTreeData hwf

/-- The mark of the tree of spheres of a rooted tree of levels is the point `∞` of the root's
sphere. -/
theorem marking_point_bubbleTreeCurve [Fintype ι] [DecidableEq ι]
    (hwf : WellFounded fun i j ↦ parent i = some j) (l : Option Empty) :
    (bubbleTreeCurve root parent w hroot hw hwf).marking.point l = ⟨root, ∞⟩ :=
  (rfl)

end SymplecticGeometry.Floer

namespace TauCeti.SmoothTwoForm.BubbleTreeLevels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}
  (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The tree of spheres of a family of bubble-tree levels.** It has one sphere for each level
of `L`, the sphere of each level `i` other than the root being glued by its point `∞` to the
point `L.w i` of the sphere of its parent, at which `i` is found, and one mark, labelled `none`,
at the point `∞` of the sphere of `L.root`. It is `SymplecticGeometry.Floer.bubbleTreeCurve` for
the root, the parent map and the points `L.w` of `L`, and reducible as that is. -/
abbrev treeCurve : SymplecticGeometry.StableCurve.TreeCurve (Option Empty) :=
  letI := Classical.decEq L.ι
  SymplecticGeometry.Floer.bubbleTreeCurve L.root L.parent L.w L.parent_eq_none_iff
    (fun j ↦ (L.bijOn_w j).injOn) L.wellFounded_parent

end TauCeti.SmoothTwoForm.BubbleTreeLevels

end
