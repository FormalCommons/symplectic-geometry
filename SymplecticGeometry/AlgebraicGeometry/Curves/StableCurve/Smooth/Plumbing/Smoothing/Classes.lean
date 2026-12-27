/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Collapse
public import TauCeti.Combinatorics.Graph.Serre.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Collapse

/-!
# The components and nodes of a partly smoothed tree of spheres

Smoothing a tree of spheres `C : TreeCurve L` at a set `S : Set C.Flag` of its nodes merges the
components that the nodes of `S` join, and keeps the other nodes. This file sets up this
combinatorics, before any coordinates are chosen.

The branches of the nodes of `S`, `TreeCurve.smoothingDarts C S`, form a reversal-closed set of
darts of the Serre graph of `C`, and the components of the smoothed curve are the vertices of Tau
Ceti's collapse of the Serre graph along them, `TreeCurve.SmoothingClass C S`: classes of
components of `C` joined by nodes of `S`. A component `v` lies in the class
`TreeCurve.smoothingClass C S v`, and each class has a chosen base component,
`TreeCurve.smoothingBase C S c`.

The remaining nodes, those outside `S`, join classes: `TreeCurve.smoothingData C S` is the
flag-pair data on the classes whose nodes are the remaining nodes, and whose flag points are the
flag points of `C`, seen as points over the classes of their components. Its Serre graph is the
collapse (`TreeCurve.serreGraphSmoothingDataIso`), so it is a tree, by Tau Ceti's
`TauCeti.SerreGraph.IsTree.collapse` (`TreeCurve.isTree_serreGraph_smoothingData`). This follows
the way `TauCeti.NodalGluing.serreGraphContractBridgeIso` treats the contraction of one bridge.

Two components lie in the same class exactly when every node that the path between them in the
tree crosses is in `S` (`TreeCurve.smoothingClass_eq_iff`). Between the classes of two components,
the path in the tree of classes crosses a branch of a remaining node exactly when the path in `C`
does (`TreeCurve.crosses_serreGraph_smoothingData_iff`): this is
`TauCeti.SerreGraph.IsAcyclic.crosses_collapse_iff`, carried along the isomorphism.

Smoothing no node leaves each component in a class of its own
(`TreeCurve.smoothingClassEquivOfEmpty`), and smoothing every node leaves a single class.

## Main definitions

* `TreeCurve.SmoothingClass`: the components of the curve smoothed at `S`.
* `TreeCurve.smoothingClass`, `TreeCurve.smoothingBase`: the class of a component, and the base
  component of a class.
* `TreeCurve.smoothingData`: the remaining nodes, as flag-pair data on the classes.
* `TreeCurve.serreGraphSmoothingDataIso`: the Serre graph of `smoothingData` is the collapse.

## Main results

* `TreeCurve.isTree_serreGraph_smoothingData`: the classes and the remaining nodes form a tree.
* `TreeCurve.smoothingClass_eq_iff`: two components lie in the same class exactly when every node
  crossed between them is smoothed.
* `TreeCurve.crosses_serreGraph_smoothingData_iff`: the crossings of the remaining nodes.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix D][McDuffSalamon2012]
* J.-P. Serre, *Trees*, Chapter I, §2, for graphs and trees.
* V. Guirardel and G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §1.4.1, for
  collapse maps.
-/

public section

namespace SymplecticGeometry.StableCurve

open TauCeti TauCeti.NodalGluing TauCeti.SerreGraph

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L) (S : Set C.Flag)

/-! ### The classes of components -/

/-- The branches of the nodes of `S`, as darts of the Serre graph of `C`. -/
def smoothingDarts : Set (serreGraph C.data).E := {e | e.1 ∈ S}

variable {C S} in
@[simp]
theorem mem_smoothingDarts {e : (serreGraph C.data).E} : e ∈ C.smoothingDarts S ↔ e.1 ∈ S :=
  Iff.rfl

/-- The branches of the nodes of `S` are closed under reversal. -/
theorem rev_mem_smoothingDarts :
    ∀ e ∈ C.smoothingDarts S, (serreGraph C.data).rev e ∈ C.smoothingDarts S :=
  fun e he ↦ by rwa [mem_smoothingDarts, serreGraph_rev_fst]

/-- **The components of a tree of spheres smoothed at `S`**: the vertices of the collapse of its
Serre graph along the branches of the nodes of `S`, that is, the classes of components joined by
nodes of `S`. -/
abbrev SmoothingClass : Type :=
  ((serreGraph C.data).collapse (C.smoothingDarts S) (C.rev_mem_smoothingDarts S)).V

/-- The class of a component of `C`. -/
def smoothingClass (v : C.V) : C.SmoothingClass S :=
  (serreGraph C.data).collapseVertex _ (C.rev_mem_smoothingDarts S) v

theorem smoothingClass_def (v : C.V) :
    C.smoothingClass S v = (serreGraph C.data).collapseVertex _ (C.rev_mem_smoothingDarts S) v :=
  (rfl)

theorem smoothingClass_surjective : Function.Surjective (C.smoothingClass S) :=
  (serreGraph C.data).collapseVertex_surjective _ _

instance : Finite (C.SmoothingClass S) :=
  Finite.of_surjective _ (C.smoothingClass_surjective S)

noncomputable instance : Fintype (C.SmoothingClass S) :=
  Fintype.ofFinite _

noncomputable instance : DecidableEq (C.SmoothingClass S) :=
  Classical.decEq _

instance : Nonempty (C.SmoothingClass S) :=
  .map (C.smoothingClass S) inferInstance

/-- The base component of a class: a component of `C` that lies in it. -/
noncomputable def smoothingBase (c : C.SmoothingClass S) : C.V :=
  Function.surjInv (C.smoothingClass_surjective S) c

/-- The base component of a class lies in it. -/
@[simp]
theorem smoothingClass_smoothingBase (c : C.SmoothingClass S) :
    C.smoothingClass S (C.smoothingBase S c) = c :=
  Function.surjInv_eq _ c

variable {C S}

/-- **The components of a class.** Two components of `C` lie in the same class exactly when every
node crossed by the path between them in the tree is in `S`. -/
theorem smoothingClass_eq_iff {u w : C.V} :
    C.smoothingClass S u = C.smoothingClass S w ↔
      ∀ e : (serreGraph C.data).E, (serreGraph C.data).Crosses u w e → e.1 ∈ S := by
  obtain ⟨p⟩ := C.isTree.nonempty_path u w
  have hred := Path.isReduced_reduce _ p
  simp only [C.isTree.isAcyclic.crosses_iff_mem_darts hred]
  refine ⟨fun h e he ↦ C.isTree.isAcyclic.mem_of_collapseVertex_eq _ h hred he, fun h ↦ ?_⟩
  exact (collapseVertex_eq_iff _).2 ⟨_, h⟩

/-- The two ends of a node of `S` lie in the same class. -/
theorem smoothingClass_data_fst_eq_snd {f : C.Flag} (hf : f ∈ S) :
    C.smoothingClass S (C.data.fst f) = C.smoothingClass S (C.data.snd f) := by
  rw [← serreGraph_src_false, ← serreGraph_tgt_false]
  exact collapseVertex_src_eq_tgt (C.rev_mem_smoothingDarts S) (e := (f, false))
    (mem_smoothingDarts.2 hf)

/-! ### The remaining nodes -/

variable (C S)

/-- **The remaining nodes of a tree of spheres smoothed at `S`.** The flag-pair data on the
classes whose nodes are the nodes of `C` outside `S`, a remaining node joining the classes of its
two ends. The points over a class `c` are the points of the components of `C` that lie in `c`,
and the flag points of a remaining node are its flag points in `C`. -/
def smoothingData : FlagPairData (C.SmoothingClass S) {f // f ∉ S}
    (fun c ↦ {x : Σ _ : C.V, OnePoint ℂ // C.smoothingClass S x.1 = c}) where
  fst f := C.smoothingClass S (C.data.fst f)
  snd f := C.smoothingClass S (C.data.snd f)
  fstPt f := ⟨⟨C.data.fst f, C.data.fstPt f⟩, rfl⟩
  sndPt f := ⟨⟨C.data.snd f, C.data.sndPt f⟩, rfl⟩
  flagPointOf_injective' := by
    rintro ⟨f, b⟩ ⟨f', b'⟩ h
    have key : ∀ (g : {f // f ∉ S}) (c : Bool), (Sigma.snd (flagPointOf
        (fun f : {f // f ∉ S} ↦ C.smoothingClass S (C.data.fst f))
        (fun f ↦ C.smoothingClass S (C.data.snd f))
        (X := fun c ↦ {x : Σ _ : C.V, OnePoint ℂ // C.smoothingClass S x.1 = c})
        (fun f ↦ ⟨⟨C.data.fst f, C.data.fstPt f⟩, rfl⟩)
        (fun f ↦ ⟨⟨C.data.snd f, C.data.sndPt f⟩, rfl⟩) (g, c))).val =
        flagPoint C.data (g.val, c) := by
      rintro g (_ | _)
      · rw [flagPointOf_false, flagPoint_false, fstPoint_def]
      · rw [flagPointOf_true, flagPoint_true, sndPoint_def]
    have h' := (key f b).symm.trans ((congrArg (fun y ↦ y.2.val) h).trans (key f' b'))
    obtain ⟨hf, rfl⟩ := Prod.ext_iff.1 (flagPoint_injective C.data h')
    exact Prod.ext (Subtype.ext hf) rfl

@[simp]
theorem smoothingData_fst (f : {f // f ∉ S}) :
    (C.smoothingData S).fst f = C.smoothingClass S (C.data.fst f) :=
  (rfl)

@[simp]
theorem smoothingData_snd (f : {f // f ∉ S}) :
    (C.smoothingData S).snd f = C.smoothingClass S (C.data.snd f) :=
  (rfl)

@[simp]
theorem coe_smoothingData_fstPt (f : {f // f ∉ S}) :
    ((C.smoothingData S).fstPt f).val = ⟨C.data.fst f, C.data.fstPt f⟩ :=
  (rfl)

@[simp]
theorem coe_smoothingData_sndPt (f : {f // f ∉ S}) :
    ((C.smoothingData S).sndPt f).val = ⟨C.data.snd f, C.data.sndPt f⟩ :=
  (rfl)

/-- A flag point of a remaining node lies over the class of the component of its flag point
in `C`. -/
@[simp]
theorem fst_flagPoint_smoothingData (f : {f // f ∉ S}) (b : Bool) :
    (flagPoint (C.smoothingData S) (f, b)).1 = C.smoothingClass S (flagPoint C.data (f.val, b)).1 :=
  by cases b <;> simp only [flagPoint_false, flagPoint_true, fstPoint_def, sndPoint_def,
    smoothingData_fst, smoothingData_snd]

/-- A flag point of a remaining node is its flag point in `C`. -/
@[simp]
theorem coe_snd_flagPoint_smoothingData (f : {f // f ∉ S}) (b : Bool) :
    (flagPoint (C.smoothingData S) (f, b)).2.val = flagPoint C.data (f.val, b) := by
  cases b
  · rw [flagPoint_false, flagPoint_false, fstPoint_def, fstPoint_def, coe_smoothingData_fstPt]
  · rw [flagPoint_true, flagPoint_true, sndPoint_def, sndPoint_def, coe_smoothingData_sndPt]

/-- The source of a branch of a remaining node is the class of its source in `C`. -/
theorem serreGraph_smoothingData_src (f : {f // f ∉ S}) (b : Bool) :
    (serreGraph (C.smoothingData S)).src (f, b) =
      C.smoothingClass S ((serreGraph C.data).src (f.val, b)) := by
  rw [serreGraph_src, serreGraph_src, fst_flagPoint_smoothingData]

/-- **The Serre graph of the remaining nodes is the collapse.** The Serre graph of
`smoothingData C S` is the collapse of the Serre graph of `C` along the branches of the nodes of
`S`: the classes are the same, and a branch `(f, b)` of a node `f ∉ S` is the branch
`(⟨f, _⟩, b)`. -/
def serreGraphSmoothingDataIso :
    ((serreGraph C.data).collapse _ (C.rev_mem_smoothingDarts S)).Iso
      (serreGraph (C.smoothingData S)) where
  equivV := Equiv.refl _
  equivE :=
    { toFun e := (⟨e.val.1, fun h ↦ e.property (mem_smoothingDarts.2 h)⟩, e.val.2)
      invFun e := ⟨(e.1.val, e.2), fun h ↦ e.1.property (mem_smoothingDarts.1 h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_src e := ((serreGraph_smoothingData_src C S _ _).trans (C.smoothingClass_def S _)).trans
    (collapse_src _ _ _ e).symm
  map_rev _ := rfl

@[simp]
theorem serreGraphSmoothingDataIso_equivV (c : C.SmoothingClass S) :
    (C.serreGraphSmoothingDataIso S).equivV c = c :=
  (rfl)

@[simp]
theorem serreGraphSmoothingDataIso_equivE
    (e : ((serreGraph C.data).collapse _ (C.rev_mem_smoothingDarts S)).E) :
    (C.serreGraphSmoothingDataIso S).equivE e =
      (⟨e.val.1, fun h ↦ e.property (mem_smoothingDarts.2 h)⟩, e.val.2) :=
  (rfl)

@[simp]
theorem coe_serreGraphSmoothingDataIso_equivE_symm (f : {f // f ∉ S}) (b : Bool) :
    ((C.serreGraphSmoothingDataIso S).equivE.symm (f, b)).val = (f.val, b) :=
  (rfl)

/-- **The classes and the remaining nodes form a tree.** -/
theorem isTree_serreGraph_smoothingData : (serreGraph (C.smoothingData S)).IsTree :=
  (C.serreGraphSmoothingDataIso S).isTree_iff.1 (C.isTree.collapse _ _)

variable {C S}

/-- **The crossings of the remaining nodes.** The path in the tree of classes from the class of
`u` to the class of `w` crosses the branch `(f, b)` of a remaining node exactly when the path in
`C` from `u` to `w` crosses it. -/
theorem crosses_serreGraph_smoothingData_iff {u w : C.V} {f : {f // f ∉ S}} {b : Bool} :
    (serreGraph (C.smoothingData S)).Crosses (C.smoothingClass S u) (C.smoothingClass S w)
        (f, b) ↔ (serreGraph C.data).Crosses u w (f.val, b) := by
  have h := (C.serreGraphSmoothingDataIso S).crosses_equivV_iff
    (a := C.smoothingClass S u) (b := C.smoothingClass S w)
    (e := ⟨(f.val, b), fun h ↦ f.property (mem_smoothingDarts.1 h)⟩)
  exact h.trans C.isTree.isAcyclic.crosses_collapse_iff

/-! ### Smoothing no node and every node -/

/-- Smoothing at a set `S` merges no components exactly when `S` is empty. -/
theorem smoothingClass_injective_iff : Function.Injective (C.smoothingClass S) ↔ S = ∅ := by
  refine (C.isTree.isAcyclic.collapseVertex_injective_iff _ _).trans ?_
  simp only [Set.eq_empty_iff_forall_notMem, mem_smoothingDarts]
  exact ⟨fun h f ↦ h (f, false), fun h e ↦ h e.1⟩

variable (C)

theorem smoothingClass_empty_injective : Function.Injective (C.smoothingClass ∅) :=
  smoothingClass_injective_iff.2 rfl

/-- Smoothing no node leaves each component in a class of its own. -/
noncomputable def smoothingClassEquivOfEmpty : C.V ≃ C.SmoothingClass ∅ :=
  .ofBijective _ ⟨C.smoothingClass_empty_injective, C.smoothingClass_surjective ∅⟩

@[simp]
theorem smoothingClassEquivOfEmpty_apply (v : C.V) :
    C.smoothingClassEquivOfEmpty v = C.smoothingClass ∅ v :=
  (rfl)

@[simp]
theorem smoothingClassEquivOfEmpty_symm_smoothingClass (v : C.V) :
    C.smoothingClassEquivOfEmpty.symm (C.smoothingClass ∅ v) = v :=
  C.smoothingClassEquivOfEmpty.symm_apply_apply v

/-- Smoothing no node, the base component of the class of a component is that component. -/
@[simp]
theorem smoothingBase_smoothingClass_empty (v : C.V) :
    C.smoothingBase ∅ (C.smoothingClass ∅ v) = v :=
  C.smoothingClass_empty_injective (C.smoothingClass_smoothingBase ∅ _)

/-- Smoothing every node leaves a single class. -/
instance : Subsingleton (C.SmoothingClass Set.univ) where
  allEq c c' := by
    obtain ⟨u, rfl⟩ := C.smoothingClass_surjective _ c
    obtain ⟨w, rfl⟩ := C.smoothingClass_surjective _ c'
    exact smoothingClass_eq_iff.2 fun _ _ ↦ Set.mem_univ _

end TreeCurve

end SymplecticGeometry.StableCurve

end
