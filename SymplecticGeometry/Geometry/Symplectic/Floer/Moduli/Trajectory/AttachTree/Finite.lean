/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachTree.Basic
public import TauCeti.Logic.Equiv.Sigma

/-!
# Attaching finitely many trees of spheres to a trajectory domain

For a trajectory domain `D`, points `P.point a` (`a : Fin n`) of its components that are pairwise
distinct and neither node points nor marks
(`SymplecticGeometry.Floer.TrajectoryDomain.AttachPoints`), and trees of spheres
`T a : TreeCurve (Option Empty)`, `D.attachTrees P T` is the trajectory domain obtained by gluing
the mark of each `T a` to the point `P.point a`. The classes of these points lie in the punctured
domain (`AttachPoints.mk_point_mem_punctured`).

It is built by gluing `T 0` at `P.point 0` with
`SymplecticGeometry.Floer.TrajectoryDomain.attachTree`, and then the others, by recursion on `n`.
The other points stay pairwise distinct and are still neither node points nor marks of the new
domain (`SymplecticGeometry.Floer.TrajectoryDomain.specialPoints_attachTreeCurve_inl`), which is
what lets the recursion go on (`AttachPoints.tail`). Most lemmas below are proved by the same
induction: in its successor case, the statement for `D` is, by the definitions, the statement for
the domain with `T 0` attached, which the induction hypothesis gives from the lemmas of
`attachTree`.

The API does not mention the order of the gluing:

* the new domain has the cylinders of `D` and as many of them;
* its components are those of `D` and those of the trees, through the equivalence
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesEquiv` with `D.V ⊕ Σ a, (T a).V`; the
  components of the trees are not cylinders, and are attached to the cylinder of their point, at
  that point when the point lies on a cylinder;
* a component of `D` keeps its special points and gains the points of attachment on it, and a
  component of a tree keeps its special points;
* the glued curves of `D` and of each `T a` map into the new glued curve by topological embeddings,
  which send the punctured domain of `D` and the whole glued curve of `T a` into the new punctured
  domain, compatibly with `cylinderPoint` and `spherePoint`;
* the mark of `T a` goes to the image of the class of `P.point a`;
* the images of these maps cover the new glued curve and the new punctured domain;
* the images in the new punctured domain are closed;
* the images of `D` and of `T a` meet only at the image of the class of `P.point a`, and the
  images of two different trees are disjoint.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.AttachPoints`: finitely many distinct points of a
  trajectory domain that are neither node points nor marks.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTrees`: the trajectory domain with a tree of
  spheres glued at each of them.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesEquiv`: its components.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesInlMap`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesInlPunctured`: the glued curve and the
  punctured domain of `D` in those of the new domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesInrMap`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesInrPunctured`: the glued curve of `T a` in
  the glued curve and the punctured domain of the new domain.

## Main results

* `length_attachTrees`, `cylinders_attachTrees`: the cylinders are those of `D`.
* `inl_mem_range_cylinders_attachTrees_iff`, `inr_notMem_range_cylinders_attachTrees`,
  `attachedCylinder_attachTrees_inl`, `attachedCylinder_attachTrees_inr`,
  `attachedIndex_attachTrees_inl`, `attachedIndex_attachTrees_inr`,
  `attachmentPoint_attachTrees_inl`, `attachmentPoint_attachTrees_inr_of_mem_range` and
  `attachmentPoint_attachTrees_inr_of_notMem_range`: where the components are attached.
* `specialPoints_attachTrees_inl`, `specialPoints_attachTrees_inr`: the special points of the
  components.
* `attachTreesInlPunctured_cylinderPoint`, `attachTreesInlPunctured_spherePoint`,
  `attachTreesInrPunctured_mk`: the maps are compatible with `cylinderPoint` and `spherePoint`.
* `attachTreesInrMap_mk_marking_point_none`: the mark of `T a` is glued to `P.point a`.
* `range_attachTreesInlMap_union_iUnion_range_attachTreesInrMap` and
  `range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured`: the covering.
* `attachTreesInlMap_eq_attachTreesInrMap_iff`,
  `range_attachTreesInlMap_inter_range_attachTreesInrMap`,
  `range_attachTreesInlPunctured_inter_range_attachTreesInrPunctured`,
  `disjoint_range_attachTreesInrMap` and `disjoint_range_attachTreesInrPunctured`: where the
  images meet.
* `isClosed_range_attachTreesInlPunctured`, `isClosed_range_attachTreesInrPunctured`: the images
  in the new punctured domain are closed.

All names above are in the namespace `SymplecticGeometry.Floer.TrajectoryDomain`.

## Implementation notes

As in `Trajectory/AttachTree/Basic.lean`, in `simp` normal form a point sent by
`attachTreesInlPunctured` or `attachTreesInrPunctured` and seen in the glued curve is its image
under `attachTreesInlMap` or `attachTreesInrMap`: `coe_attachTreesInlPunctured` and
`coe_attachTreesInrPunctured` are simp lemmas. The simp lemmas
`attachTreesInlMap_mem_punctured_iff` and `attachTreesInrMap_mem_punctured` then say when such an
image lies in the punctured domain of the attached domain. Likewise the simp lemma
`range_attachTreesInrPunctured` turns membership in the range of `attachTreesInrPunctured` into
membership of the underlying point in the range of `attachTreesInrMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

/-! ### The points of attachment -/

/-- **Points at which to attach trees of spheres**: `n` pairwise distinct points of the components
of `D`, none of them a node point or a mark. -/
structure AttachPoints (D : TrajectoryDomain) (n : ℕ) where
  /-- The component and the position of the `a`-th point. -/
  point : Fin n → Σ _ : D.V, OnePoint ℂ
  /-- No point is a node point or a mark. -/
  notMem_specialPoints (a : Fin n) : (point a).2 ∉ D.marking.specialPoints (point a).1
  /-- The points are pairwise distinct. -/
  injective : Function.Injective point

namespace AttachPoints

variable {D : TrajectoryDomain} {n : ℕ}

/-- The class of a point of attachment lies in the punctured domain. -/
theorem mk_point_mem_punctured (P : D.AttachPoints n) (a : Fin n) :
    Quotient.mk _ (P.point a) ∈ D.punctured :=
  D.mk_mem_punctured_of_notMem_specialPoints (P.notMem_specialPoints a)

/-- A point of attachment is not a flag point. -/
theorem point_notMem_flagPointSet (P : D.AttachPoints n) (a : Fin n) :
    P.point a ∉ flagPointSet D.data :=
  fun h ↦ P.notMem_specialPoints a (Marking.mem_specialPoints_iff.2 (.inl h))

/-- **The points of attachment have distinct classes** in the glued curve of `D`. -/
theorem mk_point_injective (P : D.AttachPoints n) :
    Function.Injective fun a ↦ (Quotient.mk _ (P.point a) : GluedCurve D.data) :=
  fun a _ h ↦ P.injective (eq_of_mk_eq_of_notMem_flagPointSet (P.point_notMem_flagPointSet a) h)

/-- **The other points, once the first tree is attached.** After `T` is glued at `P.point 0`, the
points `P.point a.succ`, as points of the components `.inl` of the new domain, are still pairwise
distinct and neither node points nor marks. -/
def tail (P : D.AttachPoints (n + 1)) (T : TreeCurve (Option Empty)) :
    (D.attachTree (P.notMem_specialPoints 0) T).AttachPoints n where
  point a := ⟨.inl (P.point a.succ).1, (P.point a.succ).2⟩
  notMem_specialPoints a := by
    -- The marking of the reducible `attachTree` is that of `attachTreeCurve`; `rw` with
    -- `toTreeCurve_attachTree` would not give a type-correct motive here.
    change _ ∉ (D.attachTreeCurve _ T).marking.specialPoints (.inl _)
    rw [specialPoints_attachTreeCurve_inl]
    rintro (h | h)
    · exact P.notMem_specialPoints _ h
    · exact Fin.succ_ne_zero a (P.injective h)
  injective a b h := by
    simp only [Sigma.mk.injEq, Sum.inl.injEq, heq_eq_eq] at h
    exact Fin.succ_injective _ (P.injective (Sigma.ext h.1 (heq_of_eq h.2)))

@[simp]
theorem point_tail (P : D.AttachPoints (n + 1)) (T : TreeCurve (Option Empty)) (a : Fin n) :
    (P.tail T).point a = ⟨.inl (P.point a.succ).1, (P.point a.succ).2⟩ :=
  (rfl)

end AttachPoints

/-! ### The trajectory domain -/

/-- **Trees of spheres attached to a trajectory domain at finitely many points.** The tree `T a`
is glued at its mark to the point `P.point a`. It is built by gluing `T 0` first, with
`attachTree`, and then the others at the points `AttachPoints.tail`. -/
def attachTrees : {n : ℕ} → (D : TrajectoryDomain) → D.AttachPoints n →
    (Fin n → TreeCurve (Option Empty)) → TrajectoryDomain
  | 0, D, _, _ => D
  | _ + 1, _, P, T => attachTrees _ (P.tail (T 0)) (Fin.tail T)

/-- With no points, the attached domain is `D`. -/
theorem attachTrees_zero (D : TrajectoryDomain) (P : D.AttachPoints 0)
    (T : Fin 0 → TreeCurve (Option Empty)) : D.attachTrees P T = D :=
  (rfl)

/-- With `n + 1` points, the attached domain is obtained by gluing `T 0` at `P.point 0` and then
the other trees at the other points. -/
theorem attachTrees_succ {n : ℕ} (D : TrajectoryDomain) (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) :
    D.attachTrees P T = (D.attachTree _ (T 0)).attachTrees (P.tail (T 0)) (Fin.tail T) :=
  (rfl)

variable {n : ℕ} (D : TrajectoryDomain) (P : D.AttachPoints n)
  (T : Fin n → TreeCurve (Option Empty))

/-- **The attached domain has as many cylinders as `D`.** -/
@[simp]
theorem length_attachTrees : (D.attachTrees P T).length = D.length := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih => exact (ih _ (P.tail (T 0)) (Fin.tail T)).trans (D.length_attachTree _ _)

/-! ### The components -/

/-- **The components of the attached domain** are those of `D` and those of the trees. -/
def attachTreesEquiv : {n : ℕ} → (D : TrajectoryDomain) → (P : D.AttachPoints n) →
    (T : Fin n → TreeCurve (Option Empty)) → D.V ⊕ (Σ a, (T a).V) ≃ (D.attachTrees P T).V
  | 0, _, _, T => Equiv.sumEmpty _ (Σ a : Fin 0, (T a).V)
  | _ + 1, D, P, T =>
    (((Equiv.refl D.V).sumCongr (Equiv.sigmaFinSucc fun a ↦ (T a).V)).trans
      (Equiv.sumAssoc _ _ _).symm).trans (attachTreesEquiv _ (P.tail (T 0)) (Fin.tail T))

/-! The two sides of each of the following equations have types that are equal only through the
body of `attachTrees`, which other files do not see, so these steps of the inductions below are
`private`. -/

private theorem attachTreesEquiv_succ_inl (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) (u : D.V) :
    D.attachTreesEquiv P T (.inl u) =
      (D.attachTree _ (T 0)).attachTreesEquiv (P.tail (T 0)) (Fin.tail T) (.inl (.inl u)) :=
  (rfl)

private theorem attachTreesEquiv_succ_inr_zero (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) (w : (T 0).V) :
    D.attachTreesEquiv P T (.inr ⟨0, w⟩) =
      (D.attachTree _ (T 0)).attachTreesEquiv (P.tail (T 0)) (Fin.tail T) (.inl (.inr w)) :=
  -- The composite in `attachTreesEquiv` applies `sigmaFinSucc` and then reassociates.
  congrArg (fun x ↦ (D.attachTree _ (T 0)).attachTreesEquiv (P.tail (T 0)) (Fin.tail T)
    ((Equiv.sumAssoc _ _ _).symm (.inr x))) (Equiv.sigmaFinSucc_apply_zero (fun a ↦ (T a).V) w)

private theorem attachTreesEquiv_succ_inr_succ (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) (b : Fin n) (w : (T b.succ).V) :
    D.attachTreesEquiv P T (.inr ⟨b.succ, w⟩) =
      (D.attachTree _ (T 0)).attachTreesEquiv (P.tail (T 0)) (Fin.tail T) (.inr ⟨b, w⟩) :=
  -- The composite in `attachTreesEquiv` applies `sigmaFinSucc` and then reassociates.
  congrArg (fun x ↦ (D.attachTree _ (T 0)).attachTreesEquiv (P.tail (T 0)) (Fin.tail T)
    ((Equiv.sumAssoc _ _ _).symm (.inr x))) (Equiv.sigmaFinSucc_apply_succ (fun a ↦ (T a).V) b w)

/-- **The cylinders of the attached domain are those of `D`.** -/
theorem cylinders_attachTrees (i : Fin ((D.attachTrees P T).length + 1)) :
    (D.attachTrees P T).cylinders i =
      D.attachTreesEquiv P T (.inl (D.cylinders (Fin.cast (by rw [length_attachTrees]) i))) := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    refine (ih _ (P.tail (T 0)) (Fin.tail T) i).trans ?_
    rw [cylinders_attachTree]
    rfl

/-- A component of `D` is a cylinder of the attached domain exactly when it is a cylinder of
`D`. -/
theorem inl_mem_range_cylinders_attachTrees_iff {u : D.V} :
    D.attachTreesEquiv P T (.inl u) ∈ range (D.attachTrees P T).cylinders ↔
      u ∈ range D.cylinders := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    exact (ih _ (P.tail (T 0)) (Fin.tail T)).trans (D.inl_mem_range_cylinders_attachTree_iff _ _)

/-- **The components of the trees are not cylinders** of the attached domain. -/
theorem inr_notMem_range_cylinders_attachTrees (a : Fin n) (w : (T a).V) :
    D.attachTreesEquiv P T (.inr ⟨a, w⟩) ∉ range (D.attachTrees P T).cylinders := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero]
      exact mt (inl_mem_range_cylinders_attachTrees_iff _ (P.tail (T 0)) (Fin.tail T)).1
        (D.inr_notMem_range_cylinders_attachTree _ _ w)
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact ih _ (P.tail (T 0)) (Fin.tail T) b w

/-- **The components of `D` keep the cylinder to which they are attached.** -/
@[simp]
theorem attachedCylinder_attachTrees_inl (u : D.V) :
    (D.attachTrees P T).attachedCylinder (D.attachTreesEquiv P T (.inl u)) =
      D.attachTreesEquiv P T (.inl (D.attachedCylinder u)) := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    rw [attachTreesEquiv_succ_inl, attachTreesEquiv_succ_inl, ← attachedCylinder_attachTree_inl]
    exact ih _ (P.tail (T 0)) (Fin.tail T) _

/-- **The components of the tree `T a` are attached to the cylinder to which `P.point a` is
attached.** -/
@[simp]
theorem attachedCylinder_attachTrees_inr (a : Fin n) (w : (T a).V) :
    (D.attachTrees P T).attachedCylinder (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) =
      D.attachTreesEquiv P T (.inl (D.attachedCylinder (P.point a).1)) := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    rw [attachTreesEquiv_succ_inl]
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero, ← attachedCylinder_attachTree_inr]
      exact attachedCylinder_attachTrees_inl _ (P.tail (T 0)) (Fin.tail T) _
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ, ← attachedCylinder_attachTree_inl]
      exact ih _ (P.tail (T 0)) (Fin.tail T) b w

/-- The index of the cylinder of the attached domain to which a component of `D` is attached is
the index of its cylinder in `D`. -/
theorem val_attachedIndex_attachTrees_inl (u : D.V) :
    ((D.attachTrees P T).attachedIndex (D.attachTreesEquiv P T (.inl u)) : ℕ) =
      D.attachedIndex u := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    exact (ih _ (P.tail (T 0)) (Fin.tail T) _).trans (D.val_attachedIndex_attachTree_inl _ _ u)

/-- **The components of `D` keep the index of the cylinder to which they are attached.** -/
@[simp]
theorem attachedIndex_attachTrees_inl (u : D.V) :
    (D.attachTrees P T).attachedIndex (D.attachTreesEquiv P T (.inl u)) =
      Fin.cast (by rw [length_attachTrees]) (D.attachedIndex u) :=
  Fin.ext <| by rw [val_attachedIndex_attachTrees_inl, Fin.val_cast]

/-- The index of the cylinder of the attached domain to which a component of the tree `T a` is
attached is the index of the cylinder of `D` to which `P.point a` is attached. -/
theorem val_attachedIndex_attachTrees_inr (a : Fin n) (w : (T a).V) :
    ((D.attachTrees P T).attachedIndex (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) : ℕ) =
      D.attachedIndex (P.point a).1 := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero]
      exact (val_attachedIndex_attachTrees_inl _ (P.tail (T 0)) (Fin.tail T) (.inr w)).trans
        (D.val_attachedIndex_attachTree_inr _ _ w)
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact (ih _ (P.tail (T 0)) (Fin.tail T) b w).trans (D.val_attachedIndex_attachTree_inl _ _ _)

/-- **The components of the tree `T a` are attached to the cylinder of `P.point a`.** -/
@[simp]
theorem attachedIndex_attachTrees_inr (a : Fin n) (w : (T a).V) :
    (D.attachTrees P T).attachedIndex (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) =
      Fin.cast (by rw [length_attachTrees]) (D.attachedIndex (P.point a).1) :=
  Fin.ext <| by rw [val_attachedIndex_attachTrees_inr, Fin.val_cast]

/-- **The components of `D` keep their point of attachment.** -/
@[simp]
theorem attachmentPoint_attachTrees_inl (u : D.V) :
    (D.attachTrees P T).attachmentPoint (D.attachTreesEquiv P T (.inl u)) =
      D.attachmentPoint u := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    exact (ih _ (P.tail (T 0)) (Fin.tail T) _).trans (D.attachmentPoint_attachTree_inl _ _ u)

/-- **A tree attached at a point of a cylinder is attached at that point.** -/
theorem attachmentPoint_attachTrees_inr_of_mem_range (a : Fin n)
    (ha : (P.point a).1 ∈ range D.cylinders) (w : (T a).V) :
    (D.attachTrees P T).attachmentPoint (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) =
      (P.point a).2 := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero]
      exact (attachmentPoint_attachTrees_inl _ (P.tail (T 0)) (Fin.tail T) (.inr w)).trans
        (D.attachmentPoint_attachTree_inr_of_mem_range _ _ ha w)
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact ih _ (P.tail (T 0)) (Fin.tail T) b
        ((D.inl_mem_range_cylinders_attachTree_iff _ _).2 ha) w

/-- **A tree attached at a point of a tree of spheres is attached where that tree is.** -/
theorem attachmentPoint_attachTrees_inr_of_notMem_range (a : Fin n)
    (ha : (P.point a).1 ∉ range D.cylinders) (w : (T a).V) :
    (D.attachTrees P T).attachmentPoint (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) =
      D.attachmentPoint (P.point a).1 := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero]
      exact (attachmentPoint_attachTrees_inl _ (P.tail (T 0)) (Fin.tail T) (.inr w)).trans
        (D.attachmentPoint_attachTree_inr_of_notMem_range _ _ ha w)
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact (ih _ (P.tail (T 0)) (Fin.tail T) b
        (mt (D.inl_mem_range_cylinders_attachTree_iff _ _).1 ha) w).trans
          (D.attachmentPoint_attachTree_inl _ _ _)

/-! ### The special points -/

/-- **The special points of a component of `D` in the attached domain** are its special points in
`D` and the points of attachment that lie on it. -/
@[simp]
theorem specialPoints_attachTrees_inl (u : D.V) :
    (D.attachTrees P T).marking.specialPoints (D.attachTreesEquiv P T (.inl u)) =
      D.marking.specialPoints u ∪ Sigma.mk (β := fun _ ↦ OnePoint ℂ) u ⁻¹' range P.point := by
  induction n generalizing D with
  | zero =>
    rw [range_eq_empty, preimage_empty, union_empty]
    rfl
  | succ n ih =>
    refine (ih _ (P.tail (T 0)) (Fin.tail T) (.inl u)).trans ?_
    -- The marking of the reducible `attachTree` is that of `attachTreeCurve`, as in
    -- `AttachPoints.tail`.
    change (D.attachTreeCurve _ (T 0)).marking.specialPoints (.inl u) ∪ _ = _
    rw [specialPoints_attachTreeCurve_inl]
    ext y
    simp only [mem_union, mem_preimage, mem_singleton_iff, mem_range, AttachPoints.point_tail,
      Sum.inl.injEq, heq_eq_eq, Fin.exists_fin_succ, Sigma.ext_iff]
    tauto

/-- **The special points of a component of the tree `T a` in the attached domain** are its
special points in `T a`: the mark of `T a` becomes a point of a node. -/
@[simp]
theorem specialPoints_attachTrees_inr (a : Fin n) (w : (T a).V) :
    (D.attachTrees P T).marking.specialPoints (D.attachTreesEquiv P T (.inr ⟨a, w⟩)) =
      (T a).marking.specialPoints w := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      refine (congrArg (D.attachTrees P T).marking.specialPoints
        (attachTreesEquiv_succ_inr_zero D P T w)).trans
          ((specialPoints_attachTrees_inl _ (P.tail (T 0)) (Fin.tail T) (.inr w)).trans ?_)
      -- As in `AttachPoints.tail`.
      change (D.attachTreeCurve _ (T 0)).marking.specialPoints (.inr w) ∪ _ = _
      rw [specialPoints_attachTreeCurve_inr, union_eq_left]
      rintro y ⟨b, hb⟩
      simp at hb
    | succ b =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact ih _ (P.tail (T 0)) (Fin.tail T) b w

/-! ### The glued curve of `D` -/

/-- **The glued curve of `D` in the attached domain**, the composite of the maps `attachTreeInlMap`
of the successive gluings. -/
def attachTreesInlMap : {n : ℕ} → (D : TrajectoryDomain) → (P : D.AttachPoints n) →
    (T : Fin n → TreeCurve (Option Empty)) → GluedCurve D.data →
      GluedCurve (D.attachTrees P T).data
  | 0, _, _, _ => id
  | _ + 1, D, P, T =>
    attachTreesInlMap _ (P.tail (T 0)) (Fin.tail T) ∘ D.attachTreeInlMap _ (T 0)

-- Private, as `attachTreesEquiv_succ_inl` is: the types of its sides are equal only through the
-- body of `attachTrees`.
private theorem attachTreesInlMap_succ (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) :
    D.attachTreesInlMap P T =
      (D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T) ∘
        D.attachTreeInlMap _ (T 0) :=
  (rfl)

/-- The inclusion of the glued curve of `D` sends the class of the point `y` of `u` to the class
of the point `y` of the corresponding component. -/
@[simp]
theorem attachTreesInlMap_mk (u : D.V) (y : OnePoint ℂ) :
    D.attachTreesInlMap P T (Quotient.mk _ ⟨u, y⟩) =
      Quotient.mk _ ⟨D.attachTreesEquiv P T (.inl u), y⟩ := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    exact (congrArg ((D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0))
        (Fin.tail T))
      (D.attachTreeInlMap_mk _ _ u y)).trans (ih _ (P.tail (T 0)) (Fin.tail T) _)

/-- The inclusion of the glued curve of `D` into that of the attached domain is a topological
embedding. -/
theorem isEmbedding_attachTreesInlMap : Topology.IsEmbedding (D.attachTreesInlMap P T) := by
  induction n generalizing D with
  | zero => exact Topology.IsEmbedding.id
  | succ n ih => exact (ih _ (P.tail (T 0)) (Fin.tail T)).comp (D.isEmbedding_attachTreeInlMap _ _)

/-- The inclusion of the glued curve of `D` into that of the attached domain is injective. -/
theorem attachTreesInlMap_injective : Function.Injective (D.attachTreesInlMap P T) :=
  (D.isEmbedding_attachTreesInlMap P T).injective

/-- The inclusion of the glued curve of `D` into that of the attached domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreesInlMap : Continuous (D.attachTreesInlMap P T) :=
  (D.isEmbedding_attachTreesInlMap P T).continuous

/-- A point of the glued curve of `D` lies in the punctured domain of `D` exactly when its image
lies in that of the attached domain. -/
@[simp]
theorem attachTreesInlMap_mem_punctured_iff {y : GluedCurve D.data} :
    D.attachTreesInlMap P T y ∈ (D.attachTrees P T).punctured ↔ y ∈ D.punctured := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    exact (ih _ (P.tail (T 0)) (Fin.tail T)).trans (D.attachTreeInlMap_mem_punctured_iff _ _)

example {y : GluedCurve D.data} (hy : y ∈ D.punctured) :
    D.attachTreesInlMap P T y ∈ (D.attachTrees P T).punctured := by
  simpa using hy

/-- **The punctured domain of `D` in that of the attached domain**, the restriction of
`attachTreesInlMap` (`attachTreesInlMap_mem_punctured_iff`). -/
def attachTreesInlPunctured : D.punctured → (D.attachTrees P T).punctured :=
  MapsTo.restrict (D.attachTreesInlMap P T) _ _ fun _ ↦
    (D.attachTreesInlMap_mem_punctured_iff P T).2

/-- The map of punctured domains acts as `attachTreesInlMap`. -/
@[simp]
theorem coe_attachTreesInlPunctured (y : D.punctured) :
    (D.attachTreesInlPunctured P T y : GluedCurve (D.attachTrees P T).data) =
      D.attachTreesInlMap P T y :=
  (rfl)

/-- The map of punctured domains is a topological embedding. -/
theorem isEmbedding_attachTreesInlPunctured :
    Topology.IsEmbedding (D.attachTreesInlPunctured P T) :=
  (D.isEmbedding_attachTreesInlMap P T).restrict _

/-- The map of punctured domains is injective. -/
theorem attachTreesInlPunctured_injective : Function.Injective (D.attachTreesInlPunctured P T) :=
  (D.isEmbedding_attachTreesInlPunctured P T).injective

/-- The map of punctured domains is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreesInlPunctured : Continuous (D.attachTreesInlPunctured P T) :=
  (D.isEmbedding_attachTreesInlPunctured P T).continuous

/-- **The map of punctured domains is compatible with `cylinderPoint`.** -/
@[simp]
theorem attachTreesInlPunctured_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.attachTreesInlPunctured P T (D.cylinderPoint i p) =
      (D.attachTrees P T).cylinderPoint (Fin.cast (by rw [length_attachTrees]) i) p := by
  ext1
  rw [coe_attachTreesInlPunctured, coe_cylinderPoint, coe_cylinderPoint, attachTreesInlMap_mk,
    cylinders_attachTrees, Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of punctured domains is compatible with `spherePoint`.** -/
@[simp]
theorem attachTreesInlPunctured_spherePoint {u : D.V} (hu : u ∉ range D.cylinders)
    (y : OnePoint ℂ) :
    D.attachTreesInlPunctured P T (D.spherePoint hu y) =
      (D.attachTrees P T).spherePoint
        (mt (D.inl_mem_range_cylinders_attachTrees_iff P T).1 hu) y := by
  ext1
  rw [coe_attachTreesInlPunctured, coe_spherePoint, coe_spherePoint, attachTreesInlMap_mk]

/-! ### The glued curves of the trees -/

/-- **The glued curve of the tree `T a` in the attached domain**: the map `attachTreeInrMap` of
the gluing of `T a`, followed by the inclusions of the later gluings. -/
def attachTreesInrMap : {n : ℕ} → (D : TrajectoryDomain) → (P : D.AttachPoints n) →
    (T : Fin n → TreeCurve (Option Empty)) → (a : Fin n) → GluedCurve (T a).data →
      GluedCurve (D.attachTrees P T).data
  | 0, _, _, _, a => a.elim0
  | _ + 1, D, P, T, a =>
    Fin.cases (motive := fun a ↦ GluedCurve (T a).data → _)
      ((D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T) ∘
        D.attachTreeInrMap _ (T 0))
      (attachTreesInrMap _ (P.tail (T 0)) (Fin.tail T)) a

-- Private, as `attachTreesEquiv_succ_inl` is: the types of its sides are equal only through the
-- body of `attachTrees`.
private theorem attachTreesInrMap_succ_zero (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) :
    D.attachTreesInrMap P T 0 =
      (D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T) ∘
        D.attachTreeInrMap _ (T 0) :=
  (rfl)

private theorem attachTreesInrMap_succ_succ (P : D.AttachPoints (n + 1))
    (T : Fin (n + 1) → TreeCurve (Option Empty)) (b : Fin n) :
    D.attachTreesInrMap P T b.succ =
      (D.attachTree _ (T 0)).attachTreesInrMap (P.tail (T 0)) (Fin.tail T) b :=
  (rfl)

/-- The inclusion of the glued curve of `T a` sends the class of the point `y` of `w` to the
class of the point `y` of the corresponding component. -/
@[simp]
theorem attachTreesInrMap_mk (a : Fin n) (w : (T a).V) (y : OnePoint ℂ) :
    D.attachTreesInrMap P T a (Quotient.mk _ ⟨w, y⟩) =
      Quotient.mk _ ⟨D.attachTreesEquiv P T (.inr ⟨a, w⟩), y⟩ := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesEquiv_succ_inr_zero]
      exact (congrArg ((D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T))
        (D.attachTreeInrMap_mk _ _ w y)).trans
          (attachTreesInlMap_mk _ (P.tail (T 0)) (Fin.tail T) (.inr w) y)
    | succ c =>
      rw [attachTreesEquiv_succ_inr_succ]
      exact ih _ (P.tail (T 0)) (Fin.tail T) c w

/-- The inclusion of the glued curve of `T a` into that of the attached domain is a topological
embedding. -/
theorem isEmbedding_attachTreesInrMap (a : Fin n) :
    Topology.IsEmbedding (D.attachTreesInrMap P T a) := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      exact ((D.attachTree _ (T 0)).isEmbedding_attachTreesInlMap _ _).comp
        (D.isEmbedding_attachTreeInrMap _ _)
    | succ c => exact ih _ (P.tail (T 0)) (Fin.tail T) c

/-- The inclusion of the glued curve of `T a` into that of the attached domain is injective. -/
theorem attachTreesInrMap_injective (a : Fin n) : Function.Injective (D.attachTreesInrMap P T a) :=
  (D.isEmbedding_attachTreesInrMap P T a).injective

/-- The inclusion of the glued curve of `T a` into that of the attached domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreesInrMap (a : Fin n) : Continuous (D.attachTreesInrMap P T a) :=
  (D.isEmbedding_attachTreesInrMap P T a).continuous

/-- **The mark of `T a` is glued to `P.point a`.** The inclusion of the glued curve of `T a`
sends the class of its mark to the image of the class of `P.point a`. -/
theorem attachTreesInrMap_mk_marking_point_none (a : Fin n) :
    D.attachTreesInrMap P T a (Quotient.mk _ ((T a).marking.point none)) =
      D.attachTreesInlMap P T (Quotient.mk _ (P.point a)) := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      exact congrArg ((D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T))
        (D.attachTreeInrMap_mk_marking_point_none _ _)
    | succ c =>
      exact (ih _ (P.tail (T 0)) (Fin.tail T) c).trans
        (congrArg ((D.attachTree _ (T 0)).attachTreesInlMap (P.tail (T 0)) (Fin.tail T))
          (D.attachTreeInlMap_mk _ _ _ _).symm)

/-- **The glued curve of `T a` lies in the punctured domain of the attached domain.** -/
@[simp]
theorem attachTreesInrMap_mem_punctured (a : Fin n) (b : GluedCurve (T a).data) :
    D.attachTreesInrMap P T a b ∈ (D.attachTrees P T).punctured := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      exact ((D.attachTree _ (T 0)).attachTreesInlMap_mem_punctured_iff _ _).2
        (D.attachTreeInrMap_mem_punctured _ _ b)
    | succ c => exact ih _ (P.tail (T 0)) (Fin.tail T) c b

/-- **The glued curve of `T a` in the punctured domain of the attached domain**, the
corestriction of `attachTreesInrMap` (`attachTreesInrMap_mem_punctured`). -/
def attachTreesInrPunctured (a : Fin n) :
    GluedCurve (T a).data → (D.attachTrees P T).punctured :=
  codRestrict (D.attachTreesInrMap P T a) _ (D.attachTreesInrMap_mem_punctured P T a)

/-- The map from the glued curve of `T a` to the punctured domain acts as `attachTreesInrMap`. -/
@[simp]
theorem coe_attachTreesInrPunctured (a : Fin n) (b : GluedCurve (T a).data) :
    (D.attachTreesInrPunctured P T a b : GluedCurve (D.attachTrees P T).data) =
      D.attachTreesInrMap P T a b :=
  (rfl)

/-- The image of the glued curve of `T a` in the punctured domain is the preimage of the image of
`attachTreesInrMap`. -/
@[simp]
theorem range_attachTreesInrPunctured (a : Fin n) :
    range (D.attachTreesInrPunctured P T a) =
      Subtype.val ⁻¹' range (D.attachTreesInrMap P T a) :=
  range_codRestrict _

/-- The map from the glued curve of `T a` to the punctured domain is injective. -/
theorem attachTreesInrPunctured_injective (a : Fin n) :
    Function.Injective (D.attachTreesInrPunctured P T a) :=
  (D.attachTreesInrMap_injective P T a).codRestrict _

/-- The map from the glued curve of `T a` to the punctured domain is a topological embedding. -/
theorem isEmbedding_attachTreesInrPunctured (a : Fin n) :
    Topology.IsEmbedding (D.attachTreesInrPunctured P T a) :=
  (D.isEmbedding_attachTreesInrMap P T a).codRestrict _ (D.attachTreesInrMap_mem_punctured P T a)

/-- The map from the glued curve of `T a` to the punctured domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreesInrPunctured (a : Fin n) :
    Continuous (D.attachTreesInrPunctured P T a) :=
  (D.isEmbedding_attachTreesInrPunctured P T a).continuous

/-- **The map from the glued curve of `T a` is compatible with `spherePoint`.** -/
@[simp]
theorem attachTreesInrPunctured_mk (a : Fin n) (w : (T a).V) (y : OnePoint ℂ) :
    D.attachTreesInrPunctured P T a (Quotient.mk _ ⟨w, y⟩) =
      (D.attachTrees P T).spherePoint (D.inr_notMem_range_cylinders_attachTrees P T a w) y := by
  ext1
  rw [coe_attachTreesInrPunctured, coe_spherePoint, attachTreesInrMap_mk]

/-- **The mark of `T a` is glued to `P.point a`**, in the punctured domains. -/
theorem attachTreesInrPunctured_mk_marking_point_none (a : Fin n) :
    D.attachTreesInrPunctured P T a (Quotient.mk _ ((T a).marking.point none)) =
      D.attachTreesInlPunctured P T ⟨_, P.mk_point_mem_punctured a⟩ :=
  Subtype.ext (D.attachTreesInrMap_mk_marking_point_none P T a)

/-! ### The covering -/

/-- **The glued curve of the attached domain** is covered by those of `D` and of the trees. -/
theorem range_attachTreesInlMap_union_iUnion_range_attachTreesInrMap :
    range (D.attachTreesInlMap P T) ∪ ⋃ a, range (D.attachTreesInrMap P T a) = univ := by
  induction n generalizing D with
  | zero => exact eq_univ_of_forall fun x ↦ .inl ⟨x, rfl⟩
  | succ n ih =>
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, rfl⟩ | hx := (ih _ (P.tail (T 0)) (Fin.tail T) ▸ mem_univ x :
      x ∈ range _ ∪ ⋃ b, range _)
    · obtain ⟨y, rfl⟩ | ⟨b, rfl⟩ :=
        (D.range_attachTreeInlMap_union_range_attachTreeInrMap _ _ ▸
          mem_univ y : y ∈ range (D.attachTreeInlMap _ (T 0)) ∪ range (D.attachTreeInrMap _ (T 0)))
      exacts [.inl ⟨y, rfl⟩, .inr (mem_iUnion.2 ⟨0, b, rfl⟩)]
    · obtain ⟨c, b, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨c.succ, b, rfl⟩)

/-- **The punctured domain of the attached domain** is covered by the punctured domain of `D` and
the glued curves of the trees. -/
theorem range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured :
    range (D.attachTreesInlPunctured P T) ∪ ⋃ a, range (D.attachTreesInrPunctured P T a) =
      univ := by
  refine eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨y, rfl⟩ | hy := (D.range_attachTreesInlMap_union_iUnion_range_attachTreesInrMap P T ▸
    mem_univ x : x ∈ range (D.attachTreesInlMap P T) ∪ ⋃ a, range (D.attachTreesInrMap P T a))
  · exact .inl ⟨⟨y, (D.attachTreesInlMap_mem_punctured_iff P T).1 hx⟩, rfl⟩
  · obtain ⟨a, b, rfl⟩ := mem_iUnion.1 hy
    exact .inr (mem_iUnion.2 ⟨a, b, rfl⟩)

/-! ### Where the images meet -/

/-- **The glued curves of `D` and of `T a` meet only at the new node**: a point of `D` and a
point of `T a` have the same image in the attached domain exactly when they are the point
`P.point a` and the mark of `T a`. -/
theorem attachTreesInlMap_eq_attachTreesInrMap_iff (a : Fin n) (x : GluedCurve D.data)
    (b : GluedCurve (T a).data) :
    D.attachTreesInlMap P T x = D.attachTreesInrMap P T a b ↔
      x = Quotient.mk _ (P.point a) ∧ b = Quotient.mk _ ((T a).marking.point none) := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    rw [attachTreesInlMap_succ]
    induction a using Fin.cases with
    | zero =>
      rw [attachTreesInrMap_succ_zero]
      exact ((D.attachTree _ (T 0)).attachTreesInlMap_injective _ _).eq_iff.trans
        (D.attachTreeInlMap_eq_attachTreeInrMap_iff _ _ x b)
    | succ c =>
      rw [attachTreesInrMap_succ_succ]
      refine (ih _ (P.tail (T 0)) (Fin.tail T) c _ b).trans ?_
      rw [AttachPoints.point_tail]
      exact and_congr_left'
        ((D.attachTreeInlMap_injective _ _).eq_iff' (D.attachTreeInlMap_mk _ _ _ _))

/-- **The glued curves of `D` and of `T a` meet exactly at the image of the class of
`P.point a`.** -/
theorem range_attachTreesInlMap_inter_range_attachTreesInrMap (a : Fin n) :
    range (D.attachTreesInlMap P T) ∩ range (D.attachTreesInrMap P T a) =
      {D.attachTreesInlMap P T (Quotient.mk _ (P.point a))} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, rfl⟩, b, hb⟩
    rw [((D.attachTreesInlMap_eq_attachTreesInrMap_iff P T a x b).1 hb.symm).1]
    exact mem_singleton _
  · rintro _ rfl
    exact ⟨mem_range_self _, _, D.attachTreesInrMap_mk_marking_point_none P T a⟩

/-- **The glued curves of two different trees are disjoint** in the attached domain. -/
theorem disjoint_range_attachTreesInrMap {a b : Fin n} (hab : a ≠ b) :
    Disjoint (range (D.attachTreesInrMap P T a)) (range (D.attachTreesInrMap P T b)) := by
  induction n generalizing D with
  | zero => exact a.elim0
  | succ n ih =>
    -- The tree glued first meets a later one only if the point of the later one is the point
    -- of the first.
    have first (c : Fin n) : Disjoint (range (D.attachTreesInrMap P T 0))
        (range (D.attachTreesInrMap P T c.succ)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have h := ((attachTreesInlMap_eq_attachTreesInrMap_iff _ (P.tail (T 0)) (Fin.tail T) c _ y).1
        ((congrFun (attachTreesInrMap_succ_zero D P T) x).symm.trans
          (hy.symm.trans (congrFun (attachTreesInrMap_succ_succ D P T c) y)))).1
      rw [AttachPoints.point_tail, ← attachTreeInlMap_mk] at h
      exact Fin.succ_ne_zero c (P.mk_point_injective
        ((D.attachTreeInlMap_eq_attachTreeInrMap_iff _ _ _ x).1 h.symm).1)
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact (hab rfl).elim
      | succ d => exact first d
    | succ c =>
      induction b using Fin.cases with
      | zero => exact (first c).symm
      | succ d =>
        rw [attachTreesInrMap_succ_succ, attachTreesInrMap_succ_succ]
        exact ih _ (P.tail (T 0)) (Fin.tail T) (ne_of_apply_ne Fin.succ hab)

/-- **The punctured domain of `D` and the glued curve of `T a` meet exactly at the image of the
class of `P.point a`** in the punctured domain of the attached domain. -/
theorem range_attachTreesInlPunctured_inter_range_attachTreesInrPunctured (a : Fin n) :
    range (D.attachTreesInlPunctured P T) ∩ range (D.attachTreesInrPunctured P T a) =
      {D.attachTreesInlPunctured P T ⟨_, P.mk_point_mem_punctured a⟩} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨x, hx⟩, rfl⟩, b, hb⟩
    have h := congrArg Subtype.val hb
    rw [coe_attachTreesInrPunctured, coe_attachTreesInlPunctured] at h
    obtain ⟨rfl, -⟩ := (D.attachTreesInlMap_eq_attachTreesInrMap_iff P T a x b).1 h.symm
    exact mem_singleton _
  · rintro _ rfl
    exact ⟨mem_range_self _, _, D.attachTreesInrPunctured_mk_marking_point_none P T a⟩

/-- **The glued curves of two different trees are disjoint** in the punctured domain of the
attached domain. -/
theorem disjoint_range_attachTreesInrPunctured {a b : Fin n} (hab : a ≠ b) :
    Disjoint (range (D.attachTreesInrPunctured P T a))
      (range (D.attachTreesInrPunctured P T b)) := by
  rw [range_attachTreesInrPunctured, range_attachTreesInrPunctured]
  exact (D.disjoint_range_attachTreesInrMap P T hab).preimage _

/-! ### The images are closed -/

/-- The image of the punctured domain of `D` in that of the attached domain is the preimage of
the image of its glued curve. -/
theorem range_attachTreesInlPunctured :
    range (D.attachTreesInlPunctured P T) = Subtype.val ⁻¹' range (D.attachTreesInlMap P T) := by
  ext ⟨x, hx⟩
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, (D.coe_attachTreesInlPunctured P T y).symm.trans
    (congrArg Subtype.val hy)⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  subst hy
  exact ⟨⟨y, (D.attachTreesInlMap_mem_punctured_iff P T).1 hx⟩,
    Subtype.ext (D.coe_attachTreesInlPunctured P T _)⟩

/-- The image of the punctured domain of `D` is closed in that of the attached domain. -/
theorem isClosed_range_attachTreesInlPunctured :
    IsClosed (range (D.attachTreesInlPunctured P T)) := by
  rw [range_attachTreesInlPunctured]
  exact ((isCompact_range (D.continuous_attachTreesInlMap P T)).isClosed).preimage
    continuous_subtypeVal

/-- The image of the glued curve of `T a` is closed in the punctured domain of the attached
domain. -/
theorem isClosed_range_attachTreesInrPunctured (a : Fin n) :
    IsClosed (range (D.attachTreesInrPunctured P T a)) := by
  rw [range_attachTreesInrPunctured]
  exact ((isCompact_range (D.continuous_attachTreesInrMap P T a)).isClosed).preimage
    continuous_subtypeVal

end TrajectoryDomain

end SymplecticGeometry.Floer

end
