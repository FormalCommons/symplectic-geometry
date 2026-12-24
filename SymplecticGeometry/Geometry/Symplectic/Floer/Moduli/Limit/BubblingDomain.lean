/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachTree.Lift
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Concat
import SymplecticGeometry.Data.Set.UnionLift

/-!
# The domain of a bubbling limit: trees of spheres on a chain of cylinders

A bubbling limit of Floer trajectories lives on a chain of `k + 1` cylinders
(`SymplecticGeometry.Floer.TrajectoryDomain.chain`) with a tree of spheres glued at each of
finitely many points of each cylinder. Here the points of the cylinder `i` are given by a finite
set `Z i` of coordinates `(s, t) ∈ ℝ × ℝ/ℤ`, the point of coordinates `(s, t)` being the class of
`e^{2π(s + i t)}`, so that two points of one cylinder are distinct exactly when their coordinates
are. A tree `T x : TreeCurve (Option Empty)` is given for each `x = ⟨i, (s, t)⟩` with
`(s, t) ∈ Z i`, and `TrajectoryDomain.chainAttachTrees Z T` is the trajectory domain obtained by
gluing the mark of `T x` to the point of coordinates `(s, t)` of the cylinder `i`.

All components of the chain are cylinders, so the points `0` and `∞` of the cylinders are its only
node points and marks (`TrajectoryDomain.notMem_specialPoints_of_surjective_cylinders`), and the
points of coordinates `(s, t)` are none of them. The domain is therefore
`TrajectoryDomain.attachTrees` of the chain at these points
(`TrajectoryDomain.chainAttachPoints`), listed in some order, and its API is read off that of
`attachTrees`, with the trees indexed by the points themselves rather than by that order:

* it has `k + 1` cylinders, those of the chain (`length_chainAttachTrees`,
  `cylinders_chainAttachTrees`);
* its components are the cylinders and the components of the trees
  (`TrajectoryDomain.chainAttachTreesEquiv`); the components of `T ⟨i, (s, t)⟩` are not cylinders,
  and are attached to the cylinder `i` at the point of coordinates `(s, t)`;
* the glued curve of each tree maps into its punctured domain, continuously and injectively,
  compatibly with `spherePoint`; the punctured domain of the chain maps into it by
  `attachTreesInlPunctured`, whose general API applies as it is, since `chainAttachTrees` is an
  `abbrev`;
* the special points of the cylinder `i` are `0`, `∞` and the points of coordinates in `Z i`,
  and those of a component of a tree are its special points in that tree
  (`specialPoints_chainAttachTreesEquiv_inl`, `specialPoints_chainAttachTreesEquiv_inr`);
* the mark of `T ⟨i, (s, t)⟩` goes to the point `cylinderPoint i (s, t)`;
* the images of these maps cover the punctured domain; the image of the chain meets that of a tree
  only at the image of its mark, and the images of two trees are disjoint.

A map on the punctured domain is glued from a map on the punctured domain of the chain and maps on
the glued curves of the trees (`TrajectoryDomain.chainAttachTreesLift`); it reads as them when they
agree at the marks, and it is `attachTreesLift` read through the order of the points.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.chainAttachPoints`: the points of coordinates in `Z i`
  on the cylinders `i` of the chain, as points of attachment.
* `SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTrees`: the chain with the trees glued at
  them.
* `SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTreesEquiv`: its components.
* `SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTreesInrPunctured`: the glued curves of
  the trees in its punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTreesLift`: a map on its punctured domain
  glued from maps on the pieces.

## Main results

* `length_chainAttachTrees`, `cylinders_chainAttachTrees`,
  `chainAttachTreesEquiv_inr_notMem_range_cylinders`,
  `attachedIndex_chainAttachTreesEquiv_inr`, `attachmentPoint_chainAttachTreesEquiv_inr`: the
  cylinders, and where the trees are attached.
* `specialPoints_chainAttachTreesEquiv_inl`, `specialPoints_chainAttachTreesEquiv_inr`: the
  special points of the components.
* `chainAttachTreesInrPunctured_mk`: the maps of the trees are compatible with `spherePoint`.
* `chainAttachTreesInrPunctured_mk_marking_point_none`: the mark of the tree glued at
  `⟨i, (s, t)⟩` goes to `cylinderPoint i (s, t)`.
* `range_attachTreesInlPunctured_union_iUnion_range_chainAttachTreesInrPunctured`,
  `range_attachTreesInlPunctured_inter_range_chainAttachTreesInrPunctured`,
  `disjoint_range_chainAttachTreesInrPunctured`: the covering, and where the images meet.
* `chainAttachTreesLift_attachTreesInlPunctured`,
  `chainAttachTreesLift_chainAttachTreesInrPunctured`, `continuous_chainAttachTreesLift`: the glued
  map reads as the given maps on the pieces, and is continuous when they are.
* `ext_chainAttachTrees`, `chainAttachTreesLift_unique`: maps on the punctured domain that agree
  on the pieces are equal, so the glued map is the only one that reads as the given maps.

All names above are in the namespace `SymplecticGeometry.Floer.TrajectoryDomain`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

/-! ### The points of attachment on the chain -/

variable {k : ℕ} (Z : Fin (k + 1) → Finset (ℝ × AddCircle (1 : ℝ)))

/-- **The points of coordinates in `Z i` on the cylinders `i` of the chain**, as points of
attachment of trees, listed in the order of `Fintype.equivFin`: the point of `⟨i, (s, t)⟩` is the
point `e^{2π(s + i t)}` of the cylinder `i`. They are pairwise distinct, and neither node points
nor marks, since they are not `0` or `∞`. -/
def chainAttachPoints : (chain k).AttachPoints (Fintype.card ((i : Fin (k + 1)) × Z i)) where
  point a := ⟨chainCylindersEquiv k ((Fintype.equivFin _).symm a).1,
    ((Complex.cylinderExp ((Fintype.equivFin _).symm a).2.val : ℂ) : OnePoint ℂ)⟩
  notMem_specialPoints _ := (chain k).notMem_specialPoints_of_surjective_cylinders
    (cylinders_chain_bijective k).2
    (fun h ↦ Complex.cylinderExp_ne_zero _ (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty _)
  injective a b h := by
    have key : ∀ x y : (i : Fin (k + 1)) × Z i,
        (⟨chainCylindersEquiv k x.1, ((Complex.cylinderExp x.2.val : ℂ) : OnePoint ℂ)⟩ :
          Σ _ : (chain k).V, OnePoint ℂ) =
          ⟨chainCylindersEquiv k y.1, ((Complex.cylinderExp y.2.val : ℂ) : OnePoint ℂ)⟩ →
          x = y := by
      rintro ⟨i, p, hp⟩ ⟨j, q, hq⟩ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := (chainCylindersEquiv k).injective h1
      obtain rfl := Complex.cylinderExp_injective (OnePoint.coe_injective (eq_of_heq h2))
      rfl
    exact (Fintype.equivFin _).symm.injective (key _ _ h)

theorem chainAttachPoints_point (a : Fin (Fintype.card ((i : Fin (k + 1)) × Z i))) :
    (chainAttachPoints Z).point a = ⟨chainCylindersEquiv k ((Fintype.equivFin _).symm a).1,
      ((Complex.cylinderExp ((Fintype.equivFin _).symm a).2.val : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

/-! ### The domain -/

variable (T : ((i : Fin (k + 1)) × Z i) → TreeCurve (Option Empty))

/-- The trees `T x`, listed in the order of the points `chainAttachPoints Z`. -/
abbrev chainTrees (a : Fin (Fintype.card ((i : Fin (k + 1)) × Z i))) : TreeCurve (Option Empty) :=
  T ((Fintype.equivFin _).symm a)

/-- **The domain of a bubbling limit**: the chain of `k + 1` cylinders with the tree `T ⟨i, p⟩`
glued by its mark to the point of coordinates `p ∈ Z i` of the cylinder `i`. It is `attachTrees`
of the chain at the points `chainAttachPoints Z`. -/
abbrev chainAttachTrees : TrajectoryDomain :=
  (chain k).attachTrees (chainAttachPoints Z) (chainTrees Z T)

/-- **The domain of a bubbling limit has `k + 1` cylinders.** -/
theorem length_chainAttachTrees : (chainAttachTrees Z T).length = k :=
  ((chain k).length_attachTrees _ _).trans (length_chain k)

/-- **The components of the domain of a bubbling limit** are the cylinders `i : Fin (k + 1)` and
the components of the trees. -/
def chainAttachTreesEquiv :
    Fin (k + 1) ⊕ (Σ x : (i : Fin (k + 1)) × Z i, (T x).V) ≃ (chainAttachTrees Z T).V :=
  ((chainCylindersEquiv k).sumCongr (Equiv.sigmaCongrLeft' (Fintype.equivFin _))).trans
    ((chain k).attachTreesEquiv (chainAttachPoints Z) (chainTrees Z T))

/-- The component `⟨x, w⟩` of a tree, read through the order of the points of attachment. -/
private theorem chainAttachTreesEquiv_inr_symm (a : Fin (Fintype.card ((i : Fin (k + 1)) × Z i)))
    (w : (T ((Fintype.equivFin _).symm a)).V) :
    chainAttachTreesEquiv Z T (.inr ⟨(Fintype.equivFin _).symm a, w⟩) =
      (chain k).attachTreesEquiv (chainAttachPoints Z)
        (chainTrees Z T) (.inr ⟨a, w⟩) :=
  congrArg (fun y ↦ (chain k).attachTreesEquiv (chainAttachPoints Z) (chainTrees Z T) (.inr y))
    ((Equiv.sigmaCongrLeft' (β := fun x ↦ (T x).V) (Fintype.equivFin _)).apply_symm_apply
      ⟨a, w⟩)

/-- **The cylinders of the domain of a bubbling limit are those of the chain.** -/
theorem cylinders_chainAttachTrees (i : Fin (k + 1)) :
    (chainAttachTrees Z T).cylinders (Fin.cast (by rw [length_chainAttachTrees]) i) =
      chainAttachTreesEquiv Z T (.inl i) := by
  rw [chainAttachTreesEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    chainCylindersEquiv_apply]
  refine ((chain k).cylinders_attachTrees _ _ _).trans ?_
  rw [Fin.cast_cast]

/-- The cylinder `i` of the chain is a cylinder of the domain of a bubbling limit. -/
theorem chainAttachTreesEquiv_inl_mem_range_cylinders (i : Fin (k + 1)) :
    chainAttachTreesEquiv Z T (.inl i) ∈ range (chainAttachTrees Z T).cylinders :=
  ⟨_, cylinders_chainAttachTrees Z T i⟩

/-- The cylinder `i` of the chain is the cylinder of index `i` of the domain of a bubbling
limit. -/
@[simp]
theorem attachedIndex_chainAttachTreesEquiv_inl (i : Fin (k + 1)) :
    (chainAttachTrees Z T).attachedIndex (chainAttachTreesEquiv Z T (.inl i)) =
      Fin.cast (by rw [length_chainAttachTrees]) i := by
  rw [← cylinders_chainAttachTrees, attachedIndex_cylinders]

/-- **The components of the trees are not cylinders** of the domain of a bubbling limit. -/
theorem chainAttachTreesEquiv_inr_notMem_range_cylinders (x : (i : Fin (k + 1)) × Z i)
    (w : (T x).V) :
    chainAttachTreesEquiv Z T (.inr ⟨x, w⟩) ∉ range (chainAttachTrees Z T).cylinders := by
  obtain ⟨a, rfl⟩ := (Fintype.equivFin _).symm.surjective x
  rw [chainAttachTreesEquiv_inr_symm]
  exact (chain k).inr_notMem_range_cylinders_attachTrees (chainAttachPoints Z) (chainTrees Z T) a w

/-- **The tree glued at `⟨i, p⟩` is attached to the cylinder `i`.** -/
@[simp]
theorem attachedIndex_chainAttachTreesEquiv_inr (x : (i : Fin (k + 1)) × Z i) (w : (T x).V) :
    (chainAttachTrees Z T).attachedIndex (chainAttachTreesEquiv Z T (.inr ⟨x, w⟩)) =
      Fin.cast (by rw [length_chainAttachTrees]) x.1 := by
  obtain ⟨a, rfl⟩ := (Fintype.equivFin _).symm.surjective x
  rw [chainAttachTreesEquiv_inr_symm]
  refine ((chain k).attachedIndex_attachTrees_inr (chainAttachPoints Z) (chainTrees Z T) a
    w).trans ?_
  rw [chainAttachPoints_point, chainCylindersEquiv_apply, attachedIndex_cylinders, Fin.cast_cast]

/-- **The tree glued at `⟨i, p⟩` is attached to the cylinder `i`**, as a component. -/
@[simp]
theorem attachedCylinder_chainAttachTreesEquiv_inr (x : (i : Fin (k + 1)) × Z i) (w : (T x).V) :
    (chainAttachTrees Z T).attachedCylinder (chainAttachTreesEquiv Z T (.inr ⟨x, w⟩)) =
      chainAttachTreesEquiv Z T (.inl x.1) := by
  rw [← cylinders_chainAttachTrees, ← attachedIndex_chainAttachTreesEquiv_inr Z T x w,
    cylinders_attachedIndex]

/-- **The cylinder `i` of the chain is its own cylinder** in the domain of a bubbling limit. -/
@[simp]
theorem attachedCylinder_chainAttachTreesEquiv_inl (i : Fin (k + 1)) :
    (chainAttachTrees Z T).attachedCylinder (chainAttachTreesEquiv Z T (.inl i)) =
      chainAttachTreesEquiv Z T (.inl i) := by
  rw [← cylinders_chainAttachTrees, attachedCylinder_cylinders]

/-- **The tree glued at `⟨i, p⟩` is attached at the point of coordinates `p`** of the
cylinder `i`. -/
@[simp]
theorem attachmentPoint_chainAttachTreesEquiv_inr (x : (i : Fin (k + 1)) × Z i) (w : (T x).V) :
    (chainAttachTrees Z T).attachmentPoint (chainAttachTreesEquiv Z T (.inr ⟨x, w⟩)) =
      ((Complex.cylinderExp x.2.val : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, rfl⟩ := (Fintype.equivFin _).symm.surjective x
  rw [chainAttachTreesEquiv_inr_symm]
  exact (chain k).attachmentPoint_attachTrees_inr_of_mem_range (chainAttachPoints Z)
    (chainTrees Z T) a ((cylinders_chain_bijective k).2 _) w

/-! ### The special points -/

/-- **The special points of the cylinder `i`** of the domain of a bubbling limit are its points
`0` and `∞` and the points `e^{2π(s + i t)}` for `(s, t) ∈ Z i`, at which the trees are glued. -/
@[simp]
theorem specialPoints_chainAttachTreesEquiv_inl (i : Fin (k + 1)) :
    (chainAttachTrees Z T).marking.specialPoints (chainAttachTreesEquiv Z T (.inl i)) =
      {((0 : ℂ) : OnePoint ℂ), ∞} ∪
        (fun p ↦ ((Complex.cylinderExp p : ℂ) : OnePoint ℂ)) ''
          (Z i : Set (ℝ × AddCircle (1 : ℝ))) := by
  rw [chainAttachTreesEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    specialPoints_attachTrees_inl,
    (chain k).specialPoints_of_surjective_cylinders (cylinders_chain_bijective k).2]
  congr 1
  ext z
  simp only [mem_preimage, mem_range, chainAttachPoints_point, Sigma.mk.injEq, heq_eq_eq,
    EmbeddingLike.apply_eq_iff_eq, mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨_, h ▸ ((Fintype.equivFin _).symm a).2.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Fintype.equivFin _ ⟨i, p, hp⟩, by rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩⟩

/-- **The special points of a component of the tree glued at `x`** in the domain of a bubbling
limit are its special points in `T x`: the mark of `T x` becomes a point of a node. -/
@[simp]
theorem specialPoints_chainAttachTreesEquiv_inr (x : (i : Fin (k + 1)) × Z i) (w : (T x).V) :
    (chainAttachTrees Z T).marking.specialPoints (chainAttachTreesEquiv Z T (.inr ⟨x, w⟩)) =
      (T x).marking.specialPoints w := by
  obtain ⟨a, rfl⟩ := (Fintype.equivFin _).symm.surjective x
  rw [chainAttachTreesEquiv_inr_symm]
  exact (chain k).specialPoints_attachTrees_inr (chainAttachPoints Z) (chainTrees Z T) a w

/-! ### The glued curves of the trees -/

/-- The glued curve of the tree glued at the point `a` of the list `chainAttachPoints Z`, as a map
from the glued curve of `T x` for any `x` equal to that point. -/
private def inrAux (a : Fin (Fintype.card ((i : Fin (k + 1)) × Z i)))
    {x : (i : Fin (k + 1)) × Z i} (h : (Fintype.equivFin _).symm a = x) :
    GluedCurve (T x).data → (chainAttachTrees Z T).punctured :=
  h.rec (motive := fun x _ ↦ GluedCurve (T x).data → (chainAttachTrees Z T).punctured)
    ((chain k).attachTreesInrPunctured (chainAttachPoints Z) (chainTrees Z T) a)

/-- **The glued curve of the tree `T x` in the punctured domain of the domain of a bubbling
limit.** -/
def chainAttachTreesInrPunctured (x : (i : Fin (k + 1)) × Z i) :
    GluedCurve (T x).data → (chainAttachTrees Z T).punctured :=
  inrAux Z T _ ((Fintype.equivFin _).symm_apply_apply x)

/-- A property of the maps `attachTreesInrPunctured` of the points in the list holds for the maps
`chainAttachTreesInrPunctured` of the trees. -/
private theorem chainAttachTreesInrPunctured_induction
    (Q : Fin (Fintype.card ((i : Fin (k + 1)) × Z i)) → (x : (i : Fin (k + 1)) × Z i) →
      (GluedCurve (T x).data → (chainAttachTrees Z T).punctured) → Prop)
    (hQ : ∀ a, Q a ((Fintype.equivFin _).symm a)
      ((chain k).attachTreesInrPunctured (chainAttachPoints Z) (chainTrees Z T) a))
    (x : (i : Fin (k + 1)) × Z i) :
    Q (Fintype.equivFin _ x) x (chainAttachTreesInrPunctured Z T x) := by
  have key : ∀ a x (h : (Fintype.equivFin _).symm a = x), Q a x (inrAux Z T a h) := by
    rintro a _ rfl
    exact hQ a
  exact key _ x _

/-- The map from the glued curve of a tree has the image of `attachTreesInrPunctured` at its
point. -/
private theorem range_chainAttachTreesInrPunctured (x : (i : Fin (k + 1)) × Z i) :
    range (chainAttachTreesInrPunctured Z T x) =
      range ((chain k).attachTreesInrPunctured (chainAttachPoints Z)
        (chainTrees Z T) (Fintype.equivFin _ x)) :=
  chainAttachTreesInrPunctured_induction Z T
    (fun a _ f ↦ range f =
      range ((chain k).attachTreesInrPunctured (chainAttachPoints Z) (chainTrees Z T) a))
    (fun _ ↦ rfl) x

/-- The map from the glued curve of a tree is a topological embedding. -/
theorem isEmbedding_chainAttachTreesInrPunctured (x : (i : Fin (k + 1)) × Z i) :
    Topology.IsEmbedding (chainAttachTreesInrPunctured Z T x) :=
  chainAttachTreesInrPunctured_induction Z T (fun _ _ f ↦ Topology.IsEmbedding f)
    (fun a ↦ (chain k).isEmbedding_attachTreesInrPunctured (chainAttachPoints Z) (chainTrees Z T)
      a) x

/-- The map from the glued curve of a tree is injective. -/
theorem chainAttachTreesInrPunctured_injective (x : (i : Fin (k + 1)) × Z i) :
    Function.Injective (chainAttachTreesInrPunctured Z T x) :=
  (isEmbedding_chainAttachTreesInrPunctured Z T x).injective

/-- The map from the glued curve of a tree is continuous. -/
@[fun_prop]
theorem continuous_chainAttachTreesInrPunctured (x : (i : Fin (k + 1)) × Z i) :
    Continuous (chainAttachTreesInrPunctured Z T x) :=
  (isEmbedding_chainAttachTreesInrPunctured Z T x).continuous

/-- **The map from the glued curve of a tree is compatible with `spherePoint`.** -/
@[simp]
theorem chainAttachTreesInrPunctured_mk (x : (i : Fin (k + 1)) × Z i) (w : (T x).V)
    (y : OnePoint ℂ) :
    chainAttachTreesInrPunctured Z T x (Quotient.mk _ ⟨w, y⟩) =
      (chainAttachTrees Z T).spherePoint
        (chainAttachTreesEquiv_inr_notMem_range_cylinders Z T x w) y := by
  refine chainAttachTreesInrPunctured_induction Z T
    (fun _ x f ↦ ∀ w y, f (Quotient.mk _ ⟨w, y⟩) = (chainAttachTrees Z T).spherePoint
      (chainAttachTreesEquiv_inr_notMem_range_cylinders Z T x w) y) (fun a w y ↦ ?_) x w y
  refine ((chain k).attachTreesInrPunctured_mk (chainAttachPoints Z) (chainTrees Z T) a w
    y).trans (Subtype.ext ?_)
  rw [coe_spherePoint, coe_spherePoint, chainAttachTreesEquiv_inr_symm]

/-- The mark of the tree glued at `x` goes to the image of its point of attachment, the point of
coordinates `x.2` of the cylinder `x.1`, under the map from the chain. -/
private theorem chainAttachTreesInrPunctured_mk_marking_point_none_aux
    (x : (i : Fin (k + 1)) × Z i) :
    chainAttachTreesInrPunctured Z T x (Quotient.mk _ ((T x).marking.point none)) =
      (chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)
        ⟨Quotient.mk _ ⟨chainCylindersEquiv k x.1,
          ((Complex.cylinderExp x.2.val : ℂ) : OnePoint ℂ)⟩,
          (chain k).mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩ :=
  chainAttachTreesInrPunctured_induction Z T
    (fun _ x f ↦ f (Quotient.mk _ ((T x).marking.point none)) =
      (chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)
        ⟨Quotient.mk _ ⟨chainCylindersEquiv k x.1,
          ((Complex.cylinderExp x.2.val : ℂ) : OnePoint ℂ)⟩,
          (chain k).mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩)
    (fun a ↦ (chain k).attachTreesInrPunctured_mk_marking_point_none (chainAttachPoints Z)
      (chainTrees Z T) a) x

/-- **The mark of the tree glued at `⟨i, (s, t)⟩` goes to `cylinderPoint i (s, t)`.** -/
theorem chainAttachTreesInrPunctured_mk_marking_point_none (x : (i : Fin (k + 1)) × Z i)
    {s t : ℝ} (hst : ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val) :
    chainAttachTreesInrPunctured Z T x (Quotient.mk _ ((T x).marking.point none)) =
      (chainAttachTrees Z T).cylinderPoint (Fin.cast (by rw [length_chainAttachTrees]) x.1)
        (s, t) := by
  have h := (chain k).attachTreesInlPunctured_cylinderPoint (chainAttachPoints Z)
    (chainTrees Z T) (Fin.cast (by rw [length_chain]) x.1) (s, t)
  rw [Fin.cast_cast] at h
  rw [chainAttachTreesInrPunctured_mk_marking_point_none_aux, ← h]
  congr 1
  ext1
  rw [coe_cylinderPoint, ← hst, chainCylindersEquiv_apply]

/-! ### The covering, and where the images meet -/

/-- **The punctured domain of the domain of a bubbling limit** is covered by the punctured domain
of the chain and the glued curves of the trees. -/
theorem range_attachTreesInlPunctured_union_iUnion_range_chainAttachTreesInrPunctured :
    range ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)) ∪
      ⋃ x, range (chainAttachTreesInrPunctured Z T x) = univ := by
  simp_rw [range_chainAttachTreesInrPunctured]
  rw [(Fintype.equivFin _).surjective.iUnion_comp
    (fun a ↦ range ((chain k).attachTreesInrPunctured (chainAttachPoints Z)
      (chainTrees Z T) a))]
  exact (chain k).range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured _ _

/-- **The punctured domain of the chain and the glued curve of a tree meet only at the image of
the mark of the tree.** -/
theorem range_attachTreesInlPunctured_inter_range_chainAttachTreesInrPunctured
    (x : (i : Fin (k + 1)) × Z i) :
    range ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)) ∩
      range (chainAttachTreesInrPunctured Z T x) =
      {chainAttachTreesInrPunctured Z T x (Quotient.mk _ ((T x).marking.point none))} :=
  chainAttachTreesInrPunctured_induction Z T
    (fun _ x f ↦
      range ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)) ∩
        range f = {f (Quotient.mk _ ((T x).marking.point none))})
    (fun a ↦ ((chain k).range_attachTreesInlPunctured_inter_range_attachTreesInrPunctured
      (chainAttachPoints Z) (chainTrees Z T) a).trans (congrArg _
        ((chain k).attachTreesInrPunctured_mk_marking_point_none (chainAttachPoints Z)
          (chainTrees Z T) a).symm))
    x

/-- **The glued curves of two different trees are disjoint** in the punctured domain of the
domain of a bubbling limit. -/
theorem disjoint_range_chainAttachTreesInrPunctured {x y : (i : Fin (k + 1)) × Z i}
    (hxy : x ≠ y) :
    Disjoint (range (chainAttachTreesInrPunctured Z T x))
      (range (chainAttachTreesInrPunctured Z T y)) := by
  rw [range_chainAttachTreesInrPunctured, range_chainAttachTreesInrPunctured]
  exact (chain k).disjoint_range_attachTreesInrPunctured _ _
    ((Fintype.equivFin _).injective.ne hxy)

/-! ### Maps glued from maps on the pieces -/

variable {M : Type*} (f : (chain k).punctured → M) (g : (x : (i : Fin (k + 1)) × Z i) →
  GluedCurve (T x).data → M)

/-- **Maps on the punctured domain of the domain of a bubbling limit are equal** when they agree
on the image of the punctured domain of the chain and on the image of the glued curve of every
tree. -/
theorem ext_chainAttachTrees {u v : (chainAttachTrees Z T).punctured → M}
    (hl : ∀ y, u ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T) y) =
      v ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T) y))
    (hr : ∀ x b, u (chainAttachTreesInrPunctured Z T x b) =
      v (chainAttachTreesInrPunctured Z T x b)) :
    u = v :=
  eq_of_iUnion_range_eq_univ
    (X := fun i : Option ((i : Fin (k + 1)) × Z i) ↦
      i.elim (chain k).punctured fun x ↦ GluedCurve (T x).data)
    (e := fun
      | none => (chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T)
      | some x => chainAttachTreesInrPunctured Z T x)
    (by
      rw [iUnion_option]
      exact range_attachTreesInlPunctured_union_iUnion_range_chainAttachTreesInrPunctured Z T)
    fun
      | none, y => hl y
      | some x, b => hr x b

/-- The condition at the marks, for the trees in the order of the points of attachment. -/
private theorem chainAttachTreesLift_aux
    (hfg : ∀ x {s t : ℝ}, ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val →
      g x (Quotient.mk _ ((T x).marking.point none)) =
        f ((chain k).cylinderPoint (Fin.cast (by rw [length_chain]) x.1) (s, t)))
    (a : Fin (Fintype.card ((i : Fin (k + 1)) × Z i))) :
    g ((Fintype.equivFin _).symm a)
        (Quotient.mk _ ((chainTrees Z T a).marking.point none)) =
      f ⟨_, (chainAttachPoints Z).mk_point_mem_punctured a⟩ := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ((Fintype.equivFin _).symm a).2.val.2
  have hst : ((((Fintype.equivFin _).symm a).2.val.1, t) : ℝ × AddCircle (1 : ℝ)) =
      ((Fintype.equivFin _).symm a).2.val := Prod.ext rfl ht
  refine (hfg _ hst).trans (congrArg f (Subtype.ext ?_))
  rw [coe_cylinderPoint, ← chainCylindersEquiv_apply]
  refine congrArg (Quotient.mk _) ?_
  rw [chainAttachPoints_point, ← hst]

/-- **A map on the punctured domain of the domain of a bubbling limit**, glued from a map `f` on
the punctured domain of the chain and maps `g x` on the glued curves of the trees `T x`. It is
`attachTreesLift`, with the trees indexed by their points. When `g x` takes at the mark of `T x`
the value of `f` at the point `cylinderPoint x.1 (s, t)` of coordinates `x.2 = (s, t)`, it reads
as `f` and as the maps `g x` on the pieces. -/
def chainAttachTreesLift : (chainAttachTrees Z T).punctured → M :=
  (chain k).attachTreesLift (chainAttachPoints Z) (chainTrees Z T) f
    (fun a ↦ g ((Fintype.equivFin _).symm a))

/-- The glued map is `attachTreesLift` of the chain, with the trees in the order of the points of
attachment. -/
private theorem chainAttachTreesLift_def : chainAttachTreesLift Z T f g =
    (chain k).attachTreesLift (chainAttachPoints Z) (chainTrees Z T) f
      (fun a ↦ g ((Fintype.equivFin _).symm a)) :=
  (rfl)

-- The cast is a term, not a tactic proof: a `by` block here would become a private auxiliary
-- proof, which the kernel cannot see when another module uses the lemmas below.
variable {Z T f g} (hfg : ∀ x {s t : ℝ}, ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val →
  g x (Quotient.mk _ ((T x).marking.point none)) =
    f ((chain k).cylinderPoint (Fin.cast (congrArg (· + 1) (length_chain k).symm) x.1) (s, t)))

include hfg in
/-- **The glued map reads as `f` on the punctured domain of the chain**, when every `g x` takes at
the mark of `T x` the value of `f` at the point of coordinates `x.2`. -/
theorem chainAttachTreesLift_attachTreesInlPunctured (y : (chain k).punctured) :
    chainAttachTreesLift Z T f g
      ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T) y) = f y := by
  rw [chainAttachTreesLift_def,
    attachTreesLift_attachTreesInlPunctured (chainAttachTreesLift_aux Z T f g hfg)]

include hfg in
/-- **The glued map reads as `g x` on the glued curve of the tree `T x`**, when every `g x` takes
at the mark of `T x` the value of `f` at the point of coordinates `x.2`. -/
theorem chainAttachTreesLift_chainAttachTreesInrPunctured (x : (i : Fin (k + 1)) × Z i)
    (b : GluedCurve (T x).data) :
    chainAttachTreesLift Z T f g (chainAttachTreesInrPunctured Z T x b) = g x b :=
  chainAttachTreesInrPunctured_induction Z T
    (fun _ x F ↦ ∀ b, chainAttachTreesLift Z T f g (F b) = g x b)
    (fun a b ↦ by
      rw [chainAttachTreesLift_def,
        attachTreesLift_attachTreesInrPunctured (chainAttachTreesLift_aux Z T f g hfg)]) x b

include hfg in
/-- **The glued map is continuous** when `f` and every `g x` are, and every `g x` takes at the
mark of `T x` the value of `f` at the point of coordinates `x.2`. -/
theorem continuous_chainAttachTreesLift [TopologicalSpace M] (hf : Continuous f)
    (hg : ∀ x, Continuous (g x)) : Continuous (chainAttachTreesLift Z T f g) := by
  rw [chainAttachTreesLift_def]
  exact continuous_attachTreesLift (chainAttachTreesLift_aux Z T f g hfg) hf fun _ ↦ hg _

include hfg in
/-- **The glued map is the only map that reads as `f` on the punctured domain of the chain and as
`g x` on the glued curve of every tree `T x`**, when every `g x` takes at the mark of `T x` the
value of `f` at the point of coordinates `x.2`. -/
theorem chainAttachTreesLift_unique {u : (chainAttachTrees Z T).punctured → M}
    (hl : ∀ y, u ((chain k).attachTreesInlPunctured (chainAttachPoints Z) (chainTrees Z T) y) =
      f y)
    (hr : ∀ x b, u (chainAttachTreesInrPunctured Z T x b) = g x b) :
    u = chainAttachTreesLift Z T f g :=
  ext_chainAttachTrees Z T (by simp [hl, chainAttachTreesLift_attachTreesInlPunctured hfg])
    (by simp [hr, chainAttachTreesLift_chainAttachTreesInrPunctured hfg])

end TrajectoryDomain

end SymplecticGeometry.Floer

end
