/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachTree.Finite
import SymplecticGeometry.Topology.UnionLift

/-!
# Maps on a trajectory domain with trees attached, glued from maps on the pieces

For a trajectory domain `D` with trees of spheres `T a` attached at the points `P.point a`
(`SymplecticGeometry.Floer.TrajectoryDomain.attachTrees`), a map `f` on the punctured domain of
`D` and maps `g a` on the glued curves of the trees, define a map
`SymplecticGeometry.Floer.TrajectoryDomain.attachTreesLift` on the punctured domain of
`D.attachTrees P T`. When `g a` takes at the mark of `T a` the value of `f` at the class of
`P.point a`, it reads as `f` along `attachTreesInlPunctured` and as `g a` along
`attachTreesInrPunctured`, and it is continuous when `f` and every `g a` are.

The images of the punctured domain of `D` and of the glued curves of the trees cover the new
punctured domain, the first meets the image of `T a` only at the image of its mark, and the images
of two trees are disjoint; so the maps glue, by `Set.liftCoverRange` applied to the finite family
made of `attachTreesInlPunctured` and the maps `attachTreesInrPunctured a`. These maps are
embeddings with closed images: each image is the preimage of the image of a compact glued curve in
the Hausdorff glued curve of the new domain. So the glued map is continuous, by
`Set.continuous_liftCoverRange`. A map on the punctured domain of `D.attachTrees P T` is
determined by its values on these pieces (`ext_attachTrees`, from
`Set.eq_of_iUnion_range_eq_univ`), and the glued map is the only one that reads as `f` and as the
maps `g a` (`attachTreesLift_unique`, from `Set.eq_liftCoverRange`).

A map on the glued curve of a tree is in turn given by maps on its spheres that agree at the two
points of each node, by Tau Ceti's `TauCeti.NodalGluing.GluedCurve.lift`, which is continuous
when they are (`TauCeti.NodalGluing.GluedCurve.continuous_lift`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreesLift`: the map on the punctured domain
  of `D.attachTrees P T` glued from `f` and the maps `g a`.

## Main results

* `attachTreesLift_attachTreesInlPunctured`, `attachTreesLift_attachTreesInrPunctured`: it reads
  as `f` and as `g a` on the pieces.
* `continuous_attachTreesLift`: it is continuous when `f` and every `g a` are.
* `ext_attachTrees`: maps on the punctured domain of `D.attachTrees P T` that agree on the pieces
  are equal.
* `attachTreesLift_unique`: the glued map is the only map that reads as `f` and as every `g a`.

All names above are in the namespace `SymplecticGeometry.Floer.TrajectoryDomain`.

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

variable {n : ℕ} (D : TrajectoryDomain) (P : D.AttachPoints n)
  (T : Fin n → TreeCurve (Option Empty)) {M : Type*}
  (f : D.punctured → M) (g : (a : Fin n) → GluedCurve (T a).data → M)

/-- The pieces of the punctured domain of the attached domain: the punctured domain of `D`, and
the glued curves of the trees. -/
private def Piece : Option (Fin n) → Type
  | none => D.punctured
  | some a => GluedCurve (T a).data

private instance : ∀ i, TopologicalSpace (Piece D T i)
  | none => inferInstanceAs (TopologicalSpace D.punctured)
  | some a => inferInstanceAs (TopologicalSpace (GluedCurve (T a).data))

/-- The embeddings of the pieces in the punctured domain of the attached domain. -/
private def piece : ∀ i, Piece D T i → (D.attachTrees P T).punctured
  | none => D.attachTreesInlPunctured P T
  | some a => D.attachTreesInrPunctured P T a

/-- The maps `f` and `g a` on the pieces. -/
private def pieceMap : ∀ i, Piece D T i → M
  | none => f
  | some a => g a

private theorem iUnion_range_piece : ⋃ i, range (piece D P T i) = univ := by
  rw [← D.range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured P T,
    iUnion_option]
  rfl

/-- **Maps on the punctured domain of a trajectory domain with trees attached are equal** when
they agree on the image of the punctured domain of `D` and on the image of the glued curve of
every tree. -/
theorem ext_attachTrees {u v : (D.attachTrees P T).punctured → M}
    (hl : ∀ y, u (D.attachTreesInlPunctured P T y) = v (D.attachTreesInlPunctured P T y))
    (hr : ∀ a b, u (D.attachTreesInrPunctured P T a b) = v (D.attachTreesInrPunctured P T a b)) :
    u = v :=
  eq_of_iUnion_range_eq_univ (iUnion_range_piece D P T) fun
    | none, y => hl y
    | some a, b => hr a b

variable {D P T f g}

private theorem pieceMap_agree
    (hfg : ∀ a, g a (Quotient.mk _ ((T a).marking.point none)) =
      f ⟨_, P.mk_point_mem_punctured a⟩) (i j : Option (Fin n)) (x : Piece D T i)
    (x' : Piece D T j) (h : piece D P T i x = piece D P T j x') :
    pieceMap D T f g i x = pieceMap D T f g j x' := by
  -- A point of `D` and a point of `T a` with the same image are `P.point a` and the mark.
  have mixed (a : Fin n) (y : D.punctured) (b : GluedCurve (T a).data)
      (h : D.attachTreesInlPunctured P T y = D.attachTreesInrPunctured P T a b) :
      f y = g a b := by
    have hy : D.attachTreesInlPunctured P T y ∈ range (D.attachTreesInlPunctured P T) ∩
        range (D.attachTreesInrPunctured P T a) := ⟨mem_range_self y, b, h.symm⟩
    rw [D.range_attachTreesInlPunctured_inter_range_attachTreesInrPunctured P T a,
      mem_singleton_iff] at hy
    have hb := h.symm.trans hy
    rw [← D.attachTreesInrPunctured_mk_marking_point_none P T a] at hb
    rw [D.attachTreesInlPunctured_injective P T hy, D.attachTreesInrPunctured_injective P T a hb,
      hfg]
  match i, j with
  | none, none => exact congrArg f (D.attachTreesInlPunctured_injective P T h)
  | none, some b => exact mixed b x x' h
  | some a, none => exact (mixed a x' x h.symm).symm
  | some a, some b =>
    obtain rfl | hab := eq_or_ne a b
    · exact congrArg (g a) (D.attachTreesInrPunctured_injective P T a h)
    · exact ((D.disjoint_range_attachTreesInrPunctured P T hab).ne_of_mem
        (mem_range_self x) (mem_range_self x') h).elim

variable (D P T f g)

/-- **A map on the punctured domain of a trajectory domain with trees attached**, glued from a
map `f` on the punctured domain of `D` and maps `g a` on the glued curves of the trees `T a`. When
`g a` takes at the mark of `T a` the value of `f` at the class of `P.point a`, it reads as `f` and
as the maps `g a` on the pieces (`attachTreesLift_attachTreesInlPunctured`,
`attachTreesLift_attachTreesInrPunctured`). -/
def attachTreesLift : (D.attachTrees P T).punctured → M :=
  liftCoverRange (piece D P T) (pieceMap D T f g) (iUnion_range_piece D P T)

/-- The glued map is the map that `Set.liftCoverRange` glues from the maps on the pieces. -/
private theorem attachTreesLift_def : D.attachTreesLift P T f g =
    liftCoverRange (piece D P T) (pieceMap D T f g) (iUnion_range_piece D P T) :=
  (rfl)

variable {D P T f g} (hfg : ∀ a, g a (Quotient.mk _ ((T a).marking.point none)) =
  f ⟨_, P.mk_point_mem_punctured a⟩)

include hfg in
/-- **The glued map reads as `f` on the punctured domain of `D`**, when every `g a` takes at the
mark of `T a` the value of `f` at the class of `P.point a`. -/
@[simp]
theorem attachTreesLift_attachTreesInlPunctured (y : D.punctured) :
    D.attachTreesLift P T f g (D.attachTreesInlPunctured P T y) = f y := by
  rw [attachTreesLift_def]
  exact liftCoverRange_apply _ (pieceMap_agree hfg) none y

include hfg in
/-- **The glued map reads as `g a` on the glued curve of `T a`**, when every `g a` takes at the
mark of `T a` the value of `f` at the class of `P.point a`. -/
@[simp]
theorem attachTreesLift_attachTreesInrPunctured (a : Fin n) (b : GluedCurve (T a).data) :
    D.attachTreesLift P T f g (D.attachTreesInrPunctured P T a b) = g a b := by
  rw [attachTreesLift_def]
  exact liftCoverRange_apply _ (pieceMap_agree hfg) (some a) b

include hfg in
/-- **The glued map is continuous** when `f` and every `g a` are, and every `g a` takes at the
mark of `T a` the value of `f` at the class of `P.point a`. -/
theorem continuous_attachTreesLift [TopologicalSpace M] (hf : Continuous f)
    (hg : ∀ a, Continuous (g a)) : Continuous (D.attachTreesLift P T f g) := by
  rw [attachTreesLift_def]
  refine continuous_liftCoverRange _ (pieceMap_agree hfg) ?_ ?_ (locallyFinite_of_finite _) ?_
  · rintro (_ | a)
    exacts [(D.isEmbedding_attachTreesInlPunctured P T).isInducing,
      (D.isEmbedding_attachTreesInrPunctured P T a).isInducing]
  · rintro (_ | a)
    exacts [D.isClosed_range_attachTreesInlPunctured P T,
      D.isClosed_range_attachTreesInrPunctured P T a]
  · rintro (_ | a)
    exacts [hf, hg a]

include hfg in
/-- **The glued map is the only map that reads as `f` on the punctured domain of `D` and as `g a`
on the glued curve of every tree `T a`**, when every `g a` takes at the mark of `T a` the value of
`f` at the class of `P.point a`. -/
theorem attachTreesLift_unique {u : (D.attachTrees P T).punctured → M}
    (hl : ∀ y, u (D.attachTreesInlPunctured P T y) = f y)
    (hr : ∀ a b, u (D.attachTreesInrPunctured P T a b) = g a b) :
    u = D.attachTreesLift P T f g := by
  rw [attachTreesLift_def]
  exact eq_liftCoverRange _ (pieceMap_agree hfg) fun
    | none, y => hl y
    | some a, b => hr a b

end TrajectoryDomain

end SymplecticGeometry.Floer

end
