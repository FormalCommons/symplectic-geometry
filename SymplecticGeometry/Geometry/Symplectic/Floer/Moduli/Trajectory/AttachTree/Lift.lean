/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachTree.Finite

/-!
# Maps on a trajectory domain with trees attached, glued from maps on the pieces

For a trajectory domain `D` with trees of spheres `T a` attached at the points `P.point a`
(`SymplecticGeometry.Floer.TrajectoryDomain.attachTrees`), a map `f` on the punctured domain of
`D` and maps `g a` on the glued curves of the trees, such that `g a` takes at the mark of `T a`
the value of `f` at the class of `P.point a`, define a map
`SymplecticGeometry.Floer.TrajectoryDomain.attachTreesLift` on the punctured domain of
`D.attachTrees P T`. It reads as `f` along `attachTreesInlPunctured` and as `g a` along
`attachTreesInrPunctured`, and it is continuous when `f` and every `g a` are.

The images of the punctured domain of `D` and of the glued curves of the trees cover the new
punctured domain, the first meets the image of `T a` only at the image of its mark, and the images
of two trees are disjoint; so the maps glue, by Mathlib's `Set.liftCover`. These images are
closed: each is the preimage of the image of a compact glued curve in the Hausdorff glued curve of
the new domain. So the glued map is continuous, by Mathlib's `LocallyFinite.continuous` on this
finite closed cover. A map on the punctured domain of `D.attachTrees P T` is determined by its
values on these pieces (`ext_attachTrees`), so the glued map is the only one that reads as `f` and
as the maps `g a` (`attachTreesLift_unique`).

The construction and its reading lemmas adapt Tau Ceti's `ContinuousMap.glueClosedEmbeddings`
(its private underlying function and the lemmas `glueClosedEmbeddings_apply_left` and
`glueClosedEmbeddings_apply_right`) from two closed embeddings to the finite family made of
`attachTreesInlPunctured` and the maps `attachTreesInrPunctured a`; the extensionality and
uniqueness lemmas adapt `ContinuousMap.ext_of_range_union_range` and
`ContinuousMap.eq_glueClosedEmbeddings` in the same way. The continuity is proved differently
here, by `LocallyFinite.continuous`.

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

/-- The pieces of the punctured domain of the attached domain: the image of the punctured domain
of `D`, and the images of the glued curves of the trees. -/
private def cover : Option (Fin n) → Set (D.attachTrees P T).punctured
  | none => range (D.attachTreesInlPunctured P T)
  | some a => range (D.attachTreesInrPunctured P T a)

/-- The maps `f` and `g a` on the pieces, through the inverses of the embeddings. -/
private def pieceMap : (i : Option (Fin n)) → cover D P T i → M
  | none => f ∘ (D.isEmbedding_attachTreesInlPunctured P T).toHomeomorph.symm
  | some a => g a ∘ (D.isEmbedding_attachTreesInrPunctured P T a).toHomeomorph.symm

private theorem pieceMap_none (y : D.punctured) :
    pieceMap D P T f g none ⟨D.attachTreesInlPunctured P T y, mem_range_self y⟩ = f y :=
  congrArg f ((D.isEmbedding_attachTreesInlPunctured P T).toHomeomorph_symm_apply y)

private theorem pieceMap_some (a : Fin n) (b : GluedCurve (T a).data) :
    pieceMap D P T f g (some a) ⟨D.attachTreesInrPunctured P T a b, mem_range_self b⟩ = g a b :=
  congrArg (g a) ((D.isEmbedding_attachTreesInrPunctured P T a).toHomeomorph_symm_apply b)

private theorem iUnion_cover : ⋃ i, cover D P T i = univ := by
  rw [← D.range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured P T,
    iUnion_option]
  rfl

/-- **Maps on the punctured domain of a trajectory domain with trees attached are equal** when
they agree on the image of the punctured domain of `D` and on the image of the glued curve of
every tree. -/
theorem ext_attachTrees {u v : (D.attachTrees P T).punctured → M}
    (hl : ∀ y, u (D.attachTreesInlPunctured P T y) = v (D.attachTreesInlPunctured P T y))
    (hr : ∀ a b, u (D.attachTreesInrPunctured P T a b) = v (D.attachTreesInrPunctured P T a b)) :
    u = v := by
  funext x
  have hx := mem_univ x
  rw [← D.range_attachTreesInlPunctured_union_iUnion_range_attachTreesInrPunctured P T] at hx
  obtain ⟨y, rfl⟩ | hx := hx
  · exact hl y
  · obtain ⟨a, b, rfl⟩ := mem_iUnion.1 hx
    exact hr a b

variable {D P T f g}

private theorem pieceMap_agree
    (hfg : ∀ a, g a (Quotient.mk _ ((T a).marking.point none)) =
      f ⟨_, P.mk_point_mem_punctured a⟩)
    (i j : Option (Fin n)) (x : (D.attachTrees P T).punctured) (hi : x ∈ cover D P T i)
    (hj : x ∈ cover D P T j) : pieceMap D P T f g i ⟨x, hi⟩ = pieceMap D P T f g j ⟨x, hj⟩ := by
  -- On the image of `D` and of `T a` at once, the point is the image of the mark of `T a`.
  have mixed (a : Fin n) (x) (hi : x ∈ cover D P T none) (hj : x ∈ cover D P T (some a)) :
      pieceMap D P T f g none ⟨x, hi⟩ = pieceMap D P T f g (some a) ⟨x, hj⟩ := by
    have hx : x ∈ range (D.attachTreesInlPunctured P T) ∩
        range (D.attachTreesInrPunctured P T a) := ⟨hi, hj⟩
    rw [D.range_attachTreesInlPunctured_inter_range_attachTreesInrPunctured P T a,
      mem_singleton_iff] at hx
    subst hx
    have hm := (D.attachTreesInrPunctured_mk_marking_point_none P T a).symm
    rw [pieceMap_none]
    simp_rw [hm]
    rw [pieceMap_some, hfg]
  match i, j with
  | none, none => rfl
  | none, some b => exact mixed b x hi hj
  | some a, none => exact (mixed a x hj hi).symm
  | some a, some b =>
    obtain rfl | hab := eq_or_ne a b
    · rfl
    · exact ((D.disjoint_range_attachTreesInrPunctured P T hab).ne_of_mem hi hj rfl).elim

variable (D P T f g)

/-- **A map on the punctured domain of a trajectory domain with trees attached**, glued from a
map `f` on the punctured domain of `D` and maps `g a` on the glued curves of the trees `T a`,
where `g a` takes at the mark of `T a` the value of `f` at the class of `P.point a`. -/
def attachTreesLift
    (hfg : ∀ a, g a (Quotient.mk _ ((T a).marking.point none)) =
      f ⟨_, P.mk_point_mem_punctured a⟩) :
    (D.attachTrees P T).punctured → M :=
  liftCover (cover D P T) (pieceMap D P T f g) (pieceMap_agree hfg) (iUnion_cover D P T)

variable (hfg : ∀ a, g a (Quotient.mk _ ((T a).marking.point none)) =
  f ⟨_, P.mk_point_mem_punctured a⟩)

/-- The glued map is the map that `Set.liftCover` glues from the maps on the pieces. -/
private theorem attachTreesLift_def : D.attachTreesLift P T f g hfg =
    liftCover (cover D P T) (pieceMap D P T f g) (pieceMap_agree hfg) (iUnion_cover D P T) :=
  (rfl)

/-- **The glued map reads as `f` on the punctured domain of `D`.** -/
@[simp]
theorem attachTreesLift_attachTreesInlPunctured (y : D.punctured) :
    D.attachTreesLift P T f g hfg (D.attachTreesInlPunctured P T y) = f y := by
  rw [attachTreesLift_def, liftCover_of_mem (i := none) (mem_range_self y), pieceMap_none]

/-- **The glued map reads as `g a` on the glued curve of `T a`.** -/
@[simp]
theorem attachTreesLift_attachTreesInrPunctured (a : Fin n) (b : GluedCurve (T a).data) :
    D.attachTreesLift P T f g hfg (D.attachTreesInrPunctured P T a b) = g a b := by
  rw [attachTreesLift_def, liftCover_of_mem (i := some a) (mem_range_self b), pieceMap_some]

/-- **The glued map is continuous** when `f` and every `g a` are. -/
theorem continuous_attachTreesLift [TopologicalSpace M] (hf : Continuous f)
    (hg : ∀ a, Continuous (g a)) : Continuous (D.attachTreesLift P T f g hfg) := by
  refine (locallyFinite_of_finite (cover D P T)).continuous (iUnion_cover D P T) ?_ ?_
  · rintro (_ | a)
    exacts [D.isClosed_range_attachTreesInlPunctured P T,
      D.isClosed_range_attachTreesInrPunctured P T a]
  · intro i
    have h : (cover D P T i).domRestrict (D.attachTreesLift P T f g hfg) =
        pieceMap D P T f g i := by
      ext x
      rw [domRestrict_apply, attachTreesLift_def, liftCover_coe]
    rw [continuousOn_iff_continuous_domRestrict, h]
    cases i with
    | none => exact hf.comp (Homeomorph.continuous _)
    | some a => exact (hg a).comp (Homeomorph.continuous _)

/-- **The glued map is the only map that reads as `f` on the punctured domain of `D` and as `g a`
on the glued curve of every tree `T a`.** -/
theorem attachTreesLift_unique {u : (D.attachTrees P T).punctured → M}
    (hl : ∀ y, u (D.attachTreesInlPunctured P T y) = f y)
    (hr : ∀ a b, u (D.attachTreesInrPunctured P T a b) = g a b) :
    u = D.attachTreesLift P T f g hfg :=
  D.ext_attachTrees P T (by simp [hl]) (by simp [hr])

end TrajectoryDomain

end SymplecticGeometry.Floer

end
