/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Perfect
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Topology.Perfect

/-!
# Special points of a marked nodal curve

Complements to Tau Ceti's `TauCeti.NodalGluing.Marking.specialPoints`, the set of points of a
normalization component that are flag points or marks: its unfolding
(`TauCeti.NodalGluing.Marking.specialPoints_def`), its finiteness when there are finitely many
nodes and labels (`TauCeti.NodalGluing.Marking.finite_specialPoints`), and its invariance under a
relabelling of the marks by a bijection (`TauCeti.NodalGluing.Marking.specialPoints_reindex`).
A marking is determined by its marks (`TauCeti.NodalGluing.Marking.ext`), and relabelling along
embeddings of labels is functorial (`TauCeti.NodalGluing.Marking.reindex_refl`,
`TauCeti.NodalGluing.Marking.reindex_reindex`).
It also records that a mark is never a flag point
(`TauCeti.NodalGluing.Marking.point_ne_flagPoint`), which points of the normalization are glued
to a flag point (`TauCeti.NodalGluing.mk_eq_mk_flagPoint_iff`), that two points form a flag pair
exactly when they are the flag points of the two branches of one node
(`TauCeti.NodalGluing.flagRel_iff_exists_flagPoint`), that a component that no node joins to
itself injects into the glued curve, and embeds as a closed subset when it is compact
(`TauCeti.NodalGluing.injective_mk_sigmaMk`, `TauCeti.NodalGluing.isClosedEmbedding_mk_sigmaMk`),
and that the points of the
normalization that are not flag points are dense when the components have no isolated points
(`TauCeti.NodalGluing.dense_compl_flagPointSet_of_perfectSpace`).
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

/-- When the flag pairs are finitely many and the components are T1 spaces without isolated
points, the points of the normalization that are not flag points are dense. -/
theorem dense_compl_flagPointSet_of_perfectSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] [∀ i, PerfectSpace (X i)] [Finite Flag] (d : FlagPairData ι Flag X) :
    Dense (flagPointSet d)ᶜ := by
  simpa [Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite (flagPointSet_finite d)

/-- **The points glued to a flag point.** A point of the normalization has the same class in the
glued curve as the flag point selected by `p` exactly when it is that flag point or the other point
of the same flag pair. -/
theorem mk_eq_mk_flagPoint_iff {x : Σ i, X i} {p : Flag × Bool} :
    Quotient.mk (gluedRelSetoid d) x = Quotient.mk _ (flagPoint d p) ↔
      x = flagPoint d p ∨ x = flagPoint d (p.1, !p.2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact h)) with h | h
    · exact .inl h
    · have hx := (mem_flagPointSet_iff_exists_flagRel d x).2 ⟨_, h⟩
      rw [flagPointSet_eq_range] at hx
      obtain ⟨q, rfl⟩ := hx
      exact .inr (by rw [(flagRel_flagPoint_iff d _ _).1 (flagRel_symm d h)])
  · rintro (rfl | rfl)
    · rfl
    · rw [mk_flagPoint, mk_flagPoint]

/-- Two points are the two points of a flag pair exactly when they are the flag points of some
branch and of the other branch of its node. -/
theorem flagRel_iff_exists_flagPoint {x y : Σ i, X i} :
    flagRel d x y ↔ ∃ p : Flag × Bool, x = flagPoint d p ∧ y = flagPoint d (p.1, !p.2) := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hx, hy⟩ ↦ by rw [hx, hy, flagRel_flagPoint_iff]⟩
  obtain ⟨f, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (flagRel_def d x y).mp h
  · exact ⟨(f, false), by simpa using hx, by simpa using hy⟩
  · exact ⟨(f, true), by simpa using hx, by simpa using hy⟩

/-- **A component injects into the glued curve** when no node joins it to itself: two distinct
points of one normalization component never have the same class in the glued curve. -/
theorem injective_mk_sigmaMk (i : ι) (hd : ∀ f, d.fst f = i → d.snd f ≠ i) :
    Function.Injective fun x : X i ↦ Quotient.mk (gluedRelSetoid d) (⟨i, x⟩ : Σ i, X i) := by
  intro x y h
  rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact h)) with h | h
  · exact eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨f, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (flagRel_def d _ _).mp h
    · rw [fstPoint_def] at hx
      rw [sndPoint_def] at hy
      exact (hd f (Sigma.mk.inj hx).1.symm (Sigma.mk.inj hy).1.symm).elim
    · rw [sndPoint_def] at hx
      rw [fstPoint_def] at hy
      exact (hd f (Sigma.mk.inj hy).1.symm (Sigma.mk.inj hx).1.symm).elim

/-- **A compact component embeds in the glued curve** as a closed subset, when no node joins it to
itself, the components are Hausdorff and there are finitely many nodes. -/
theorem isClosedEmbedding_mk_sigmaMk [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [Finite Flag] (i : ι) (hd : ∀ f, d.fst f = i → d.snd f ≠ i) [CompactSpace (X i)] :
    Topology.IsClosedEmbedding
      fun x : X i ↦ Quotient.mk (gluedRelSetoid d) (⟨i, x⟩ : Σ i, X i) :=
  (continuous_quotient_mk'.comp continuous_sigmaMk).isClosedEmbedding (injective_mk_sigmaMk i hd)

namespace Marking

/-- A marking is determined by its marks. -/
@[ext]
theorem ext {m m' : Marking d L} (h : ∀ l, m.point l = m'.point l) : m = m' := by
  cases m
  cases m'
  congr
  exact funext h

/-- Relabelling along the identity of the labels does not change the marks. -/
@[simp]
theorem reindex_refl (m : Marking d L) : m.reindex (Function.Embedding.refl L) = m :=
  ext fun _ ↦ point_reindex _ _ _

/-- Relabelling twice is relabelling along the composite embedding of labels. -/
@[simp]
theorem reindex_reindex {L' L'' : Type*} (m : Marking d L) (e : L' ↪ L) (e' : L'' ↪ L') :
    (m.reindex e).reindex e' = m.reindex (e'.trans e) :=
  ext fun l ↦ by simp only [point_reindex, Function.Embedding.trans_apply]

/-- A mark is never a flag point. -/
theorem point_ne_flagPoint (m : Marking d L) (l : L) (p : Flag × Bool) :
    m.point l ≠ flagPoint d p :=
  fun h ↦ m.point_notMem_flagPointSet l (h ▸ (flagPointSet_eq_range d).symm ▸ ⟨p, rfl⟩)

/-- The special points of the component `i` are the points of `X i` whose image in the disjoint
union is a flag point or a mark. -/
theorem specialPoints_def (m : Marking d L) (i : ι) :
    m.specialPoints i = Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point) :=
  Set.ext fun _ ↦ mem_specialPoints_iff

/-- With finitely many flag pairs and labels, each component has finitely many special points. -/
theorem finite_specialPoints [Finite Flag] [Finite L] (m : Marking d L) (i : ι) :
    (m.specialPoints i).Finite := by
  rw [specialPoints_def]
  exact ((flagPointSet_finite d).union (finite_range _)).preimage sigma_mk_injective.injOn

/-- Relabelling the marks along a bijection of labels does not change the special points. -/
@[simp]
theorem specialPoints_reindex {L' : Type*} (m : Marking d L) (e : L' ≃ L) (i : ι) :
    (m.reindex e.toEmbedding).specialPoints i = m.specialPoints i := by
  ext x
  simp only [mem_specialPoints_iff, point_reindex, Equiv.coe_toEmbedding]
  exact or_congr_right (e.surjective.exists (p := fun l ↦ m.point l = ⟨i, x⟩)).symm

end Marking

end TauCeti.NodalGluing

end
