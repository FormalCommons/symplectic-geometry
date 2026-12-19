/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# Special points of a marked nodal curve

Complements to Tau Ceti's `TauCeti.NodalGluing.Marking.specialPoints`, the set of points of a
normalization component that are flag points or marks: its unfolding
(`TauCeti.NodalGluing.Marking.specialPoints_def`), its finiteness when there are finitely many
nodes and labels (`TauCeti.NodalGluing.Marking.finite_specialPoints`), and its invariance under a
relabelling of the marks by a bijection (`TauCeti.NodalGluing.Marking.specialPoints_reindex`).
It also records that a mark is never a flag point
(`TauCeti.NodalGluing.Marking.point_ne_flagPoint`).
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

namespace Marking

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
