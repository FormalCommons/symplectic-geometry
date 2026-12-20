/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# Adding marks until every component has enough special points

On a marked nodal curve with finitely many components, nodes and marks, whose components are
infinite sets, finitely many new marks can be added so that every component carries at least `k`
special points: put `k` new marks on each component, at points that are neither flag points nor
marks. The new marks are labelled by `Fin r`, the old ones keep their labels through `Sum.inl`
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_le_encard_specialPoints`). With `k = 3` and
components the Riemann sphere, this is how every tree of spheres becomes stable once enough marks
are added.
-/

public section

open Set

namespace TauCeti.NodalGluing.Marking

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

/-- **Adding marks on every component.** On a marked nodal curve with finitely many components,
nodes and marks, whose components are infinite, there are `r` new marks, labelled by `Fin r`,
which together with the marks of `m`, labelled through `Sum.inl`, form a marking with at least `k`
special points on every component. -/
theorem exists_reindex_inl_eq_le_encard_specialPoints [Finite ι] [Finite Flag] [Finite L]
    [∀ i, Infinite (X i)] (m : Marking d L) (k : ℕ) :
    ∃ (r : ℕ) (m' : Marking d (L ⊕ Fin r)), m'.reindex .inl = m ∧
      ∀ i, (k : ℕ∞) ≤ (m'.specialPoints i).encard := by
  classical
  have := Fintype.ofFinite ι
  -- `k` points of each component, none of them special.
  have hinf (i : ι) : Infinite ((m.specialPoints i)ᶜ : Set (X i)) :=
    ((m.finite_specialPoints i).infinite_compl).to_subtype
  let a' (i : ι) : Fin k ↪ ((m.specialPoints i)ᶜ : Set (X i)) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let a (i : ι) : Fin k ↪ X i := (a' i).trans (Function.Embedding.subtype _)
  have ha (i : ι) (j : Fin k) : a i j ∉ m.specialPoints i :=
    (a' i j).property
  -- The new points, labelled by the pairs of a component and an index.
  let b : ι × Fin k → Σ i, X i := fun p ↦ ⟨p.1, a p.1 p.2⟩
  have hb : Function.Injective b := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact Prod.ext rfl ((a i).injective (eq_of_heq h))
  have hbm (l : L) (p : ι × Fin k) : m.point l ≠ b p := fun h ↦
    ha p.1 p.2 (mem_specialPoints_iff.2 (.inr ⟨l, h⟩))
  let e := (Fintype.equivFin (ι × Fin k)).symm
  refine ⟨Fintype.card (ι × Fin k),
    { point := Sum.elim m.point (b ∘ e)
      point_injective := ?_
      point_notMem_flagPointSet := ?_ }, ?_, fun i ↦ ?_⟩
  · rintro (l | j) (l' | j') h
    · exact congrArg _ (m.point_injective h)
    · exact (hbm l _ h).elim
    · exact (hbm l' _ h.symm).elim
    · exact congrArg _ (e.injective (hb h))
  · rintro (l | j)
    · exact m.point_notMem_flagPointSet l
    · exact fun h ↦ ha _ _ (mem_specialPoints_iff.2 (.inl h))
  · exact ext fun l ↦ point_reindex _ _ _
  · calc (k : ℕ∞) = (range (a i)).encard := by
          rw [(a i).injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      _ ≤ _ := encard_le_encard <| by
          rintro _ ⟨j, rfl⟩
          refine mem_specialPoints_iff.2 (.inr ⟨.inr (e.symm (i, j)), ?_⟩)
          exact congrArg b (e.apply_symm_apply (i, j))

end TauCeti.NodalGluing.Marking

end
