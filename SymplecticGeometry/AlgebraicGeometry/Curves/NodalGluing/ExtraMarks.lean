/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Perfect
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Topology.Perfect

/-!
# Adding marks until every component has enough special points

On a marked nodal curve with finitely many components, nodes and marks, whose components are
infinite sets, finitely many new marks can be added so that every component carries at least `k`
special points: put `k` new marks on each component, at points that are neither flag points nor
marks. The new marks are labelled by `Fin r`, the old ones keep their labels through `Sum.inl`
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_le_encard_specialPoints`). With `k = 3` and
components the Riemann sphere, this is how every tree of spheres becomes stable once enough marks
are added.

New marks can also break symmetry: given finitely many automorphisms of the nodal curve, whose
components are Hausdorff without isolated points, finitely many new marks can be added so that
the identity is the only one of them that fixes every new mark
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_and_eq_refl_of_forall_apply_eq`): each other
one moves some point that is neither a flag point nor a mark, since those points are dense, and
that point is made a mark.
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
  -- `k` points of each component, none of them special.
  have hinf (i : ι) : Infinite ((m.specialPoints i)ᶜ : Set (X i)) :=
    ((m.finite_specialPoints i).infinite_compl).to_subtype
  let a' (i : ι) : Fin k ↪ ((m.specialPoints i)ᶜ : Set (X i)) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let a (i : ι) : Fin k ↪ X i := (a' i).trans (Function.Embedding.subtype _)
  have ha (i : ι) (j : Fin k) : a i j ∉ m.specialPoints i :=
    (a' i j).property
  -- The new points, as a finite subset of the normalization.
  let b : ι × Fin k → Σ i, X i := fun p ↦ ⟨p.1, a p.1 p.2⟩
  obtain ⟨r, m', hm', -, hsp⟩ := m.exists_reindex_inl_eq_and_range_eq (finite_range b)
    fun _ ⟨p, hp⟩ ↦ hp ▸ ⟨fun h ↦ ha _ _ (mem_specialPoints_iff.2 (.inl h)),
      fun l h ↦ ha _ _ (mem_specialPoints_iff.2 (.inr ⟨l, h.symm⟩))⟩
  refine ⟨r, m', hm', fun i ↦ ?_⟩
  calc (k : ℕ∞) = (range (a i)).encard := by
        rw [(a i).injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ ≤ _ := encard_le_encard <| by
        rintro _ ⟨j, rfl⟩
        rw [hsp]
        exact .inr ⟨(i, j), rfl⟩

section Automorphisms

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]

/-- **Adding marks that only the identity fixes.** Let `G` be a finite set of automorphisms of a
nodal curve with finitely many nodes and marks, whose components are Hausdorff without isolated
points. There are `r` new marks, labelled by `Fin r`, which together with the marks of `m`,
labelled through `Sum.inl`, form a marking whose special points on each component contain those
of `m`, and such that the only element of `G` fixing each new mark is the identity. -/
theorem exists_reindex_inl_eq_and_eq_refl_of_forall_apply_eq [∀ i, T2Space (X i)]
    [∀ i, PerfectSpace (X i)] [Finite Flag] [Finite L] (m : Marking d L)
    {G : Set (Iso I n d d)} (hG : G.Finite) :
    ∃ (r : ℕ) (m' : Marking d (L ⊕ Fin r)), m'.reindex .inl = m ∧
      (∀ i, m.specialPoints i ⊆ m'.specialPoints i) ∧
      ∀ e ∈ G, (∀ k, e (m'.point (.inr k)) = m'.point (.inr k)) → e = Iso.refl I n d := by
  -- Every automorphism other than the identity moves a point that is not special, since the
  -- points that are not special are dense.
  have hdense : Dense (flagPointSet d ∪ range m.point)ᶜ :=
    ((flagPointSet_finite d).union (finite_range _)).dense_compl
  have hmove (e : ↥{e ∈ G | e ≠ Iso.refl I n d}) :
      ∃ x, x ∉ flagPointSet d ∪ range m.point ∧ (e : Iso I n d d) x ≠ x := by
    by_contra! h
    exact e.property.2 <| Iso.ext <| congrFun <|
      Continuous.ext_on hdense (e : Iso I n d d).continuous (Iso.refl I n d).continuous
        fun x hx ↦ (h x hx).trans (Iso.refl_apply x).symm
  choose p hp hpe using hmove
  have := (hG.subset (sep_subset G (· ≠ Iso.refl I n d))).to_subtype
  -- These points become the new marks.
  obtain ⟨r, m', hm', hr, hsp⟩ := m.exists_reindex_inl_eq_and_range_eq (finite_range p)
    fun _ ⟨e, he⟩ ↦ he ▸ by simpa [not_or, eq_comm] using hp e
  refine ⟨r, m', hm', fun i ↦ hsp i ▸ subset_union_left, fun e he hfix ↦ ?_⟩
  by_contra hne
  obtain ⟨k, hk⟩ : p ⟨e, he, hne⟩ ∈ range fun k ↦ m'.point (.inr k) := hr ▸ mem_range_self _
  exact hpe ⟨e, he, hne⟩ (hk ▸ hfix k)

end Automorphisms

end TauCeti.NodalGluing.Marking

end
