/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.Side
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Top simplices on the two sides of a codimension-one face

Let `L` be a geometric simplicial complex and `τ` a nonempty face of it. Two distinct faces `s`
and `s'` of `L` with one vertex more than `τ`, both containing `τ` and with the same affine span,
lie on the two sides of `τ` in that span: their vertices outside `τ` lie strictly on opposite
sides of `affineSpan ℝ τ`. Otherwise the point `c + ε • (a - c)` of the open simplex of `s`,
for `c` the centroid of `τ`, `a` the vertex of `s` outside `τ` and `ε > 0` small, also lies in the
closed simplex of `s'`, and the open simplices of a complex meet its closed simplices only in their
faces (Tau Ceti's `Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull`).

So in a given affine subspace whose direction has dimension `τ.card`, at most two faces of `L`
with `τ.card + 1` vertices contain `τ`: of three, two would have their outer vertices on the same
side. No finiteness of `L` is needed.

## Main results

* `Geometry.SimplicialComplex.sOppSide_affineSpan_of_affineSpan_eq`: two distinct faces with one
  vertex more than a common nonempty face `τ`, and with the same affine span, have their outer
  vertices strictly on opposite sides of `affineSpan ℝ τ`.
* `Geometry.SimplicialComplex.encard_setOf_subset_le_two`,
  `Geometry.SimplicialComplex.ncard_setOf_subset_le_two`: in an affine subspace whose direction
  has dimension `τ.card`, at most two faces with `τ.card + 1` vertices contain `τ`.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Geometry.SimplicialComplex

variable {L : SimplicialComplex ℝ E} {s s' τ : Finset E} {a b : E}

/-- Let `s` and `s'` be distinct faces of a geometric simplicial complex, each with one vertex
more than a common nonempty face `τ`, and with the same affine span. Then the vertex `a` of `s`
outside `τ` and the vertex `b` of `s'` outside `τ` lie strictly on opposite sides of the affine
span of `τ`. -/
theorem sOppSide_affineSpan_of_affineSpan_eq (hs : s ∈ L.faces) (hs' : s' ∈ L.faces)
    (hss' : s ≠ s') (hτs : τ ⊆ s) (hτs' : τ ⊆ s') (hτ : τ.Nonempty)
    (hcard : s.card = τ.card + 1) (hcard' : s'.card = τ.card + 1)
    (hspan : affineSpan ℝ (s : Set E) = affineSpan ℝ (s' : Set E)) (ha : a ∈ s) (haτ : a ∉ τ)
    (hb : b ∈ s') (hbτ : b ∉ τ) : (affineSpan ℝ (τ : Set E)).SOppSide a b := by
  classical
  set A := affineSpan ℝ (τ : Set E)
  have hbA : b ∉ A := (L.indep hs').notMem_affineSpan_of_subset hτs' hb hbτ
  have hsa : s = insert a τ :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha hτs)
      (by rw [Finset.card_insert_of_notMem haτ, hcard])).symm
  have hs'b : s' = insert b τ :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hτs')
      (by rw [Finset.card_insert_of_notMem hbτ, hcard'])).symm
  have hbs : b ∈ affineSpan ℝ (insert a (A : Set E)) := by
    rw [affineSpan_insert_affineSpan, ← Finset.coe_insert, ← hsa, hspan]
    exact subset_affineSpan ℝ _ hb
  have hA : (A : Set E).Nonempty := hτ.to_set.mono (subset_affineSpan ℝ _)
  refine ((AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert hA hbA hbs).resolve_left
    fun hsame => hss' ?_).symm
  -- Otherwise a point of the open simplex of `s` lies in the closed simplex of `s'`.
  obtain ⟨y, hy, hy'⟩ := Finset.nonempty_intrinsicInterior_convexHull_insert_inter_of_sSameSide
    (hsa ▸ L.indep hs) (AffineSubspace.sSameSide_comm.1 hsame)
  rw [← Finset.coe_insert, ← hsa] at hy
  rw [← Finset.coe_insert, ← hs'b] at hy'
  exact Finset.eq_of_subset_of_card_le (subset_of_mem_intrinsicInterior_of_mem_convexHull hs hs'
    hy hy') (by rw [hcard, hcard'])

/-- In an affine subspace `P` whose direction has dimension `τ.card`, for a nonempty finset `τ`,
at most two faces of a geometric simplicial complex with `τ.card + 1` vertices contain `τ`. -/
theorem encard_setOf_subset_le_two {P : AffineSubspace ℝ E} (hτ : τ.Nonempty)
    (hP : Module.finrank ℝ P.direction = τ.card) :
    {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}.encard ≤ 2 := by
  have : FiniteDimensional ℝ P.direction :=
    Module.finite_of_finrank_pos (by rw [hP]; exact hτ.card_pos)
  set S := {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}
  have hspan : ∀ s ∈ S, affineSpan ℝ (s : Set E) = P := by
    rintro s ⟨hs, -, hcard, hsP⟩
    have h := (L.indep hs).affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := P)
      (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact affineSpan_le.2 hsP)
      (by rw [Fintype.card_coe, hcard, hP])
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h
  have hvert : ∀ s ∈ S, ∃ a ∈ s, a ∉ τ := fun s ⟨_, hτs, hcard, _⟩ =>
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hτs, by
      rintro rfl; omega⟩)
  have hopp : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ a ∈ s, a ∉ τ → ∀ b ∈ s', b ∉ τ →
      (affineSpan ℝ (τ : Set E)).SOppSide a b :=
    fun s hs s' hs' hss' a ha haτ b hb hbτ =>
      sOppSide_affineSpan_of_affineSpan_eq hs.1 hs'.1 hss' hs.2.1 hs'.2.1 hτ hs.2.2.1 hs'.2.2.1
        ((hspan s hs).trans (hspan s' hs').symm) ha haτ hb hbτ
  by_contra h
  obtain ⟨t, htS, ht⟩ := Set.exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt
    (not_le.1 h))
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht
  have hx : x ∈ S := htS (by simp)
  have hy : y ∈ S := htS (by simp)
  have hz : z ∈ S := htS (by simp)
  obtain ⟨a, ha, haτ⟩ := hvert x hx
  obtain ⟨b, hb, hbτ⟩ := hvert y hy
  obtain ⟨c, hc, hcτ⟩ := hvert z hz
  exact ((hopp x hx y hy hxy a ha haτ b hb hbτ).trans
    (hopp y hy z hz hyz b hb hbτ c hc hcτ)).not_sOppSide (hopp x hx z hz hxz a ha haτ c hc hcτ)

/-- In an affine subspace `P` whose direction has dimension `τ.card`, for a nonempty finset `τ`,
at most two faces of a geometric simplicial complex with `τ.card + 1` vertices contain `τ`,
counted by `Set.ncard`. -/
theorem ncard_setOf_subset_le_two {P : AffineSubspace ℝ E} (hτ : τ.Nonempty)
    (hP : Module.finrank ℝ P.direction = τ.card) :
    {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}.ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.1 (encard_setOf_subset_le_two hτ hP)).2

end Geometry.SimplicialComplex

end
