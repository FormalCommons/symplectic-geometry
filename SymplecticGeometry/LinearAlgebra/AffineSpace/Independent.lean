/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.GroupTheory.Perm.Fin

/-!
# Affinely independent finite sets

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/Independent.lean`.

## Main results

* `AffineIndependent.notMem_affineSpan_of_subset`: a point of an affinely independent finite set
  `s` lies outside the affine span of each subset `τ` of `s` that does not contain it.
* `AffineIndependent.affineSpan_eq_of_subset_of_card_eq_finrank_add_one`: an affinely
  independent finite set inside an affine subspace whose direction has dimension one less than
  its cardinality spans that subspace.
* `AffineIndependent.of_affineSpan_range_eq`: a finite family with the same affine span as an
  affinely independent family indexed by the same type is affinely independent.
* `AffineIndependent.cons_removeNth`: moving one point of an affinely independent tuple to the
  front keeps it affinely independent.
* `AffineIndependent.affineBasisOf`: an affinely independent family that spans an affine
  subspace `S` is an affine basis of `S`.
-/

public section

/-- A point `a` of an affinely independent finite set `s` lies outside the affine span of a
subset `τ` of `s` with `a ∉ τ`. -/
theorem AffineIndependent.notMem_affineSpan_of_subset {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {s τ : Finset P} {a : P}
    (hs : AffineIndependent k ((↑) : s → P)) (hτs : τ ⊆ s) (ha : a ∈ s) (haτ : a ∉ τ) :
    a ∉ affineSpan k (τ : Set P) := fun h =>
  hs.notMem_affineSpan_sdiff ⟨a, ha⟩ {y | (y : P) ∈ τ} <| affineSpan_mono k
    (s₂ := ((↑) : s → P) '' ({y | (y : P) ∈ τ} \ {⟨a, ha⟩})) (fun x hx =>
      ⟨⟨x, hτs hx⟩, ⟨hx, fun e => haτ (by obtain rfl : x = a := congrArg Subtype.val e; exact hx)⟩,
        rfl⟩) h

/-- An affinely independent finite set `s` that lies in an affine subspace `sp`, whose direction
has dimension one less than the cardinality of `s`, has affine span `sp`. This is the form of
`AffineIndependent.affineSpan_eq_of_le_of_card_eq_finrank_add_one` for the points of a finset. -/
theorem AffineIndependent.affineSpan_eq_of_subset_of_card_eq_finrank_add_one {k V P : Type*}
    [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {s : Finset P}
    {sp : AffineSubspace k P} [FiniteDimensional k sp.direction]
    (hs : AffineIndependent k ((↑) : s → P)) (hsp : (s : Set P) ⊆ sp)
    (hc : s.card = Module.finrank k sp.direction + 1) :
    affineSpan k (s : Set P) = sp := by
  have h := hs.affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := sp)
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact affineSpan_le.2 hsp)
    (by rw [Fintype.card_coe, hc])
  rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h

/-- A finite family `q` with the same affine span as an affinely independent family `p` indexed
by the same type is affinely independent. -/
theorem AffineIndependent.of_affineSpan_range_eq {k V P ι : Type*} [Ring k] [Nontrivial k]
    [OrzechProperty k] [AddCommGroup V] [Module k V] [AddTorsor V P] [Finite ι] {p q : ι → P}
    (hp : AffineIndependent k p) (h : affineSpan k (Set.range p) = affineSpan k (Set.range q)) :
    AffineIndependent k q := by
  have := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι
  · exact affineIndependent_of_subsingleton k q
  have hc : Fintype.card ι = Fintype.card ι - 1 + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  rw [affineIndependent_iff_finrank_vectorSpan_eq k _ hc] at hp ⊢
  rwa [← direction_affineSpan, ← h, direction_affineSpan]

namespace AffineIndependent

variable {k V P ι : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Moving the point `p i` of an affinely independent tuple `p` to the front, keeping the other
points in their order, gives an affinely independent tuple. -/
theorem cons_removeNth {n : ℕ} {p : Fin (n + 1) → P} (hp : AffineIndependent k p)
    (i : Fin (n + 1)) : AffineIndependent k (Fin.cons (p i) (i.removeNth p)) := by
  rw [Fin.cons_removeNth_eq_comp_cycleRange_symm]
  exact hp.comp_embedding i.cycleRange.symm.toEmbedding

/-- An affinely independent family `p` of points of an affine subspace `S` that spans `S` is an
affine basis of `S`. -/
noncomputable def affineBasisOf {p : ι → P} (hp : AffineIndependent k p) (S : AffineSubspace k P)
    [Nonempty S] (hpS : ∀ i, p i ∈ S) (hspan : affineSpan k (Set.range p) = S) :
    AffineBasis ι k S :=
  ⟨fun i => ⟨p i, hpS i⟩, AffineIndependent.of_comp S.subtype hp, by
      subst hspan
      have : Nonempty (Set.range p) := by
        obtain ⟨x⟩ := ‹Nonempty (affineSpan k (Set.range p))›
        exact ((affineSpan_nonempty (k := k)).1 ⟨(x : P), x.property⟩).to_subtype
      convert affineSpan_coe_preimage_eq_top (k := k) (Set.range p)
      ext x
      simp only [Set.mem_range, Set.mem_preimage]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy]⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩⟩

/-- The points of the affine basis `hp.affineBasisOf S hpS hspan` are those of `p`. -/
@[simp]
theorem coe_affineBasisOf {p : ι → P} (hp : AffineIndependent k p) (S : AffineSubspace k P)
    [Nonempty S] (hpS : ∀ i, p i ∈ S) (hspan : affineSpan k (Set.range p) = S) :
    ⇑(hp.affineBasisOf S hpS hspan) = fun i => ⟨p i, hpS i⟩ :=
  (rfl)

end AffineIndependent

end
