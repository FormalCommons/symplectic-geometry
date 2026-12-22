/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Affine bases of affine subspaces

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/Basis.lean`, for an affine basis of
an affine subspace `S`, seen as an affine space of its own.

## Main results

* `AffineBasis.affineSpan_range_coe`: the points of an affine basis of `S` span `S`.
* `AffineBasis.coord_comp_embedding_eq_coord`: if an affine basis `bt` of a subspace `Q` of `S`
  consists of some of the points of an affine basis `b` of `S`, then the barycentric coordinates
  of a point of `Q` with respect to `b`, at those points, are its coordinates with respect to `bt`.
-/

public section

open Set

namespace AffineBasis

variable {k V P ι ι' : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The points of an affine basis of an affine subspace `S` span `S`. -/
theorem affineSpan_range_coe {S : AffineSubspace k P} [Nonempty S] (b : AffineBasis ι k S) :
    affineSpan k (range fun i => (b i : P)) = S := by
  rw [show (fun i => (b i : P)) = S.subtype ∘ b from rfl, range_comp, ← AffineSubspace.map_span,
    b.tot]
  ext x
  exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩

/-- Let `b` be an affine basis of an affine subspace `S`, and `bt` one of an affine subspace `Q`
whose points are those of `b` at the indices `e j`. A point `y` of `S` that lies in `Q` has, at
the index `e j`, the same barycentric coordinate with respect to `b` as at the index `j` with
respect to `bt`. -/
theorem coord_comp_embedding_eq_coord [Finite ι'] {S Q : AffineSubspace k P} [Nonempty S]
    [Nonempty Q] (b : AffineBasis ι k S) (bt : AffineBasis ι' k Q) (e : ι' ↪ ι)
    (hbt : ∀ j, (bt j : P) = b (e j)) {y : P} (hyS : y ∈ S) (hyQ : y ∈ Q) (j : ι') :
    b.coord (e j) ⟨y, hyS⟩ = bt.coord j ⟨y, hyQ⟩ := by
  have := Fintype.ofFinite ι'
  set c := fun j => bt.coord j ⟨y, hyQ⟩
  have hc : ∑ j, c j = 1 := bt.sum_coord_apply_eq_one _
  set s := (Finset.univ : Finset ι').map e
  set w : ι → k := Function.extend e c 0
  have hwe : w ∘ e = c := funext fun j => e.injective.extend_apply c 0 j
  have hw : s.sum w = 1 := by
    rw [Finset.sum_map, ← hc]
    exact Finset.sum_congr rfl fun j _ => congrFun hwe j
  have hy : (⟨y, hyS⟩ : S) = s.affineCombination k b w := by
    apply Subtype.ext
    have h₁ := Finset.map_affineCombination s (⇑b) w hw S.subtype
    have h₂ := Finset.map_affineCombination Finset.univ (⇑bt) c hc Q.subtype
    rw [affineCombination_coord_eq_self] at h₂
    simp only [AffineSubspace.subtype_apply] at h₁ h₂
    have e₁ : (Q.subtype ∘ bt) = (S.subtype ∘ b) ∘ e := funext fun j => by simp [hbt]
    rw [e₁, ← hwe, ← Finset.affineCombination_map, ← h₁] at h₂
    exact h₂
  rw [hy, b.coord_apply_combination_of_mem (by simp [s]) hw]
  exact congrFun hwe j

end AffineBasis

end
