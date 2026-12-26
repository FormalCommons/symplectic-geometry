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
* `AffineBasis.coord_map_eq_coord`: an affine map carries the barycentric coordinates of a point
  with respect to an affine basis to those of its image with respect to the image basis.
* `AffineBasis.coord_apply_of_coe_eq_single`: with respect to an affine basis of a subspace of
  `ι → k` made of the standard basis vectors, the barycentric coordinates of a point are its
  entries.
* `mem_affineSpan_range_single_one`: a vector whose entries sum to `1` lies in the affine span of
  the standard basis vectors.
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

/-- Let `f` be an affine map, `b` an affine basis of an affine subspace `S` and `b'` one of an
affine subspace `S'` whose points are the images under `f` of those of `b`. A point `y` of `S`
whose image lies in `S'` has the same barycentric coordinates with respect to `b` as its image
with respect to `b'`. -/
theorem coord_map_eq_coord [Finite ι] {V₂ P₂ : Type*} [AddCommGroup V₂] [Module k V₂]
    [AddTorsor V₂ P₂] {S : AffineSubspace k P} {S' : AffineSubspace k P₂} [Nonempty S]
    [Nonempty S'] (b : AffineBasis ι k S) (b' : AffineBasis ι k S') (f : P →ᵃ[k] P₂)
    (hb : ∀ i, (b' i : P₂) = f (b i)) {y : P} (hy : y ∈ S) (hfy : f y ∈ S') (j : ι) :
    b'.coord j ⟨f y, hfy⟩ = b.coord j ⟨y, hy⟩ := by
  have := Fintype.ofFinite ι
  set c := fun j => b.coord j ⟨y, hy⟩
  have hc : ∑ j, c j = 1 := b.sum_coord_apply_eq_one _
  have h : (⟨f y, hfy⟩ : S') = Finset.univ.affineCombination k b' c := by
    apply Subtype.ext
    have h₁ := Finset.map_affineCombination Finset.univ (⇑b') c hc S'.subtype
    have h₂ := Finset.map_affineCombination Finset.univ (⇑b) c hc (f.comp S.subtype)
    rw [affineCombination_coord_eq_self] at h₂
    have e : (f.comp S.subtype) ∘ b = S'.subtype ∘ b' := funext fun i => by simp [hb]
    rw [e, ← h₁] at h₂
    simpa using h₂
  rw [h, b'.coord_apply_combination_of_mem (Finset.mem_univ j) hc]

/-- Let `b` be an affine basis of an affine subspace `S` of `ι → k` whose points are the standard
basis vectors `Pi.single i 1`. Then the barycentric coordinate of a point `x` of `S` at the index
`j` is its `j`-th entry. -/
theorem coord_apply_of_coe_eq_single [DecidableEq ι] {S : AffineSubspace k (ι → k)} [Nonempty S]
    (b : AffineBasis ι k S) (hb : ∀ i, (b i : ι → k) = Pi.single i 1) (j : ι) (x : S) :
    b.coord j x = (x : ι → k) j := by
  have : b.coord j = (LinearMap.proj j : (ι → k) →ₗ[k] k).toAffineMap.comp S.subtype :=
    AffineMap.ext_on b.tot fun _ ⟨i, hi⟩ => by
      subst hi; simp [AffineBasis.coord_apply, hb, Pi.single_apply]
  simp [this]

end AffineBasis

/-- A vector `x : ι → k` whose entries sum to `1` lies in the affine span of the standard basis
vectors `Pi.single i 1`: it is their affine combination with weights `x i`. -/
theorem mem_affineSpan_range_single_one {k ι : Type*} [Ring k] [Nontrivial k] [Fintype ι]
    [DecidableEq ι] {x : ι → k} (hx : ∑ i, x i = 1) :
    x ∈ affineSpan k (range fun i : ι => (Pi.single i 1 : ι → k)) := by
  have h := affineCombination_mem_affineSpan (s := Finset.univ) hx
    (fun i : ι => (Pi.single i 1 : ι → k))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hx] at h
  convert h
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end
