/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Projective
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.AddCircle
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Projection
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The homology of a pair times the circle

For a pair `(X, A)`, the circle `S = ℝ / pℤ` (`AddCircle p`, `p ≠ 0`) and coefficients in a
commutative ring `k`, this file describes the relative homology
`Hₙ(X × S, A × S ∪ X × ∅; k)` through bilinear cross products of pairs
(`TopCat.singularHomologyCrossRelPairBilinear`). With `k = ULift ℤ`
and `p = 1` these are the coefficients of the orientation modules and the model circle.

## Main results

* `TopCat.exists_eq_singularHomologyCrossRelPairBilinear_addCircle`: every class of
  `Hₙ₊₁(X × S, A × S ∪ X × ∅; k)` is `c₀ × [x₀] + c₁ × g`, for `c₀ ∈ Hₙ₊₁(X, A; k)`,
  `c₁ ∈ Hₙ(X, A; k)`, the class `[x₀]` of a point of `S` and the generator
  `g = AddCircle.singularHomologyGenerator p k` of `H₁(S; k)`.
* `TopCat.exists_eq_singularHomologyCrossRelPairBilinear_singularHomologyGenerator_iff`: such a
  class is `c₁ × g` exactly when the projection to `X` sends it to `0`.
* `TopCat.exists_eq_singularHomologyCrossRelPairBilinear_addCircle_zero`: in degree `0`, every
  class is `c₀ × [x₀]`, so the projection to `X` is injective there
  (`TopCat.singularHomologyMap_fst_addCircle_injective`).

The decomposition comes from the Künneth theorem for a pair times a space with projective
homology (`TopCat.isIso_singularHomologyKunnethRelPair_empty_of_projective`) and the homology of
the circle (`SymplecticGeometry/AlgebraicTopology/Singular/Circle/AddCircle.lean`): only the
summands of degrees `(n + 1, 0)` and `(n, 1)` survive. Through the Künneth map, a submodule that
contains every bilinear cross product of pairs is everything
(`TopCat.eq_top_of_forall_singularHomologyCrossRelPairBilinear_mem`, in
`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/Projective.lean`). The proofs adapt
those of Tau Ceti's `TopCat.surjective_singularHomologySphereProdMap` and
`TopCat.mem_range_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator_iff`
(`TauCeti/AlgebraicTopology/Singular/Kunneth/Sphere.lean`), which treat the absolute homology
of `Sᵈ⁺¹ × B`, to a pair times the circle. The kernel form uses the projection lemmas of
`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/Projection.lean`, which hold for any
space in place of the circle.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the Künneth
  formula (Theorem 3B.6) and its relative form.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicTopology

namespace TopCat

section AddCircle

variable {k : Type} [CommRing k] (X : TopCat.{0}) (A : Set X) (p : ℝ) [NeZero p]

/-- The Künneth map of the pair `(X, A)` and the circle `ℝ / pℤ`, with coefficients in a
commutative ring `k`, is an isomorphism: the homology of the circle is free. -/
instance isIso_singularHomologyKunnethRelPair_addCircle (n : ℕ) :
    IsIso (singularHomologyKunnethRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
      (ModuleCat.of k k) n) :=
  have (q : ℕ) : Projective (((singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (of (AddCircle p))) :=
    ModuleCat.projective_of_categoryTheory_projective _
  isIso_singularHomologyKunnethRelPair_empty_of_projective X _ A _ _ n

/-- The common step of the decompositions in every degree. Let `S = ℝ / pℤ`, let `[x₀]` be the
class of the point `x₀` in `H₀(S, ∅; k)` and `g` the generator
`AddCircle.singularHomologyGenerator` of `H₁(S, ∅; k)`, and write `×` for the bilinear cross
product of pairs. Let `L₁` be a submodule of `Hₙ(X × S, A × S ∪ X × ∅; k)` that contains every
cross product `c₁ × g` with `c₁ ∈ Hᵢ(X, A; k)`, `i + 1 = n`. Then every class of that module is
`c₀ × [x₀] + z` for some `c₀ ∈ Hₙ(X, A; k)` and `z ∈ L₁`. -/
private theorem exists_eq_singularHomologyCrossRelPairBilinear_add_mem (x₀ : AddCircle p) (n : ℕ)
    (L₁ : Submodule k ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) n : ModuleCat.{0} k))
    (hL₁ : ∀ i (h : i + 1 = n)
      (c₁ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) i : ModuleCat.{0} k)),
      singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ i 1 n h c₁
          ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
            (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k)) ∈ L₁)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) n : ModuleCat.{0} k)) :
    ∃ (c₀ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k)),
      ∃ z ∈ L₁, y = singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ n 0 n rfl c₀
          ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
            (ModuleCat.of k k) 0 (TauCeti.singularHomology₀Section (ModuleCat.of k k) x₀ 1)) +
        z := by
  let S := of (AddCircle p)
  let R := ModuleCat.of k k
  let E := TopPair.ofSubset (∅ : Set S)
  have : IsEmpty E.snd := inferInstanceAs (IsEmpty (∅ : Set S))
  -- The classes of the form `c₀ × [x₀] + z`.
  let L := LinearMap.range ((singularHomologyCrossRelPairBilinear k X S A ∅ n 0 n rfl).flip
      (E.singularHomologyπ R 0 (TauCeti.singularHomology₀Section R x₀ 1))) ⊔ L₁
  have hL : L = ⊤ := by
    refine eq_top_of_forall_singularHomologyCrossRelPairBilinear_mem X S A ∅ n L
      fun i j h a b ↦ ?_
    obtain ⟨b, rfl⟩ : ∃ b' : (((singularHomologyFunctor (ModuleCat.{0} k) j).obj R).obj S :
        ModuleCat.{0} k), E.singularHomologyπ R j b' = b :=
      (asIso (E.singularHomologyπ R j)).toLinearEquiv.surjective b
    rcases j with _ | _ | j
    · obtain rfl : i = n := by omega
      have hb : E.singularHomologyπ R 0 b = S.singularHomology₀ε R b •
          E.singularHomologyπ R 0 (TauCeti.singularHomology₀Section R x₀ 1) := by
        conv_lhs => rw [TauCeti.singularHomology₀_eq_smul_singularHomology₀Section x₀ b]
        exact map_smul _ _ _
      refine Submodule.mem_sup_left ⟨S.singularHomology₀ε R b • a, ?_⟩
      rw [hb, LinearMap.flip_apply, LinearMap.map_smul₂, LinearMap.map_smul]
    · have hb : E.singularHomologyπ R 1 b = AddCircle.singularHomologyGeneratorCoord p k b •
          E.singularHomologyπ R 1 (AddCircle.singularHomologyGenerator p k) := by
        conv_lhs =>
          rw [AddCircle.eq_singularHomologyGeneratorCoord_smul_singularHomologyGenerator p k b]
        exact map_smul _ _ _
      rw [hb, LinearMap.map_smul]
      exact Submodule.mem_sup_right (L₁.smul_mem _ (hL₁ i h a))
    · -- `H_q(S, ∅; k)` vanishes for `q ≥ 2`, as `H_q(S; k)` does.
      have := ModuleCat.subsingleton_of_isZero
        ((AddCircle.isZero_singularHomology_of_two_le p R (q := j + 2) (by omega)).of_iso
          (asIso (E.singularHomologyπ R (j + 2))).symm)
      rw [Subsingleton.elim (E.singularHomologyπ R (j + 2) b) 0, map_zero]
      exact L.zero_mem
  obtain ⟨_, ⟨c₀, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.1 (hL ▸ Submodule.mem_top : y ∈ L)
  exact ⟨c₀, z, hz, by rw [← hyz, LinearMap.flip_apply]⟩

/-- **The homology of `(X, A) × (ℝ / pℤ)` in positive degrees.** With coefficients in a
commutative ring `k`, every class `y ∈ Hₙ₊₁(X × S, A × S ∪ X × ∅; k)`, for the circle
`S = ℝ / pℤ`, is `c₀ × [x₀] + c₁ × g` for some `c₀ ∈ Hₙ₊₁(X, A; k)` and `c₁ ∈ Hₙ(X, A; k)`,
where `[x₀]` is the class of a point `x₀` of `S`, `g` the generator
`AddCircle.singularHomologyGenerator p k` of `H₁(S; k)`, and `×` is the bilinear cross product of
pairs. -/
theorem exists_eq_singularHomologyCrossRelPairBilinear_addCircle (x₀ : AddCircle p) (n : ℕ)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k)) :
    ∃ (c₀ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k))
      (c₁ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k)),
      y = singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ (n + 1) 0 (n + 1) rfl c₀
          ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
            (ModuleCat.of k k) 0 (TauCeti.singularHomology₀Section (ModuleCat.of k k) x₀ 1)) +
        singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ n 1 (n + 1) rfl c₁
          ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
            (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k)) := by
  obtain ⟨c₀, _, ⟨c₁, rfl⟩, rfl⟩ := exists_eq_singularHomologyCrossRelPairBilinear_add_mem X A p
    x₀ (n + 1) (LinearMap.range
      ((singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ n 1 (n + 1) rfl).flip
        ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
          (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k))))
    (fun i h c₁ ↦ by
      obtain rfl : i = n := by omega
      exact ⟨c₁, LinearMap.flip_apply _ _ _⟩) y
  exact ⟨c₀, c₁, by rw [LinearMap.flip_apply]⟩

/-- **The classes of `(X, A) × (ℝ / pℤ)` killed by the projection are cross products with the
generator.** With coefficients in a commutative ring `k`, a class
`y ∈ Hₙ₊₁(X × S, A × S ∪ X × ∅; k)`, for the circle `S = ℝ / pℤ`, is the bilinear cross product
`c₁ × g` of some `c₁ ∈ Hₙ(X, A; k)` with the generator `g = AddCircle.singularHomologyGenerator p k`
of `H₁(S; k)` if and only if the map of pairs induced by the projection to `X` sends `y` to `0`. -/
theorem exists_eq_singularHomologyCrossRelPairBilinear_singularHomologyGenerator_iff (n : ℕ)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k)) :
    (∃ c₁ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k),
      y = singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ n 1 (n + 1) rfl c₁
          ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
            (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k))) ↔
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X (of (AddCircle p)))
          (mapsTo_fst_preimage_union_snd_preimage_empty X (of (AddCircle p)) A))
        (ModuleCat.of k k) (n + 1) y = 0 := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨c₁, rfl⟩
    exact singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_eq_zero X _ A rfl
      one_ne_zero _ _
  · obtain ⟨c₀, c₁, rfl⟩ := exists_eq_singularHomologyCrossRelPairBilinear_addCircle X A p 0 n y
    rw [map_add,
      singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_singularHomology₀Section,
      singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_eq_zero X _ A rfl one_ne_zero,
      add_zero] at hy
    subst hy
    exact ⟨c₁, by rw [map_zero, LinearMap.zero_apply, zero_add]⟩


/-- **The homology of `(X, A) × (ℝ / pℤ)` in degree `0`.** With coefficients in a commutative
ring `k`, every class `y ∈ H₀(X × S, A × S ∪ X × ∅; k)`, for the circle `S = ℝ / pℤ`, is
`c₀ × [x₀]` for some `c₀ ∈ H₀(X, A; k)`, where `[x₀]` is the class of a point `x₀` of `S` and `×`
is the bilinear cross product of pairs. -/
theorem exists_eq_singularHomologyCrossRelPairBilinear_addCircle_zero (x₀ : AddCircle p)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) 0 : ModuleCat.{0} k)) :
    ∃ c₀ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) 0 : ModuleCat.{0} k),
      y = singularHomologyCrossRelPairBilinear k X (of (AddCircle p)) A ∅ 0 0 0 rfl c₀
        ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
          (ModuleCat.of k k) 0 (TauCeti.singularHomology₀Section (ModuleCat.of k k) x₀ 1)) := by
  obtain ⟨c₀, z, hz, rfl⟩ := exists_eq_singularHomologyCrossRelPairBilinear_add_mem X A p x₀ 0 ⊥
    (fun i h ↦ absurd h (by omega)) y
  exact ⟨c₀, by rw [(Submodule.mem_bot k).1 hz, add_zero]⟩

/-- **The projection is injective on `H₀` of `(X, A) × (ℝ / pℤ)`.** With coefficients in a
commutative ring `k`, the map of pairs `H₀(X × S, A × S ∪ X × ∅; k) ⟶ H₀(X, A; k)` induced by the
projection to `X`, for the circle `S = ℝ / pℤ`, is injective. -/
theorem singularHomologyMap_fst_addCircle_injective :
    Function.Injective (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (fst X (of (AddCircle p)))
        (mapsTo_fst_preimage_union_snd_preimage_empty X (of (AddCircle p)) A))
      (ModuleCat.of k k) 0) := by
  intro y y' hy
  obtain ⟨c, rfl⟩ := exists_eq_singularHomologyCrossRelPairBilinear_addCircle_zero X A p 0 y
  obtain ⟨c', rfl⟩ := exists_eq_singularHomologyCrossRelPairBilinear_addCircle_zero X A p 0 y'
  rw [singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_singularHomology₀Section,
    singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_singularHomology₀Section] at hy
  rw [hy]

end AddCircle

end TopCat
