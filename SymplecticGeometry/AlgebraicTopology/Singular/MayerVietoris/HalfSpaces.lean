/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.Pair
import SymplecticGeometry.AlgebraicTopology.Singular.PairDeformation

/-!
# Relative classes of `V × ℝ` split along the two half-spaces

Let `V` be a topological space, `L ⊆ V` a subset and `s > 0`. In `V × ℝ` let
`K = L ×ˢ [-s, s]`, let `C₀ = V × {0}` and let `Z = (V × ℝ ∖ K) ∪ (C₀ ∩ K)`: the complement of `K`,
together with the slice of `K` at height `0`. Cut `V × ℝ` into the closed half-spaces
`F₊ = V × [0, ∞)` and `F₋ = V × (-∞, 0]`. This file shows that the map
`Hₙ(F₊, (F₊ ∖ K) ∪ C₀) ⊞ Hₙ(F₋, (F₋ ∖ K) ∪ C₀) ⟶ Hₙ(V × ℝ, Z)` induced by the two inclusions of
pairs is an isomorphism in every degree, for coefficients in any object of an abelian category
(`TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces`). Nothing is asked of `V` or `L`.

The proof thickens the half-spaces to the open sets `U = V × (-δ, ∞)` and `U' = V × (-∞, δ)` for
some `0 < δ < s`, and applies the Mayer–Vietoris sequence of the pairs `(U, U ∩ Z)` and
`(U', U' ∩ Z)` (`TopCat.isIso_pairMayerVietorisFromBiprod_of_isOpen`):

* the inclusion `(F₊, (F₊ ∖ K) ∪ C₀) ⟶ (U, U ∩ Z)` induces isomorphisms, since the straight-line
  homotopy from `t` to `max t 0` deforms `U` into `F₊` and `U ∩ Z` into `(F₊ ∖ K) ∪ C₀`; a point
  of `U ∩ Z` below height `0` lies over `V ∖ L`, as `-s < -δ`. The same holds for `F₋` and `U'`;
* the pair `(U ∩ U', U ∩ U' ∩ Z)` has no homology, since `(v, t) ↦ (v, (1 - τ) t)` deforms
  `U ∩ U'` into `C₀` while keeping `U ∩ U' ∩ Z` inside itself.

The first step applies `TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation`
and the second `TopPair.isZero_singularHomology_ofInclusion_of_deformation`, both from
`SymplecticGeometry/AlgebraicTopology/Singular/PairDeformation.lean`.

The same deformation `(v, t) ↦ (v, (1 - τ) t)` also shows that the slice
`(V × {0}, (V ∖ L) × {0})` has the relative homology of the band of height in `[0, s)` above it,
taken as the points at height `0` or over `V ∖ L`, relative to those over `V ∖ L`
(`TopPair.isIso_singularHomologyMap_zeroSlice_heightLT`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (homotopy
  invariance) and Section 2.2 (the relative Mayer–Vietoris sequence).
-/

public section

open CategoryTheory Limits Set
open scoped unitInterval

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

section HalfSpaces

variable {V : Type w} (L : Set V) (s : ℝ)

/-- The block `K = L ×ˢ [-s, s]` of `V × ℝ`. -/
private abbrev blockK : Set (V × ℝ) := L ×ˢ Icc (-s) s

/-- The subspace `Z = (V × ℝ ∖ K) ∪ (C₀ ∩ K)` of `V × ℝ`. -/
private abbrev blockZ : Set (V × ℝ) := (blockK L s)ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ blockK L s)

/-- The subspace `(F₊ ∖ K) ∪ C₀` of the upper half-space. -/
private abbrev upperRel : Set (V × ℝ) := (Prod.snd ⁻¹' Ici 0 \ blockK L s) ∪ Prod.snd ⁻¹' {0}

/-- The subspace `(F₋ ∖ K) ∪ C₀` of the lower half-space. -/
private abbrev lowerRel : Set (V × ℝ) := (Prod.snd ⁻¹' Iic 0 \ blockK L s) ∪ Prod.snd ⁻¹' {0}

variable {L s}

/-- A point of `Z` off height `0` and between heights `-s` and `s` lies over `V ∖ L`. -/
private lemma notMem_of_mem_blockZ {p : V × ℝ} (hp : p ∈ blockZ L s) (h0 : p.2 ≠ 0)
    (h₁ : -s ≤ p.2) (h₂ : p.2 ≤ s) : p.1 ∉ L := by
  rintro hL
  rcases hp with hp | ⟨hp, -⟩
  · exact hp ⟨hL, h₁, h₂⟩
  · exact h0 hp

/-- A point over `V ∖ L`, or at height `0`, lies in `Z`. -/
private lemma mem_blockZ {p : V × ℝ} (hp : p.1 ∉ L ∨ p.2 = 0) : p ∈ blockZ L s := by
  rcases hp with hp | hp
  · exact Or.inl fun h ↦ hp h.1
  · by_cases hK : p ∈ blockK L s
    · exact Or.inr ⟨hp, hK⟩
    · exact Or.inl hK

private lemma upperRel_subset : upperRel L s ⊆ Prod.snd ⁻¹' Ici 0 :=
  union_subset sdiff_subset fun _ _ ↦ by simp_all

private lemma lowerRel_subset : lowerRel L s ⊆ Prod.snd ⁻¹' Iic 0 :=
  union_subset sdiff_subset fun _ _ ↦ by simp_all

private lemma upper_subset {δ : ℝ} (hδ : 0 < δ) :
    (Prod.snd ⁻¹' Ici 0 : Set (V × ℝ)) ⊆ Prod.snd ⁻¹' Ioi (-δ) :=
  fun p hp ↦ by simp only [mem_preimage, mem_Ici, mem_Ioi] at hp ⊢; linarith

private lemma lower_subset {δ : ℝ} (hδ : 0 < δ) :
    (Prod.snd ⁻¹' Iic 0 : Set (V × ℝ)) ⊆ Prod.snd ⁻¹' Iio δ :=
  fun p hp ↦ by simp only [mem_preimage, mem_Iic, mem_Iio] at hp ⊢; linarith

private lemma upperRel_subset_inter {δ : ℝ} (hδ : 0 < δ) :
    upperRel L s ⊆ Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s := by
  rintro p (⟨hp, hK⟩ | hp)
  · exact ⟨upper_subset hδ hp, Or.inl hK⟩
  · exact ⟨upper_subset hδ (upperRel_subset (L := L) (s := s) (Or.inr hp)), mem_blockZ (Or.inr hp)⟩

private lemma lowerRel_subset_inter {δ : ℝ} (hδ : 0 < δ) :
    lowerRel L s ⊆ Prod.snd ⁻¹' Iio δ ∩ blockZ L s := by
  rintro p (⟨hp, hK⟩ | hp)
  · exact ⟨lower_subset hδ hp, Or.inl hK⟩
  · exact ⟨lower_subset hδ (lowerRel_subset (L := L) (s := s) (Or.inr hp)), mem_blockZ (Or.inr hp)⟩

variable [TopologicalSpace V] (L) {δ : ℝ} (hδ : 0 < δ) (hδs : δ < s)
include hδ hδs

omit hδ in
/-- The pair `(U ∩ U', U ∩ U' ∩ Z)`, for `U = V × (-δ, ∞)` and `U' = V × (-∞, δ)`, has no
homology: `(v, t) ↦ (v, (1 - τ) t)` deforms `U ∩ U'` into `V × {0}` within `U ∩ U'`, while keeping
`U ∩ U' ∩ Z` inside itself. -/
private lemma isZero_singularHomology_inter (m : ℕ) :
    IsZero ((ofInclusion (X := TopCat.of (V × ℝ)) (inter_subset_inter
      (inter_subset_left : Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s ⊆ _)
      (inter_subset_left : Prod.snd ⁻¹' Iio δ ∩ blockZ L s ⊆ _))).singularHomology R m) := by
  -- The points of `U ∩ U'` have heights in `(-δ, δ)`, and so do those of the deformation.
  have hW {p : V × ℝ} (τ : I) (hp : p ∈ Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ) :
      ((p.1, (1 - (τ : ℝ)) * p.2) : V × ℝ) ∈ Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ := by
    obtain ⟨hp₁, hp₂⟩ := hp
    simp only [mem_preimage, mem_Ioi, mem_Iio] at hp₁ hp₂
    have := unitInterval.nonneg τ
    have := unitInterval.le_one τ
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
    constructor <;>
      rcases le_total 0 p.2 with _ | _ <;> nlinarith
  -- The deformation keeps `Z` inside `Z` on `U ∩ U'`.
  have hZ {p : V × ℝ} (τ : I) (hp : p ∈ Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ)
      (hz : p ∈ blockZ L s) : ((p.1, (1 - (τ : ℝ)) * p.2) : V × ℝ) ∈ blockZ L s := by
    obtain ⟨hp₁, hp₂⟩ := hp
    simp only [mem_preimage, mem_Ioi, mem_Iio] at hp₁ hp₂
    by_cases h0 : p.2 = 0
    · exact mem_blockZ (Or.inr (by simp [h0]))
    · exact mem_blockZ (Or.inl (notMem_of_mem_blockZ (p := p) hz h0 (by linarith) (by linarith)))
  have hSB : (Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s) ∩ (Prod.snd ⁻¹' Iio δ ∩ blockZ L s) ⊆
      Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ := inter_subset_inter inter_subset_left
    inter_subset_left
  let H : I × ↥(Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ : Set (V × ℝ)) → V × ℝ :=
    fun p ↦ ((p.2 : V × ℝ).1, (1 - (p.1 : ℝ)) * (p.2 : V × ℝ).2)
  have h₁ (x : ↥(Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ : Set (V × ℝ))) :
      H (1, x) ∈ (Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s) ∩ (Prod.snd ⁻¹' Iio δ ∩ blockZ L s) := by
    have hz : ((x : V × ℝ).1, (0 : ℝ)) ∈ blockZ L s := mem_blockZ (Or.inr rfl)
    have := hW 1 x.property
    simp only [Icc.coe_one, sub_self, zero_mul] at this
    have e : H (1, x) = ((x : V × ℝ).1, 0) := by simp [H]
    rw [e]
    exact ⟨⟨this.1, hz⟩, this.2, hz⟩
  have hS (τ : I) (x : ↥(Prod.snd ⁻¹' Ioi (-δ) ∩ Prod.snd ⁻¹' Iio δ : Set (V × ℝ)))
      (hx : (x : V × ℝ) ∈ (Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s) ∩
        (Prod.snd ⁻¹' Iio δ ∩ blockZ L s)) :
      H (τ, x) ∈ (Prod.snd ⁻¹' Ioi (-δ) ∩ blockZ L s) ∩ (Prod.snd ⁻¹' Iio δ ∩ blockZ L s) :=
    ⟨⟨(hW τ x.property).1, hZ τ x.property hx.1.2⟩, (hW τ x.property).2,
      hZ τ x.property hx.1.2⟩
  exact isZero_singularHomology_ofInclusion_of_deformation (X := TopCat.of (V × ℝ)) R hSB H
    (by fun_prop) (fun p ↦ hW p.1 p.2.property) (fun x ↦ by simp [H]) h₁ hS m

/-- The inclusion `(F₊, (F₊ ∖ K) ∪ C₀) ⟶ (U, U ∩ Z)` induces isomorphisms: the straight-line
homotopy from `t` to `max t 0` deforms the second pair into the first. -/
private lemma isIso_singularHomologyMap_upper (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of (V × ℝ)) (upperRel_subset (L := L) (s := s)) inter_subset_left
      (ContinuousMap.inclusion (upper_subset hδ)) fun _ hx ↦ upperRel_subset_inter hδ hx) R n) := by
  refine isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation
    (X := TopCat.of (V × ℝ)) R
    _ _ _ _ (fun p ↦ ((p.2 : V × ℝ).1, (p.2 : V × ℝ).2 - p.1 * min (p.2 : V × ℝ).2 0))
    (by fun_prop) ?hB ?h₀ ?h₁ ?hA ?hB' ?h₁' ?hA' n
  case hB =>
    rintro ⟨τ, p, hp⟩
    simp only [mem_preimage, mem_Ioi] at hp ⊢
    have := unitInterval.nonneg τ
    have := unitInterval.le_one τ
    rcases le_total 0 p.2 with h | h
    · rw [min_eq_right h]; linarith
    · rw [min_eq_left h]; nlinarith
  case h₀ =>
    rintro ⟨p, -⟩
    simp
  case h₁ =>
    rintro ⟨p, -⟩
    simp only [mem_preimage, mem_Ici, Icc.coe_one, one_mul, sub_nonneg]
    exact min_le_left _ _
  case hA =>
    rintro τ ⟨p, _⟩ hp
    rw [mem_preimage, mem_Ici] at hp
    simpa [min_eq_right hp] using hp
  case hB' =>
    rintro τ ⟨p, hpU⟩ ⟨-, hpZ⟩
    by_cases h : 0 ≤ p.2
    · convert (⟨hpU, hpZ⟩ : p ∈ (Prod.snd ⁻¹' Ioi (-δ) : Set (V × ℝ)) ∩ blockZ L s) using 1
      simp [min_eq_right h]
    · rw [not_le] at h
      simp only [mem_preimage, mem_Ioi] at hpU
      have := unitInterval.nonneg τ
      have := unitInterval.le_one τ
      refine ⟨?_, mem_blockZ (Or.inl (notMem_of_mem_blockZ (p := p) hpZ h.ne (by linarith)
        (by linarith)))⟩
      simp only [mem_preimage, mem_Ioi]
      rw [min_eq_left h.le]; nlinarith
  case h₁' =>
    rintro ⟨p, hpU⟩ ⟨-, hpZ⟩
    rcases le_total 0 p.2 with h | h
    · by_cases hK : p ∈ blockK L s
      · right
        simp only [mem_preimage, mem_singleton_iff, min_eq_right h]
        rcases hpZ with hpZ | ⟨hpZ, -⟩
        · exact absurd hK hpZ
        · simpa using hpZ
      · left
        convert (⟨h, hK⟩ : p ∈ (Prod.snd ⁻¹' Ici 0 : Set (V × ℝ)) \ blockK L s) using 1
        simp [min_eq_right h]
    · right
      simp [min_eq_left h]
  case hA' =>
    rintro τ ⟨p, -⟩ (hp : p ∈ _)
    have h : 0 ≤ p.2 := mem_Ici.1 (upperRel_subset hp)
    convert hp using 1
    simp [min_eq_right h]

/-- The inclusion `(F₋, (F₋ ∖ K) ∪ C₀) ⟶ (U', U' ∩ Z)` induces isomorphisms: the straight-line
homotopy from `t` to `min t 0` deforms the second pair into the first. -/
private lemma isIso_singularHomologyMap_lower (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of (V × ℝ)) (lowerRel_subset (L := L) (s := s)) inter_subset_left
      (ContinuousMap.inclusion (lower_subset hδ)) fun _ hx ↦ lowerRel_subset_inter hδ hx) R n) := by
  refine isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation
    (X := TopCat.of (V × ℝ)) R
    _ _ _ _ (fun p ↦ ((p.2 : V × ℝ).1, (p.2 : V × ℝ).2 - p.1 * max (p.2 : V × ℝ).2 0))
    (by fun_prop) ?hB ?h₀ ?h₁ ?hA ?hB' ?h₁' ?hA' n
  case hB =>
    rintro ⟨τ, p, hp⟩
    simp only [mem_preimage, mem_Iio] at hp ⊢
    have := unitInterval.nonneg τ
    have := unitInterval.le_one τ
    rcases le_total p.2 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; nlinarith
  case h₀ =>
    rintro ⟨p, -⟩
    simp
  case h₁ =>
    rintro ⟨p, -⟩
    simp only [mem_preimage, mem_Iic, Icc.coe_one, one_mul, sub_nonpos]
    exact le_max_left _ _
  case hA =>
    rintro τ ⟨p, _⟩ hp
    rw [mem_preimage, mem_Iic] at hp
    simpa [max_eq_right hp] using hp
  case hB' =>
    rintro τ ⟨p, hpU⟩ ⟨-, hpZ⟩
    by_cases h : p.2 ≤ 0
    · convert (⟨hpU, hpZ⟩ : p ∈ (Prod.snd ⁻¹' Iio δ : Set (V × ℝ)) ∩ blockZ L s) using 1
      simp [max_eq_right h]
    · rw [not_le] at h
      simp only [mem_preimage, mem_Iio] at hpU
      have := unitInterval.nonneg τ
      have := unitInterval.le_one τ
      refine ⟨?_, mem_blockZ (Or.inl (notMem_of_mem_blockZ (p := p) hpZ h.ne' (by linarith)
        (by linarith)))⟩
      simp only [mem_preimage, mem_Iio]
      rw [max_eq_left h.le]; nlinarith
  case h₁' =>
    rintro ⟨p, hpU⟩ ⟨-, hpZ⟩
    rcases le_total p.2 0 with h | h
    · by_cases hK : p ∈ blockK L s
      · right
        simp only [mem_preimage, mem_singleton_iff, max_eq_right h]
        rcases hpZ with hpZ | ⟨hpZ, -⟩
        · exact absurd hK hpZ
        · simpa using hpZ
      · left
        convert (⟨h, hK⟩ : p ∈ (Prod.snd ⁻¹' Iic 0 : Set (V × ℝ)) \ blockK L s) using 1
        simp [max_eq_right h]
    · right
      simp [max_eq_left h]
  case hA' =>
    rintro τ ⟨p, -⟩ (hp : p ∈ _)
    have h : p.2 ≤ 0 := mem_Iic.1 (lowerRel_subset hp)
    convert hp using 1
    simp [max_eq_right h]

omit hδ hδs

/-- **Relative classes of `V × ℝ` split along the two half-spaces.** Let `L ⊆ V` and `s > 0`, let
`K = L ×ˢ [-s, s]` and `C₀ = V × {0}` in `V × ℝ`, and let `Z = (V × ℝ ∖ K) ∪ (C₀ ∩ K)`. Then the map
`Hₙ(F₊, (F₊ ∖ K) ∪ C₀) ⊞ Hₙ(F₋, (F₋ ∖ K) ∪ C₀) ⟶ Hₙ(V × ℝ, Z)` induced by the inclusions of pairs,
where `F₊ = V × [0, ∞)` and `F₋ = V × (-∞, 0]`, is an isomorphism in every degree `n`. -/
theorem isIso_biprodDesc_singularHomologyMap_halfSpaces (hs : 0 < s) (n : ℕ) :
    IsIso (biprod.desc
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
        (Y := TopCat.of (V × ℝ))
        (s := (Prod.snd ⁻¹' Ici 0 \ L ×ˢ Icc (-s) s) ∪ Prod.snd ⁻¹' {0})
        (t := Prod.snd ⁻¹' Ici 0)
        (s' := (L ×ˢ Icc (-s) s)ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ L ×ˢ Icc (-s) s))
        (union_subset sdiff_subset fun _ _ ↦ by simp_all) (subset_univ _)
        (ContinuousMap.inclusion (subset_univ _)) fun p hp ↦ by
          rcases hp with ⟨-, hp⟩ | hp
          · exact Or.inl hp
          · by_cases hK : (p : V × ℝ) ∈ L ×ˢ Icc (-s) s
            · exact Or.inr ⟨hp, hK⟩
            · exact Or.inl hK) R n)
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
        (Y := TopCat.of (V × ℝ))
        (s := (Prod.snd ⁻¹' Iic 0 \ L ×ˢ Icc (-s) s) ∪ Prod.snd ⁻¹' {0})
        (t := Prod.snd ⁻¹' Iic 0)
        (s' := (L ×ˢ Icc (-s) s)ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ L ×ˢ Icc (-s) s))
        (union_subset sdiff_subset fun _ _ ↦ by simp_all) (subset_univ _)
        (ContinuousMap.inclusion (subset_univ _)) fun p hp ↦ by
          rcases hp with ⟨-, hp⟩ | hp
          · exact Or.inl hp
          · by_cases hK : (p : V × ℝ) ∈ L ×ˢ Icc (-s) s
            · exact Or.inr ⟨hp, hK⟩
            · exact Or.inl hK) R n)) := by
  -- Thicken the half-spaces to the open sets `U = V × (-δ, ∞)` and `U' = V × (-∞, δ)`, with
  -- `δ = s / 2`, and apply the Mayer–Vietoris sequence of `(U, U ∩ Z)` and `(U', U' ∩ Z)`.
  have hδ : 0 < s / 2 := half_pos hs
  have hδs : s / 2 < s := half_lt_self hs
  let Z := blockZ L s
  let U : Set (V × ℝ) := Prod.snd ⁻¹' Ioi (-(s / 2))
  let U' : Set (V × ℝ) := Prod.snd ⁻¹' Iio (s / 2)
  have hU : IsOpen (X := TopCat.of (V × ℝ)) U := isOpen_Ioi.preimage continuous_snd
  have hU' : IsOpen (X := TopCat.of (V × ℝ)) U' := isOpen_Iio.preimage continuous_snd
  have hMV := TopCat.isIso_pairMayerVietorisFromBiprod_of_isOpen R (X := TopCat.of (V × ℝ)) Z hU
    hU' (isZero_singularHomology_inter R L hδs n)
    fun m _ ↦ isZero_singularHomology_inter R L hδs m
  let fp := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of (V × ℝ)) (upperRel_subset (L := L) (s := s)) inter_subset_left
    (ContinuousMap.inclusion (upper_subset hδ)) fun _ hx ↦ upperRel_subset_inter hδ hx) R n
  let fm := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of (V × ℝ)) (lowerRel_subset (L := L) (s := s)) inter_subset_left
    (ContinuousMap.inclusion (lower_subset hδ)) fun _ hx ↦ lowerRel_subset_inter hδ hx) R n
  have : IsIso fp := isIso_singularHomologyMap_upper R L hδ hδs n
  have : IsIso fm := isIso_singularHomologyMap_lower R L hδ hδs n
  -- The pair `(U ∪ U', (U ∩ Z) ∪ (U' ∩ Z))` is the pair `(V × ℝ, Z)`.
  have hUU' : U ∪ U' = univ := eq_univ_of_forall fun p ↦ by
    simp only [U, U', mem_union, mem_preimage, mem_Ioi, mem_Iio]
    rcases lt_or_ge p.2 (s / 2) with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  have hUZ : (U ∩ Z) ∪ (U' ∩ Z) = Z := by rw [← union_inter_distrib_right, hUU', univ_inter]
  let j := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of (V × ℝ)) (union_subset_union (inter_subset_left : U ∩ Z ⊆ U)
      (inter_subset_left : U' ∩ Z ⊆ U')) (subset_univ Z) (ContinuousMap.inclusion (subset_univ _))
    fun x hx ↦ hUZ.subset hx) R n
  have hj : IsIso j := by
    have h := isIso_singularHomologyMap_ofInclusion_congr R (X := TopCat.of (V × ℝ))
      (Y := TopCat.of (V × ℝ)) id (h := union_subset_union (inter_subset_left : U ∩ Z ⊆ U)
        (inter_subset_left : U' ∩ Z ⊆ U')) (h' := subset_univ Z) (h₁ := subset_univ Z)
      (h₁' := subset_univ Z) hUZ hUU' rfl rfl
      (ofInclusionMap _ _ (ContinuousMap.inclusion (subset_univ _)) fun x hx ↦ hUZ.subset hx)
      (ofInclusionMap _ _ (ContinuousMap.id _) fun _ hx ↦ hx)
      (fun x ↦ congrArg Subtype.val (ofInclusionMap_fst_apply _ _ x))
      (fun x ↦ congrArg Subtype.val (ofInclusionMap_fst_apply _ _ x)) n
    rw [ofInclusionMap_id, singularHomologyMap_id] at h
    exact h.2 inferInstance
  -- The sum map factors through the two isomorphisms of the half-spaces, the Mayer–Vietoris sum
  -- map, and `j`.
  have : IsIso (biprod.map fp fm ≫ TopCat.pairMayerVietorisFromBiprod R
      (inter_subset_left : U ∩ Z ⊆ U) (inter_subset_left : U' ∩ Z ⊆ U') n ≫ j) := by
    have := isIso_of_mono_of_epi (biprod.map fp fm)
    infer_instance
  convert this using 1
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc, biprod.inr_desc, biprod.inl_map_assoc, biprod.inr_map_assoc,
      TopCat.inl_pairMayerVietorisFromBiprod_assoc, TopCat.inr_pairMayerVietorisFromBiprod_assoc,
      fp, fm, j, ← singularHomologyMap_comp, ← ofInclusionMap_comp,
      ContinuousMap.inclusion_comp_inclusion]

end HalfSpaces

section ZeroSlice

variable {V : Type w} [TopologicalSpace V]

/-- **The slice at height `0` and a band above it.** Let `L ⊆ V` and `s > 0`. In `V × ℝ`, the
inclusion of the pair `(V × {0}, (V ∖ L) × {0})` into the pair of the points of height in
`[0, s)` that lie at height `0` or outside `L × ℝ`, relative to those that lie outside `L × ℝ`,
induces an isomorphism on relative singular homology in every degree `n`. -/
theorem isIso_singularHomologyMap_zeroSlice_heightLT (L : Set V) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of (V × ℝ)) (s := {p | p.2 = 0 ∧ p.1 ∉ L}) (t := {p | p.2 = 0})
      (s' := {p | 0 ≤ p.2 ∧ p.2 < s ∧ p.1 ∉ L})
      (t' := {p | 0 ≤ p.2 ∧ p.2 < s ∧ (p.2 = 0 ∨ p.1 ∉ L)}) (fun _ hp ↦ hp.1)
      (fun _ hp ↦ ⟨hp.1, hp.2.1, Or.inr hp.2.2⟩)
      (ContinuousMap.inclusion fun p (hp : p.2 = 0) ↦ ⟨hp.ge, hp.le.trans_lt hs, Or.inl hp⟩)
      fun _ hp ↦ ⟨hp.1.ge, hp.1.le.trans_lt hs, hp.2⟩) R n) := by
  have hAA' : {p : V × ℝ | p.2 = 0 ∧ p.1 ∉ L} ⊆ {p | p.2 = 0} := fun _ hp ↦ hp.1
  have hMM' : {p : V × ℝ | 0 ≤ p.2 ∧ p.2 < s ∧ p.1 ∉ L} ⊆
      {p | 0 ≤ p.2 ∧ p.2 < s ∧ (p.2 = 0 ∨ p.1 ∉ L)} := fun _ hp ↦ ⟨hp.1, hp.2.1, Or.inr hp.2.2⟩
  have hAM : {p : V × ℝ | p.2 = 0} ⊆ {p | 0 ≤ p.2 ∧ p.2 < s ∧ (p.2 = 0 ∨ p.1 ∉ L)} :=
    fun p (hp : p.2 = 0) ↦ ⟨hp.ge, hp.le.trans_lt hs, Or.inl hp⟩
  have hAM' : {p : V × ℝ | p.2 = 0 ∧ p.1 ∉ L} ⊆ {p | 0 ≤ p.2 ∧ p.2 < s ∧ p.1 ∉ L} :=
    fun _ hp ↦ ⟨hp.1.ge, hp.1.le.trans_lt hs, hp.2⟩
  -- The straight-line homotopy `(v, t) ↦ (v, (1 - τ) t)` to height `0`.
  refine isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation R hAA' hMM' hAM hAM'
    (fun q ↦ ((q.2 : V × ℝ).1, (1 - (q.1 : ℝ)) * (q.2 : V × ℝ).2)) (by fun_prop) ?_
    (fun x ↦ by simp) (fun x ↦ by simp) ?_ ?_ ?_ ?_ n
  · rintro ⟨τ, ⟨x, h0, hxs, hx⟩⟩
    have := unitInterval.nonneg τ; have := unitInterval.le_one τ
    refine ⟨mul_nonneg (by linarith) h0, ?_, ?_⟩
    · nlinarith
    · rcases hx with hx | hx
      · exact Or.inl (by simp [hx])
      · exact Or.inr hx
  · rintro τ ⟨x, -⟩ (hx : x.2 = 0)
    simp [hx]
  · intro τ x hx
    obtain ⟨h0, hxs, hx⟩ : 0 ≤ (x : V × ℝ).2 ∧ (x : V × ℝ).2 < s ∧ (x : V × ℝ).1 ∉ L := hx
    have := unitInterval.nonneg τ; have := unitInterval.le_one τ
    exact ⟨mul_nonneg (by linarith) h0, by nlinarith, hx⟩
  · intro x hx
    obtain ⟨-, -, hx⟩ : 0 ≤ (x : V × ℝ).2 ∧ (x : V × ℝ).2 < s ∧ (x : V × ℝ).1 ∉ L := hx
    exact ⟨by simp, hx⟩
  · intro τ x hx
    obtain ⟨hx0, hx⟩ : (x : V × ℝ).2 = 0 ∧ (x : V × ℝ).1 ∉ L := hx
    exact ⟨by simp [hx0], hx⟩

end ZeroSlice

end TopPair

end
