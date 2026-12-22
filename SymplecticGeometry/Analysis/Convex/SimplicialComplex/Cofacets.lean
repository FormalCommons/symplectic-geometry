/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.LocallyFinite
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.Side
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Sides
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Topology.Algebra.Affine.Segment

/-!
# Top simplices of a subdivision around a codimension-one simplex

Let `L` be a locally finite subdivision of a geometric simplicial complex `K` that is pure of
dimension `k`, let `σ` be a face of `K` with `k + 1` vertices, and let `τ` be a face of `L` with
`k` vertices whose convex hull lies in that of `σ`. This file counts the faces of `L` with `k + 1`
vertices that contain `τ` and whose convex hulls lie in that of `σ`:

* there is exactly one when the convex hull of `τ` lies in a facet of `σ`, that is in the convex
  hull of some `ρ ⊆ σ` with `k` vertices;
* there are exactly two otherwise.

Write `H` for the affine span of `τ`, a hyperplane of the affine span of `σ`. Take a point `x` of
the open simplex of `τ`. A point `y` of the open simplex of `σ` close to `x` and off `H` lies, by
local finiteness, in the convex hull of a face `s` of `L` that contains `τ`; that convex hull lies
in a face of `K` that contains `σ`, hence equal to `σ` by purity, so `s` is `insert a τ` for a
vertex `a` on the side of `y` (`IsSubdivision.eventually_exists_insert_mem_faces`). If the convex
hull of `τ` lies in a facet of `σ`, all of the convex hull of `σ` off `H` lies on one side of `H`,
and two faces as above on the same side of `τ` are equal (`sOppSide_affineSpan_of_affineSpan_eq`).
Otherwise `x` lies in the open simplex of `σ`, points on both sides of `H` near `x` give two faces,
and there are no more by `encard_setOf_subset_le_two`.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.eventually_exists_insert_mem_faces`: near a point of
  the open simplex of `τ`, every point of the open simplex of `σ` off the affine span of `τ` lies
  in a face `insert a τ` of `L` inside the convex hull of `σ`, with `a` on its side of `τ`.
* `Geometry.SimplicialComplex.IsSubdivision.encard_setOf_convexHull_subset_eq_one`: exactly one
  face of `L` with `k + 1` vertices inside the convex hull of `σ` contains `τ` when the convex
  hull of `τ` lies in a facet of `σ`.
* `Geometry.SimplicialComplex.IsSubdivision.encard_setOf_convexHull_subset_eq_two`: exactly two
  do otherwise.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2.
-/

public section

open Set Filter Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {σ τ ρ : Finset E} {k : ℕ}

/-- Let `L` be a locally finite subdivision of a pure `k`-dimensional complex `K`, `σ` a face of
`K` with `k + 1` vertices, `τ` a face of `L` with `k` vertices, and `x` a point of the open simplex
of `τ`. Every point `y` close enough to `x` that lies in the open simplex of `σ` and off the affine
span of `τ` lies in the convex hull of a face `insert a τ` of `L`, with `a ∉ τ`, whose convex hull
lies in that of `σ`, and `y` lies strictly on the side of `a` with respect to the affine span of
`τ`. -/
theorem IsSubdivision.eventually_exists_insert_mem_faces [DecidableEq E] (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hσ : σ ∈ K.faces) (hσk : σ.card = k + 1) (hτ : τ ∈ L.faces) (hτk : τ.card = k) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    ∀ᶠ y in 𝓝 x, y ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) →
      y ∉ affineSpan ℝ (τ : Set E) → ∃ a ∉ τ, insert a τ ∈ L.faces ∧
        convexHull ℝ (insert a τ : Set E) ⊆ convexHull ℝ (σ : Set E) ∧
        y ∈ convexHull ℝ (insert a τ : Set E) ∧ (affineSpan ℝ (τ : Set E)).SSameSide y a := by
  filter_upwards [mem_nhdsWithin_iff_eventually.1
    (biUnion_convexHull_mem_nhdsWithin_space hL hτ hx)] with y hy hyσ hyH
  obtain ⟨s, hτs, hs, hys⟩ : ∃ s, τ ⊆ s ∧ s ∈ L.faces ∧ y ∈ convexHull ℝ (s : Set E) := by
    simpa using hy (h.space_eq ▸ mem_iUnion₂.2 ⟨σ, hσ, intrinsicInterior_subset hyσ⟩)
  -- The face of `K` whose convex hull contains that of `s` contains `σ`, so it is `σ`.
  obtain ⟨σ', hσ', hsσ'⟩ := h.exists_convexHull_subset hs
  obtain rfl : σ = σ' := Finset.eq_of_subset_of_card_le
    (subset_of_mem_intrinsicInterior_of_mem_convexHull hσ hσ' hyσ (hsσ' hys))
    (hσk ▸ hK.card_le hσ')
  have hscard : s.card ≤ k + 1 := hσk ▸ (L.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hsσ'.trans (convexHull_subset_affineSpan _)))
  obtain ⟨a, has, haτ⟩ : ∃ a ∈ s, a ∉ τ := Finset.not_subset.1 fun hsτ => hyH <|
    convexHull_subset_affineSpan _ (convexHull_mono (Finset.coe_subset.2 hsτ) hys)
  obtain rfl : s = insert a τ := (Finset.eq_of_subset_of_card_le (Finset.insert_subset has hτs)
    (by rw [Finset.card_insert_of_notMem haτ, hτk]; exact hscard)).symm
  rw [Finset.coe_insert] at hys hsσ'
  exact ⟨a, haτ, hs, hsσ', hys, AffineSubspace.sSameSide_of_mem_convexHull_insert
    (subset_affineSpan ℝ _) (Finset.coe_nonempty.2 (L.nonempty_of_mem_faces hτ)) hys hyH⟩

/-- **One top simplex next to a facet.** Let `L` be a locally finite subdivision of a pure
`k`-dimensional complex `K`, `σ` a face of `K` with `k + 1` vertices, and `τ` a face of `L` with
`k` vertices whose convex hull lies in that of a facet `ρ ⊆ σ` with `k` vertices. Then exactly one
face of `L` with `k + 1` vertices contains `τ` and has its convex hull inside that of `σ`. -/
theorem IsSubdivision.encard_setOf_convexHull_subset_eq_one (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hσ : σ ∈ K.faces) (hσk : σ.card = k + 1) (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hρσ : ρ ⊆ σ) (hρk : ρ.card = k)
    (hτρ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    {t ∈ L.faces | t.card = k + 1 ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}.encard = 1 := by
  classical
  set H := affineSpan ℝ (τ : Set E)
  have hτne := L.nonempty_of_mem_faces hτ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hτne.card_pos; omega⟩
  have hρne : ρ.Nonempty := Finset.card_pos.1 (by omega)
  have hρK : ρ ∈ K.faces := K.down_closed hσ hρσ hρne
  have := finite_direction_affineSpan_of_finite ℝ ρ.finite_toSet
  have := finite_direction_affineSpan_of_finite ℝ σ.finite_toSet
  -- The vertex `v` of `σ` outside `ρ`.
  obtain ⟨v, hvσ, hvρ⟩ : ∃ v ∈ σ, v ∉ ρ := Finset.not_subset.1 fun hσρ => by
    have := Finset.card_le_card hσρ
    omega
  have hσv : σ = insert v ρ := (Finset.eq_of_subset_of_card_le (Finset.insert_subset hvσ hρσ)
    (by rw [Finset.card_insert_of_notMem hvρ]; omega)).symm
  -- The affine span of `τ` is that of `ρ`, and `v` is off it.
  have hHρ : H = affineSpan ℝ (ρ : Set E) := by
    have hfin := (K.indep hρK).finrank_vectorSpan (n := m) (by simp [hρk])
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hfin
    have := (L.indep hτ).affineSpan_eq_of_le_of_card_eq_finrank_add_one
      (sp := affineSpan ℝ (ρ : Set E))
      (by
        rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
        exact affineSpan_le.2 ((subset_convexHull ℝ _).trans
          (hτρ.trans (convexHull_subset_affineSpan _))))
      (by rw [Fintype.card_coe, direction_affineSpan, hfin, hτk])
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  have hvH : v ∉ H := hHρ ▸ (K.indep hσ).notMem_affineSpan_of_subset hρσ hvσ hvρ
  have hρH : (ρ : Set E) ⊆ H := hHρ ▸ subset_affineSpan ℝ _
  -- A face as counted has the affine span of `σ`, and its vertex outside `τ` is on the side of `v`.
  have hfinσ := (K.indep hσ).finrank_vectorSpan (n := m + 1) (by simp [hσk])
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hfinσ
  have hside : ∀ t ∈ {t ∈ L.faces | t.card = m + 1 + 1 ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}, ∀ a ∈ t, a ∉ τ →
      affineSpan ℝ (t : Set E) = affineSpan ℝ (σ : Set E) ∧ H.SSameSide a v := by
    rintro t ⟨ht, htk, hτt, htσ⟩ a hat haτ
    refine ⟨?_, AffineSubspace.sSameSide_of_mem_convexHull_insert hρH
      (Finset.coe_nonempty.2 hρne) ?_ ((L.indep ht).notMem_affineSpan_of_subset hτt hat haτ)⟩
    · have := (L.indep ht).affineSpan_eq_of_le_of_card_eq_finrank_add_one
        (sp := affineSpan ℝ (σ : Set E))
        (by
          rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
          exact affineSpan_le.2 ((subset_convexHull ℝ _).trans
            (htσ.trans (convexHull_subset_affineSpan _))))
        (by rw [Fintype.card_coe, direction_affineSpan, hfinσ, htk])
      rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
    · rw [← Finset.coe_insert, ← hσv]
      exact htσ (subset_convexHull ℝ _ hat)
  refine le_antisymm (encard_le_one_iff.2 fun t t' ht ht' => by_contra fun htt' => ?_)
    (one_le_encard_iff_nonempty.2 ?_)
  · -- Two distinct faces would have their outer vertices on opposite sides of `τ`.
    obtain ⟨a, hat, haτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
      ⟨ht.2.2.1, by rintro rfl; have := ht.2.1; omega⟩)
    obtain ⟨b, hbt, hbτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
      ⟨ht'.2.2.1, by rintro rfl; have := ht'.2.1; omega⟩)
    obtain ⟨hspan, hav⟩ := hside t ht a hat haτ
    obtain ⟨hspan', hbv⟩ := hside t' ht' b hbt hbτ
    exact (hav.trans hbv.symm).not_sOppSide (sOppSide_affineSpan_of_affineSpan_eq ht.1 ht'.1 htt'
      ht.2.2.1 ht'.2.2.1 hτne (by rw [ht.2.1, hτk]) (by rw [ht'.2.1, hτk])
      (hspan.trans hspan'.symm) hat haτ hbt hbτ)
  · -- A point of the open simplex of `σ` near the open simplex of `τ` gives a face.
    have := hτne.coe_sort
    set x := Finset.univ.centroid ℝ ((↑) : τ → E)
    have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)) := by
      have h0 := (L.indep hτ).centroid_mem_intrinsicInterior_convexHull
      rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h0
    have hxσ : x ∈ convexHull ℝ (σ : Set E) := by
      rw [hσv, Finset.coe_insert]
      exact convexHull_mono (subset_insert _ _) (hτρ (intrinsicInterior_subset hx))
    have hxH : x ∈ H := hHρ ▸ convexHull_subset_affineSpan _ (hτρ (intrinsicInterior_subset hx))
    set c := AffineMap.lineMap (ρ.centroid ℝ id) v (1 / 2 : ℝ)
    have hc : c ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) := by
      rw [hσv, Finset.coe_insert]
      exact Finset.lineMap_centroid_mem_intrinsicInterior_convexHull_insert (hσv ▸ K.indep hσ)
        hvρ hρne (by norm_num) (by norm_num)
    have hcH : H.SSameSide c v := AffineSubspace.sSameSide_lineMap_left
      (hHρ ▸ convexHull_subset_affineSpan _ (ρ.centroid_mem_convexHull hρne)) hvH (by norm_num)
    have hev := (AffineMap.tendsto_lineMap_zero (R := ℝ) x c).eventually
      (h.eventually_exists_insert_mem_faces hL hK hσ hσk hτ hτk hx)
    obtain ⟨ε, ⟨hε, hε1⟩, hε0⟩ := ((hev.and (eventually_lt_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hyσ : AffineMap.lineMap x c ε ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) := by
      have hconv := convex_convexHull ℝ (σ : Set E)
      refine hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc
        (subset_intrinsicClosure hxσ) ?_
      rw [openSegment_symm, openSegment_eq_image_lineMap]
      exact ⟨ε, ⟨hε0, hε1⟩, rfl⟩
    obtain ⟨a, haτ, ha, haσ, -⟩ :=
      hε hyσ (AffineSubspace.sSameSide_lineMap_left hxH hcH.left_notMem hε0).left_notMem
    exact ⟨_, ha, by rw [Finset.card_insert_of_notMem haτ, hτk], Finset.subset_insert a τ, by
      rwa [Finset.coe_insert]⟩

/-- **Two top simplices away from the facets.** Let `L` be a locally finite subdivision of a pure
`k`-dimensional complex `K`, `σ` a face of `K` with `k + 1` vertices, and `τ` a face of `L` with
`k` vertices whose convex hull lies in that of `σ` but not in that of any `ρ ⊆ σ` with `k`
vertices. Then exactly two faces of `L` with `k + 1` vertices contain `τ` and have their convex
hulls inside that of `σ`. -/
theorem IsSubdivision.encard_setOf_convexHull_subset_eq_two (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hσ : σ ∈ K.faces) (hσk : σ.card = k + 1) (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hτσ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E))
    (hρ : ∀ ρ ⊆ σ, ρ.card = k → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    {t ∈ L.faces | t.card = k + 1 ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}.encard = 2 := by
  classical
  set H := affineSpan ℝ (τ : Set E)
  have hτne := L.nonempty_of_mem_faces hτ
  have := finite_direction_affineSpan_of_finite ℝ σ.finite_toSet
  refine le_antisymm ?_ ?_
  · -- At most two, as in any affine subspace of dimension `k`.
    have hfinσ := (K.indep hσ).finrank_vectorSpan (n := k) (by simp [hσk])
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hfinσ
    refine (encard_le_encard ?_).trans (encard_setOf_subset_le_two (L := L)
      (P := affineSpan ℝ (σ : Set E)) hτne (by rw [direction_affineSpan, hfinσ, hτk]))
    rintro t ⟨ht, htk, hτt, htσ⟩
    exact ⟨ht, hτt, by rw [htk, hτk],
      (subset_convexHull ℝ _).trans (htσ.trans (convexHull_subset_affineSpan _))⟩
  -- The centroid `x` of `τ` lies in the open simplex of `σ`.
  have := hτne.coe_sort
  set x := Finset.univ.centroid ℝ ((↑) : τ → E)
  have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)) := by
    have h0 := (L.indep hτ).centroid_mem_intrinsicInterior_convexHull
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h0
  have hxσ : x ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) :=
    Finset.mem_intrinsicInterior_convexHull_of_forall_not_subset_erase (K.indep hσ) hτσ hx
      fun v hv => hρ _ (Finset.erase_subset v σ)
        (by rw [Finset.card_erase_of_mem hv, hσk, Nat.add_sub_cancel])
  have hxH : x ∈ H := convexHull_subset_affineSpan _ (intrinsicInterior_subset hx)
  -- A vertex `w` of `σ` off the affine span of `τ`; moving from `x` towards `w` or away from it
  -- gives points of the open simplex of `σ` on both sides of `τ`.
  obtain ⟨w, hwσ, hwH⟩ : ∃ w ∈ σ, w ∉ H := by
    by_contra! hσH
    have := (K.indep hσ).card_le_card_of_subset_affineSpan fun w hw => hσH w hw
    omega
  have hxA : x ∈ affineSpan ℝ (convexHull ℝ (σ : Set E)) :=
    subset_affineSpan ℝ _ (intrinsicInterior_subset hxσ)
  have hwA : w ∈ affineSpan ℝ (convexHull ℝ (σ : Set E)) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ hwσ)
  have hlim := AffineMap.tendsto_lineMap_zero (R := ℝ) x w
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AffineMap.lineMap x w ε ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) ∧
      (AffineMap.lineMap x w ε ∉ H → ∃ a ∉ τ, insert a τ ∈ L.faces ∧
        convexHull ℝ (insert a τ : Set E) ⊆ convexHull ℝ (σ : Set E) ∧
        AffineMap.lineMap x w ε ∈ convexHull ℝ (insert a τ : Set E) ∧
        H.SSameSide (AffineMap.lineMap x w ε) a) := by
    filter_upwards [hlim.eventually (mem_nhdsWithin_iff_eventually.1
        (TauCeti.intrinsicInterior_mem_nhdsWithin_affineSpan hxσ)),
      hlim.eventually (h.eventually_exists_insert_mem_faces hL hK hσ hσk hτ hτk hx)] with ε h₁ h₂
    have h₁ := h₁ (AffineMap.lineMap_mem ε hxA hwA)
    exact ⟨h₁, h₂ h₁⟩
  obtain ⟨ε₁, ⟨-, hε₁⟩, hε₁0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨ε₂, ⟨-, hε₂⟩, hε₂0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have h₁ := AffineSubspace.sSameSide_lineMap_left hxH hwH hε₁0
  have h₂ := AffineSubspace.sOppSide_lineMap_left hxH hwH hε₂0
  obtain ⟨a₁, ha₁τ, ha₁, ha₁σ, -, hs₁⟩ := hε₁ h₁.left_notMem
  obtain ⟨a₂, ha₂τ, ha₂, ha₂σ, -, hs₂⟩ := hε₂ h₂.left_notMem
  -- The vertices `a₁` and `a₂` lie on opposite sides of `τ`, so the two faces differ.
  have hopp : H.SOppSide a₁ a₂ := (hs₁.symm.trans h₁).trans_sOppSide (h₂.symm.trans_sSameSide hs₂)
  have hne : insert a₁ τ ≠ insert a₂ τ := fun he => by
    rcases Finset.mem_insert.1 (he ▸ Finset.mem_insert_self a₁ τ) with rfl | hτ₁
    · exact H.not_sOppSide_self _ hopp
    · exact ha₁τ hτ₁
  rw [← encard_pair hne]
  exact encard_le_encard (pair_subset
    ⟨ha₁, by rw [Finset.card_insert_of_notMem ha₁τ, hτk], Finset.subset_insert a₁ τ, by
      rwa [Finset.coe_insert]⟩
    ⟨ha₂, by rw [Finset.card_insert_of_notMem ha₂τ, hτk], Finset.subset_insert a₂ τ, by
      rwa [Finset.coe_insert]⟩)

end Geometry.SimplicialComplex

end
