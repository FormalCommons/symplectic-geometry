/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap

/-!
# The footprint of the thickened map of a stable map

For a stable map `x` and a finite set `A` of thickening data whose divisors `x` meets
transversally, `SymplecticGeometry.StableMap.ThickenedMap.ofStableMap` (in
`StableMap/Thickening.lean`) is the `A`-thickened map with the parameter, the curve and the map
of `x`, the vector `0` at each datum, and given markings, points of the bases of the charts and
isomorphisms to their fibres. For `A = {α}`, this is the thickened map that Pardon builds from a
stable map and a datum to show that the footprints of the thickened spaces cover the moduli space
([Pardon2016], Lemma 9.2.9).

This file relates it to the restrictions and the footprint maps. Its restriction to a subset of
`A` is the thickened map of `x` for that subset, with the restricted data
(`restrict_ofStableMap`), so its restriction to the empty set of data is the thickened map
`x.toThickenedMap` of `x` for no data (`restrict_empty_ofStableMap`), whose stable map is `x`
(`ofStableMap_toStableMap`). Its vectors vanish, so its class lies in the zero set of every
`A' ⊆ A` (`ofStableMap_mem_kuranishiZeroSet`), and the footprint map of `∅ ⊆ A` sends its class
to the class of `x` in the moduli set, read through
`SymplecticGeometry.StableMap.thickenedEmptyEquiv`
(`thickenedEmptyEquiv_footprintMap_ofStableMap`).

Its class in the thickened space needs its automorphism group to be finite
(`finite_aut_ofStableMap`): that group is trivial when `A` is not empty
(`ThickenedMap.subsingleton_aut`), and for `A = ∅` the thickened map is `x.toThickenedMap`, whose
automorphism group is a copy of the isotropy group of `x` (`StableMap.finite_aut_toThickenedMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing Set

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M}

variable (x : StableMap Jfam g n β) (A : Finset (Datum I M g n))
  (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
  (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
  (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
  (hm₂ : ∀ α, range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
  (b : ∀ α : A, α.val.chart.B)
  (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking)

/-- **The restriction of the thickened map of a stable map** `x` to a subset `A'` of `A` is the
thickened map of `x` for `A'`, with the markings, points and isomorphisms of the data of `A'`. -/
theorem restrict_ofStableMap {A' : Finset (Datum I M g n)} (h : A' ⊆ A) :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).restrict h
        (fun α _ ↦ ofStableMap_e x A hT m' hm₁ hm₂ b φ α) =
      ofStableMap x A' (fun α ↦ hT ⟨α, h α.property⟩) (fun α ↦ m' ⟨α, h α.property⟩)
        (fun α ↦ hm₁ ⟨α, h α.property⟩) (fun α ↦ hm₂ ⟨α, h α.property⟩)
        (fun α ↦ b ⟨α, h α.property⟩) (fun α ↦ φ ⟨α, h α.property⟩) :=
  (rfl)

/-- The restriction of the thickened map of a stable map `x` to the empty set of data is the
thickened map of `x` for no data. -/
@[simp]
theorem restrict_empty_ofStableMap :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
        (fun α _ ↦ ofStableMap_e x A hT m' hm₁ hm₂ b φ α) = x.toThickenedMap := by
  rw [restrict_ofStableMap, ofStableMap_empty]

/-- **The stable map of the thickened map of a stable map** is that stable map: the restriction of
`ofStableMap x …` to the empty set of data, at which its vectors vanish, has the stable map `x`. -/
theorem ofStableMap_toStableMap
    (hx : Finite (Aut ((ofStableMap x A hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
      fun α _ ↦ ofStableMap_e x A hT m' hm₁ hm₂ b φ α))) :
    ((ofStableMap x A hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
      fun α _ ↦ ofStableMap_e x A hT m' hm₁ hm₂ b φ α).toStableMap hx = x := by
  revert hx
  rw [restrict_empty_ofStableMap]
  exact fun _ ↦ toThickenedMap_toStableMap x

/-- The thickened map of a stable map has finite automorphism group, for every set `A` of data:
the group is trivial if `A` is not empty, and has the isotropy group of `x` as a copy if
`A = ∅`. -/
theorem finite_aut_ofStableMap : Finite (Aut (ofStableMap x A hT m' hm₁ hm₂ b φ)) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rw [ofStableMap_empty]
    exact x.finite_aut_toThickenedMap
  · have := subsingleton_aut (ofStableMap x A hT m' hm₁ hm₂ b φ) hA
    exact Finite.of_subsingleton

/-- **The class of the thickened map of a stable map is in the zero set** of every `A' ⊆ A`:
the Kuranishi maps of the data of `A` vanish at it. -/
theorem ofStableMap_mem_kuranishiZeroSet (A' : Finset (Datum I M g n)) :
    thickened.mk (ofStableMap x A hT m' hm₁ hm₂ b φ)
        (finite_aut_ofStableMap x A hT m' hm₁ hm₂ b φ) ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' A :=
  mk_mem_kuranishiZeroSet_iff.mpr fun α _ ↦ ofStableMap_e x A hT m' hm₁ hm₂ b φ α

/-- **The footprint of the thickened map of a stable map** `x` is the class of `x`: the footprint
map of `∅ ⊆ A` sends the class of `ofStableMap x …` to the point of the thickened space of no
data that `thickenedEmptyEquiv` identifies with the class of `x` in the moduli set. -/
theorem thickenedEmptyEquiv_footprintMap_ofStableMap :
    thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset A)
        ⟨thickened.mk _ (finite_aut_ofStableMap x A hT m' hm₁ hm₂ b φ),
          ofStableMap_mem_kuranishiZeroSet x A hT m' hm₁ hm₂ b φ ∅⟩) =
      moduli.mk x := by
  rw [footprintMap_mk, thickenedEmptyEquiv_mk, ofStableMap_toStableMap]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
