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
`StableMap/Thickening/Basic.lean`) is the `A`-thickened map with the parameter, the curve and the
map of `x`, the vector `0` at each datum, and given markings, points of the bases of the charts and
isomorphisms to their fibres. For `A = {α}`, this is the thickened map that Pardon builds from a
stable map and a datum to show that the footprints of the thickened spaces cover the moduli space
([Pardon2016], Lemma 9.2.9).

This file relates it to the restrictions and the footprint maps. Its restriction to a subset of
`A` is the thickened map of `x` for that subset, with the restricted data
(`restrict_ofStableMap`), so its restriction to the empty set of data is the thickened map
`x.toThickenedMap` of `x` for no data (`restrict_empty_ofStableMap`), whose stable map is `x`
(`ofStableMap_toStableMap`). Conversely, extending the thickened map of `x` for a subset of `A`
by the markings, points and isomorphisms of the other data of `A`
(`SymplecticGeometry.StableMap.ThickenedMap.extend`) gives the thickened map of `x` for `A`
(`extend_ofStableMap`); for the empty subset, `ofStableMap x A …` is the extension of
`x.toThickenedMap` (`extend_toThickenedMap`). The two constructions stay separate:
`toThickenedMap` and the finiteness of the automorphism groups need `ofStableMap` in
`StableMap/Thickening/Basic.lean`, which `ThickenedMap.extend` builds on.

Its vectors vanish, so it vanishes off every set of data (`vanishesOff_ofStableMap`), its class
lies in the zero set of every `A' ⊆ A` (`ofStableMap_mem_kuranishiZeroSet`), and the footprint
map of `∅ ⊆ A` sends its class to the class of `x` in the moduli set, read through
`SymplecticGeometry.StableMap.thickenedEmptyEquiv` (`thickenedEmptyEquiv_footprintMap_ofStableMap`).

Its class in the thickened space uses the finiteness of its automorphism group,
`ThickenedMap.finite_aut_ofStableMap` of `StableMap/Thickening/Basic.lean`.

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

/-- **The thickened map of a stable map vanishes off every set of data** `A'`: all of its vectors
are `0`, as for every thickened map with vector `0` (`vanishesOff_ofDelbarEqZero`). -/
theorem vanishesOff_ofStableMap (A' : Finset (Datum I M g n)) :
    VanishesOff A' (ofStableMap x A hT m' hm₁ hm₂ b φ) :=
  vanishesOff_ofDelbarEqZero x.toSmoothNodalMap x.p _ A hT m' hm₁ hm₂ b φ A'

/-- **The restriction of the thickened map of a stable map** `x` to a subset `A'` of `A` is the
thickened map of `x` for `A'`, with the markings, points and isomorphisms of the data of `A'`. -/
theorem restrict_ofStableMap {A' : Finset (Datum I M g n)} (h : A' ⊆ A) :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).restrict h (vanishesOff_ofStableMap ..) =
      ofStableMap x A' (fun α ↦ hT ⟨α, h α.property⟩) (fun α ↦ m' ⟨α, h α.property⟩)
        (fun α ↦ hm₁ ⟨α, h α.property⟩) (fun α ↦ hm₂ ⟨α, h α.property⟩)
        (fun α ↦ b ⟨α, h α.property⟩) (fun α ↦ φ ⟨α, h α.property⟩) :=
  (rfl)

/-- **Extending the thickened map of a stable map** `x` for a subset `A'` of `A`, by the markings,
points and isomorphisms of the data of `A \ A'`, gives the thickened map of `x` for `A`. The two
constructions put the vector `0` at the data of `A \ A'`; at the data of `A'`, the vectors of the
thickened map of `x` vanish too. This is the converse of `restrict_ofStableMap`. -/
theorem extend_ofStableMap {A' : Finset (Datum I M g n)} (h : A' ⊆ A) :
    (ofStableMap x A' (fun α ↦ hT ⟨α, h α.property⟩) (fun α ↦ m' ⟨α, h α.property⟩)
        (fun α ↦ hm₁ ⟨α, h α.property⟩) (fun α ↦ hm₂ ⟨α, h α.property⟩)
        (fun α ↦ b ⟨α, h α.property⟩) (fun α ↦ φ ⟨α, h α.property⟩)).extend h
        (fun γ _ ↦ hT γ) (fun γ _ ↦ m' γ) (fun γ _ ↦ hm₁ γ) (fun γ _ ↦ hm₂ γ) (fun γ _ ↦ b γ)
        (fun γ _ ↦ φ γ) =
      ofStableMap x A hT m' hm₁ hm₂ b φ := by
  refine ext ((extend_toSmoothNodalMap ..).trans (by simp)) ((extend_p ..).trans (by simp))
    (funext fun γ ↦ ?_) (fun γ ↦ ?_) <;>
    by_cases hγ : γ.val ∈ A'
  -- `rw` cannot find the extension in these goals, whose hypotheses on it match the stated
  -- ones only up to the curve of `x`, by definition, and `ofStableMap_u`, so its projection
  -- lemmas are applied with `Eq.trans` and `HEq.trans`.
  · refine (extend_e_of_mem _ _ _ _ _ _ _ _ γ hγ).trans ?_
    simp
  · refine (extend_e_of_notMem _ _ _ _ _ _ _ _ γ hγ).trans ?_
    simp
  -- At the data, both presentations are given by `m'`, `b` and `φ`; they are over the curves of
  -- the two thickened maps, both that of `x` by definition.
  · exact heq_of_eq ((extend_presentation_of_mem _ _ _ _ _ _ _ _ γ hγ).trans
      ((ofStableMap_presentation ..).trans (ofStableMap_presentation ..).symm))
  · exact heq_of_eq ((extend_presentation_of_notMem _ _ _ _ _ _ _ _ γ hγ).trans
      (ofStableMap_presentation ..).symm)

/-- **Extending the thickened map of a stable map for no data**, by markings, points and
isomorphisms at the data of `A`, gives the thickened map of `x` for `A`: the case `A' = ∅` of
`extend_ofStableMap`, with `x.toThickenedMap` in place of `ofStableMap x ∅ …`. -/
theorem extend_toThickenedMap :
    x.toThickenedMap.extend (Finset.empty_subset A) (fun γ _ ↦ hT γ) (fun γ _ ↦ m' γ)
        (fun γ _ ↦ hm₁ γ) (fun γ _ ↦ hm₂ γ) (fun γ _ ↦ b γ) (fun γ _ ↦ φ γ) =
      ofStableMap x A hT m' hm₁ hm₂ b φ := by
  rw [← extend_ofStableMap x A hT m' hm₁ hm₂ b φ (Finset.empty_subset A)]
  congr 1
  exact (ofStableMap_empty x ..).symm

/-- The restriction of the thickened map of a stable map `x` to the empty set of data is the
thickened map of `x` for no data. -/
@[simp]
theorem restrict_empty_ofStableMap :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
        (vanishesOff_ofStableMap ..) = x.toThickenedMap := by
  rw [restrict_ofStableMap, ofStableMap_empty]

/-- **The stable map of the thickened map of a stable map** is that stable map: the restriction of
`ofStableMap x …` to the empty set of data, at which its vectors vanish, has the stable map `x`. -/
theorem ofStableMap_toStableMap :
    ((ofStableMap x A hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
      (vanishesOff_ofStableMap ..)).toStableMap
        (finite_aut_restrict _ _ (finite_aut_ofStableMap x A hT m' hm₁ hm₂ b φ)) = x := by
  simp only [restrict_empty_ofStableMap, toThickenedMap_toStableMap]

/-- **The class of the thickened map of a stable map is in the zero set** of every `A' ⊆ A`:
the Kuranishi maps of the data of `A` vanish at it. -/
theorem ofStableMap_mem_kuranishiZeroSet (A' : Finset (Datum I M g n)) :
    ObjectProperty.IsoClasses.mk (ofStableMap x A hT m' hm₁ hm₂ b φ)
        (finite_aut_ofStableMap x A hT m' hm₁ hm₂ b φ) ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' A :=
  mk_mem_kuranishiZeroSet_iff.mpr (vanishesOff_ofStableMap ..)

/-- **The footprint of the thickened map of a stable map** `x` is the class of `x`: the footprint
map of `∅ ⊆ A` sends the class of `ofStableMap x …` to the point of the thickened space of no
data that `thickenedEmptyEquiv` identifies with the class of `x` in the moduli set. -/
theorem thickenedEmptyEquiv_footprintMap_ofStableMap :
    thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset A)
        ⟨ObjectProperty.IsoClasses.mk _ (finite_aut_ofStableMap x A hT m' hm₁ hm₂ b φ),
          ofStableMap_mem_kuranishiZeroSet x A hT m' hm₁ hm₂ b φ ∅⟩) =
      Groupoid.IsoClasses.mk x := by
  rw [footprintMap_mk, thickenedEmptyEquiv_mk, ofStableMap_toStableMap]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
