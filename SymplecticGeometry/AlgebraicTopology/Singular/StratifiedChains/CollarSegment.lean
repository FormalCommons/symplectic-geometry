/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarChart
import SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension

/-!
# Stratified chains along the family of a collar segment

Let `σ : M → S` be a stratification and `t : S` a stratum. For collar data `c` of `M^{<t}` in
`M^{≤t}` at a point `p`, this file defines the family of sets that is the collar segment
`c.segment` at `t` and `{p}` at every other stratum, to which the stratified chains along a
family (`SymplecticGeometry.stratifiedChainsAlong`) apply. It is meant for a step of the proof of
Pardon's Proposition 6.2.3: the stratified chains along this family agree with the stratified
chains at `p` (`SymplecticGeometry.stratifiedChains`, the case of the constant family `{p}`)
except in the summand of `t`, which is the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)`.

* `SymplecticGeometry.CollarChartData.segmentFamily`: the family. Every set of it contains `p`
  (`CollarChartData.mem_segmentFamily`), and it satisfies the hypothesis of the stratum maps
  along a family (`CollarChartData.inter_segmentFamily_subset`), by
  `CollarChartData.preimage_Iic_inter_segment_subset`.
* `SymplecticGeometry.CollarChartData.isIso_stratumChainsAlongHom_segmentFamily`: away from `t`,
  the map of the chains along this family to the chains at `p`
  (`SymplecticGeometry.stratumChainsAlongHom` to the constant family `{p}`) is an isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

namespace CollarChartData

variable {S : Type} [PartialOrder S] {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] {σ : M → S}
  {p : M} {t : S} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p E)

open scoped Classical in
/-- For collar data `c` of `M^{<t}` in `M^{≤t}` at `p`, the family of sets that is the collar
segment `c.segment` at `t` and `{p}` at every other stratum. -/
def segmentFamily : S → Set M :=
  Function.update (fun _ ↦ {p}) t c.segment

/-- The family of the collar segment is the collar segment at `t`. -/
@[simp]
theorem segmentFamily_self : c.segmentFamily t = c.segment := by
  classical
  rw [segmentFamily, Function.update_self]

/-- The family of the collar segment is `{p}` away from `t`. -/
theorem segmentFamily_of_ne {s : S} (hs : s ≠ t) : c.segmentFamily s = {p} := by
  classical
  rw [segmentFamily, Function.update_of_ne hs]

/-- Every set of the family of the collar segment contains `p`. -/
theorem mem_segmentFamily (s : S) : p ∈ c.segmentFamily s := by
  by_cases hs : s = t
  · rw [hs, segmentFamily_self]
    exact c.mem_segment
  · rw [c.segmentFamily_of_ne hs]
    exact mem_singleton p

/-- The family of the collar segment shrinks along the strata: for `s < s'`, the closed stratum
`M^{≤s}` meets the set of `s'` only in the set of `s`. So the stratum maps along it are defined. -/
theorem inter_segmentFamily_subset ⦃s s' : S⦄ (hss' : s < s') :
    σ ⁻¹' Iic s ∩ c.segmentFamily s' ⊆ c.segmentFamily s := by
  by_cases hs' : s' = t
  · subst hs'
    rw [segmentFamily_self, c.segmentFamily_of_ne hss'.ne]
    exact c.preimage_Iic_inter_segment_subset hss'.not_ge
  · rw [c.segmentFamily_of_ne hs']
    rintro x ⟨-, rfl⟩
    exact c.mem_segmentFamily s

/-- The constant family `{p}` lies in the family of the collar segment, so the stratified chains
along the family of the collar segment map to the stratified chains at `p`. -/
theorem inter_singleton_subset_segmentFamily (s : S) :
    σ ⁻¹' Iic s ∩ (fun _ : S ↦ ({p} : Set M)) s ⊆ c.segmentFamily s :=
  inter_subset_right.trans (singleton_subset_iff.2 (c.mem_segmentFamily s))

/-- Away from `t`, the map of the chains along the family of the collar segment to the chains at
`p` is an isomorphism: there both are the chains of `(M^{≤s}, M^{≤s} \ {p})`. -/
theorem isIso_stratumChainsAlongHom_segmentFamily [HasCoproducts.{w} C] [Preadditive C]
    (R : C) {s : S} (hs : s ≠ t) :
    IsIso (stratumChainsAlongHom σ c.segmentFamily (fun _ ↦ {p})
      c.inter_singleton_subset_segmentFamily R s) :=
  isIso_stratumChainsAlongHom _ _ R fun _ hx ↦ (c.segmentFamily_of_ne hs).subset hx.2

end CollarChartData

end SymplecticGeometry

end
