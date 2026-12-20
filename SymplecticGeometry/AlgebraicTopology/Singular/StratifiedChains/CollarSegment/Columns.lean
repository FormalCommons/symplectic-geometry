/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.ClosedStratumAlongColumns
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Basic

/-!
# The collar segment family in a closed stratum

Let `σ : M → S` be a stratification by a poset, `t : S`, and let `p` be a point of the boundary
`M^{<t}` of the closed stratum `Y = M^{≤t}`. For collar data `c` of `M^{<t}` in `Y` at `p`, the
family `SymplecticGeometry.CollarChartData.segmentFamily` is the collar segment `c.segment` at
`t` and `{p}` at every other stratum. This file states the facts about its preimage in `Y`, the
family `s ↦ Subtype.val ⁻¹' c.segmentFamily s` on the strata `Iic t` of `Y`, that the stratified
chains of `Y` along it (`SymplecticGeometry.stratifiedChainsAlong`) and the comparisons of their
columns in `Singular/StratifiedChains/ClosedStratumAlongColumns.lean` take as hypotheses, in a
step of Pardon's proof of Proposition 6.2.3.

* `SymplecticGeometry.CollarChartData.preimage_Iic_inter_preimage_val_segmentFamily_subset`: the
  preimage of the family shrinks along the strata, as the stratum maps along a family require,
  by `SymplecticGeometry.preimage_Iic_inter_preimage_val_subset_of_lt`.
* `SymplecticGeometry.CollarChartData.preimage_val_segmentFamily_of_ne` and
  `SymplecticGeometry.CollarChartData.closedStratumPoint_mem_preimage_val_segment`: the preimage
  of the family is `{p}` away from `t`, and `p` lies in the preimage of `c.segment`, which is
  its set at `t`. With these, `SymplecticGeometry.closedStratumAlongColumnSuccIso` and
  `SymplecticGeometry.closedStratumAlongColumnZeroIsoOfEq` apply to this family.
* `CollarChartData.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily`:
  `p` lies in every set of the family, so the chains along it map to the chains at `p`.
* `SymplecticGeometry.CollarChartData.preimage_Iic_inter_preimage_val_segment_subset`: `Y` meets
  `c.segment` only inside the set of `t` of the family, which gives the inclusion of pairs into
  `(Y, Y \ c.segment)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] {σ : M → S}

namespace CollarChartData

variable {t : S} (p : σ ⁻¹' Iio t) {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)

variable {p} in
/-- The preimage of the family of the collar segment in the closed stratum `M^{≤t}` shrinks along
the strata, so the stratified chains of `M^{≤t}` along it are defined. -/
theorem preimage_Iic_inter_preimage_val_segmentFamily_subset ⦃s s' : Iic t⦄ (hss' : s < s') :
    (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ Subtype.val ⁻¹' c.segmentFamily s' ⊆
      Subtype.val ⁻¹' c.segmentFamily s :=
  preimage_Iic_inter_preimage_val_subset_of_lt c.inter_segmentFamily_subset hss'

/-- The point `p`, as a point of the closed stratum `M^{≤t}`, lies in the preimage of the collar
segment. -/
theorem closedStratumPoint_mem_preimage_val_segment :
    closedStratumPoint p ∈ Subtype.val ⁻¹' c.segment :=
  mem_preimage.2 c.mem_segment

/-- The point `p` lies in every set of the preimage of the family of the collar segment in
`M^{≤t}`, so the stratified chains of `M^{≤t}` along it map to those at `p`. -/
theorem preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily (s : Iic t) :
    (Iic t).restrictPreimage σ ⁻¹' Iic s ∩
        (fun _ : Iic t ↦ ({closedStratumPoint p} : Set (σ ⁻¹' Iic t))) s ⊆
      Subtype.val ⁻¹' c.segmentFamily s :=
  preimage_Iic_inter_singleton_closedStratumPoint_subset
    (K := fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
    (fun s ↦ c.mem_segmentFamily s.val) s

/-- Away from `t`, the preimage of the family of the collar segment in `M^{≤t}` is `{p}`. -/
theorem preimage_val_segmentFamily_of_ne (s : Iic t) (hs : s.val ≠ t) :
    Subtype.val ⁻¹' c.segmentFamily s.val = {closedStratumPoint p} := by
  ext x
  rw [mem_preimage, c.segmentFamily_of_ne hs, mem_singleton_iff, mem_singleton_iff,
    Subtype.ext_iff]

variable {p} in
/-- The closed stratum `M^{≤t}` meets the collar segment only inside the set of `t` of the
preimage of the family of the collar segment. -/
theorem preimage_Iic_inter_preimage_val_segment_subset :
    (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ Subtype.val ⁻¹' c.segment ⊆
      Subtype.val ⁻¹' c.segmentFamily t := by
  rw [segmentFamily_self]
  exact inter_subset_right

end CollarChartData

end SymplecticGeometry

end
