/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumColumns
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Basic

/-!
# The columns of the stratified chains of a closed stratum along the collar segment family

Let `σ : M → S` be a stratification by a finite poset with a dimension function `dim`, let
`L : StratumLines σ dim C`, `t : S`, and let `p` be a point of the boundary `M^{<t}` of the closed
stratum `Y = M^{≤t}`. For collar data `c` of `M^{<t}` in `Y` at `p`, the family
`SymplecticGeometry.CollarChartData.segmentFamily` is the collar segment `c.segment` at `t` and
`{p}` at every other stratum. Its preimage in `Y`, the family
`s ↦ Subtype.val ⁻¹' c.segmentFamily s` on the strata `Iic t` of `Y`, gives the stratified chains
of `Y` along it, of dimension `dim t` (`SymplecticGeometry.stratifiedChainsAlong`).
This file compares their columns with those of the stratified chains of `M^{<t}` at `p` and with
the relative chains of `(Y, Y \ c.segment)`, as `ClosedStratumColumns.lean` does for the
stratified chains of `Y` at `p`. These are the inputs of the description of the stratified
chains of `Y` along this family as a homotopy cofiber, in a step of Pardon's proof of
Proposition 6.2.3.

* `SymplecticGeometry.CollarChartData.preimage_Iic_inter_preimage_val_segmentFamily_subset`: the
  preimage of the family in `Y` satisfies the hypothesis of the stratum maps along a family, by
  `SymplecticGeometry.preimage_Iic_inter_preimage_val_subset_of_lt`.
* `SymplecticGeometry.CollarChartData.segmentColumnSuccIso`: the column of index `i + 1` along
  the family is isomorphic to the column of index `i` of the stratified chains of `M^{<t}` at
  `p`, of dimension `dim t - 1`. Only strata `s < t` occur in it, where the set of the family is
  `{p}`, so the map of chains along the family to the chains at `p`
  (`SymplecticGeometry.stratifiedChainsAlongColumnHom`) is an isomorphism on it
  (`SymplecticGeometry.CollarChartData.isIso_stratumChainsAlongHom_preimage_val_segmentFamily`);
  the isomorphism is that map followed by `SymplecticGeometry.closedStratumColumnSuccIso`
  (`SymplecticGeometry.CollarChartData.segmentColumnSuccIso_hom`). Its value on each summand is
  `SymplecticGeometry.CollarChartData.ι_segmentColumnSuccIso_hom`, and it carries the first
  differential along the family to that of `M^{<t}`
  (`SymplecticGeometry.CollarChartData.stratifiedChainsAlongColumnD_comp_segmentColumnSuccIso_hom`).
* `SymplecticGeometry.CollarChartData.segmentColumnZeroIso`: for `σ` cell-like, the column of
  index `0` along the family is isomorphic to the relative chains of `(Y, Y \ c.segment)` with
  coefficients in the line of `t`, by the projection to the summand of `t` and the inclusion of
  pairs (`SymplecticGeometry.CollarChartData.segmentColumnZeroIso_hom`). Followed by the map of
  `(Y, Y \ c.segment) ⟶ (Y, Y \ {p})`, it is the map to the column `0` at `p` followed by
  `SymplecticGeometry.closedStratumColumnZeroIso` and
  `SymplecticGeometry.stratumChainsIsoOfForallLE`
  (`SymplecticGeometry.CollarChartData.segmentColumnZeroIso_hom_comp_map_ofSubsetMap`).

The general statements behind these points,
`SymplecticGeometry.isIso_stratifiedChainsAlongColumnHom`,
`SymplecticGeometry.stratifiedChainsAlongColumnZeroIsoOfIsTop` and
`SymplecticGeometry.stratumChainsAlongIsoOfForallLE`, are in `StratifiedChains/Along.lean`.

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
  inter_subset_right.trans (singleton_subset_iff.2 (c.mem_segmentFamily s.val))

/-- Away from `t`, the map of the chains of `M^{≤t}` along the preimage of the family of the
collar segment to its chains at `p` is an isomorphism: there the set of the family is `{p}`. -/
theorem isIso_stratumChainsAlongHom_preimage_val_segmentFamily [HasCoproducts.{w} C]
    [Preadditive C] (R : C) {s : Iic t} (hs : s.val ≠ t) :
    IsIso (stratumChainsAlongHom ((Iic t).restrictPreimage σ)
      (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
      (fun _ ↦ {closedStratumPoint p})
      (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) R s) :=
  isIso_stratumChainsAlongHom _ _ R fun x hx ↦ by
    have hx' : x.val ∈ c.segmentFamily s.val := hx.2
    rw [c.segmentFamily_of_ne hs] at hx'
    exact Subtype.ext hx'

section Columns

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Away from `t`, which does not occur in the column of index `i + 1`, the map of that column
along the preimage of the family of the collar segment to the column at `p` is an isomorphism. -/
theorem isIso_stratifiedChainsAlongColumnHom_preimage_val_segmentFamily (i : ℕ) :
    IsIso (stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
      (fun _ ↦ {closedStratumPoint p})
      (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) (i + 1)) :=
  isIso_stratifiedChainsAlongColumnHom _ _ _ _ _ fun s ↦
    c.isIso_stratumChainsAlongHom_preimage_val_segmentFamily p _ <| by
      simpa using (closedStratumColumnSuccEquiv i s).val.property.ne

/-- The column of index `i + 1` of the double complex of stratified chains of `M^{≤t}` along the
preimage of the family of the collar segment, of dimension `dim t`, is isomorphic to the column of
index `i` of that of `M^{<t}` at `p`, of dimension `dim t - 1`: the map to the column of the
stratified chains of `M^{≤t}` at `p`, an isomorphism since only strata `s < t` occur, followed by
`SymplecticGeometry.closedStratumColumnSuccIso`. -/
def segmentColumnSuccIso (i : ℕ) :
    stratifiedChainsAlongColumn (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
        (L.restrictPreimage (Iic t)) (dim t) (i + 1) ≅
      stratifiedChainsColumn p (L.restrictPreimage (Iio t)) (dim t - 1) i :=
  have := c.isIso_stratifiedChainsAlongColumnHom_preimage_val_segmentFamily p L i
  asIso (stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
      (fun _ ↦ {closedStratumPoint p})
      (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) (i + 1)) ≪≫
    closedStratumColumnSuccIso p L i

/-- The isomorphism `segmentColumnSuccIso` is the map of columns from the chains along the
preimage of the family of the collar segment to the chains at `p`, followed by
`SymplecticGeometry.closedStratumColumnSuccIso`. -/
theorem segmentColumnSuccIso_hom (i : ℕ) :
    (c.segmentColumnSuccIso p L i).hom =
      stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
          (fun _ ↦ {closedStratumPoint p})
          (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) (i + 1) ≫
        (closedStratumColumnSuccIso p L i).hom := by
  rw [segmentColumnSuccIso, Iso.trans_hom, asIso_hom]

/-- On the summand of a stratum `s < t`, the isomorphism `segmentColumnSuccIso` is the map of the
chains along the family to the chains at `p`, followed by
`SymplecticGeometry.closedStratumPieceIso` into the summand of `s`. -/
@[reassoc]
theorem ι_segmentColumnSuccIso_hom (i : ℕ) {s : S} (hst : s < t)
    (hs : dim s = dim t - ↑(i + 1)) :
    biproduct.ι (fun s : {s : Iic t // dim s = dim t - ↑(i + 1)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ)
            (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (L.line s.val.val) s.val)
        ⟨⟨s, hst.le⟩, hs⟩ ≫ (c.segmentColumnSuccIso p L i).hom =
      stratumChainsAlongHom ((Iic t).restrictPreimage σ)
          (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (fun _ ↦ {closedStratumPoint p})
          (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) (L.line s)
          ⟨s, hst.le⟩ ≫
        (closedStratumPieceIso p L hst).hom ≫
          biproduct.ι (fun s : {s : Iio t // dim s = dim t - 1 - ↑i} ↦
            stratumChains C ((Iio t).restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨⟨s, hst⟩, by dsimp only; push_cast at hs; omega⟩ := by
  rw [segmentColumnSuccIso_hom, ι_stratifiedChainsAlongColumnHom_assoc (L.restrictPreimage (Iic t)),
    ι_closedStratumColumnSuccIso_hom]

/-- The isomorphisms `segmentColumnSuccIso` carry the first differential of the double complex of
`M^{≤t}` along the preimage of the family of the collar segment, from the column of index `i + 2`
to that of index `i + 1`, to that of `M^{<t}` at `p`, from the column of index `i + 1` to that of
index `i`. -/
@[reassoc]
theorem stratifiedChainsAlongColumnD_comp_segmentColumnSuccIso_hom (i : ℕ) :
    stratifiedChainsAlongColumnD (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset (i + 1) ≫
        (c.segmentColumnSuccIso p L i).hom =
      (c.segmentColumnSuccIso p L (i + 1)).hom ≫
        stratifiedChainsColumnD p (L.restrictPreimage (Iio t)) (dim t - 1) i := by
  rw [segmentColumnSuccIso_hom, segmentColumnSuccIso_hom, Category.assoc,
    ← stratifiedChainsAlongColumnHom_comp_stratifiedChainsAlongColumnD_assoc _ _ _ _
      (fun _ _ _ ↦ inter_subset_right),
    stratifiedChainsColumnD_comp_closedStratumColumnSuccIso_hom]

omit [Finite S] in
variable {p} in
/-- The closed stratum `M^{≤t}` meets the collar segment only inside the set of `t` of the
preimage of the family of the collar segment. -/
theorem preimage_Iic_inter_preimage_val_segment_subset :
    (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ Subtype.val ⁻¹' c.segment ⊆
      Subtype.val ⁻¹' c.segmentFamily t := by
  rw [segmentFamily_self]
  exact inter_subset_right

/-- For a cell-like stratification, the column of index `0` of the double complex of stratified
chains of `M^{≤t}` along the preimage of the family of the collar segment, of dimension `dim t`,
is isomorphic to the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)` with coefficients in the
line of `t`. -/
def segmentColumnZeroIso (h : TauCeti.IsCellLike σ dim) :
    stratifiedChainsAlongColumn (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
        (L.restrictPreimage (Iic t)) (dim t) 0 ≅
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsAlongColumnZeroIsoOfIsTop _ (L.restrictPreimage (Iic t))
      (h.restrictPreimage (IsLowerSet.Iic t)) (t := ⟨t, le_rfl⟩)
      -- Typed as `IsTop`, so that `stratifiedChainsAlongColumnZeroIsoOfIsTop_hom`/`_inv` rewrite
      -- this.
      (show IsTop _ from fun s ↦ s.property) ≪≫
    stratumChainsAlongIsoOfForallLE (σ := (Iic t).restrictPreimage σ) _ (t := ⟨t, le_rfl⟩)
      (fun x ↦ x.property) (L.line t) ≪≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).mapIso
      (TopPair.ofSubsetIso (Homeomorph.refl _) fun x ↦ by
        simp only [mem_compl_iff, mem_preimage, segmentFamily_self, Homeomorph.refl_apply, id_eq])

/-- The isomorphism `segmentColumnZeroIso` is the projection to the summand of `t`, followed by
the map of relative chains of the inclusion of pairs `stratumPairAlongToCompl`, from the pair of
the closed stratum of `t` of `M^{≤t}` along the family to `(M^{≤t}, M^{≤t} \ c.segment)`. -/
theorem segmentColumnZeroIso_hom (h : TauCeti.IsCellLike σ dim) :
    (c.segmentColumnZeroIso p L h).hom =
      biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ)
            (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (L.line s.val.val) s.val)
          ⟨⟨t, le_rfl⟩, by simp⟩ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (stratumPairAlongToCompl (σ := (Iic t).restrictPreimage σ)
            (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (Subtype.val ⁻¹' c.segment)
            c.preimage_Iic_inter_preimage_val_segment_subset) := by
  rw [segmentColumnZeroIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    stratifiedChainsAlongColumnZeroIsoOfIsTop_hom,
    stratumChainsAlongIsoOfForallLE_hom (σ := (Iic t).restrictPreimage σ) _ (t := ⟨t, le_rfl⟩)
      (fun x ↦ x.property), ← Functor.map_comp]
  congr 2
  refine eq_stratumPairAlongToCompl (K := fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
    c.preimage_Iic_inter_preimage_val_segment_subset _ ?_
  rw [TopPair.Hom.fst_comp, TopCat.restrictPreimagePairMap_fst, TopPair.ofSubsetIso_hom]
  exact TopCat.ext fun _ ↦ TopPair.ofSubsetMap_fst_apply _ _ _

/-- The isomorphism `segmentColumnZeroIso`, followed by the map of relative chains of
`(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {p})`, is the map of the column `0` along the
preimage of the family of the collar segment to the column `0` at `p`, followed by
`SymplecticGeometry.closedStratumColumnZeroIso` and
`SymplecticGeometry.stratumChainsIsoOfForallLE`. -/
theorem segmentColumnZeroIso_hom_comp_map_ofSubsetMap (h : TauCeti.IsCellLike σ dim) :
    (c.segmentColumnZeroIso p L h).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2
              (c.closedStratumPoint_mem_preimage_val_segment p)))) =
      stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
          (fun _ ↦ {closedStratumPoint p})
          (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) 0 ≫
        (closedStratumColumnZeroIso p L h).hom ≫
          (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
            (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom := by
  rw [stratumChainsIsoOfForallLE_hom (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
      (closedStratumPoint p) (fun x ↦ x.property), segmentColumnZeroIso_hom,
    closedStratumColumnZeroIso_hom, stratifiedChainsAlongColumnHom_def, biproduct.map_π_assoc,
    stratumChainsAlongHom_def, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [stratumPairAlongToCompl_comp_ofSubsetMap (singleton_subset_iff.2
    (c.closedStratumPoint_mem_preimage_val_segment p)),
    stratumPairAlongToCompl_def]

end Columns

end CollarChartData

end SymplecticGeometry

end
