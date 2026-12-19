/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.CellBasis
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.PushedAttachingMap
import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
import SymplecticGeometry.Geometry.Manifold.Morse.CellWidth

/-!
# The connecting map of a triple of sublevels on the cell of a critical point

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` an adapted
pseudo-gradient with orientation data `𝔬 : TauCeti.MorseOrientation f X`, and write
`M_t = {f ≤ t}`. Take levels `a ≤ b ≤ c` such that every critical point of `f` in the band
`f⁻¹[b, c]` lies on the level `c₁`, a choice `D : 𝔬.BandCellChoice b c c₁` of width `ε`, and a
critical point `p` of index `m + 1` on the level `c₁`. The connecting map
`H_{m+1}(M_c, M_b) ⟶ H_m(M_b, M_a)` of the triple `M_a ⊆ M_b ⊆ M_c` sends the class of the cell
of `p` (`TauCeti.MorseOrientation.bandCellClass`) to the class of the attaching sphere of `p`:

* in `H_m(M_{c₁-ε}, M_a)`, its image is the image of the boundary class
  `δ [Dᵐ⁺¹, ∂Dᵐ⁺¹] ∈ H_m(∂Dᵐ⁺¹)` under the attaching map of the cell
  (`TauCeti.MorseOrientation.singularHomologyMap_singularHomologyδ_bandCellClass`). This is the
  naturality of the connecting maps of pairs along the inclusions
  `(M_c, M_b) ⟶ (M_c, M_{c₁-ε}) ⟵ (M_{c₁+ε}, M_{c₁-ε})` and along the characteristic map of the
  cell, whose restriction to the boundary sphere is the attaching map;
* for a level `d ≤ b` such that no critical value of `f` lies in `[d, c₁ - ε]`, the value of the
  connecting map is the image of the same boundary class under the attaching sphere pushed down
  the flow to the level `d`, followed by `M_d ⊆ M_b`
  (`TauCeti.MorseOrientation.singularHomologyδ_bandCellClass`). Pushing the sphere down does not
  change its class in `H_m(M_{c₁-ε}, M_a)`
  (`TauCeti.IsAdaptedPseudoGradient.homologyMap_morseAttachingMap_comp_singularHomologyπ`), and
  `H_m(M_b, M_a) ⟶ H_m(M_{c₁-ε}, M_a)` is an isomorphism, since the collar `f⁻¹[b, c₁ - ε]` holds
  no critical point
  (`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero`).

The chart `D.chart p` of the cell is a restriction of the normalized Morse chart of `𝔬` at `p`,
with the same inverse, so both charts give the same characteristic map
(`TauCeti.MorseOrientation.bandCellCharacteristicMap_eq_morseCharacteristicPairMap`).

This is the first step of the cellular boundary formula: the coefficient of a critical point `q`
of index `m` in the boundary of the cell of `p` is read off the pushed-down attaching sphere.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002, §2.2.
-/

public section

noncomputable section

open CategoryTheory Set Metric Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable {𝔬 : MorseOrientation f X} {b c c₁ : ℝ}

namespace BandCellChoice

/-- The negative-coordinate disc of radius `√ε` lies in the target of the normalized Morse chart
of `𝔬` at a critical point on the level `c₁`, for a choice of width `ε`. -/
theorem closedBall_inter_subset_normalizedChart_target (D : 𝔬.BandCellChoice b c c₁)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁}) (k : ℕ) :
    closedBall 0 √D.ε ∩ {y | ∀ j : Fin (finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.target :=
  closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
    ((D.closedBall_subset p).trans inter_subset_left)

end BandCellChoice

variable (D : 𝔬.BandCellChoice b c c₁) {m : ℕ}

/-- **The cell of a choice is the cell of the normalized Morse chart.** The characteristic map of
the cell of `p` in the restricted chart `D.chart p` is the characteristic map of the cell in the
normalized Morse chart of `𝔬` at `p`, since the two charts have the same inverse. -/
theorem bandCellCharacteristicMap_eq_morseCharacteristicPairMap
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
    (hdisc : closedBall 0 √D.ε ∩ {y | ∀ j : Fin (finrank ℝ E), m ≤ j.val → y j = 0} ⊆
      (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.target)
    (hf : ∀ y ∈ (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.source,
      f y = c₁ + ∑ j, (if j.val < m then -1 else 1) *
        (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph y j ^ 2)
    (hk : m ≤ finrank ℝ E) :
    bandCellCharacteristicMap D m p =
      (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.morseCharacteristicPairMap hdisc hf
        hk D.ε_pos.le := by
  rw [bandCellCharacteristicMap_def]
  -- The open partial homeomorphism of a chart has the inverse of its partial equivalence.
  have hψ : ⇑(D.chart p.val).toOpenPartialHomeomorph.symm =
      ⇑(𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.symm :=
    D.coe_chart_symm p.val
  exact OpenPartialHomeomorph.morseCharacteristicPairMap_congr_symm _ _ hψ _ _ _ _

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {a : ℝ} (hab : a ≤ b)
  (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc b c))
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc b c → f x = c₁)

/-- **The connecting map on a cell, below the critical level.** Let `a ≤ b ≤ c`, with the band
`f⁻¹[b, c]` compact and every critical point of `f` in it on the level `c₁`, and let `p` be a
critical point of index `m + 1` on that level. The connecting map
`H_{m+1}(M_c, M_b) ⟶ H_m(M_b, M_a)` of the triple `M_a ⊆ M_b ⊆ M_c`, followed by the inclusion
`(M_b, M_a) ⟶ (M_{c₁-ε}, M_a)`, sends the class of the cell of `p` to the image of the boundary
class `δ [Dᵐ⁺¹, ∂Dᵐ⁺¹]` of `H_m(∂Dᵐ⁺¹)` under the attaching map of the cell, the restriction of
its characteristic map to the boundary sphere. -/
theorem singularHomologyMap_singularHomologyδ_bandCellClass
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m + 1}) :
    TopPair.singularHomologyMap
        (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m
        ((TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hab)
          (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl
            (bandCellClass D (m + 1) hfs hcompact hcrit p)) =
      (sublevelPair f (hab.trans D.le_sub_ε)).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) m
        (SSet.homologyMap
          (TopCat.toSSet.map (TopPair.Hom.snd (bandCellCharacteristicMap D (m + 1) p)))
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl (diskFundamentalClass.{u} (m + 1)))) := by
  set R := ModuleCat.of ℤ (ULift.{u} ℤ)
  -- On `H_m(M_b)`, the inclusion into `M_{c₁-ε}` is the subspace part of `bandLowerInclusion`.
  have hlow : TopPair.Hom.fst
      (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) =
      TopPair.Hom.snd (bandLowerInclusion D) := by
    ext y
    apply Subtype.ext
    dsimp only [bandLowerInclusion]
    rw [sublevelPairInclusion_fst, sublevelPairInclusion_eq_ofInclusionMap]
    erw [TopPair.ofInclusionMap_snd_apply]
    rfl
  -- The subspace part of `bandUpperInclusion` is the identity of `M_{c₁-ε}`.
  have hup : TopPair.Hom.snd (bandUpperInclusion D) = 𝟙 _ := by
    ext y
    apply Subtype.ext
    dsimp only [bandUpperInclusion]
    rw [sublevelPairInclusion_eq_ofInclusionMap]
    exact TopPair.ofInclusionMap_snd_apply _ _ y
  -- The triple's connecting map, followed by the inclusion, through `(M_c, M_{c₁-ε})`.
  have key₁ : (TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hab)
        (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ R (m + 1) m rfl ≫
        TopPair.singularHomologyMap
          (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) R m =
      TopPair.singularHomologyMap (bandLowerInclusion D) R (m + 1) ≫
        (sublevelPair f D.sub_ε_le).singularHomologyδ R (m + 1) m rfl ≫
        (sublevelPair f (hab.trans D.le_sub_ε)).singularHomologyπ R m := by
    rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ_assoc _ R (m + 1) m rfl]
    have hn := (TopPair.singularHomologyπ_naturality (R := R)
      (f := sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) (n := m)).symm
    rw [hlow] at hn
    exact (whisker_eq _ hn).trans (TopPair.singularHomologyδ_naturality_assoc (R := R)
      (f := bandLowerInclusion D) (n := m + 1) (m := m) (h := rfl) _)
  -- The cell's class, through the narrow band, is the attaching map on the boundary class.
  have key₂ : TopPair.singularHomologyMap (bandCellCharacteristicMap D (m + 1) p) R (m + 1) ≫
        TopPair.singularHomologyMap (bandUpperInclusion D) R (m + 1) ≫
        (sublevelPair f D.sub_ε_le).singularHomologyδ R (m + 1) m rfl =
      (diskBoundaryPair.{u} (m + 1)).singularHomologyδ R (m + 1) m rfl ≫
        SSet.homologyMap
          (TopCat.toSSet.map (TopPair.Hom.snd (bandCellCharacteristicMap D (m + 1) p))) R m := by
    have hu := TopPair.singularHomologyδ_naturality (R := R) (f := bandUpperInclusion D)
      (n := m + 1) (m := m) (h := rfl)
    rw [hup, TopCat.toSSet.map_id, SSet.homologyMap_id] at hu
    erw [Category.comp_id] at hu
    rw [← hu]
    exact (TopPair.singularHomologyδ_naturality (R := R)
      (f := bandCellCharacteristicMap D (m + 1) p) (n := m + 1) (m := m) (h := rfl)).symm
  have h₁ := ConcreteCategory.congr_hom key₁ (bandCellClass D (m + 1) hfs hcompact hcrit p)
  have h₂ := ConcreteCategory.congr_hom
    (key₂ =≫ (sublevelPair f (hab.trans D.le_sub_ε)).singularHomologyπ R m)
    (diskFundamentalClass.{u} (m + 1))
  -- Composites of linear maps apply as composites of functions.
  refine h₁.trans ((congrArg (ConcreteCategory.hom
    ((sublevelPair f D.sub_ε_le).singularHomologyδ R (m + 1) m rfl ≫
      (sublevelPair f (hab.trans D.le_sub_ε)).singularHomologyπ R m))
    (singularHomologyMap_bandCellClass D (m + 1) hfs hcompact hcrit p)).trans ?_)
  rw [bandCellMap_def]
  exact h₂

variable [CompactSpace M] (hX : IsAdaptedPseudoGradient f X)

/-- **The connecting map sends the cell of `p` to the pushed-down attaching sphere.** Let
`a ≤ b ≤ c`, with every critical point of `f` in the band `f⁻¹[b, c]` on the level `c₁`, let `p` be
a critical point of index `m + 1` on that level, and let `d ≤ b` be a level such that no critical
value of `f` lies in `[d, c₁ - ε]`. The connecting map `H_{m+1}(M_c, M_b) ⟶ H_m(M_b, M_a)` of the
triple `M_a ⊆ M_b ⊆ M_c` sends the class of the cell of `p` to the image of the boundary class
`δ [Dᵐ⁺¹, ∂Dᵐ⁺¹]` of `H_m(∂Dᵐ⁺¹)` under the attaching sphere of `p` pushed down the flow of `X` to
the level `d`, followed by the inclusion `M_d ⊆ M_b`. -/
theorem singularHomologyδ_bandCellClass
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m + 1})
    {d : ℝ} (hdb : d ≤ b) (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - D.ε)) :
    (TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hab)
        (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl
          (bandCellClass D (m + 1) hfs ((isClosed_Icc.preimage hfs.continuous).isCompact) hcrit
            p) =
      (sublevelPair f hab).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) m
        (SSet.homologyMap (TopCat.toSSet.map
          (hX.pushedMorseAttachingMap (𝔬.chart p.val) (𝔬.coord_mfderiv_chart p.val)
            (p.property ▸ manifoldMorseIndex_le_finrank) p.property D.ε_pos
            (D.closedBall_inter_subset_normalizedChart_target p.val (m + 1))
            (hdb.trans (D.le_sub_ε.trans_eq (by rw [p.val.property]))) hgap ≫
          TopCat.ofHom (sublevelInclusion f d b hdb))) (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl (diskFundamentalClass.{u} (m + 1)))) := by
  set R := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hcompact : IsCompact (f ⁻¹' Icc b c) := (isClosed_Icc.preimage hfs.continuous).isCompact
  -- The collar `f⁻¹[b, c₁ - ε]` holds no critical point, so `(M_b, M_a) ⟶ (M_{c₁-ε}, M_a)` is an
  -- isomorphism on homology.
  have := isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero hfs hab D.le_sub_ε
    (isCompact_preimage_Icc_of_subset hfs.continuous hcompact le_rfl D.sub_ε_le)
    (mfderiv_ne_zero_of_notMem_Icc hcrit le_rfl D.sub_ε_le fun h ↦ by linarith [h.2, D.ε_pos]) R m
  refine (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap
    (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) R m)).1 inferInstance ?_
  rw [singularHomologyMap_singularHomologyδ_bandCellClass D hab hfs hcompact hcrit p]
  obtain ⟨⟨p, hp⟩, hpm⟩ := p
  subst hp
  have hk : m + 1 ≤ finrank ℝ E := hpm ▸ manifoldMorseIndex_le_finrank
  have hf : ∀ y ∈ (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.source,
      f y = f p + ∑ j, (if j.val < m + 1 then -1 else 1) *
        (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph y j ^ 2 := by
    intro y hy
    rw [← hpm]
    exact (𝔬.chart p).eq_quadratic_normalizedChart (by simpa using hy)
  have hdisc := D.closedBall_inter_subset_normalizedChart_target ⟨p, rfl⟩ (m + 1)
  -- The inclusion `M_d ⊆ M_b`, followed by `M_b ⊆ M_{c₁-ε}`, is the inclusion `M_d ⊆ M_{c₁-ε}`.
  have hincl : TopCat.ofHom (sublevelInclusion f d b hdb) ≫ TopPair.Hom.fst
      (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) =
      TopCat.ofHom (sublevelInclusion f d (f p - D.ε) (hdb.trans D.le_sub_ε)) := by
    ext y
    apply Subtype.ext
    rw [sublevelPairInclusion_fst]
    exact (coe_sublevelInclusion_apply f hdb y).trans (coe_sublevelInclusion_apply f _ y).symm
  have key : SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.snd (bandCellCharacteristicMap D (m + 1) ⟨⟨p, rfl⟩, hpm⟩))) R m ≫
        (sublevelPair f (hab.trans D.le_sub_ε)).singularHomologyπ R m =
      SSet.homologyMap (TopCat.toSSet.map
        (hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hpm D.ε_pos hdisc
          (hdb.trans D.le_sub_ε) hgap ≫ TopCat.ofHom (sublevelInclusion f d b hdb))) R m ≫
        (sublevelPair f hab).singularHomologyπ R m ≫ TopPair.singularHomologyMap
          (sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) R m := by
    rw [bandCellCharacteristicMap_eq_morseCharacteristicPairMap D _ hdisc hf hk,
      OpenPartialHomeomorph.morseCharacteristicPairMap_snd,
      hX.homologyMap_morseAttachingMap_comp_singularHomologyπ (𝔬.chart p)
        (𝔬.coord_mfderiv_chart p) hk hpm D.ε_pos hdisc (hdb.trans D.le_sub_ε) hgap hf R m
        (hab.trans D.le_sub_ε)]
    have hn := (TopPair.singularHomologyπ_naturality (R := R)
      (f := sublevelPairInclusion f hab (hab.trans D.le_sub_ε) le_rfl D.le_sub_ε) (n := m)).symm
    refine Eq.trans ?_ (whisker_eq _ hn).symm
    rw [← hincl, ← Category.assoc, TopCat.toSSet.map_comp, SSet.homologyMap_comp]
    exact Category.assoc _ _ _
  -- Composites of linear maps apply as composites of functions.
  exact ConcreteCategory.congr_hom key _

end MorseOrientation

end TauCeti

end
