/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableDisc

/-!
# The normal-slice map on a class pushed into the narrow band

Let `f` be a Morse function with orientation data `𝔬`, `D : 𝔬.BandCellChoice a b c` choices for
the cells of the band `f⁻¹[a, b]`, of width `ε`, and `q` a critical point of index `m` on the
level `c`, with its stable disc `S_q`, the neighbourhood `V_q` of `S_q` in `M_{c+ε} = {f ≤ c + ε}`,
the map `ν_q : (V_q, V_q ∖ S_q) ⟶ (ℝᵐ, ℝᵐ ∖ {0})` and the normal-slice map
`ρ_q : Hₘ(M_b, M_a) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})` of
`SymplecticGeometry/Geometry/Manifold/Morse/SublevelBoundary/StableDisc.lean`.

Let `g : Y ⟶ M_{c+ε}` be a continuous map from any space. Its preimages `K = g⁻¹(S_q)` and
`W = g⁻¹(V_q)` are closed and open in `Y`, with `K ⊆ W`, so excision gives
`Hₙ(W, W ∖ K) ≅ Hₙ(Y, Y ∖ K)`
(`TauCeti.MorseOrientation.BandCellChoice.preimageStableDiscExcisionIso`, an instance of
`TopPair.singularHomologyExcisionIso`), and `g` restricts to a map of pairs
`(W, W ∖ K) ⟶ (V_q, V_q ∖ S_q)`
(`TauCeti.MorseOrientation.BandCellChoice.preimageStableDiscPairMap`). We show that `ρ_q` of the
image in `Hₘ(M_b, M_a)` of a class `β ∈ Hₘ(Y)` under `g` is obtained from `β` by the map to
`Hₘ(Y, Y ∖ K)`, the inverse of that excision, and the map of `ν_q ∘ g`
(`TauCeti.MorseOrientation.BandCellChoice.homologyMap_comp_singularHomologyπ_comp_normalSliceMap`).
For `Y` the boundary sphere `∂Dᵐ⁺¹` and `β` the boundary of its fundamental class this reads the
normal-slice map on a sphere in `M_{c+ε}`, such as the attaching sphere of a critical point of
index `m + 1` pushed down to a level between `c` and `c + ε`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_singularHomologyπ_diskBoundary`).
This holds for every `m`; for `m = 0` the space `ℝ⁰ ∖ {0}` is empty.

The proof follows that of
`BandCellChoice.singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap`
in `StableDisc.lean`, which does the same for the cell of `q`: `ρ_q` factors through the
normal-slice map `ρ'_q` of the narrow band
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_eq_comp`), and the excision maps are
natural in the excision data (Tau Ceti's `TopPair.interPairMap_comp_excisionMap`), and so are their
inverses (`TopPair.singularHomologyExcisionIso_inv_comp_singularHomologyMap_interPairMap`).

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  §2.1 (excision), §2.2 (local degree).
-/

public section

noncomputable section

open CategoryTheory Limits TopPair Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.MorseOrientation.BandCellChoice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X} {a b c : ℝ}
  (D : 𝔬.BandCellChoice a b c) {m : ℕ}
  (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
  {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Abelian A] (R : A)
  {Y : TopCat.{u}} (g : Y ⟶ TopCat.of {y | f y ≤ c + D.ε})

/-- The pair `(Y, Y ∖ K)` of a space `Y` and the complement of the preimage `K = g⁻¹(S_q)` of the
stable disc under a map `g : Y ⟶ M_{c+ε}`. -/
abbrev preimageComplStableDiscPair : TopPair.{u} :=
  ofSubset (X := Y) (g ⁻¹' ((↑) ⁻¹' D.stableDisc q))ᶜ

/-- The pair `(W, W ∖ K)` of the preimages `W = g⁻¹(V_q)` of the neighbourhood of the stable disc
and `K = g⁻¹(S_q)` of the stable disc under a map `g : Y ⟶ M_{c+ε}`. -/
abbrev preimageStableDiscPair : TopPair.{u} :=
  interPair (X := Y) (g ⁻¹' ((↑) ⁻¹' D.stableDiscNeighborhood q))
    (g ⁻¹' ((↑) ⁻¹' D.stableDisc q))ᶜ

/-- The map of pairs `(W, W ∖ K) ⟶ (V_q, V_q ∖ S_q)` that `g : Y ⟶ M_{c+ε}` restricts to, for
`W = g⁻¹(V_q)` and `K = g⁻¹(S_q)`. -/
def preimageStableDiscPairMap :
    D.preimageStableDiscPair q g ⟶ D.stableDiscNeighborhoodPair q :=
  interPairMap g (mapsTo_preimage _ _) fun _ hy hS ↦ hy hS

theorem preimageStableDiscPairMap_def :
    D.preimageStableDiscPairMap q g =
      (interPairMap g (mapsTo_preimage _ _) (fun _ hy hS ↦ hy hS) :
        D.preimageStableDiscPair q g ⟶ D.stableDiscNeighborhoodPair q) :=
  (rfl)

/-- The map of pairs `(W, W ∖ K) ⟶ (V_q, V_q ∖ S_q)` is `g` on each point. -/
@[simp]
theorem preimageStableDiscPairMap_fst_apply (x : (D.preimageStableDiscPair q g).fst) :
    (Hom.fst (D.preimageStableDiscPairMap q g) x).val = g x.val :=
  interPairMap_fst_apply _ _ _ x

/-- The map of pairs `(Y, Y ∖ K) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)` of `g : Y ⟶ M_{c+ε}`, for
`K = g⁻¹(S_q)`. -/
abbrev preimageComplStableDiscPairMap :
    D.preimageComplStableDiscPair q g ⟶ D.complStableDiscPair q :=
  ofSubsetMap (B := (g ⁻¹' ((↑) ⁻¹' D.stableDisc q))ᶜ) (B' := ((↑) ⁻¹' D.stableDisc q)ᶜ) g
    fun _ hy hS ↦ hy hS

variable [T2Space M]

/-- **Excision onto the preimage of the neighbourhood of the stable disc**: for a map
`g : Y ⟶ M_{c+ε}`, the inclusion `(W, W ∖ K) ⟶ (Y, Y ∖ K)`, for `W = g⁻¹(V_q)` and
`K = g⁻¹(S_q)`, induces an isomorphism on relative singular homology, since `W` is open, `K` is
closed and `K ⊆ W`. -/
def preimageStableDiscExcisionIso (n : ℕ) :
    (D.preimageStableDiscPair q g).singularHomology R n ≅
      (D.preimageComplStableDiscPair q g).singularHomology R n :=
  singularHomologyExcisionIso R (interior_union_interior_compl_eq_univ
    ((D.isOpen_stableDiscNeighborhood q).preimage g.hom.continuous)
    (((D.isClosed_stableDisc q).preimage continuous_subtypeVal).preimage g.hom.continuous)
    (preimage_mono (preimage_mono (D.stableDisc_subset_stableDiscNeighborhood q)))) n

theorem preimageStableDiscExcisionIso_def (n : ℕ) :
    D.preimageStableDiscExcisionIso q R g n =
      singularHomologyExcisionIso R (interior_union_interior_compl_eq_univ
        ((D.isOpen_stableDiscNeighborhood q).preimage g.hom.continuous)
        (((D.isClosed_stableDisc q).preimage continuous_subtypeVal).preimage g.hom.continuous)
        (preimage_mono (preimage_mono (D.stableDisc_subset_stableDiscNeighborhood q)))) n :=
  (rfl)

theorem preimageStableDiscExcisionIso_hom (n : ℕ) :
    (D.preimageStableDiscExcisionIso q R g n).hom =
      TopPair.singularHomologyMap (excisionMap _ _) R n :=
  singularHomologyExcisionIso_hom R _ n

/-- The inverse of the excision onto `(W, W ∖ K)`, followed by the map of `g` into
`(V_q, V_q ∖ S_q)`, is the map of `g` into `(M_{c+ε}, M_{c+ε} ∖ S_q)`, followed by the inverse of
the excision onto `(V_q, V_q ∖ S_q)`. -/
@[reassoc]
theorem preimageStableDiscExcisionIso_inv_comp_singularHomologyMap (n : ℕ) :
    (D.preimageStableDiscExcisionIso q R g n).inv ≫
        TopPair.singularHomologyMap (D.preimageStableDiscPairMap q g) R n =
      TopPair.singularHomologyMap (D.preimageComplStableDiscPairMap q g) R n ≫
        (D.stableDiscExcisionIso q R n).inv := by
  rw [preimageStableDiscPairMap_def, preimageStableDiscExcisionIso_def, stableDiscExcisionIso_def]
  exact singularHomologyExcisionIso_inv_comp_singularHomologyMap_interPairMap R _ _ g _ _ n

/-- **The normal-slice map of the narrow band on a class pushed into it.** For a map
`g : Y ⟶ M_{c+ε}`, the map `Hₘ(Y) ⟶ Hₘ(M_{c+ε}, M_{c-ε})` of `g`, followed by `ρ'_q`, is the map
`Hₘ(Y) ⟶ Hₘ(Y, Y ∖ K)`, the inverse of the excision onto `(W, W ∖ K)`, and the map of
`ν_q ∘ g : (W, W ∖ K) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`, for `W = g⁻¹(V_q)` and `K = g⁻¹(S_q)`. -/
theorem homologyMap_comp_singularHomologyπ_comp_symmetricBandNormalSliceMap :
    SSet.homologyMap (TopCat.toSSet.map g) R m ≫
        (sublevelPair f D.sub_ε_le_add_ε).singularHomologyπ R m ≫
          D.symmetricBandNormalSliceMap q R =
      (D.preimageComplStableDiscPair q g).singularHomologyπ R m ≫
        (D.preimageStableDiscExcisionIso q R g m).inv ≫
          TopPair.singularHomologyMap
            (D.preimageStableDiscPairMap q g ≫ D.negativeCoordPairMap q) R m := by
  have hfst : g ≫ Hom.fst (D.sublevelPairToComplStableDisc q) =
      Hom.fst (D.preimageComplStableDiscPairMap q g) := by
    ext y
    rw [ConcreteCategory.comp_apply, sublevelPairToComplStableDisc_fst_apply]
    exact (ofSubsetMap_fst_apply _ _ y).symm
  have h₁ := TopPair.singularHomologyπ_naturality (R := R) (D.preimageComplStableDiscPairMap q g) m
  have h₂ := TopPair.singularHomologyπ_naturality (R := R) (D.sublevelPairToComplStableDisc q) m
  -- The source of `singularHomologyπ` is the homology of the ambient space only up to unfolding,
  -- so `Category.assoc` does not rewrite its composites, and they are reassociated by `exact`.
  set k := (D.stableDiscExcisionIso q R m).inv ≫
    TopPair.singularHomologyMap (D.negativeCoordPairMap q) R m
  have h₂' : (sublevelPair f D.sub_ε_le_add_ε).singularHomologyπ R m ≫
      TopPair.singularHomologyMap (D.sublevelPairToComplStableDisc q) R m ≫ k =
      SSet.homologyMap (TopCat.toSSet.map (Hom.fst (D.sublevelPairToComplStableDisc q))) R m ≫
        (D.complStableDiscPair q).singularHomologyπ R m ≫ k :=
    (Category.assoc _ _ _).symm.trans ((h₂.symm =≫ k).trans (Category.assoc _ _ _))
  calc _ = SSet.homologyMap (TopCat.toSSet.map g) R m ≫
        SSet.homologyMap (TopCat.toSSet.map (Hom.fst (D.sublevelPairToComplStableDisc q))) R m ≫
          (D.complStableDiscPair q).singularHomologyπ R m ≫ k := by
        rw [symmetricBandNormalSliceMap_def]
        exact congrArg (SSet.homologyMap (TopCat.toSSet.map g) R m ≫ ·) h₂'
    _ = SSet.homologyMap (TopCat.toSSet.map (Hom.fst (D.preimageComplStableDiscPairMap q g))) R m ≫
          (D.complStableDiscPair q).singularHomologyπ R m ≫ k := by
        rw [← hfst, TopCat.toSSet.map_comp, SSet.homologyMap_comp, Category.assoc]
    _ = ((D.preimageComplStableDiscPair q g).singularHomologyπ R m ≫
          TopPair.singularHomologyMap (D.preimageComplStableDiscPairMap q g) R m ≫ k :
          (TopCat.toSSet.obj Y).homology R m ⟶ _) :=
        (Category.assoc _ _ _).symm.trans ((h₁ =≫ k).trans (Category.assoc _ _ _))
    _ = _ := by
        rw [TopPair.singularHomologyMap_comp,
          preimageStableDiscExcisionIso_inv_comp_singularHomologyMap_assoc]
        -- The two sides differ only in how the source of `singularHomologyπ` is written.
        rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M] (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
  (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)

/-- **The normal-slice map on a class pushed into `M_{c+ε}`.** For a map `g : Y ⟶ M_{c+ε}`, the
map `Hₘ(Y) ⟶ Hₘ(M_b, M_a)` of `g`, followed by the normal-slice map `ρ_q`, is the map
`Hₘ(Y) ⟶ Hₘ(Y, Y ∖ K)`, the inverse of the excision onto `(W, W ∖ K)`, and the map of
`ν_q ∘ g : (W, W ∖ K) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`, for `W = g⁻¹(V_q)` and `K = g⁻¹(S_q)`. -/
theorem homologyMap_comp_singularHomologyπ_comp_normalSliceMap :
    SSet.homologyMap
        (TopCat.toSSet.map (g ≫ TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le))) R m ≫
        (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomologyπ R m ≫
          D.normalSliceMap q R hfs hcompact hcrit =
      (D.preimageComplStableDiscPair q g).singularHomologyπ R m ≫
        (D.preimageStableDiscExcisionIso q R g m).inv ≫
          TopPair.singularHomologyMap
            (D.preimageStableDiscPairMap q g ≫ D.negativeCoordPairMap q) R m := by
  set σ := D.upperBandNormalSliceMap q R hfs hcompact hcrit
  have hL := TopPair.singularHomologyπ_naturality (R := R) (bandLowerInclusion D) m
  have hU := TopPair.singularHomologyπ_naturality (R := R) (bandUpperInclusion D) m
  have hcomp : (g ≫ TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le)) ≫
      Hom.fst (bandLowerInclusion D) = g ≫ Hom.fst (bandUpperInclusion D) := by
    rw [sublevelPairInclusion_fst, sublevelPairInclusion_fst]
    ext y
    exact Subtype.ext (coe_sublevelInclusion_apply f D.add_ε_le (g y))
  -- As in the proof above, the composites with `singularHomologyπ` are reassociated by `exact`.
  calc _ = SSet.homologyMap
        (TopCat.toSSet.map (g ≫ TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le))) R m ≫
          SSet.homologyMap (TopCat.toSSet.map (Hom.fst (bandLowerInclusion D))) R m ≫
            (sublevelPair f D.sub_ε_le).singularHomologyπ R m ≫ σ := by
        rw [normalSliceMap_eq_comp]
        exact whisker_eq _
          ((Category.assoc _ _ _).symm.trans ((hL.symm =≫ σ).trans (Category.assoc _ _ _)))
    _ = SSet.homologyMap (TopCat.toSSet.map g) R m ≫
          SSet.homologyMap (TopCat.toSSet.map (Hom.fst (bandUpperInclusion D))) R m ≫
            (sublevelPair f D.sub_ε_le).singularHomologyπ R m ≫ σ := by
        rw [← Category.assoc, ← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp, hcomp,
          TopCat.toSSet.map_comp, SSet.homologyMap_comp, Category.assoc]
    _ = SSet.homologyMap (TopCat.toSSet.map g) R m ≫
          (sublevelPair f D.sub_ε_le_add_ε).singularHomologyπ R m ≫
            D.symmetricBandNormalSliceMap q R := by
        rw [← singularHomologyMap_bandUpperInclusion_comp_upperBandNormalSliceMap D q R hfs
          hcompact hcrit]
        exact whisker_eq _
          ((Category.assoc _ _ _).symm.trans ((hU =≫ σ).trans (Category.assoc _ _ _)))
    _ = _ := by exact D.homologyMap_comp_singularHomologyπ_comp_symmetricBandNormalSliceMap q R g

/-- **The normal-slice map on a sphere in `M_{c+ε}`.** For a map `g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}`, `ρ_q`
sends the image in `Hₘ(M_b, M_a; ℤ)` of the boundary `δ [Dᵐ⁺¹, ∂Dᵐ⁺¹] ∈ Hₘ(∂Dᵐ⁺¹; ℤ)` of the
fundamental class of the disc to the image of the same boundary class under the map to
`Hₘ(∂Dᵐ⁺¹, ∂Dᵐ⁺¹ ∖ K)`, the inverse of the excision onto `(W, W ∖ K)`, and the map of
`ν_q ∘ g : (W, W ∖ K) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`, for `W = g⁻¹(V_q)` and `K = g⁻¹(S_q)`. This holds for
every `m`, `m = 0` included. -/
theorem normalSliceMap_singularHomologyπ_diskBoundary
    (g : TopCat.diskBoundary.{u} (m + 1) ⟶ TopCat.of {y | f y ≤ c + D.ε}) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        ((sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          (SSet.homologyMap (TopCat.toSSet.map
              (g ≫ TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le)))
            (ModuleCat.of ℤ (ULift.{u} ℤ)) m
            ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
              (m + 1) m rfl (diskFundamentalClass.{u} (m + 1))))) =
      TopPair.singularHomologyMap (D.preimageStableDiscPairMap q g ≫ D.negativeCoordPairMap q)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m
        ((D.preimageStableDiscExcisionIso q (ModuleCat.of ℤ (ULift.{u} ℤ)) g m).inv
          ((D.preimageComplStableDiscPair q g).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) m
            ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
              (m + 1) m rfl (diskFundamentalClass.{u} (m + 1))))) :=
  -- Composites of linear maps apply as composites of functions.
  ConcreteCategory.congr_hom
    (D.homologyMap_comp_singularHomologyπ_comp_normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) g hfs
      hcompact hcrit) _

end TauCeti.MorseOrientation.BandCellChoice

end
