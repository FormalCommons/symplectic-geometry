/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameFamily
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Gromov
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Stabilization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintSection
public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationTrivialization
import Mathlib.Topology.Maps.Strict.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.ChartOrientationLocallyConstant

/-!
# The implicit atlas on the moduli space of stable maps

This file defines the virtual dimension of the moduli space of stable maps and puts together the
implicit atlases on it ([Pardon2016], Definition 9.2.4 and Theorem 9.2.10): for a single almost
complex structure, that is, for families over `PUnit`, and for a family over `unitInterval`, with
boundary at its two ends.

* `SymplecticGeometry.StableMap.virtualDim hσ hF g n β`, the integer
  `6g - 6 + 2n + 2m(1 - g) + 2⟨c₁, β⟩` for a manifold of dimension `2m`, with `c₁` the first
  Chern class of the nondegenerate two-form `σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass`), paired with `β` by the Kronecker map
  of singular cohomology with integer coefficients. The same pairing with the first Chern class of
  `(TM, J)` gives it, for every almost complex structure `J` that `σ` tames
  (`SymplecticGeometry.StableMap.virtualDim_eq_of_tames`).
* The footprint maps of the index type `UnfoldableDatum I M 𝒰` of `Thickening/Unfoldable.lean`
  have open images and are quotient maps onto them: these are the lemmas
  `isOpen_range_footprintMap` and `isQuotientMap_footprintMap` of
  `Thickening/FootprintSection.lean`, carried across the identification of the zero sets. They
  hold for a smooth family over any parameter manifold, possibly with boundary, such as
  `unitInterval`.
* `SymplecticGeometry.StableMap.atlas`, Tau Ceti's `TauCeti.ImplicitAtlas` of dimension
  `virtualDim hσ hF g n β` on the moduli space, indexed by `UnfoldableDatum I M 𝒰`, for a family
  `𝒰` of charts of stable curves that covers them by charts with unfoldings and has transitions,
  under the compactness and gluing hypotheses of `Gromov.lean`. Its thickened spaces, regular
  loci, Kuranishi maps, actions and footprint maps are those of `Thickening/Unfoldable.lean`; its
  covering axiom is `SymplecticGeometry.StableMap.exists_datum_mem_footprint`. All of it but the
  product charts is `SymplecticGeometry.StableMap.atlasCore`, which takes any Hausdorff parameter
  manifold.
* `SymplecticGeometry.StableMap.atlasWithBoundary`, Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary`
  of dimension `virtualDim hσ hF g n β + 1` on the moduli space of a family over `unitInterval`,
  with the same core, whose boundaries are the points with parameter `0` or `1` and whose
  product charts are those of
  `SymplecticGeometry.StableMap.GluingHypothesis.exists_openPartialHomeomorph_or`.
* `SymplecticGeometry.StableMap.GluingOrientation 𝒜 k`, the orientation part of [Pardon2016],
  Proposition 9.2.6, as data: invariant sections of `o_(X_S^reg) ⊗ o_(E_S)^∨` over the regular
  zero sets that generate every stalk and agree along the footprint maps, stated for any implicit
  atlas with boundary. By
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section`
  they make the atlas locally orientable (`GluingOrientation.isLocallyOrientable`), and so
  `atlas` is locally orientable given orientation data (`atlas_isLocallyOrientable`).
* `SymplecticGeometry.StableMap.orientationSheafTrivialization o`, the isomorphism of the
  constant sheaf `k` with the virtual orientation sheaf that orientation data `o` give, over any
  commutative ring `k`: the sections of the chart orientation sheaves that `o` defines are
  compatible and freely generate the stalks, so
  `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafIsoOfChartSection` applies to them.
  `virtualOrientationSheafπ_orientationSheafTrivialization` says what it does on the sections
  over the footprints.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2, Definition 9.2.4, Proposition 9.2.6
  (iii) and Theorem 9.2.10, and §9.3, Lemma 9.3.2.
-/

public noncomputable section

open scoped Manifold ContDiff
open TauCeti TauCeti.ImplicitAtlas Set Module

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n m : ℕ}

/-! ### The virtual dimension -/

section VirtualDim

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}

/-- **The virtual dimension** of the moduli space of stable maps of genus `g` with `n` marks in
the class `β` into a manifold `M` of dimension `2m` with a nondegenerate two-form `σ`:
`6g - 6 + 2n + 2m(1 - g) + 2⟨c₁(σ), β⟩`, the pairing being the Kronecker map of singular
cohomology with integer coefficients. The formula is used for every `g` and `n`. -/
def virtualDim (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m) (g n : ℕ)
    (β : secondHomology M) : ℤ :=
  haveI : Fact (finrank ℝ F = 2 * finrank ℂ (Fin m → ℂ)) := ⟨by simp [hF]⟩
  6 * g - 6 + 2 * n + 2 * m * (1 - g) +
    2 * (((TopCat.of M).singularKronecker ℤ 2 (hσ.firstChernClass (Fin m → ℂ))).hom β).down

theorem virtualDim_def (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m) (g n : ℕ)
    (β : secondHomology M) :
    haveI : Fact (finrank ℝ F = 2 * finrank ℂ (Fin m → ℂ)) := ⟨by simp [hF]⟩
    virtualDim hσ hF g n β = 6 * g - 6 + 2 * n + 2 * m * (1 - g) +
      2 * (((TopCat.of M).singularKronecker ℤ 2 (hσ.firstChernClass (Fin m → ℂ))).hom β).down :=
  (rfl)

/-- The virtual dimension is computed with the first Chern class of `(TM, J)`, in any complex
model `G`, for any almost complex structure `J` that `σ` tames. -/
theorem virtualDim_eq_of_tames (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m)
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] {J : SmoothAlmostComplexStructure I M}
    (hJ : σ.Tames J) (g n : ℕ) (β : secondHomology M) :
    virtualDim hσ hF g n β = 6 * g - 6 + 2 * n + 2 * m * (1 - g) +
      2 * (((TopCat.of M).singularKronecker ℤ 2 (TauCeti.firstChernClass G
        (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom β).down := by
  have : Fact (finrank ℝ F = 2 * finrank ℂ (Fin m → ℂ)) := ⟨by simp [hF]⟩
  rw [virtualDim_def, SmoothTwoForm.IsNondegenerate.firstChernClass_congr_model G (Fin m → ℂ) hσ,
    hσ.firstChernClass_eq_of_tames G hJ]

end VirtualDim

/-! ### The footprint maps of the index type -/

open scoped UnfoldableDatum

section FootprintMapOpen

variable {P : Type} [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP]
  [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P]
  [IsManifold IP ∞ P] {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {𝒰 : ∀ r, Set (CurveChart g n r)} {S T : Finset (UnfoldableDatum I M 𝒰)}
  [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M] [T2Space M]

/-- The images of the footprint maps of the index type are open, for `Jfam` the freezing of a
smooth family and `𝒰` a family of charts with transitions (`isOpen_range_footprintMap`). This is
the form of the field `TauCeti.ImplicitAtlas.Core.isOpen_range_footprintMap`. -/
theorem isOpen_range_unfoldableFootprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (ht : HasTransitions 𝒰) (h : S ⊆ T) :
    IsOpen (range (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) := by
  rw [range_unfoldableFootprintMap]
  exact isOpen_range_footprintMap hJ _ ht fun γ _ ↦ UnfoldableDatum.chart_mem_of_mem_map γ.property

/-- The footprint maps of the index type are quotient maps onto their images, under the
hypotheses of `isOpen_range_unfoldableFootprintMap` (`isQuotientMap_footprintMap`). This is the
form of the field `TauCeti.ImplicitAtlas.Core.isQuotientMap_footprintMap`. -/
theorem isQuotientMap_unfoldableFootprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (ht : HasTransitions 𝒰) (h : S ⊆ T) :
    Topology.IsQuotientMap
      (rangeFactorization (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) := by
  -- the footprint map of the atlas is that of the images in the data after a homeomorphism
  rw [unfoldableFootprintMap_def]
  exact (Homeomorph.setCongr _).isStrictMap_comp_iff.2 <|
    isQuotientMap_footprintMap hJ _ ht fun γ _ ↦ UnfoldableDatum.chart_mem_of_mem_map γ.property

/-- The parameter may be a manifold with boundary: both lemmas apply to a smooth family over
`unitInterval`, with its model `𝓡∂ 1`. -/
example {Jfam : unitInterval → SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓡∂ 1) unitInterval ⊤,
      K.freezeSmooth = Jfam)
    (ht : HasTransitions 𝒰) (h : S ⊆ T) :
    IsOpen (range (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) ∧
      Topology.IsQuotientMap
        (rangeFactorization (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) :=
  ⟨isOpen_range_unfoldableFootprintMap hJ ht h, isQuotientMap_unfoldableFootprintMap hJ ht h⟩

end FootprintMapOpen

/-! ### The core of the atlases -/

section Core

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]
  {P : Type} [TopologicalSpace P] [T2Space P] {EP HP : Type} [NormedAddCommGroup EP]
  [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P]
  [IsManifold IP ∞ P] {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)]

/-- **The core of the implicit atlases on the moduli space of stable maps**, for the freezing
`Jfam` of a smooth family of almost complex structures over a Hausdorff parameter manifold `P`,
possibly with boundary: the data and axioms of `TauCeti.ImplicitAtlas.Core`, indexed by
`UnfoldableDatum I M 𝒰`, with the thickened spaces, regular loci, Kuranishi maps, actions and
footprint maps of `Thickening/Unfoldable.lean`. Here `𝒰` is a family of charts of stable curves
that covers them by charts with unfoldings and has transitions, the compactness hypothesis holds,
and the regular loci are open, as a gluing hypothesis gives (`GluingHypothesis.isOpen_regLocus`).
The product charts, the one axiom that involves a dimension and a boundary, are not part of the
core: `atlas` and `atlasWithBoundary` add them. -/
def atlasCore (hF : finrank ℝ F = 2 * m)
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (h𝒰 : IsUnfoldingCover 𝒰) (ht : HasTransitions 𝒰) (hc : CompactnessHypothesis Jfam g n β)
    (hreg : ∀ S : Finset (UnfoldableDatum I M 𝒰),
      IsOpen (regLocus Jfam β (S.map (Function.Embedding.subtype _)))) :
    haveI := hc.t2Space_thickened
    ImplicitAtlas.Core (fun α : UnfoldableDatum I M 𝒰 ↦ Datum.Γ α.val) UnfoldableDatum.E
      UnfoldableDatum.ρ (fun S ↦ thickened Jfam g n β (S.map (Function.Embedding.subtype _)))
      (relabelAct (Function.Embedding.subtype _) (act Jfam β)) (moduli Jfam g n β) :=
  haveI := hc.t2Space_thickened
  { baseHomeomorph := thickenedEmptyHomeomorph Jfam g n β
    kuranishi := 𝒦[Jfam, β]
    continuous_kuranishi := continuous_relabelKuranishi_liftKuranishi
    kuranishi_act := relabelKuranishi_liftKuranishi_relabelAct
    regLocus := fun S ↦ regLocus Jfam β (S.map (Function.Embedding.subtype _))
    isOpen_regLocus := hreg
    act_mem_regLocus := fun _ γ _ hc ↦ relabelAct_mem_regLocus γ hc
    footprintMap := fun _ _ h ↦ unfoldableFootprintMap h
    continuous_footprintMap := fun _ _ h ↦ continuous_unfoldableFootprintMap h
    footprintMap_act := fun _ _ h ↦ unfoldableFootprintMap_relabelAct h
    footprintMap_self := unfoldableFootprintMap_self
    footprintMap_footprintMap := fun _ _ _ h h' ↦
      unfoldableFootprintMap_unfoldableFootprintMap h h'
    kuranishi_footprintMap := fun _ _ h ↦
      relabelKuranishi_liftKuranishi_unfoldableFootprintMap h
    isOpen_range_footprintMap := fun _ _ h ↦ isOpen_range_unfoldableFootprintMap hJ ht h
    range_footprintMap_inter := fun _ _ _ h₁ h₂ ↦ range_unfoldableFootprintMap_inter h₁ h₂
    footprintMap_mem_range_iff := fun _ _ _ h h' ↦
      unfoldableFootprintMap_mem_range_iff h h'
    isQuotientMap_footprintMap := fun _ _ h ↦ isQuotientMap_unfoldableFootprintMap hJ ht h
    footprintMap_eq_footprintMap_iff := fun _ _ h ↦
      unfoldableFootprintMap_eq_unfoldableFootprintMap_iff h
    mem_regLocus_of_footprintMap_mem := fun _ _ h ↦
      mem_regLocus_of_unfoldableFootprintMap_mem h
    eq_one_of_act_eq := fun _ _ h ↦ eq_one_of_relabelAct_eq h
    exists_footprintMap_eq := fun y ↦ by
      obtain ⟨α, z, hz, hzy⟩ := exists_datum_mem_footprint hF h𝒰 y
      exact ⟨{α}, z, hz, (congrFun coe_thickenedEmptyHomeomorph _).trans hzy⟩ }

variable (hF : finrank ℝ F = 2 * m)
  (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
  (h𝒰 : IsUnfoldingCover 𝒰) (ht : HasTransitions 𝒰) (hc : CompactnessHypothesis Jfam g n β)
  (hreg : ∀ S : Finset (UnfoldableDatum I M 𝒰),
    IsOpen (regLocus Jfam β (S.map (Function.Embedding.subtype _))))

/-- The base identification of the core is `thickenedEmptyHomeomorph`. -/
@[simp]
theorem baseHomeomorph_atlasCore :
    haveI := hc.t2Space_thickened
    (atlasCore hF hJ h𝒰 ht hc hreg).baseHomeomorph = thickenedEmptyHomeomorph Jfam g n β :=
  (rfl)

/-- The Kuranishi maps of the core are the relabelled lifted Kuranishi maps. -/
@[simp]
theorem kuranishi_atlasCore :
    haveI := hc.t2Space_thickened
    (atlasCore hF hJ h𝒰 ht hc hreg).kuranishi = 𝒦[Jfam, β] :=
  (rfl)

/-- The regular locus of the core over `S` is that of the image of `S` in the data. -/
@[simp]
theorem regLocus_atlasCore (S : Finset (UnfoldableDatum I M 𝒰)) :
    haveI := hc.t2Space_thickened
    (atlasCore hF hJ h𝒰 ht hc hreg).regLocus S =
      regLocus Jfam β (S.map (Function.Embedding.subtype _)) :=
  (rfl)

/-- The footprint maps of the core are `unfoldableFootprintMap`, on the zero sets of the
Kuranishi maps of the core, which are those of the relabelled lifted Kuranishi maps
(`kuranishi_atlasCore`). -/
@[simp]
theorem footprintMap_atlasCore {S T : Finset (UnfoldableDatum I M 𝒰)} (h : S ⊆ T)
    (c : haveI := hc.t2Space_thickened
      kuranishiZeroSet (atlasCore hF hJ h𝒰 ht hc hreg).kuranishi S T) :
    haveI := hc.t2Space_thickened
    (atlasCore hF hJ h𝒰 ht hc hreg).footprintMap h c =
      unfoldableFootprintMap h ⟨c.val, kuranishi_atlasCore hF hJ h𝒰 ht hc hreg ▸ c.property⟩ :=
  (rfl)

end Core

/-! ### The atlas -/

section Atlas

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] {σ : SmoothTwoForm I M}
  {Jfam : PUnit → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)]

/-- **The implicit atlas on the moduli space of stable maps.** Let `M` be a σ-compact Hausdorff
pseudo-metrizable boundaryless manifold of dimension `2m` with a nondegenerate two-form `σ` that
tames the almost complex structure `Jfam ()`, let `β` be a class in its second homology, and let
`𝒰` be a family of charts of stable curves of genus `g` with `n` marks that covers them by charts
with unfoldings and has transitions. Under the compactness hypothesis and the gluing hypothesis
for `𝒰`, with no boundary parameters and dimension `virtualDim hσ hF g n β`, the thickening data
of the index type `UnfoldableDatum I M 𝒰` with their thickened spaces, regular loci, Kuranishi
maps, actions and footprint maps form an implicit atlas of dimension `virtualDim hσ hF g n β` on
the moduli space of stable maps.

This is [Pardon2016], Theorem 9.2.10, with the following differences. The atlas is indexed by
the data whose charts lie in `𝒰` and have unfoldings, not by all thickening data; the gluing
proposition (Proposition 9.2.6, without its part on orientations) and Gromov compactness are
hypotheses; the atlas depends on `𝒰`, whose independence is not stated.

Milestone: *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the implicit atlas
of the first statement. -/
def atlas (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m)
    (hJ : σ.TamesSmoothFamily 𝓘(ℝ, PUnit) Jfam) (h𝒰 : IsUnfoldingCover 𝒰)
    (ht : HasTransitions 𝒰) (hc : CompactnessHypothesis Jfam g n β)
    (hg : GluingHypothesis 𝒰 Jfam ∅ (virtualDim hσ hF g n β) β) :
    haveI := hc.t2Space_thickened
    ImplicitAtlas (fun α : UnfoldableDatum I M 𝒰 ↦ Datum.Γ α.val) UnfoldableDatum.E
      UnfoldableDatum.ρ (fun S ↦ thickened Jfam g n β (S.map (Function.Embedding.subtype _)))
      (relabelAct (Function.Embedding.subtype _) (act Jfam β)) (moduli Jfam g n β)
      (virtualDim hσ hF g n β) :=
  haveI := hc.t2Space_thickened
  { atlasCore hF hJ.exists_freezeSmooth_eq h𝒰 ht hc hg.isOpen_regLocus with
    exists_openPartialHomeomorph := fun _ _ h ↦ hg.exists_openPartialHomeomorph_of_empty h }

variable (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m)
  (hJ : σ.TamesSmoothFamily 𝓘(ℝ, PUnit) Jfam) (h𝒰 : IsUnfoldingCover 𝒰) (ht : HasTransitions 𝒰)
  (hc : CompactnessHypothesis Jfam g n β)
  (hg : GluingHypothesis 𝒰 Jfam ∅ (virtualDim hσ hF g n β) β)

/-- The base identification of the atlas is `thickenedEmptyHomeomorph`. -/
@[simp]
theorem baseHomeomorph_atlas :
    haveI := hc.t2Space_thickened
    (atlas hσ hF hJ h𝒰 ht hc hg).baseHomeomorph = thickenedEmptyHomeomorph Jfam g n β :=
  (rfl)

/-- The Kuranishi maps of the atlas are the relabelled lifted Kuranishi maps. -/
@[simp]
theorem kuranishi_atlas :
    haveI := hc.t2Space_thickened
    (atlas hσ hF hJ h𝒰 ht hc hg).kuranishi = 𝒦[Jfam, β] :=
  (rfl)

/-- The regular locus of the atlas over `S` is that of the image of `S` in the data. -/
@[simp]
theorem regLocus_atlas (S : Finset (UnfoldableDatum I M 𝒰)) :
    haveI := hc.t2Space_thickened
    (atlas hσ hF hJ h𝒰 ht hc hg).regLocus S =
      regLocus Jfam β (S.map (Function.Embedding.subtype _)) :=
  (rfl)

/-- The footprint maps of the atlas are `unfoldableFootprintMap`, on the zero sets of the
Kuranishi maps of the atlas, which are those of the relabelled lifted Kuranishi maps
(`kuranishi_atlas`). -/
@[simp]
theorem footprintMap_atlas {S T : Finset (UnfoldableDatum I M 𝒰)} (h : S ⊆ T)
    (c : haveI := hc.t2Space_thickened
      kuranishiZeroSet (atlas hσ hF hJ h𝒰 ht hc hg).kuranishi S T) :
    haveI := hc.t2Space_thickened
    (atlas hσ hF hJ h𝒰 ht hc hg).footprintMap h c =
      unfoldableFootprintMap h ⟨c.val, kuranishi_atlas hσ hF hJ h𝒰 ht hc hg ▸ c.property⟩ :=
  (rfl)

end Atlas

/-! ### The atlas over a path -/

section AtlasWithBoundary

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] {σ : SmoothTwoForm I M}
  {Jfam : unitInterval → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)]

/-- **The implicit atlas on the moduli space of stable maps over a path.** Let `M`, `σ`, `β` and
`𝒰` be as in `atlas`, and let `Jfam` be a smooth family of almost complex structures over
`unitInterval`, each tamed by `σ`. Under the compactness hypothesis and the gluing hypothesis for
`𝒰`, with boundary parameters `{0, 1}` and dimension `virtualDim hσ hF g n β + 1`, the data of
`atlas` (from `atlasCore`) form an implicit atlas with boundary of dimension
`virtualDim hσ hF g n β + 1` on the moduli space of stable maps of the family, whose boundary is
the set of stable maps with parameter `0` or `1`. The boundary of the thickened space of a finite
set `S` of the index type is the set of its points with parameter `0` or `1`, and its product
charts are those of `GluingHypothesis.exists_openPartialHomeomorph_or`.

This is the atlas of [Pardon2016], Definition 9.2.4 and Theorem 9.2.10, for a family of almost
complex structures over `[0, 1]` as in Lemma 9.3.2, with the differences listed for `atlas`. -/
def atlasWithBoundary (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m)
    (hJ : σ.TamesSmoothFamily (𝓡∂ 1) Jfam) (h𝒰 : IsUnfoldingCover 𝒰)
    (ht : HasTransitions 𝒰) (hc : CompactnessHypothesis Jfam g n β)
    (hg : GluingHypothesis 𝒰 Jfam {0, 1} (virtualDim hσ hF g n β + 1) β) :
    haveI := hc.t2Space_thickened
    ImplicitAtlasWithBoundary (fun α : UnfoldableDatum I M 𝒰 ↦ Datum.Γ α.val)
      UnfoldableDatum.E UnfoldableDatum.ρ
      (fun S ↦ thickened Jfam g n β (S.map (Function.Embedding.subtype _)))
      (relabelAct (Function.Embedding.subtype _) (act Jfam β)) (moduli Jfam g n β)
      (moduli.param ⁻¹' {0, 1}) (virtualDim hσ hF g n β + 1) :=
  haveI := hc.t2Space_thickened
  { atlasCore hF hJ.exists_freezeSmooth_eq h𝒰 ht hc hg.isOpen_regLocus with
    boundary := fun S ↦ thickened.param (S.map (Function.Embedding.subtype _)) ⁻¹' {0, 1}
    isClosed_boundary := fun _ ↦ (Set.toFinite _).isClosed.preimage thickened.continuous_param
    -- `exact`-style term: the groups of the atlas are spelled through `Subtype.val`, those of
    -- `thickened.param_relabelAct` through the embedding, so `rw` and `simp` do not match them
    act_mem_boundary := fun S γ c hc ↦ Set.mem_preimage.2 <|
      (congrArg (· ∈ ({0, 1} : Set unitInterval)) (thickened.param_relabelAct S γ c)).mpr hc
    boundary_empty := by
      ext c
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, baseHomeomorph_atlasCore]
      -- the thickened space of `∅.map _` is that of `∅` only up to unfolding `Finset.map`, as in
      -- the field `baseHomeomorph` of `atlas`, so the last step is a term and not a rewrite
      exact iff_of_eq (congrArg (· ∈ ({0, 1} : Set unitInterval))
        ((congrArg moduli.param (congrFun coe_thickenedEmptyHomeomorph c)).trans
          (moduli.param_thickenedEmptyEquiv c)).symm)
    footprintMap_mem_boundary_iff := fun _ _ h x ↦ by
      rw [Set.mem_preimage, Set.mem_preimage]
      exact iff_of_eq (congrArg (· ∈ _) (thickened.param_unfoldableFootprintMap h x))
    exists_openPartialHomeomorph := fun _ _ h ↦ hg.exists_openPartialHomeomorph_or h }

variable (hσ : σ.IsNondegenerate) (hF : finrank ℝ F = 2 * m)
  (hJ : σ.TamesSmoothFamily (𝓡∂ 1) Jfam) (h𝒰 : IsUnfoldingCover 𝒰) (ht : HasTransitions 𝒰)
  (hc : CompactnessHypothesis Jfam g n β)
  (hg : GluingHypothesis 𝒰 Jfam {0, 1} (virtualDim hσ hF g n β + 1) β)

/-- The base identification of the atlas over a path is `thickenedEmptyHomeomorph`. -/
@[simp]
theorem baseHomeomorph_atlasWithBoundary :
    haveI := hc.t2Space_thickened
    (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).baseHomeomorph =
      thickenedEmptyHomeomorph Jfam g n β :=
  (rfl)

/-- The Kuranishi maps of the atlas over a path are the relabelled lifted Kuranishi maps. -/
@[simp]
theorem kuranishi_atlasWithBoundary :
    haveI := hc.t2Space_thickened
    (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).kuranishi = 𝒦[Jfam, β] :=
  (rfl)

/-- The regular locus of the atlas over a path over `S` is that of the image of `S` in the data.
-/
@[simp]
theorem regLocus_atlasWithBoundary (S : Finset (UnfoldableDatum I M 𝒰)) :
    haveI := hc.t2Space_thickened
    (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).regLocus S =
      regLocus Jfam β (S.map (Function.Embedding.subtype _)) :=
  (rfl)

/-- The footprint maps of the atlas over a path are `unfoldableFootprintMap`, on the zero sets of
the Kuranishi maps of the atlas, which are those of the relabelled lifted Kuranishi maps
(`kuranishi_atlasWithBoundary`). -/
@[simp]
theorem footprintMap_atlasWithBoundary {S T : Finset (UnfoldableDatum I M 𝒰)} (h : S ⊆ T)
    (c : haveI := hc.t2Space_thickened
      kuranishiZeroSet (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).kuranishi S T) :
    haveI := hc.t2Space_thickened
    (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).footprintMap h c =
      unfoldableFootprintMap h
        ⟨c.val, kuranishi_atlasWithBoundary hσ hF hJ h𝒰 ht hc hg ▸ c.property⟩ :=
  (rfl)

/-- The boundary of the thickened space of `S` in the atlas over a path is the set of its points
with parameter `0` or `1`. -/
@[simp]
theorem boundary_atlasWithBoundary (S : Finset (UnfoldableDatum I M 𝒰)) :
    haveI := hc.t2Space_thickened
    (atlasWithBoundary hσ hF hJ h𝒰 ht hc hg).boundary S =
      thickened.param (Jfam := Jfam) (β := β) (S.map (Function.Embedding.subtype _)) ⁻¹' {0, 1} :=
  (rfl)

end AtlasWithBoundary

/-! ### The orientation data -/

section Orientation

open CategoryTheory TopologicalSpace
open scoped TensorProduct

universe w

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}

/-- **The orientation data** of an implicit atlas with boundary `𝒜`, over a commutative ring `k`:
for every finite set `S` of indices, a
`Γ_S`-invariant section `orientation S`, over the whole regular zero set `Z_S`, of the sheaf
`o_(X_S^reg) ⊗ o_(E_S)^∨` of `regZeroSetOrientationEquivariantStructure 𝒜 k S`, such that

* its germ spans the stalk at every point of `Z_S` (`span_germ_orientation`), so that it
  identifies the orientation sheaf of the regular locus with the orientation line of the
  obstruction space `E_S` along `Z_S`;
* for `S ⊆ S'`, the comparison `chartOrientationSheafIso 𝒜 k h` of the chart orientation sheaves
  over `V_S ∩ V_S'` maps the restriction of the global section `chartOrientationSheafSection`
  of `chartOrientationSheaf 𝒜 k S` that `orientation S` defines to the restriction of that of
  `orientation S'` (`chartOrientationSheafIso_orientation`).

Nothing of stable maps enters the definition, so it is stated for every implicit atlas with
boundary; it is used for the atlases on the moduli space of stable maps (`atlas`).

This is the part of [Pardon2016], Proposition 9.2.6, on orientations, the third statement of the
proposition, taken as data: of the canonical isomorphism there it keeps only that it is an
isomorphism on each regular zero set, invariant under the groups and compatible along the
footprint maps, and nothing of how it comes from the linearized operators. The coefficients `k`
lie in the universe of the atlas, as `chartOrientationSheaf` asks; for the atlases on the moduli
space of stable maps, that is `Type 1`. -/
@[ext]
structure GluingOrientation (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w)
    [CommRing k] : Type w where
  /-- The invariant section of `o_(X_S^reg) ⊗ o_(E_S)^∨` over the regular zero set `Z_S`. -/
  orientation (S : Finset A) :
    (𝒜.regZeroSetOrientationEquivariantStructure k S).invariantSubmodule
      (TopCat.ofHom (𝒜.regZeroSetFootprint S)) (𝒜.regZeroSetFootprint_restrictAction S) ⊤
  /-- The germ of `orientation S` spans the stalk at every point of `Z_S`. -/
  span_germ_orientation (S : Finset A) (z : TopCat.of (𝒜.regZeroSet S)) :
    (k ∙ TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k S))
        ((TopologicalSpace.Opens.map (TopCat.ofHom (𝒜.regZeroSetFootprint S))).obj ⊤) z trivial
        (orientation S).val) = ⊤
  /-- The global sections of the chart orientation sheaves that the `orientation S` define agree
  over the overlaps of the regular footprints, through `chartOrientationSheafIso`. -/
  chartOrientationSheafIso_orientation {S S' : Finset A} (h : S ⊆ S') :
    (TopCat.Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso S S').hom
        ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).hom
        ((𝒜.chartOrientationSheafIso k h).hom.hom.app (Opposite.op ⊤)
          (eqToHom ((𝒜.footprintInter S S').sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S) ⊤).symm
            ((𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
              (𝒜.chartOrientationSheafSection k S (orientation S))))) =
      ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')).obj.map
        (homOfLE le_top).op
        (eqToHom ((𝒜.footprintInter S' S).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k S') ⊤).symm
          ((𝒜.chartOrientationSheaf k S').obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S' (orientation S'))))

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {k : Type w} [CommRing k]

/-- **Orientation data make the atlas locally orientable.** Let `k` be a nontrivial commutative
ring in which the orders of the groups `Γ_α` are units. An implicit atlas with boundary that has
orientation data over `k` is locally orientable: the
sections `orientation S` are invariant and generate every stalk, which is what
`TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section` asks for. -/
theorem GluingOrientation.isLocallyOrientable (o : GluingOrientation 𝒜 k) [Nontrivial k]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) : 𝒜.IsLocallyOrientable :=
  𝒜.isLocallyOrientable_of_invariant_section k hΓ o.orientation o.span_germ_orientation

/-- The global sections of the chart orientation sheaves that orientation data define are
compatible under `chartOrientationSheafIso`, in the form that
`TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafIsoOfChartSection` asks for: the field
`chartOrientationSheafIso_orientation`, with the identification of the sections of the
pushforward along `footprintInterIso` and the restriction to the whole overlap removed. -/
theorem GluingOrientation.chartOrientationSheafIso_chartOrientationSheafSection
    (o : GluingOrientation 𝒜 k) {S S' : Finset A} (h : S ⊆ S') :
    (𝒜.chartOrientationSheafIso k h).hom.hom.app (Opposite.op ⊤)
        (eqToHom ((𝒜.footprintInter S S').sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S) ⊤).symm
          ((𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S (o.orientation S)))) =
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso S S').hom
          ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).symm
        (eqToHom ((𝒜.footprintInter S' S).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S') _).symm
          ((𝒜.chartOrientationSheaf k S').obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S' (o.orientation S')))) := by
  have h' := congrArg (TopCat.Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso S S').hom
    ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).inv
    (o.chartOrientationSheafIso_orientation h)
  rw [Iso.hom_inv_id_apply] at h'
  -- the restriction from the overlap to the preimage of the whole overlap is an `eqToHom`
  rw [h', TopCat.Sheaf.pushforwardObjObjIso_inv_eq_eqToHom,
    show (homOfLE le_top : (TopologicalSpace.Opens.map (𝒜.footprintInterIso S S').hom).obj ⊤ ⟶ ⊤) =
      eqToHom (TopologicalSpace.Opens.map_top _) from Subsingleton.elim _ _, eqToHom_op,
    eqToHom_map]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, eqToHom_trans]
  -- both sides restrict along `⊤ ≤ ⊤` in the chart at `S'` and then compose with an `eqToHom`;
  -- the two writings of the open of the overlap and the two equations agree definitionally
  rfl

/-- The global section of `chartOrientationSheaf 𝒜 k S` that `o.orientation S` defines freely
generates the stalk at every point of the regular footprint `V_S`: `c ↦ c • germ` is a bijection
from `k` onto it. This is `bijective_smul_germ_chartOrientationSheaf` applied to the field
`span_germ_orientation`. -/
theorem GluingOrientation.bijective_smul_germ_chartOrientationSheafSection
    (o : GluingOrientation 𝒜 k) (S : Finset A) (y : TopCat.of (𝒜.footprint S)) :
    Function.Bijective fun c : k ↦ c • (𝒜.chartOrientationSheaf k S).presheaf.germ ⊤ y trivial
      (𝒜.chartOrientationSheafSection k S (o.orientation S)) :=
  𝒜.bijective_smul_germ_chartOrientationSheaf k ⊤ _ (fun z _ ↦ by
    rw [ImplicitAtlasWithBoundary.invariantPushforwardObjEquiv_chartOrientationSheafSection]
    exact o.span_germ_orientation S z) y trivial

/-- **The trivialization of the virtual orientation sheaf by orientation data.** Orientation data
`o` of an implicit atlas with boundary `𝒜` over a commutative ring `k` give an isomorphism of the
constant sheaf with value `k` on `X` with the virtual orientation sheaf
`virtualOrientationSheaf 𝒜 k`. It is
`TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafIsoOfChartSection` for the global
sections `chartOrientationSheafSection 𝒜 k S (o.orientation S)` of the chart orientation sheaves,
which are compatible (`GluingOrientation.chartOrientationSheafIso_chartOrientationSheafSection`)
and freely generate every stalk
(`GluingOrientation.bijective_smul_germ_chartOrientationSheafSection`); on the sections over the
footprints it is described by `virtualOrientationSheafπ_orientationSheafTrivialization`. Neither
the nontriviality of `k` nor the invertibility of the orders of the groups `Γ_α` is assumed.

In [Pardon2016], §9.3, the canonical identification of Proposition 9.2.6 (iii) trivializes the
virtual orientation sheaf of the atlas of Theorem 9.2.10, over every ring in which the orders of
the groups are units. This definition differs in that the properties of that identification are
the data `o`, over the one ring `k`, for any implicit atlas with boundary.

Milestone: *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the trivialization
of the virtual orientation sheaf of the first statement. -/
def orientationSheafTrivialization (o : GluingOrientation 𝒜 k) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{w} k)).obj
        (ModuleCat.of k k) ≅ 𝒜.virtualOrientationSheaf k :=
  𝒜.virtualOrientationSheafIsoOfChartSection k
    (fun S ↦ 𝒜.chartOrientationSheafSection k S (o.orientation S))
    (fun _ _ h ↦ o.chartOrientationSheafIso_chartOrientationSheafSection h)
    o.bijective_smul_germ_chartOrientationSheafSection

theorem orientationSheafTrivialization_def (o : GluingOrientation 𝒜 k) :
    orientationSheafTrivialization o =
      𝒜.virtualOrientationSheafIsoOfChartSection k
        (fun S ↦ 𝒜.chartOrientationSheafSection k S (o.orientation S))
        (fun _ _ h ↦ o.chartOrientationSheafIso_chartOrientationSheafSection h)
        o.bijective_smul_germ_chartOrientationSheafSection :=
  (rfl)

/-- **The trivialization on the sections of the orientation data.** Over an open `W` of `X` inside
the regular footprint `V_S`, the projection `virtualOrientationSheafπ 𝒜 k S` sends the image of
the class of `c : k` under `orientationSheafTrivialization o` to `c` times the global section of
`chartOrientationSheaf 𝒜 k S` that `o.orientation S` defines, restricted to the preimage of
`W`. -/
theorem virtualOrientationSheafπ_orientationSheafTrivialization (o : GluingOrientation 𝒜 k)
    (S : Finset A) (W : Opens (TopCat.of X)) (hW : (W : Set X) ⊆ 𝒜.footprint S) (c : k) :
    (𝒜.virtualOrientationSheafπ k S).hom.app (Opposite.op W)
        ((orientationSheafTrivialization o).hom.hom.app (Opposite.op W)
          ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
            ((Functor.const _).obj (ModuleCat.of k k))).app (Opposite.op W) c)) =
      c • (𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
        (𝒜.chartOrientationSheafSection k S (o.orientation S)) := by
  rw [orientationSheafTrivialization_def]
  exact 𝒜.virtualOrientationSheafπ_hom_app_virtualOrientationSheafIsoOfChartSection_hom_hom_app
    k _ _ _ S W hW c

end Orientation

/-! ### The orientability of the atlas -/

section AtlasOrientation

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] {σ : SmoothTwoForm I M}
  {Jfam : PUnit → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)]
  {hσ : σ.IsNondegenerate} {hF : finrank ℝ F = 2 * m}
  {hJ : σ.TamesSmoothFamily 𝓘(ℝ, PUnit) Jfam} {h𝒰 : IsUnfoldingCover 𝒰} {ht : HasTransitions 𝒰}
  {hc : CompactnessHypothesis Jfam g n β}
  {hg : GluingHypothesis 𝒰 Jfam ∅ (virtualDim hσ hF g n β) β} {k : Type 1} [CommRing k]

/-- **The implicit atlas on the moduli space of stable maps is locally orientable**, given
orientation data over a nontrivial commutative ring `k` in which the orders of the groups of the
data are units: this is `GluingOrientation.isLocallyOrientable` for the atlas with empty boundary
that `atlas` gives, read through
`TauCeti.ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff`.

In [Pardon2016], §9.3, the canonical isomorphism of Proposition 9.2.6 (iii) trivializes the
virtual orientation sheaf of the atlas of Theorem 9.2.10, over every ring in which the orders of
the groups are units. This theorem differs in that the properties of that isomorphism are the
hypothesis `o`, over the one ring `k`.

Milestone: *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the local
orientability of the atlas of the first statement. -/
theorem atlas_isLocallyOrientable
    (o : haveI := hc.t2Space_thickened
      GluingOrientation (atlas hσ hF hJ h𝒰 ht hc hg).toImplicitAtlasWithBoundary k)
    [Nontrivial k] (hΓ : ∀ α : UnfoldableDatum I M 𝒰, IsUnit (Nat.card (Datum.Γ α.val) : k)) :
    haveI := hc.t2Space_thickened
    (atlas hσ hF hJ h𝒰 ht hc hg).IsLocallyOrientable :=
  haveI := hc.t2Space_thickened
  (ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff _).1
    (o.isLocallyOrientable hΓ)

end AtlasOrientation

end StableMap

end SymplecticGeometry

end
