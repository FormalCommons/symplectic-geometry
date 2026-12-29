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
import SymplecticGeometry.Topology.Maps.Strict

/-!
# The implicit atlas on the moduli space of stable maps

This file defines the virtual dimension of the moduli space of stable maps and puts together the
implicit atlas on it ([Pardon2016], Definition 9.2.4 and Theorem 9.2.10), for a single almost
complex structure, that is, for families over `PUnit`.

* `SymplecticGeometry.StableMap.virtualDim hσ hF g n β`, the integer
  `6g - 6 + 2n + 2m(1 - g) + 2⟨c₁, β⟩` for a manifold of dimension `2m`, with `c₁` the first
  Chern class of the nondegenerate two-form `σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass`), paired with `β` by the Kronecker map
  of singular cohomology with integer coefficients. The same pairing with the first Chern class of
  `(TM, J)` gives it, for every almost complex structure `J` that `σ` tames
  (`SymplecticGeometry.StableMap.virtualDim_eq_of_tames`).
* The footprint maps of the index type `UnfoldableDatum I M 𝒰` of `Thickening/Unfoldable.lean`
  are continuous, have open images and are quotient maps onto them, and their fibres are the
  orbits of the groups of the forgotten data: these are the lemmas `continuous_footprintMap`,
  `isOpen_range_footprintMap`, `isQuotientMap_footprintMap` and
  `footprintMap_eq_footprintMap_iff` of `Thickening/`, carried across the identification of the
  zero sets and the relabelling isomorphism `MulEquiv.piFinsetMap`.
* `SymplecticGeometry.StableMap.atlas`, Tau Ceti's `TauCeti.ImplicitAtlas` of dimension
  `virtualDim hσ hF g n β` on the moduli space, indexed by `UnfoldableDatum I M 𝒰`, for a family
  `𝒰` of charts of stable curves that covers them by charts with unfoldings and has transitions,
  under the compactness and gluing hypotheses of `Gromov.lean`. Its thickened spaces, regular
  loci, Kuranishi maps, actions and footprint maps are those of `Thickening/Unfoldable.lean`; its
  covering axiom is `SymplecticGeometry.StableMap.exists_datum_mem_footprint`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2, Definition 9.2.4 and Theorem 9.2.10.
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

/-- The chart of a datum in the image of a finite set of the index type lies in the family. -/
theorem UnfoldableDatum.chart_mem_of_mem_map {𝒰 : ∀ r, Set (CurveChart g n r)}
    {T : Finset (UnfoldableDatum I M 𝒰)} {α : Datum I M g n}
    (hα : α ∈ T.map (Function.Embedding.subtype _)) : α.chart ∈ 𝒰 α.r := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hα
  exact UnfoldableDatum.chart_mem a

section FootprintMap

variable {P : Type} [TopologicalSpace P] {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {𝒰 : ∀ r, Set (CurveChart g n r)} {S T : Finset (UnfoldableDatum I M 𝒰)}

/-- The footprint maps of the index type are continuous (`continuous_footprintMap`). This is the
form of the field `TauCeti.ImplicitAtlas.Core.continuous_footprintMap`. -/
@[fun_prop]
theorem continuous_unfoldableFootprintMap (h : S ⊆ T) :
    Continuous (unfoldableFootprintMap (Jfam := Jfam) (β := β) h) := by
  rw [unfoldableFootprintMap_def]
  exact (continuous_footprintMap _).comp (Homeomorph.continuous _)

/-- **The fibres of a footprint map of the index type are the orbits of the groups of the
forgotten data** for the relabelled actions (`footprintMap_eq_footprintMap_iff`). This is the
form of the field `TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`. -/
theorem unfoldableFootprintMap_eq_unfoldableFootprintMap_iff (h : S ⊆ T)
    (c c' : 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap h c = unfoldableFootprintMap h c' ↔
      ∃ γ : (α : T) → α.val.val.Γ,
        Finset.restrict₂ (π := fun α : UnfoldableDatum I M 𝒰 ↦ α.val.Γ) h γ = 1 ∧
          relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c.val = c'.val := by
  rw [unfoldableFootprintMap_apply, unfoldableFootprintMap_apply,
    footprintMap_eq_footprintMap_iff]
  simp only [relabelAct_act_apply]
  constructor
  · rintro ⟨γ, hγ, hcc'⟩
    refine ⟨(MulEquiv.piFinsetMap (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _)
      T).symm γ, ?_, by rwa [MulEquiv.apply_symm_apply]⟩
    refine (MulEquiv.piFinsetMap (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _)
      S).map_eq_one_iff.1 ?_
    exact (MulEquiv.restrict₂_piFinsetMap (fun α : Datum I M g n ↦ α.Γ)
      (Function.Embedding.subtype _) h _).symm.trans
      ((congrArg (Finset.restrict₂ (Finset.map_subset_map.2 h))
        (MulEquiv.apply_symm_apply _ γ)).trans hγ)
  · rintro ⟨γ, hγ, hcc'⟩
    refine ⟨_, ?_, hcc'⟩
    exact (MulEquiv.restrict₂_piFinsetMap (fun α : Datum I M g n ↦ α.Γ)
      (Function.Embedding.subtype _) h γ).trans ((congrArg _ hγ).trans (map_one _))

end FootprintMap

section FootprintMapOpen

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {𝒰 : ∀ r, Set (CurveChart g n r)} {S T : Finset (UnfoldableDatum I M 𝒰)}
  [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M] [T2Space M]

/-- The images of the footprint maps of the index type are open, for `Jfam` the freezing of a
smooth family and `𝒰` a family of charts with transitions (`isOpen_range_footprintMap`). This is
the form of the field `TauCeti.ImplicitAtlas.Core.isOpen_range_footprintMap`. -/
theorem isOpen_range_unfoldableFootprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (ht : HasTransitions 𝒰) (h : S ⊆ T) :
    IsOpen (range (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) := by
  rw [range_unfoldableFootprintMap]
  exact isOpen_range_footprintMap hJ _ ht fun γ _ ↦ UnfoldableDatum.chart_mem_of_mem_map γ.property

/-- The footprint maps of the index type are quotient maps onto their images, under the
hypotheses of `isOpen_range_unfoldableFootprintMap` (`isQuotientMap_footprintMap`). This is the
form of the field `TauCeti.ImplicitAtlas.Core.isQuotientMap_footprintMap`. -/
theorem isQuotientMap_unfoldableFootprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (ht : HasTransitions 𝒰) (h : S ⊆ T) :
    Topology.IsQuotientMap
      (rangeFactorization (unfoldableFootprintMap (Jfam := Jfam) (β := β) h)) := by
  refine Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mp
    (Topology.isStrictMap_of_isOpen_of_subset_range (continuous_unfoldableFootprintMap h)
      fun V hV hV' ↦ isOpen_of_subset_range_footprintMap hJ (Finset.map_subset_map.2 h) ht
        (fun γ _ ↦ UnfoldableDatum.chart_mem_of_mem_map γ.property) ?_ ?_)
  · rwa [range_unfoldableFootprintMap] at hV
  · rw [unfoldableFootprintMap_def, preimage_comp] at hV'
    exact (Homeomorph.isOpen_preimage _).1 hV'

end FootprintMapOpen

/-! ### The atlas -/

section Atlas

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] {σ : SmoothTwoForm I M}
  {Jfam : PUnit → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)]

/-- **The implicit atlas on the moduli space of stable maps.** Let `M` be a σ-compact Hausdorff
boundaryless manifold of dimension `2m` with a nondegenerate two-form `σ` that tames the almost
complex structure `Jfam ()`, let `β` be a class in its second homology, and let `𝒰` be a family of
charts of stable curves of genus `g` with `n` marks that covers them by charts with unfoldings and
has transitions. Under the compactness hypothesis and the gluing hypothesis for `𝒰`, with no
boundary parameters and dimension `virtualDim hσ hF g n β`, the thickening data of the index type
`UnfoldableDatum I M 𝒰` with their thickened spaces, regular loci, Kuranishi maps, actions and
footprint maps form an implicit atlas of dimension `virtualDim hσ hF g n β` on the moduli space
of stable maps.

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
  { baseHomeomorph := thickenedEmptyHomeomorph Jfam g n β
    kuranishi := 𝒦[Jfam, β]
    continuous_kuranishi := continuous_relabelKuranishi_liftKuranishi
    kuranishi_act := relabelKuranishi_liftKuranishi_relabelAct
    regLocus := fun S ↦ regLocus Jfam β (S.map (Function.Embedding.subtype _))
    isOpen_regLocus := hg.isOpen_regLocus
    act_mem_regLocus := fun _ γ _ hc ↦ relabelAct_mem_regLocus γ hc
    footprintMap := fun _ _ h ↦ unfoldableFootprintMap h
    continuous_footprintMap := fun _ _ h ↦ continuous_unfoldableFootprintMap h
    footprintMap_act := fun _ _ h ↦ unfoldableFootprintMap_relabelAct h
    footprintMap_self := unfoldableFootprintMap_self
    footprintMap_footprintMap := fun _ _ _ h h' ↦
      unfoldableFootprintMap_unfoldableFootprintMap h h'
    kuranishi_footprintMap := fun _ _ h ↦
      relabelKuranishi_liftKuranishi_unfoldableFootprintMap h
    isOpen_range_footprintMap := fun _ _ h ↦
      isOpen_range_unfoldableFootprintMap hJ.exists_freezeSmooth_eq ht h
    range_footprintMap_inter := fun _ _ _ h₁ h₂ ↦ range_unfoldableFootprintMap_inter h₁ h₂
    footprintMap_mem_range_iff := fun _ _ _ h h' ↦
      unfoldableFootprintMap_mem_range_iff h h'
    isQuotientMap_footprintMap := fun _ _ h ↦
      isQuotientMap_unfoldableFootprintMap hJ.exists_freezeSmooth_eq ht h
    footprintMap_eq_footprintMap_iff := fun _ _ h ↦
      unfoldableFootprintMap_eq_unfoldableFootprintMap_iff h
    mem_regLocus_of_footprintMap_mem := fun _ _ h ↦
      mem_regLocus_of_unfoldableFootprintMap_mem h
    eq_one_of_act_eq := fun _ _ h ↦ eq_one_of_relabelAct_eq h
    exists_footprintMap_eq := fun y ↦ by
      obtain ⟨α, z, hz, hzy⟩ := exists_datum_mem_footprint hF h𝒰 y
      exact ⟨{α}, z, hz, (congrFun coe_thickenedEmptyHomeomorph _).trans hzy⟩
    exists_openPartialHomeomorph := fun _ _ h ↦ hg.exists_openPartialHomeomorph_of_empty h }

end Atlas

end StableMap

end SymplecticGeometry

end
