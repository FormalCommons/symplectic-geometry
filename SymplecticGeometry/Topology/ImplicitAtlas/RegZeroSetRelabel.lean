/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The regular zero sets of a relabelled atlas with boundary

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types, and `𝒜.relabel f hf` the relabelled atlas
(`SymplecticGeometry.Topology.ImplicitAtlas.Subatlas`). For a finite `I ⊆ A'`, the regular
locus of the relabelling at `I` is `X_(f I)^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocus_relabel`) and its zero sets are those of `𝒜`
(`TauCeti.ImplicitAtlasWithBoundary.kuranishiZeroSet_relabel`), so its regular zero set `Z_I` is
the regular zero set `Z_(f I)` of `𝒜`, as a subspace of the same space `X_(f I)`. This file
records this identification and its compatibility with the structure that the chart sheaves of
the two atlases are built from:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim_relabel`: the regular locus of the relabelling at
  `I` has the dimension of `X_(f I)^reg`, and `setCongr_regLocus_relabel_regLocusAct`: the
  identity `X_I^reg → X_(f I)^reg` intertwines the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` with that
  of `MulEquiv.piFinsetMap Γ f I g`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelHomeomorph`: the homeomorphism
  `e_I : Z_I → Z_(f I)`, the identity on points (`coe_regZeroSetRelabelHomeomorph_apply`);
* `regZeroSetFootprint_regZeroSetRelabelHomeomorph`, `regZeroSetToBase_regZeroSetRelabelHomeomorph`
  and `ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase`: `e_I` commutes with the footprint
  maps to `V_I = V_(f I)` (`TauCeti.ImplicitAtlasWithBoundary.footprint_relabel`) and with the maps
  `Z_I → X`;
* `regZeroSetRelabelHomeomorph_restrictAction`: `e_I` intertwines the action of
  `g ∈ ∏_(α ∈ I) Γ_(f α)` with that of its image under `MulEquiv.piFinsetMap` in
  `∏_(β ∈ f I) Γ_β`;
* `ofHom_subtypeVal_comp_setCongr_regLocus_relabel`: `e_I` and the identity
  `X_I^reg → X_(f I)^reg` commute with the inclusions of the regular zero sets;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceRelabelHomeomorph`: for `I ⊆ J`, `e_J` maps
  the part `W_IJ` of `Z_J` over `X_I^reg` onto the part `W_(f I)(f J)` of `Z_(f J)`
  (`image_regZeroSetRelabelHomeomorph_regZeroSetSlice`), and the induced homeomorphism commutes
  with the footprint maps `W_IJ → Z_I` and `e_I`
  (`regZeroSetRelabelHomeomorph_regZeroSetSliceFootprint`).

The subatlas `𝒜.restrict S hS` is the relabelling along `S ↪ A`
(`TauCeti.ImplicitAtlasWithBoundary.restrict_eq_relabel`), so all of this applies to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.2.1 (implicit atlases with boundary) and
  §5.2 (subatlases).
-/

public section

open Set CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

section

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The dimension of the regular locus of the relabelled atlas at `I` is that of the regular
locus of `𝒜` at `f I`. -/
@[simp]
theorem regLocusDim_relabel (I : Finset A') :
    (𝒜.relabel f hf).regLocusDim I = 𝒜.regLocusDim (I.map f) := by
  rw [regLocusDim_def, regLocusDim_def, Finset.sum_map]

/-- The identity `X_I^reg → X_(f I)^reg` of the regular locus of the relabelled atlas at `I`
with that of `𝒜` at `f I` intertwines the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` with that of
`MulEquiv.piFinsetMap Γ f I g`. -/
theorem setCongr_regLocus_relabel_regLocusAct (I : Finset A') (g : (α : I) → Γ (f α))
    (x : (𝒜.relabel f hf).regLocus I) :
    Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) ((𝒜.relabel f hf).regLocusAct I g x) =
      𝒜.regLocusAct (I.map f) (MulEquiv.piFinsetMap Γ f I g)
        (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) x) := by
  refine Subtype.ext ?_
  rw [Homeomorph.setCongr_apply, Homeomorph.setCongr_apply,
    ImplicitAtlas.Core.coe_regLocusAct_apply, ImplicitAtlas.Core.coe_regLocusAct_apply,
    ImplicitAtlas.relabelAct_apply]

/-- A point of `X_(f I)^reg`, read in the regular locus of the relabelled atlas at `I`, is a
regular zero of the relabelled atlas exactly when it is a regular zero of `𝒜` at `f I`. -/
theorem mem_regZeroSet_relabel_iff (I : Finset A') (x : (𝒜.relabel f hf).regLocus I) :
    x ∈ (𝒜.relabel f hf).regZeroSet I ↔
      Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) x ∈ 𝒜.regZeroSet (I.map f) := by
  rw [ImplicitAtlas.Core.mem_regZeroSet, ImplicitAtlas.Core.mem_regZeroSet,
    kuranishiZeroSet_relabel, Finset.map_empty, Homeomorph.setCongr_apply]

/-- The regular zero set `Z_I` of the relabelled atlas at a finite `I ⊆ A'` is the regular zero
set `Z_(f I)` of `𝒜`: the homeomorphism `e_I : Z_I → Z_(f I)` that is the identity on points of
`X_(f I)`. -/
noncomputable def regZeroSetRelabelHomeomorph (I : Finset A') :
    (𝒜.relabel f hf).regZeroSet I ≃ₜ 𝒜.regZeroSet (I.map f) :=
  (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).subtype (𝒜.mem_regZeroSet_relabel_iff f hf I)

/-- The homeomorphism `e_I : Z_I → Z_(f I)` is the identity on points of `X_(f I)`. -/
@[simp]
theorem coe_regZeroSetRelabelHomeomorph_apply (I : Finset A')
    (x : (𝒜.relabel f hf).regZeroSet I) :
    ((𝒜.regZeroSetRelabelHomeomorph f hf I x : 𝒜.regLocus (I.map f)) : T (I.map f)) =
      ((x : (𝒜.relabel f hf).regLocus I) : T (I.map f)) :=
  (rfl)

/-- The inverse of `e_I : Z_I → Z_(f I)` is the identity on points of `X_(f I)`. -/
@[simp]
theorem coe_regZeroSetRelabelHomeomorph_symm_apply (I : Finset A')
    (x : 𝒜.regZeroSet (I.map f)) :
    (((𝒜.regZeroSetRelabelHomeomorph f hf I).symm x : (𝒜.relabel f hf).regLocus I) :
        T (I.map f)) =
      ((x : 𝒜.regLocus (I.map f)) : T (I.map f)) :=
  (rfl)

/-- The homeomorphism `e_I : Z_I → Z_(f I)` commutes with the footprint maps `Z_I → V_I` and
`Z_(f I) → V_(f I)`, read through the equality `V_I = V_(f I)`. -/
theorem regZeroSetFootprint_regZeroSetRelabelHomeomorph (I : Finset A')
    (x : (𝒜.relabel f hf).regZeroSet I) :
    𝒜.regZeroSetFootprint (I.map f) (𝒜.regZeroSetRelabelHomeomorph f hf I x) =
      Homeomorph.setCongr (𝒜.footprint_relabel f hf I)
        ((𝒜.relabel f hf).regZeroSetFootprint I x) := by
  refine Subtype.ext ?_
  rw [Homeomorph.setCongr_apply, ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    ImplicitAtlas.Core.coe_regZeroSetFootprint_apply, baseHomeomorph_relabel, footprintMap_relabel]
  simp only [coe_regZeroSetRelabelHomeomorph_apply]
  -- The two sides differ only in the index sets `∅.map f` and `∅` of the footprint maps, which
  -- agree by definition of `Finset.map`.
  rfl

/-- The homeomorphism `e_I : Z_I → Z_(f I)` intertwines the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on
`Z_I` with that of its image `MulEquiv.piFinsetMap Γ f I g ∈ ∏_(β ∈ f I) Γ_β` on `Z_(f I)`. -/
theorem regZeroSetRelabelHomeomorph_restrictAction (I : Finset A') (g : (α : I) → Γ (f α))
    (x : TopCat.of ((𝒜.relabel f hf).regZeroSet I)) :
    𝒜.regZeroSetRelabelHomeomorph f hf I
        (restrictAction (Y := TopCat.of ((𝒜.relabel f hf).regLocus I))
          ((𝒜.relabel f hf).regLocusAct I) ((𝒜.relabel f hf).regZeroSet I)
          ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus (I.map f))) (𝒜.regLocusAct (I.map f))
        (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))
        (MulEquiv.piFinsetMap Γ f I g) (𝒜.regZeroSetRelabelHomeomorph f hf I x) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_regZeroSetRelabelHomeomorph_apply, restrictAction_apply_coe, restrictAction_apply_coe,
    ImplicitAtlas.Core.coe_regLocusAct_apply, ImplicitAtlas.Core.coe_regLocusAct_apply,
    ImplicitAtlas.relabelAct_apply, coe_regZeroSetRelabelHomeomorph_apply]

/-- The square of the inclusions of the regular zero sets in the regular loci, the identity
`X_I^reg → X_(f I)^reg` and the homeomorphism `e_I : Z_I → Z_(f I)` commutes. -/
theorem ofHom_subtypeVal_comp_setCongr_regLocus_relabel (I : Finset A') :
    ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)) ≫
        ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap =
      ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet (I.map f))) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, Homeomorph.coe_toContinuousMap,
    Homeomorph.setCongr_apply]
  exact (𝒜.coe_regZeroSetRelabelHomeomorph_apply f hf I x).symm

/-- For `I ⊆ J`, a regular zero `x` of the relabelled atlas at `J` lies in the part `W_IJ` over
`X_I^reg` exactly when `e_J x` lies in the part `W_(f I)(f J)` of `Z_(f J)` over
`X_(f I)^reg`. -/
theorem regZeroSetRelabelHomeomorph_mem_regZeroSetSlice_iff {I J : Finset A'} (h : I ⊆ J)
    (x : (𝒜.relabel f hf).regZeroSet J) :
    𝒜.regZeroSetRelabelHomeomorph f hf J x ∈ 𝒜.regZeroSetSlice (Finset.map_subset_map.2 h) ↔
      x ∈ (𝒜.relabel f hf).regZeroSetSlice h := by
  rw [mem_regZeroSetSlice_iff_footprintMap_mem, mem_regZeroSetSlice_iff_footprintMap_mem,
    footprintMap_relabel]
  refine Iff.trans ?_ (Set.ext_iff.1 (𝒜.regLocus_relabel f hf I) _).symm
  simp only [coe_regZeroSetRelabelHomeomorph_apply]

/-- For `I ⊆ J`, the homeomorphism `e_J : Z_J → Z_(f J)` maps the part `W_IJ` of `Z_J` over
`X_I^reg` onto the part `W_(f I)(f J)` of `Z_(f J)` over `X_(f I)^reg`. -/
theorem image_regZeroSetRelabelHomeomorph_regZeroSetSlice {I J : Finset A'} (h : I ⊆ J) :
    𝒜.regZeroSetRelabelHomeomorph f hf J '' (𝒜.relabel f hf).regZeroSetSlice h =
      𝒜.regZeroSetSlice (Finset.map_subset_map.2 h) := by
  rw [(𝒜.regZeroSetRelabelHomeomorph f hf J).image_eq_preimage_symm]
  ext x
  rw [mem_preimage, ← regZeroSetRelabelHomeomorph_mem_regZeroSetSlice_iff,
    Homeomorph.apply_symm_apply]

/-- For `I ⊆ J`, the restriction of `e_J : Z_J → Z_(f J)` to a homeomorphism from the part
`W_IJ` of `Z_J` over `X_I^reg` onto the part `W_(f I)(f J)` of `Z_(f J)` over `X_(f I)^reg`. -/
noncomputable def regZeroSetSliceRelabelHomeomorph {I J : Finset A'} (h : I ⊆ J) :
    (𝒜.relabel f hf).regZeroSetSlice h ≃ₜ
      𝒜.regZeroSetSlice ((Finset.map_subset_map (f := f)).2 h) :=
  (𝒜.regZeroSetRelabelHomeomorph f hf J).subtype fun x ↦
    (𝒜.regZeroSetRelabelHomeomorph_mem_regZeroSetSlice_iff f hf h x).symm

/-- The homeomorphism `W_IJ → W_(f I)(f J)` is `e_J` on points of `Z_J`. -/
@[simp]
theorem coe_regZeroSetSliceRelabelHomeomorph_apply {I J : Finset A'} (h : I ⊆ J)
    (x : (𝒜.relabel f hf).regZeroSetSlice h) :
    (𝒜.regZeroSetSliceRelabelHomeomorph f hf h x : 𝒜.regZeroSet (J.map f)) =
      𝒜.regZeroSetRelabelHomeomorph f hf J x :=
  (rfl)

/-- For `I ⊆ J`, the homeomorphisms `W_IJ → W_(f I)(f J)` and `e_I : Z_I → Z_(f I)` commute with
the footprint maps `W_IJ → Z_I` of the relabelled atlas and `W_(f I)(f J) → Z_(f I)` of `𝒜`. -/
theorem regZeroSetRelabelHomeomorph_regZeroSetSliceFootprint {I J : Finset A'} (h : I ⊆ J)
    (x : (𝒜.relabel f hf).regZeroSetSlice h) :
    𝒜.regZeroSetRelabelHomeomorph f hf I ((𝒜.relabel f hf).regZeroSetSliceFootprint h x) =
      𝒜.regZeroSetSliceFootprint (Finset.map_subset_map.2 h)
        (𝒜.regZeroSetSliceRelabelHomeomorph f hf h x) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_regZeroSetRelabelHomeomorph_apply, coe_regZeroSetSliceFootprint_apply,
    coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regLocusSliceFootprint_apply, footprintMap_relabel]
  simp only [coe_regZeroSetSliceInclusion_apply, coe_regZeroSetSliceRelabelHomeomorph_apply,
    coe_regZeroSetRelabelHomeomorph_apply]

end

/-! ### The maps to the base

The maps `Z_I → X` are morphisms of `TopCat`, which asks `X` to live in the universe of the
thickenings. -/

section

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The homeomorphism `e_I : Z_I → Z_(f I)` commutes with the maps `Z_I → X` and
`Z_(f I) → X`. -/
theorem regZeroSetToBase_regZeroSetRelabelHomeomorph (I : Finset A')
    (x : (𝒜.relabel f hf).regZeroSet I) :
    𝒜.regZeroSetToBase (I.map f) (𝒜.regZeroSetRelabelHomeomorph f hf I x) =
      (𝒜.relabel f hf).regZeroSetToBase I x := by
  rw [ImplicitAtlas.Core.regZeroSetToBase_apply, ImplicitAtlas.Core.regZeroSetToBase_apply,
    regZeroSetFootprint_regZeroSetRelabelHomeomorph, Homeomorph.setCongr_apply]

/-- The homeomorphism `e_I : Z_I → Z_(f I)` followed by the map `Z_(f I) → X` of `𝒜` is the map
`Z_I → X` of the relabelled atlas, as morphisms of `TopCat`. -/
theorem ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase (I : Finset A') :
    ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap ≫
        𝒜.regZeroSetToBase (I.map f) =
      (𝒜.relabel f hf).regZeroSetToBase I := by
  ext x
  exact 𝒜.regZeroSetToBase_regZeroSetRelabelHomeomorph f hf I x

end

end TauCeti.ImplicitAtlasWithBoundary

end
