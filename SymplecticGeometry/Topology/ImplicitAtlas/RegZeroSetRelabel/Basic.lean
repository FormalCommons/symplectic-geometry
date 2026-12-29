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
  (`regZeroSetRelabelHomeomorph_regZeroSetSliceFootprint`); as squares of morphisms of `TopCat`,
  with `e_J` and the inclusions in the regular zero sets
  (`ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph`) and with the footprint maps
  (`ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint`);
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelabelHomeomorph`: for `I ⊆ J`, the identity
  `X_J^reg → X_(f J)^reg` maps the slice of `X_J^reg` over `X_I^reg` onto the slice of
  `X_(f J)^reg` over `X_(f I)^reg` (`image_setCongr_regLocus_relabel_regLocusSlice`), and the
  induced homeomorphism commutes with the footprint maps of the slices and the identity
  `X_I^reg → X_(f I)^reg` (`regLocusSliceFootprint_regLocusSliceRelabelHomeomorph`) and, as a
  square of morphisms of `TopCat`, with the inclusions of `W_IJ` and `W_(f I)(f J)` in the slices
  (`ofHom_regZeroSetSliceInclusion_comp_regLocusSliceRelabelHomeomorph`);
* `TauCeti.ImplicitAtlasWithBoundary.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabel`: the extra
  obstruction `s_(J ∖ I)` of the relabelling, which is the normal coordinate of its slices, is
  `s_(f J ∖ f I)` of `𝒜` read through `LinearEquiv.piFinsetMap` and the identification
  `(J ∖ I).map f = f J ∖ f I`, the linear equivalence along which
  `SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineRelabel` relabels orientation lines.
  It specializes `TauCeti.ImplicitAtlas.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabelKuranishi`
  (`SymplecticGeometry.Topology.ImplicitAtlas.Subatlas`) to the Kuranishi maps of `𝒜`.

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

/-! ### The slices of the regular loci and the normal coordinates -/

/-- For `I ⊆ J`, a point `y` of the regular locus of the relabelled atlas at `J` lies in its slice
over `X_I^reg` exactly when `y`, read in `X_(f J)^reg`, lies in the slice of `𝒜` over
`X_(f I)^reg`. -/
theorem setCongr_regLocus_relabel_mem_regLocusSlice_iff {I J : Finset A'} (h : I ⊆ J)
    (y : (𝒜.relabel f hf).regLocus J) :
    Homeomorph.setCongr (𝒜.regLocus_relabel f hf J) y ∈
        𝒜.regLocusSlice (Finset.map_subset_map.2 h) ↔
      y ∈ (𝒜.relabel f hf).regLocusSlice h := by
  rw [mem_regLocusSlice, mem_regLocusSlice, Homeomorph.setCongr_apply]
  constructor
  · rintro ⟨hy, hreg⟩
    refine ⟨(𝒜.kuranishiZeroSet_relabel f hf I J).symm ▸ hy, ?_⟩
    rwa [footprintMap_relabel, regLocus_relabel]
  · rintro ⟨hy, hreg⟩
    rw [footprintMap_relabel, regLocus_relabel] at hreg
    exact ⟨_, hreg⟩

/-- For `I ⊆ J`, the identity `X_J^reg → X_(f J)^reg` of the regular locus of the relabelled
atlas at `J` with that of `𝒜` at `f J` maps the slice over `X_I^reg` onto the slice of `𝒜` over
`X_(f I)^reg`. -/
theorem image_setCongr_regLocus_relabel_regLocusSlice {I J : Finset A'} (h : I ⊆ J) :
    Homeomorph.setCongr (𝒜.regLocus_relabel f hf J) '' (𝒜.relabel f hf).regLocusSlice h =
      𝒜.regLocusSlice (Finset.map_subset_map.2 h) := by
  rw [(Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)).image_eq_preimage_symm]
  ext y
  rw [mem_preimage, ← setCongr_regLocus_relabel_mem_regLocusSlice_iff,
    Homeomorph.apply_symm_apply]

/-- For `I ⊆ J`, the homeomorphism from the slice of the regular locus of the relabelled atlas at
`J` over `X_I^reg` onto the slice of `X_(f J)^reg` over `X_(f I)^reg`: the restriction of the
identity `X_J^reg → X_(f J)^reg`. -/
noncomputable def regLocusSliceRelabelHomeomorph {I J : Finset A'} (h : I ⊆ J) :
    (𝒜.relabel f hf).regLocusSlice h ≃ₜ
      𝒜.regLocusSlice ((Finset.map_subset_map (f := f)).2 h) :=
  (Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)).subtype fun y ↦
    (𝒜.setCongr_regLocus_relabel_mem_regLocusSlice_iff f hf h y).symm

/-- The homeomorphism of the slices of the regular loci of the relabelled atlas and of `𝒜` is the
identity on points of `X_(f J)`. -/
@[simp]
theorem coe_regLocusSliceRelabelHomeomorph_apply {I J : Finset A'} (h : I ⊆ J)
    (y : (𝒜.relabel f hf).regLocusSlice h) :
    ((𝒜.regLocusSliceRelabelHomeomorph f hf h y : 𝒜.regLocus (J.map f)) : T (J.map f)) =
      ((y : (𝒜.relabel f hf).regLocus J) : T (J.map f)) :=
  (rfl)

/-- The inverse of the homeomorphism of the slices of the regular loci of the relabelled atlas
and of `𝒜` is the identity on points of `X_(f J)`. -/
@[simp]
theorem coe_regLocusSliceRelabelHomeomorph_symm_apply {I J : Finset A'} (h : I ⊆ J)
    (y : 𝒜.regLocusSlice ((Finset.map_subset_map (f := f)).2 h)) :
    (((𝒜.regLocusSliceRelabelHomeomorph f hf h).symm y : (𝒜.relabel f hf).regLocus J) :
        T (J.map f)) =
      ((y : 𝒜.regLocus (J.map f)) : T (J.map f)) :=
  (rfl)

/-- The homeomorphism of the slices of the regular loci of the relabelled atlas and of `𝒜` is the
restriction of the identity `X_J^reg → X_(f J)^reg`. -/
theorem coe_regLocusSliceRelabelHomeomorph_apply_eq_setCongr {I J : Finset A'} (h : I ⊆ J)
    (y : (𝒜.relabel f hf).regLocusSlice h) :
    (𝒜.regLocusSliceRelabelHomeomorph f hf h y : 𝒜.regLocus (J.map f)) =
      Homeomorph.setCongr (𝒜.regLocus_relabel f hf J) y :=
  Subtype.ext (by rw [coe_regLocusSliceRelabelHomeomorph_apply, Homeomorph.setCongr_apply])

/-- For `I ⊆ J`, the homeomorphism of the slices of the regular loci and the identity
`X_I^reg → X_(f I)^reg` commute with the footprint maps of the slices, of the relabelled atlas to
`X_I^reg` and of `𝒜` to `X_(f I)^reg`. -/
theorem regLocusSliceFootprint_regLocusSliceRelabelHomeomorph {I J : Finset A'} (h : I ⊆ J)
    (y : (𝒜.relabel f hf).regLocusSlice h) :
    𝒜.regLocusSliceFootprint (Finset.map_subset_map.2 h)
        (𝒜.regLocusSliceRelabelHomeomorph f hf h y) =
      Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)
        ((𝒜.relabel f hf).regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  rw [Homeomorph.setCongr_apply, coe_regLocusSliceFootprint_apply,
    coe_regLocusSliceFootprint_apply, footprintMap_relabel]
  simp only [coe_regLocusSliceRelabelHomeomorph_apply]

/-- For `I ⊆ J`, the homeomorphisms `W_IJ → W_(f I)(f J)` and `e_J : Z_J → Z_(f J)` commute with
the inclusions of `W_IJ` in `Z_J` and of `W_(f I)(f J)` in `Z_(f J)`, as a square of morphisms of
`TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph {I J : Finset A'} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSetSlice h)) ≫
        ofHom (𝒜.regZeroSetRelabelHomeomorph f hf J).toContinuousMap =
      ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (Finset.map_subset_map.2 h))) := by
  ext y
  -- the homeomorphism `W_IJ → W_(f I)(f J)` is `e_J` on points by definition
  -- (`coe_regZeroSetSliceRelabelHomeomorph_apply`)
  rfl

/-- `regZeroSetRelabelHomeomorph_regZeroSetSliceFootprint` as a square of morphisms of `TopCat`:
the homeomorphism `W_IJ → W_(f I)(f J)` followed by the footprint map of `𝒜` is the footprint map
of the relabelled atlas followed by `e_I : Z_I → Z_(f I)`. -/
theorem ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint {I J : Finset A'}
    (h : I ⊆ J) :
    ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap ≫
        ofHom (𝒜.regZeroSetSliceFootprint (Finset.map_subset_map.2 h)) =
      ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint h) ≫
        ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, Homeomorph.coe_toContinuousMap,
    𝒜.regZeroSetRelabelHomeomorph_regZeroSetSliceFootprint f hf h y]

/-- For `I ⊆ J`, the square of the inclusions of the parts `W_IJ` and `W_(f I)(f J)` of the
regular zero sets in the slices of the regular loci, the homeomorphism `W_IJ → W_(f I)(f J)` and
the homeomorphism of the slices commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceRelabelHomeomorph {I J : Finset A'}
    (h : I ⊆ J) :
    ofHom ((𝒜.relabel f hf).regZeroSetSliceInclusion h) ≫
        ofHom (𝒜.regLocusSliceRelabelHomeomorph f hf h).toContinuousMap =
      ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap ≫
        ofHom (𝒜.regZeroSetSliceInclusion (Finset.map_subset_map.2 h)) := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, Homeomorph.coe_toContinuousMap,
    coe_regLocusSliceRelabelHomeomorph_apply, coe_regZeroSetSliceInclusion_apply,
    coe_regZeroSetSliceRelabelHomeomorph_apply, coe_regZeroSetRelabelHomeomorph_apply]

/-- For finite `I, J ⊆ A'`, the extra obstruction `s_(J ∖ I)` of the relabelled atlas, with
values in `∏_(α ∈ J ∖ I) E_(f α)`, is the extra obstruction `s_(f J ∖ f I)` of `𝒜`, read
through the relabelling of coordinates `LinearEquiv.piFinsetMap` followed by the identification
`(J ∖ I).map f = f J ∖ f I` (`Finset.map_sdiff`). This is
`TauCeti.ImplicitAtlas.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabelKuranishi` for the
Kuranishi maps of `𝒜`. -/
theorem piFinsetCongr_piFinsetMap_kuranishiSdiff_relabel (I J : Finset A') (y : T (J.map f)) :
    LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
        (LinearEquiv.piFinsetMap ℝ E f (J \ I)
          (kuranishiSdiff (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
            (𝒜.relabel f hf).kuranishi I J y)) =
      kuranishiSdiff 𝒜.kuranishi (I.map f) (J.map f) y := by
  rw [kuranishi_relabel]
  exact ImplicitAtlas.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabelKuranishi f ℝ _ I J y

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
