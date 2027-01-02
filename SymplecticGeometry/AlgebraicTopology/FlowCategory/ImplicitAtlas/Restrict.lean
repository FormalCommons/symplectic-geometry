/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.TopStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Prod
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Prod
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Relabel

/-!
# Restriction of an implicit atlas on a flow category diagram

Given an implicit atlas `𝒜` on a flow category diagram `D` [Pardon2016, Definition 7.2.4]
and, for every triple `t`, a subset `B t` of its index set, the atlases of `𝒜` cut down to the
indices of `B` form again an implicit atlas on `D`, as long as their regular footprints still
cover. This file defines that condition and the restricted atlas, and compares the restriction to
all indices, and a restriction of a restriction, with `𝒜` and with a single restriction.

## Main definitions

* `FlowCategoryDiagram.ImplicitAtlas.Covers 𝒜 B`: the covering axiom for sub-index-sets
  `B t ⊆ Abar t`, that the regular footprints of the atlas over each stratum `s` at the finite
  sets of indices of `B` cover `X t ^≤ s`. The full index sets satisfy it (`covers_univ`), and
  sub-index-sets that satisfy it for a restriction of `𝒜` satisfy it for `𝒜`
  (`Covers.of_restrict`).
* `FlowCategoryDiagram.ImplicitAtlas.restrict 𝒜 B hB`: the restriction of `𝒜` to sub-index-sets
  that satisfy the covering axiom, the subatlas on `B`, whose atlases,
  stratifications and orientation data are those of `𝒜` relabelled along
  `Stratum.atlasIndex.restrict` (`atlas_restrict`, `strat_restrict`, `orientation_restrict`), and
  whose three compatibilities have the order isomorphisms of those of `𝒜`
  (`isoLE_restrict_orderIso`, `isoFace_restrict_orderIso`, `isoProd_restrict_orderIso`); its
  third compatibility is `isoProdRelabel` followed by identifications of relabellings
  (`isoProd_restrict`).
* `FlowCategoryDiagram.ImplicitAtlas.restrictUnivStratIso`: over each stratum, the cell-like
  stratified atlas of the restriction of `𝒜` to all of its indices is isomorphic to that of `𝒜`;
  `FlowCategoryDiagram.ImplicitAtlas.restrictRestrictStratIso`: that of a restriction of a
  restriction is isomorphic to that of one restriction, to the images of the indices. The index
  sets differ by an equivalence, along which the left side is relabelled back; the order
  isomorphisms are the identity.
  Both isomorphisms are compatible with the face compatibilities
  (`isoFace_restrictUnivStratIso`, `isoFace_restrictRestrictStratIso`).
  Both are also compatible with the product compatibilities
  (`isoProd_restrictUnivStratIso`, `isoProd_restrictRestrictStratIso`).

## Implementation notes

The compatibilities of the restriction are those of `𝒜`, relabelled along
`Stratum.atlasIndex.restrict` (`CellLikeStratification.Iso.relabel`) and composed with the
isomorphisms that say that relabelling commutes with restriction to a closed stratum, with
transport and with products (`restrictCellLikeStratificationRelabelIso`, `transportRelabelIso`,
`relabelProdIso`), and that two successive relabellings are one
(`relabelRelabelIso`), the embeddings of index sets agreeing by
`Stratum.atlasIndex.inclusion_trans_restrict` and its neighbours. The covering axiom `Covers` asks
for the footprints over every stratum; the footprints that the three compatibilities relabel along
then cover too (`iUnion_footprint_restrict_inclusion` and its neighbours), as isomorphic atlases
have the same footprints. The index sets of the restriction carry the classical decidable equality
that the structure puts on index sets (`decidableEqSubIndex`, and `decidableEqRestrictSubIndex` for
the index sets of a restriction of a restriction). These are scoped instances: other files that
state lemmas about the restriction open `SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas`, so
that `atlas_restrict` and its neighbours elaborate and rewrite with the same decidable equality.
`restrict` is reducible, so that `simp` sees through it to the fields of `𝒜` it is built from
(`(𝒜.restrict B hB).Abar t` is `B t`) and rewrites its atlases with the lemmas about relabelling,
such as `ImplicitAtlasWithBoundary.footprint_relabel`. For the same reason `simp` unfolds the
compatibilities of the restriction into the composites that define them, so the lemmas that give
their order isomorphisms (`isoLE_restrict_orderIso` and its neighbours) are not simp lemmas and are
used with `rw`. Their proofs go through each isomorphism of the composite with `apply`, since the
intermediate atlases agree with the stated ones only up to definitional unfolding, which `rw` and
`simp` do not see through.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Set TauCeti TauCeti.ImplicitAtlasWithBoundary TensorProduct

universe w

namespace SymplecticGeometry

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{w}}

namespace ImplicitAtlas

/-! ### Restriction to sub-index-sets -/

section restrict

variable {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k] (𝒜 : D.ImplicitAtlas k)
  (B : ∀ t, Set (𝒜.Abar t))

open Classical in
/-- The **covering axiom** for sub-index-sets `B t ⊆ Abar t`: for every triple `t` and every
stratum `s` of `D` at `t`, the regular footprints of the atlas over `s` at the finite sets of
indices of `B` (`Stratum.atlasIndex.restrict`) cover `X t ^≤ s`. -/
def Covers : Prop :=
  ∀ (t : Triple D.P) (s : D.strata t), ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val),
    (𝒜.atlas t s).footprint (I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)) = univ

open Classical in
theorem covers_iff : 𝒜.Covers B ↔ ∀ (t : Triple D.P) (s : D.strata t),
    ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val),
      (𝒜.atlas t s).footprint (I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)) = univ :=
  Iff.rfl

variable {𝒜 B} in
open Classical in
/-- Under the covering axiom, the regular footprints of the atlas over a stratum `s` at the finite
sets of indices of `B` cover `X t ^≤ s`. -/
theorem Covers.iUnion_footprint_eq_univ (hB : 𝒜.Covers B) (t : Triple D.P) (s : D.strata t) :
    ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val),
      (𝒜.atlas t s).footprint (I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)) = univ :=
  covers_iff 𝒜 B |>.1 hB t s

open Classical in
/-- The full index sets `Abar t` satisfy the covering axiom, since the regular footprints of each
atlas `𝒜.atlas t s` cover its base. -/
theorem covers_univ : 𝒜.Covers fun _ ↦ univ := fun t s ↦
  (𝒜.atlas t s).iUnion_footprint_map_of_surjective _ fun a ↦ by
    simpa using (Stratum.atlasIndex.range_restrict (B := fun _ ↦ univ) s.val).ge (mem_univ a)

/-- The classical decidable equality of a set `S` of indices of `𝒜` at a triple `T`: the one that
`FlowCategoryDiagram.ImplicitAtlas` puts on the index sets of its atlases. It is a scoped instance
of high priority, so that the index sets of `restrict`, such as the sub-index-sets `B T`, `univ`
and `Subtype.val '' C T`, and the statements of its lemmas (`atlas_restrict` and its neighbours)
elaborate with the same decidable equality once `FlowCategoryDiagram.ImplicitAtlas` is opened. -/
noncomputable abbrev decidableEqSubIndex {T : Triple D.P} (S : Set (𝒜.Abar T)) :
    DecidableEq S :=
  fun a b ↦ Classical.propDecidable (a = b)

attribute [scoped instance high] decidableEqSubIndex

variable {𝒜 B} (hB : 𝒜.Covers B)

open Classical in
include hB in
/-- Under the covering axiom, for strata `s ≤ s'`, the regular footprints of the atlas over `s`
at the finite sets of indices of `B` above `s'` cover `X t ^≤ s`: through `isoLE`, they are the
traces on `X t ^≤ s` of those of the atlas over `s'`. -/
lemma iUnion_footprint_restrict_inclusion {t : Triple D.P} {s s' : D.strata t} (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s'.val),
      ((𝒜.atlas t s).relabel (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
          (hB.iUnion_footprint_eq_univ t s)).footprint
        (I.map (Stratum.atlasIndex.inclusion _ h)) = univ := by
  have := (𝒜.isoLE h).toIso.iUnion_footprint_eq_univ
    (s := fun I : Finset (Stratum.atlasIndex (fun T ↦ B T) s'.val) ↦
      I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s'.val))
    (((𝒜.strat t s').restrictAtlas ⟨s, h⟩).iUnion_footprint_transport_map _
      ((𝒜.strat t s').iUnion_footprint_restrictAtlas_map _ (hB.iUnion_footprint_eq_univ t s')
        ⟨s, h⟩) _ _)
  simpa only [footprint_relabel, Finset.map_map, Stratum.atlasIndex.inclusion_trans_restrict]
    using this

open Classical in
include hB in
/-- Under the covering axiom, for a face map `h` and a stratum `s` of the face, the regular
footprints of the atlas over `s.face h` at the finite sets of indices of `B` above `s` cover the
closed stratum of `s.face h`: through `isoFace`, they are the images of those of the atlas over
`s`. -/
lemma iUnion_footprint_restrict_faceInclusion {t t' : Triple D.P} {n : ℕ} (h : t.IsFace n t')
    (s : D.strata t') :
    ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val),
      ((𝒜.atlas t ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).relabel
          (Stratum.atlasIndex.restrict 𝒜.Abar B (s.val.face h))
          (hB.iUnion_footprint_eq_univ t
            ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩)).footprint
        (I.map (Stratum.atlasIndex.faceInclusion _ h s.val)) = univ := by
  have := (𝒜.isoFace h s).toIso.iUnion_footprint_eq_univ
    (s := fun I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val) ↦
      I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val))
    ((𝒜.atlas t' s).iUnion_footprint_transport_map _ (hB.iUnion_footprint_eq_univ t' s) _ _)
  simpa only [footprint_relabel, Finset.map_map, Stratum.atlasIndex.faceInclusion_trans_restrict]
    using this

open Classical in
include hB in
/-- Under the covering axiom, for a product map `h` and strata `s₁`, `s₂`, the regular footprints
of the atlas over `Stratum.prod h s₁ s₂` at the finite sets of indices of `B` above `s₁` and `s₂`
cover its closed stratum: through `isoProd`, they are the images of the products of those of the
atlases over `s₁` and `s₂`. -/
lemma iUnion_footprint_restrict_prodInclusion {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂)
    (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    ⋃ I : Finset (Stratum.atlasIndex (fun T ↦ B T) s₁.val ⊕
        Stratum.atlasIndex (fun T ↦ B T) s₂.val),
      ((𝒜.atlas t (FlowModule.strataProdMk h s₁ s₂)).relabel
          (Stratum.atlasIndex.restrict 𝒜.Abar B (Stratum.prod h s₁.val s₂.val))
          (hB.iUnion_footprint_eq_univ t (FlowModule.strataProdMk h s₁ s₂))).footprint
        (I.map (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val)) = univ := by
  simpa only [footprint_relabel, Finset.map_map, Stratum.atlasIndex.prodInclusion_trans_restrict]
    using 𝒜.iUnion_footprint_sumMap_prodInclusion h _ _ (hB.iUnion_footprint_eq_univ t₁ s₁)
      (hB.iUnion_footprint_eq_univ t₂ s₂)

variable (𝒜 B) in
open Classical in
/-- The **restriction** of an implicit atlas `𝒜` on `D` to sub-index-sets `B t ⊆ Abar t` that
satisfy the covering axiom `𝒜.Covers B`: the implicit atlas on `D` with index sets `B t`, whose
atlas over a stratum `s` is the subatlas of that of `𝒜` on the indices of `B`, the relabelling of
`𝒜.atlas t s` along `Stratum.atlasIndex.restrict`, with the stratification, local model and
orientation data of `𝒜` carried along. Its three compatibilities are those of `𝒜`, relabelled and
composed with the identifications of successive relabellings. -/
@[reducible, expose]
noncomputable def restrict : D.ImplicitAtlas k where
  Abar t := B t
  Γ t s a := 𝒜.Γ t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a)
  group t s _ := 𝒜.group t s _
  finite t s _ := 𝒜.finite t s _
  E t s a := 𝒜.E t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a)
  normedAddCommGroup t s _ := 𝒜.normedAddCommGroup t s _
  normedSpace t s _ := 𝒜.normedSpace t s _
  finiteDimensional t s _ := 𝒜.finiteDimensional t s _
  ρ t s a := 𝒜.ρ t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a)
  T t s I := 𝒜.T t s (I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val))
  topologicalSpace t s _ := 𝒜.topologicalSpace t s _
  t2Space t s _ := 𝒜.t2Space t s _
  act t s :=
    TauCeti.ImplicitAtlas.relabelAct (Stratum.atlasIndex.restrict 𝒜.Abar B s.val) (𝒜.act t s)
  atlas t s := (𝒜.atlas t s).relabel _ (hB.iUnion_footprint_eq_univ t s)
  strat t s := (𝒜.strat t s).relabel _ (hB.iUnion_footprint_eq_univ t s)
  baseStratum_strat t s := by
    ext y : 1
    rw [CellLikeStratification.baseStratum_relabel, 𝒜.baseStratum_strat]
  isCornerChartedOn_regLocus t s I :=
    (CellLikeStratification.isCornerChartedOn_regLocus_relabel_iff _ _ _ I).2
      (𝒜.isCornerChartedOn_regLocus t s _)
  orientation t s := (𝒜.orientation t s).relabel _ (hB.iUnion_footprint_eq_univ t s)
  orientation_model t s :=
    (𝒜.orientation_model t s).relabel _ (hB.iUnion_footprint_eq_univ t s)
  iUnion_footprint_inclusion h := iUnion_footprint_restrict_inclusion hB h
  isoLE {t s s'} h :=
    let σ' := 𝒜.strat t s'
    let ι' := Stratum.atlasIndex.restrict 𝒜.Abar B s'.val
    let hs' := hB.iUnion_footprint_eq_univ t s'
    let e := restrictHomeomorph (𝒜.baseStratum_strat t s') h
    let hbd := boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat t s') h
    (CellLikeStratification.Iso.transportCongr _ _ _
      (e' := (Homeomorph.setCongr
        (σ'.preimage_baseStratum_relabel_Iic ι' hs' ⟨s, h⟩)).trans e)
      (Homeomorph.ext fun x ↦ Subtype.ext (by simp [e, Homeomorph.setCongr_apply]))
      ((σ'.preimage_restrictAtlas_relabel_boundary ι' hs' ⟨s, h⟩).trans
        (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
    ((σ'.restrictCellLikeStratificationRelabelIso ι' hs' ⟨s, h⟩).transport e hbd hbd).trans <|
      ((σ'.restrictCellLikeStratification ⟨s, h⟩).transportRelabelIso ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' ⟨s, h⟩) e hbd).trans <|
      ((𝒜.isoLE h).relabel ι' ((σ'.restrictAtlas ⟨s, h⟩).iUnion_footprint_transport_map ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' ⟨s, h⟩) e hbd)).trans <|
      (𝒜.strat t s).relabelRelabelCongrIso _ _ (hB.iUnion_footprint_eq_univ t s) _
        (Stratum.atlasIndex.inclusion_trans_restrict h).symm
  iUnion_footprint_faceInclusion h s := iUnion_footprint_restrict_faceInclusion hB h s
  isoFace {t t'} _ h s :=
    ((𝒜.strat t' s).transportRelabelIso (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
      (hB.iUnion_footprint_eq_univ t' s) (D.faceHomeomorph h s)
      (D.boundary_eq_preimage_faceHomeomorph h s)).trans <|
    ((𝒜.isoFace h s).relabel _ _).trans <|
      (𝒜.strat _ _).relabelRelabelCongrIso _ _ (hB.iUnion_footprint_eq_univ _ _) _
        (Stratum.atlasIndex.faceInclusion_trans_restrict h s.val).symm
  iUnion_footprint_prodInclusion h s₁ s₂ := iUnion_footprint_restrict_prodInclusion hB h s₁ s₂
  isoProd {t t₁ t₂} h s₁ s₂ :=
    (𝒜.isoProdRelabel h _ _ (hB.iUnion_footprint_eq_univ t₁ s₁)
      (hB.iUnion_footprint_eq_univ t₂ s₂)).trans <|
    ((𝒜.strat t _).relabelCongrIso _
      (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val).symm _).trans
      ((𝒜.strat t _).relabelRelabelIso _ _ (hB.iUnion_footprint_eq_univ t _) _).symm

lemma Abar_restrict (t : Triple D.P) : (𝒜.restrict B hB).Abar t = B t :=
  (rfl)

lemma Γ_restrict (t : Triple D.P) (s : D.strata t)
    (a : Stratum.atlasIndex (fun T ↦ B T) s.val) :
    (𝒜.restrict B hB).Γ t s a = 𝒜.Γ t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a) :=
  (rfl)

lemma E_restrict (t : Triple D.P) (s : D.strata t)
    (a : Stratum.atlasIndex (fun T ↦ B T) s.val) :
    (𝒜.restrict B hB).E t s a = 𝒜.E t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a) :=
  (rfl)

lemma T_restrict (t : Triple D.P) (s : D.strata t)
    (I : Finset (Stratum.atlasIndex (fun T ↦ B T) s.val)) :
    (𝒜.restrict B hB).T t s I = 𝒜.T t s (I.map (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)) :=
  (rfl)

lemma ρ_restrict (t : Triple D.P) (s : D.strata t)
    (a : Stratum.atlasIndex (fun T ↦ B T) s.val) :
    (𝒜.restrict B hB).ρ t s a = 𝒜.ρ t s (Stratum.atlasIndex.restrict 𝒜.Abar B s.val a) :=
  (rfl)

lemma act_restrict (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrict B hB).act t s =
      TauCeti.ImplicitAtlas.relabelAct (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
        (𝒜.act t s) :=
  (rfl)

open Classical in
/-- The atlas of the restriction over a stratum `s` is the relabelling of that of `𝒜` along the
inclusion `Stratum.atlasIndex.restrict` of index sets. -/
lemma atlas_restrict (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrict B hB).atlas t s =
      (𝒜.atlas t s).relabel (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
        (hB.iUnion_footprint_eq_univ t s) :=
  (rfl)

open Classical in
/-- The stratification of the atlas of the restriction over a stratum `s` is the relabelling of
that of `𝒜`. -/
lemma strat_restrict (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrict B hB).strat t s =
      (𝒜.strat t s).relabel (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
        (hB.iUnion_footprint_eq_univ t s) :=
  (rfl)

open Classical in
/-- The orientation data of the atlas of the restriction over a stratum `s` are the relabelling
of those of `𝒜`. -/
lemma orientation_restrict (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrict B hB).orientation t s =
      (𝒜.orientation t s).relabel (Stratum.atlasIndex.restrict 𝒜.Abar B s.val)
        (hB.iUnion_footprint_eq_univ t s) :=
  (rfl)

open Classical in
/-- The third compatibility of the restriction, for a product map, is `isoProdRelabel` along the
inclusions `Stratum.atlasIndex.restrict` of the index sets of the two factors, followed by the
identification of the relabellings along the two sides of
`Stratum.atlasIndex.prodInclusion_trans_restrict`. -/
lemma isoProd_restrict {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) :
    (𝒜.restrict B hB).isoProd h s₁ s₂ =
      (𝒜.isoProdRelabel h _ _ (hB.iUnion_footprint_eq_univ t₁ s₁)
        (hB.iUnion_footprint_eq_univ t₂ s₂)).trans
      (((𝒜.strat t _).relabelCongrIso _
        (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val).symm _).trans
        ((𝒜.strat t _).relabelRelabelIso _ _ (hB.iUnion_footprint_eq_univ t _) _).symm) :=
  (rfl)

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the first compatibility of the restriction, for strata `s ≤ s'`, is
that of `𝒜`. -/
lemma isoLE_restrict_orderIso {t : Triple D.P} {s s' : D.strata t} (h : s ≤ s') :
    ((𝒜.restrict B hB).isoLE h).orderIso = (𝒜.isoLE h).orderIso := by
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportCongr_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
    (restrictCellLikeStratificationRelabelIso_orderIso ..))).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (relabel_orderIso ..)).trans
  apply (congrArg (OrderIso.trans _ ·) (relabelRelabelCongrIso_orderIso ..)).trans
  exact OrderIso.trans_refl _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the second compatibility of the restriction, for a face map, is that
of `𝒜`. -/
lemma isoFace_restrict_orderIso {t t' : Triple D.P} {n : ℕ} (h : t.IsFace n t')
    (s : D.strata t') :
    ((𝒜.restrict B hB).isoFace h s).orderIso = (𝒜.isoFace h s).orderIso := by
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (relabel_orderIso ..)).trans
  apply (congrArg (OrderIso.trans _ ·) (relabelRelabelCongrIso_orderIso ..)).trans
  exact OrderIso.trans_refl _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the third compatibility of the restriction, for a product map, is
that of `𝒜`. -/
lemma isoProd_restrict_orderIso {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) :
    ((𝒜.restrict B hB).isoProd h s₁ s₂).orderIso = (𝒜.isoProd h s₁ s₂).orderIso := by
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (isoProdRelabel_orderIso ..)).trans
  apply (congrArg (OrderIso.trans _ ·) ((trans_orderIso _ _).trans
    (congrArg₂ OrderIso.trans (relabelCongrIso_orderIso ..) ((symm_orderIso _).trans
      ((congrArg OrderIso.symm (relabelRelabelIso_orderIso ..)).trans
        (OrderIso.symm_refl _)))))).trans
  exact (congrArg (OrderIso.trans _) (OrderIso.refl_trans _)).trans (OrderIso.trans_refl _)

open Classical in
/-- **Covering through a double restriction.** If sub-index-sets `C t ⊆ B t` satisfy the covering
axiom for the restriction `𝒜.restrict B hB`, then their images in `Abar t` satisfy it for `𝒜`. -/
theorem Covers.of_restrict {C : ∀ t, Set (B t)} (hC : (𝒜.restrict B hB).Covers C) :
    𝒜.Covers fun t ↦ Subtype.val '' C t := fun t s ↦ by
  have h := hC.iUnion_footprint_eq_univ t s
  rw [atlas_restrict] at h
  simp only [footprint_relabel, Finset.map_map] at h
  refine (𝒜.atlas t s).iUnion_footprint_map_eq_univ_of_range_subset ?_ h
  rintro _ ⟨a, rfl⟩
  -- `a`, read as an index over `s` for `B`, has its index in `C`
  have hx := (Stratum.atlasIndex.range_restrict (B := C) s.val).subset (mem_range_self a)
  refine ⟨⟨_, _, mem_image_of_mem _ hx⟩, Stratum.atlasIndex.ext ?_ ?_⟩ <;>
    rw [Function.Embedding.trans_apply]
  · rw [Stratum.atlasIndex.place_restrict, Stratum.atlasIndex.place_restrict,
      Stratum.atlasIndex.place_mk, Stratum.atlasIndex.place_def]
  · exact (Stratum.atlasIndex.snd_restrict_heq ..).trans
      (Stratum.atlasIndex.snd_restrict_heq ..).symm

/-! #### Restricting to all indices, and restricting twice -/

variable (𝒜) in
open Classical in
/-- The atlas of the restriction of `𝒜` to all of its indices, over a stratum `s`, is that of `𝒜`:
its index set `Stratum.atlasIndex (fun T ↦ univ) s` is identified with that of `𝒜` by
`Equiv.Set.univ` at each place, and once relabelled back along this equivalence, the
stratification is isomorphic to `𝒜.strat t s`. It is `Iso.relabelSymm` of the isomorphism
`relabelCongrIso` of the relabellings along the two equal embeddings of index sets
(`Stratum.atlasIndex.restrict_univ`). -/
noncomputable def restrictUnivStratIso (t : Triple D.P) (s : D.strata t) :
    (((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t s).relabel
      (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
        Equiv.Set.univ (𝒜.Abar x.val.triple)).symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
        (Equiv.symm _).surjective)).Iso (𝒜.strat t s) :=
  CellLikeStratification.Iso.relabelSymm _ <| (𝒜.strat t s).relabelCongrIso _
    (Stratum.atlasIndex.restrict_univ 𝒜.Abar s.val)
    (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _))

open Classical CellLikeStratification in
/-- The isomorphism of atlases of `restrictUnivStratIso`: the relabelling along the inverse of the
equivalence of index sets of `relabelCongrIso`, followed by `relabelRelabelSymmIso`. -/
@[simp]
theorem restrictUnivStratIso_toIso (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrictUnivStratIso t s).toIso =
      (((𝒜.strat t s).relabelCongrIso _ (Stratum.atlasIndex.restrict_univ 𝒜.Abar s.val)
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            (Equiv.surjective _))).toIso.relabelCore _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Equiv.symm _).surjective)).trans
        ((𝒜.atlas t s).toCore.relabelRelabelSymmIso
          (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
            Equiv.Set.univ (𝒜.Abar x.val.triple))) :=
  Iso.relabelSymm_toIso ..

open Classical CellLikeStratification in
/-- The order isomorphism of `restrictUnivStratIso` is the identity of the strata below `s`. -/
@[simp]
theorem restrictUnivStratIso_orderIso (t : Triple D.P) (s : D.strata t) :
    (𝒜.restrictUnivStratIso t s).orderIso = OrderIso.refl _ := by
  rw [restrictUnivStratIso, Iso.relabelSymm_orderIso, relabelCongrIso_orderIso]

open Classical CellLikeStratification in
/-- **The restriction to all indices is compatible with the face isomorphisms.** For a face map
`h` and a stratum `s`, the second compatibility of `𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ`,
relabelled back along the equivalence of index sets and composed with `restrictUnivStratIso` at
`s.face h` (through `relabelRelabelCongrIso`, along the face inclusions of index sets, which
commute with these equivalences by `Stratum.atlasIndex.faceInclusion_trans_restrict`), is the
transport of `restrictUnivStratIso` at `s` followed by the second compatibility of `𝒜`. It is
`Iso.relabelSymm_square`, the index sets of the restriction being identified with those of `𝒜` by
`Stratum.atlasIndex.restrict_univ`. -/
theorem isoFace_restrictUnivStratIso {t t' : Triple D.P} {n : ℕ} (h : t.IsFace n t')
    (s : D.strata t') :
    (((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t' s).transportRelabelIso _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
        (D.faceHomeomorph h s) (D.boundary_eq_preimage_faceHomeomorph h s)).trans
      ((((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).isoFace h s).relabel
        (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
          Equiv.Set.univ (𝒜.Abar x.val.triple)).symm.toEmbedding
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)).trans
      ((((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t
          ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).relabelRelabelCongrIso _ _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
          ((𝒜.restrictUnivStratIso t _).symm.toIso.iUnion_footprint_eq_univ
            (𝒜.iUnion_footprint_faceInclusion h s))
          (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
            (Stratum.atlasIndex.restrict_univ 𝒜.Abar s.val ▸
              Stratum.atlasIndex.restrict_univ 𝒜.Abar (s.val.face h) ▸
              Stratum.atlasIndex.faceInclusion_trans_restrict h s.val))).trans
        ((𝒜.restrictUnivStratIso t _).relabel (Stratum.atlasIndex.faceInclusion 𝒜.Abar h s.val)
          _))) =
    ((𝒜.restrictUnivStratIso t' s).transport (D.faceHomeomorph h s)
        (D.boundary_eq_preimage_faceHomeomorph h s)
        (D.boundary_eq_preimage_faceHomeomorph h s)).trans (𝒜.isoFace h s) :=
  Iso.relabelSymm_square (𝒜.isoFace h s) (hf := Stratum.atlasIndex.restrict_univ 𝒜.Abar s.val)
    (hf₂ := Stratum.atlasIndex.restrict_univ 𝒜.Abar (s.val.face h))
    (hsq := Stratum.atlasIndex.faceInclusion_trans_restrict h s.val) ..

open Classical CellLikeStratification in
/-- **The restriction to all indices is compatible with the product isomorphisms.** For a product
map `h` and strata `s₁`, `s₂`, the third compatibility of
`𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ`, relabelled back along the equivalences of index sets
of the two factors and composed on its source with `relabelProdIso` and `transportRelabelIso`, and
on its target with `restrictUnivStratIso` at the product stratum (through
`relabelRelabelCongrIso`, along the product inclusions of index sets, which commute with these
equivalences by `Stratum.atlasIndex.prodInclusion_trans_restrict`), is the transport of the
product of `restrictUnivStratIso` at `s₁` and at `s₂` followed by the third compatibility of `𝒜`.
It is `Iso.prod_relabelSymm_square`, the index sets of the restriction being identified with those
of `𝒜` by `Stratum.atlasIndex.restrict_univ`. -/
theorem isoProd_restrictUnivStratIso {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂)
    (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    ((relabelProdIso _ _ ((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t₁ s₁)
        ((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t₂ s₂)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm
          (Equiv.sigmaCongrRight fun x : s₁.val.placesAbove ↦
            Equiv.Set.univ (𝒜.Abar x.val.triple))).surjective)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm
          (Equiv.sigmaCongrRight fun x : s₂.val.placesAbove ↦
            Equiv.Set.univ (𝒜.Abar x.val.triple))).surjective)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))).symm
        |>.transport (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)
          (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans
      (((((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t₁ s₁).prod
          ((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t₂ s₂)).transportRelabelIso _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))
          (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans
      ((((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).isoProd h s₁ s₂).relabel _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))).trans
      ((((𝒜.restrict (fun _ ↦ univ) 𝒜.covers_univ).strat t
          (FlowModule.strataProdMk h s₁ s₂)).relabelRelabelCongrIso _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
          ((𝒜.restrictUnivStratIso t (FlowModule.strataProdMk h s₁ s₂)).symm.toIso
            |>.iUnion_footprint_eq_univ (𝒜.iUnion_footprint_prodInclusion h s₁ s₂))
          (by
            have hsq := Stratum.atlasIndex.prodInclusion_trans_restrict (B := fun _ ↦ univ)
              (Abar := 𝒜.Abar) h s₁.val s₂.val
            rw [Stratum.atlasIndex.restrict_univ, Stratum.atlasIndex.restrict_univ,
              Stratum.atlasIndex.restrict_univ] at hsq
            exact Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
              (e := Equiv.sumCongr _ _) hsq)).trans
        ((𝒜.restrictUnivStratIso t (FlowModule.strataProdMk h s₁ s₂)).relabel
          (Stratum.atlasIndex.prodInclusion 𝒜.Abar h s₁.val s₂.val) _)))) =
    (((𝒜.restrictUnivStratIso t₁ s₁).prod (𝒜.restrictUnivStratIso t₂ s₂)).transport
        (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)
        (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans (𝒜.isoProd h s₁ s₂) := by
  rw [isoProd_restrict, isoProdRelabel_def]
  exact Iso.prod_relabelSymm_square (𝒜.isoProd h s₁ s₂)
    (hf₁ := Stratum.atlasIndex.restrict_univ 𝒜.Abar s₁.val)
    (hf₂ := Stratum.atlasIndex.restrict_univ 𝒜.Abar s₂.val)
    (hf := Stratum.atlasIndex.restrict_univ 𝒜.Abar (Stratum.prod h s₁.val s₂.val))
    (hsq := Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val) ..

/-- The classical decidable equality of a set `S` of indices of a restriction `𝒜.restrict B hB` at
a triple `T`, such as the sub-index-sets `C T` of `(𝒜.restrict B hB).restrict C hC`: that of
`decidableEqSubIndex` for the restriction. Instance search does not find `decidableEqSubIndex`
there, as it sees the index sets `(𝒜.restrict B hB).Abar T` only through their definition `B T`,
so this is a scoped instance of its own, of high priority. -/
noncomputable abbrev decidableEqRestrictSubIndex {T : Triple D.P} (S : Set (B T)) :
    DecidableEq S :=
  fun a b ↦ Classical.propDecidable (a = b)

attribute [scoped instance high] decidableEqRestrictSubIndex

open Classical in
/-- The atlas of a restriction of a restriction, over a stratum `s`, is that of one restriction:
for sub-index-sets `C t ⊆ B t` satisfying the covering axiom for `𝒜.restrict B hB`, the index
set of `(𝒜.restrict B hB).restrict C hC` over `s` is identified with that of
`𝒜.restrict (fun t ↦ Subtype.val '' C t)` by `Equiv.Set.image` at each place, and once relabelled
back along this equivalence, the stratification is isomorphic to that of the single restriction.
It is `relabelRelabelRelabelSymmIso` along the commuting square of embeddings of index sets
`Stratum.atlasIndex.restrict_trans_restrict`. -/
noncomputable def restrictRestrictStratIso {C : ∀ t, Set (B t)} (hC : (𝒜.restrict B hB).Covers C)
    (t : Triple D.P) (s : D.strata t) :
    ((((𝒜.restrict B hB).restrict C hC).strat t s).relabel
      (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
        Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)).Iso
      ((𝒜.restrict (fun t ↦ Subtype.val '' C t) (hB.of_restrict hC)).strat t s) :=
  (𝒜.strat t s).relabelRelabelRelabelSymmIso _ _ _
    (Stratum.atlasIndex.restrict_trans_restrict C s.val)

open Classical CellLikeStratification in
/-- The isomorphism of atlases of `restrictRestrictStratIso`: the relabelling along the inverse of
the equivalence of index sets of `relabelRelabelCongrIso`, followed by `relabelRelabelSymmIso`. -/
@[simp]
theorem restrictRestrictStratIso_toIso {C : ∀ t, Set (B t)} (hC : (𝒜.restrict B hB).Covers C)
    (t : Triple D.P) (s : D.strata t) :
    (restrictRestrictStratIso hB hC t s).toIso =
      (((𝒜.strat t s).relabelRelabelCongrIso _ _ _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _))
          (Stratum.atlasIndex.restrict_trans_restrict C s.val)).toIso.relabelCore _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Equiv.symm _).surjective)).trans
        (((𝒜.restrict (fun t ↦ Subtype.val '' C t) (hB.of_restrict hC)).atlas t s).toCore
          |>.relabelRelabelSymmIso (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
            Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective)) :=
  relabelRelabelRelabelSymmIso_toIso ..

open Classical CellLikeStratification in
/-- The order isomorphism of `restrictRestrictStratIso` is the identity of the strata below `s`. -/
@[simp]
theorem restrictRestrictStratIso_orderIso {C : ∀ t, Set (B t)}
    (hC : (𝒜.restrict B hB).Covers C) (t : Triple D.P) (s : D.strata t) :
    (restrictRestrictStratIso hB hC t s).orderIso = OrderIso.refl _ := by
  rw [restrictRestrictStratIso, relabelRelabelRelabelSymmIso_orderIso]

open Classical CellLikeStratification in
/-- **The double restriction is compatible with the face isomorphisms.** For sub-index-sets
`C t ⊆ B t` satisfying the covering axiom for `𝒜.restrict B hB`, a face map `h` and a stratum `s`,
the second compatibility of `(𝒜.restrict B hB).restrict C hC`, relabelled back along the
equivalence of index sets and composed with `restrictRestrictStratIso` at `s.face h` (through
`relabelRelabelCongrIso`, along the face inclusions of index sets, which commute with these
equivalences by `Stratum.atlasIndex.faceInclusion_trans_restrict`), is the transport of
`restrictRestrictStratIso` at `s` followed by the second compatibility of
`𝒜.restrict (fun t ↦ Subtype.val '' C t)`. It is `Iso.relabelRelabelSymm_square`, the index sets
being identified by `Stratum.atlasIndex.restrict_trans_restrict`. -/
theorem isoFace_restrictRestrictStratIso {C : ∀ t, Set (B t)} (hC : (𝒜.restrict B hB).Covers C)
    {t t' : Triple D.P} {n : ℕ} (h : t.IsFace n t') (s : D.strata t') :
    ((((𝒜.restrict B hB).restrict C hC).strat t' s).transportRelabelIso _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
        (D.faceHomeomorph h s) (D.boundary_eq_preimage_faceHomeomorph h s)).trans
      (((((𝒜.restrict B hB).restrict C hC).isoFace h s).relabel
        (Equiv.sigmaCongrRight fun x : s.val.placesAbove ↦
          Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).symm.toEmbedding
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)).trans
      (((((𝒜.restrict B hB).restrict C hC).strat t
          ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).relabelRelabelCongrIso _ _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
          ((restrictRestrictStratIso hB hC t _).symm.toIso.iUnion_footprint_eq_univ
            ((𝒜.restrict (fun t ↦ Subtype.val '' C t)
              (hB.of_restrict hC)).iUnion_footprint_faceInclusion h s))
          (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
            (Function.Embedding.trans_equiv_eq_equiv_trans
              (Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
              (Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
              (Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
              (Stratum.atlasIndex.restrict_trans_restrict C s.val)
              (Stratum.atlasIndex.restrict_trans_restrict C (s.val.face h))))).trans
        ((restrictRestrictStratIso hB hC t _).relabel
          (Stratum.atlasIndex.faceInclusion (fun T ↦ Subtype.val '' C T) h s.val) _))) =
    ((restrictRestrictStratIso hB hC t' s).transport (D.faceHomeomorph h s)
        (D.boundary_eq_preimage_faceHomeomorph h s)
        (D.boundary_eq_preimage_faceHomeomorph h s)).trans
      ((𝒜.restrict (fun t ↦ Subtype.val '' C t) (hB.of_restrict hC)).isoFace h s) :=
  Iso.relabelRelabelSymm_square (𝒜.isoFace h s)
    (hsq := Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
    (hsq₂ := Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
    (hsq₃ := Stratum.atlasIndex.faceInclusion_trans_restrict h s.val)
    (hr := Stratum.atlasIndex.restrict_trans_restrict C s.val)
    (hr₂ := Stratum.atlasIndex.restrict_trans_restrict C (s.val.face h)) ..

open Classical CellLikeStratification in
/-- **The double restriction is compatible with the product isomorphisms.** For sub-index-sets
`C t ⊆ B t` satisfying the covering axiom for `𝒜.restrict B hB`, a product map `h` and strata
`s₁`, `s₂`, the third compatibility of `(𝒜.restrict B hB).restrict C hC`, relabelled back along
the equivalences of index sets of the two factors and composed on its source with
`relabelProdIso` and `transportRelabelIso`, and on its target with `restrictRestrictStratIso` at
the product stratum (through `relabelRelabelCongrIso`, along the product inclusions of index
sets, which commute with these equivalences by `Stratum.atlasIndex.prodInclusion_trans_restrict`),
is the transport of the product of `restrictRestrictStratIso` at `s₁` and at `s₂` followed by the
third compatibility of `𝒜.restrict (fun t ↦ Subtype.val '' C t)`. It is
`Iso.prod_relabelRelabelSymm_square`, the index sets being identified by
`Stratum.atlasIndex.restrict_trans_restrict`. -/
theorem isoProd_restrictRestrictStratIso {C : ∀ t, Set (B t)} (hC : (𝒜.restrict B hB).Covers C)
    {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    ((relabelProdIso _ _ (((𝒜.restrict B hB).restrict C hC).strat t₁ s₁)
        (((𝒜.restrict B hB).restrict C hC).strat t₂ s₂)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm
          (Equiv.sigmaCongrRight fun x : s₁.val.placesAbove ↦
            Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective)).surjective)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm
          (Equiv.sigmaCongrRight fun x : s₂.val.placesAbove ↦
            Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective)).surjective)
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))).symm
        |>.transport (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)
          (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans
      ((((((𝒜.restrict B hB).restrict C hC).strat t₁ s₁).prod
          (((𝒜.restrict B hB).restrict C hC).strat t₂ s₂)).transportRelabelIso _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))
          (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans
      (((((𝒜.restrict B hB).restrict C hC).isoProd h s₁ s₂).relabel _
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
          (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))).trans
      (((((𝒜.restrict B hB).restrict C hC).strat t
          (FlowModule.strataProdMk h s₁ s₂)).relabelRelabelCongrIso _
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            (Sum.map_surjective.2 ⟨(Equiv.symm _).surjective, (Equiv.symm _).surjective⟩))
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.symm _).surjective)
          ((restrictRestrictStratIso hB hC t (FlowModule.strataProdMk h s₁ s₂)).symm.toIso
            |>.iUnion_footprint_eq_univ ((𝒜.restrict (fun t ↦ Subtype.val '' C t)
              (hB.of_restrict hC)).iUnion_footprint_prodInclusion h s₁ s₂))
          (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm (e := Equiv.sumCongr _ _)
            (Function.Embedding.trans_equiv_eq_equiv_trans
              (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
              (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
              (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
              (by
                ext (a | b) <;>
                [simpa using DFunLike.congr_fun
                  (Stratum.atlasIndex.restrict_trans_restrict C s₁.val) a;
                 simpa using DFunLike.congr_fun
                  (Stratum.atlasIndex.restrict_trans_restrict C s₂.val) b])
              (Stratum.atlasIndex.restrict_trans_restrict C
                (Stratum.prod h s₁.val s₂.val))))).trans
        ((restrictRestrictStratIso hB hC t (FlowModule.strataProdMk h s₁ s₂)).relabel
          (Stratum.atlasIndex.prodInclusion (fun T ↦ Subtype.val '' C T) h s₁.val s₂.val) _)))) =
    (((restrictRestrictStratIso hB hC t₁ s₁).prod (restrictRestrictStratIso hB hC t₂ s₂)).transport
        (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)
        (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans
      ((𝒜.restrict (fun t ↦ Subtype.val '' C t) (hB.of_restrict hC)).isoProd h s₁ s₂) := by
  rw [isoProd_restrict, isoProdRelabel_def, isoProd_restrict, isoProdRelabel_def,
    isoProd_restrict, isoProdRelabel_def]
  exact Iso.prod_relabelRelabelSymm_square (𝒜.isoProd h s₁ s₂)
    (hsq := Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
    (hsq₂ := Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
    (hsq₃ := Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val)
    (hr₁ := Stratum.atlasIndex.restrict_trans_restrict C s₁.val)
    (hr₂ := Stratum.atlasIndex.restrict_trans_restrict C s₂.val)
    (hr := Stratum.atlasIndex.restrict_trans_restrict C (Stratum.prod h s₁.val s₂.val)) ..

end restrict

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
