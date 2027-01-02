/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Data.Finset.Image
public import SymplecticGeometry.LinearAlgebra.Pi
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.Subatlas
import all TauCeti.Topology.ImplicitAtlas.Subatlas
public import SymplecticGeometry.Algebra.Group.Pi.Finset
import SymplecticGeometry.Data.Finset.Preimage
import SymplecticGeometry.Topology.Homeomorph.Cast
import SymplecticGeometry.Data.Finset.Preimage
import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas.FromTauCeti
import TauCeti.Topology.Homeomorph.SetCongr
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Relabelling and subatlases of implicit atlases with boundary

Let `𝒜` be an implicit atlas with boundary indexed by `A`, and `f : A' ↪ A` an embedding of
index types such that the regular footprints `V_(f I)`, for finite `I ⊆ A'`, cover `X`. The
*relabelling* `TauCeti.ImplicitAtlasWithBoundary.relabel 𝒜 f hf` is the atlas with boundary
indexed by `A'` with group `Γ_(f α)`, obstruction space `E_(f α)` and Kuranishi map `s_(f α)` at
`α ∈ A'`, thickening `X_(f I)`, boundary `∂X_(f I)` and footprint maps `ψ_(f I)(f J)`, on the
same space `X` with the same boundary `∂X`. Its local product models at `I ⊆ J` are those of `𝒜`
at `f I ⊆ f J`. The *subatlas* `TauCeti.ImplicitAtlasWithBoundary.restrict 𝒜 S hS` on a set
`S ⊆ A` of indices is the relabelling along the inclusion `S ↪ A` [Pardon2016, §5.2].

Tau Ceti relabels only implicit atlases without boundary (`TauCeti.ImplicitAtlas.relabel` and
`TauCeti.ImplicitAtlas.restrict`). An atlas with boundary extends `TauCeti.ImplicitAtlas.Core`
and not `TauCeti.ImplicitAtlas`, so the relabelling is built here in two steps:

* `TauCeti.ImplicitAtlas.Core.relabel` relabels the data and axioms other than the local product
  models. For an implicit atlas it is the core of Tau Ceti's relabelling
  (`TauCeti.ImplicitAtlas.toCore_relabel`).
* `TauCeti.ImplicitAtlasWithBoundary.relabel` adds the boundaries `∂X_(f I)` and checks the
  boundary axioms and the local product models at `f I ⊆ f J`. For an atlas without boundary it
  is Tau Ceti's relabelling, viewed as an atlas with empty boundary
  (`TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary_relabel`).

The construction of `TauCeti.ImplicitAtlas.Core.relabel` and of the product models follows Tau
Ceti's `TauCeti.ImplicitAtlas.relabel`, field by field: the footprint map is `ψ_(f I)(f J)`
composed with the identification of the equal zero sets
(`TauCeti.ImplicitAtlas.kuranishiZeroSet_relabelKuranishi`), and the coordinates of `E_(J \ I)`
are reordered along `J \ I ≃ f J \ f I`. Where Tau Ceti's proof writes out how a quotient map onto
the image and the condition of triviality on `I` pass through these identifications, this file
uses Mathlib's `Homeomorph.isStrictMap_comp_iff` and the library's
`MulEquiv.restrict₂_piFinsetMap_eq_one_iff`. The subatlas and its covering hypothesis
(`TauCeti.ImplicitAtlas.Core.iUnion_footprint_map_subtype_eq_univ`) follow Tau Ceti's
`TauCeti.ImplicitAtlas.restrict`, and the API of the subatlas follows Tau Ceti's API of
`restrict`. That covering hypothesis and
`TauCeti.ImplicitAtlas.Core.iUnion_footprint_map_of_surjective`, used below, are both cases of
`TauCeti.ImplicitAtlas.Core.iUnion_footprint_map_eq_univ`: for an embedding `f : A' ↪ A`, if the
footprints `V_I` with `(I : Set A) ⊆ Set.range f` cover `X`, then so do the footprints
`V_(f I)` for finite `I ⊆ A'`. Tau Ceti's module does not expose the definition of
`TauCeti.ImplicitAtlas.relabel`, which this file imports with `import all` to prove
`TauCeti.ImplicitAtlas.toCore_relabel` by unfolding it.

An isomorphism of cores `𝒜 ≅ 𝒜'` induces an isomorphism of their relabellings,
`TauCeti.ImplicitAtlas.Core.Iso.relabelCore`. Tau Ceti states this only for implicit atlases
without boundary, as `TauCeti.ImplicitAtlas.Core.Iso.relabel`; the definition here, its simp
lemmas and its laws for `refl`, `symm` and `trans` adapt those of
`TauCeti.ImplicitAtlas.Core.Iso.relabel` to cores, with the same proofs.

The thickenings of a core at equal finite sets of indices are identified by `Homeomorph.cast`,
which carries its Kuranishi maps and regular loci at one set to those at the other
(`Homeomorph.apply_mk_cast`, `Homeomorph.cast_mem_iff`), and its footprint maps too
(`TauCeti.ImplicitAtlas.Core.footprintMap_cast`). The last adapts to cores the `private` lemma
`footprintMap_cast` of Tau Ceti's `TauCeti/Topology/ImplicitAtlas/Subatlas.lean`.

Relabelling a core along the identity, and along `f` and then `g`, gives a core isomorphic to
`𝒜` and to the relabelling along `g.trans f` (`TauCeti.ImplicitAtlas.Core.relabelReflIso`,
`TauCeti.ImplicitAtlas.Core.relabelRelabelIso`), the thickenings at equal sets of indices being
identified by `Homeomorph.cast`. Tau Ceti states these only for implicit atlases, as
`TauCeti.ImplicitAtlas.relabelReflIso` and `TauCeti.ImplicitAtlas.relabelRelabelIso`; the
definitions here adapt those to cores with the same proofs. Tau Ceti's `private` lemma
`TauCeti.ImplicitAtlas.cast_act`, which does not involve the atlas, is copied in
`SymplecticGeometry.Topology.ImplicitAtlas.Subatlas.FromTauCeti`.

Their maps of isotropy groups and of obstruction spaces are identities, from `Γ_((refl A) α)` to
`Γ_α` and from `Γ_(f (g α))` to `Γ_((g.trans f) α)`. These indices agree only after unfolding
`Function.Embedding.refl` and `Function.Embedding.trans`, so a rewrite by the statement that these
maps are `MulEquiv.refl` (`TauCeti.ImplicitAtlas.Core.relabelReflIso_groupEquiv`) leaves a term
on which `MulEquiv.trans_apply` and `MulEquiv.refl_apply` no longer match. The lemmas
`TauCeti.ImplicitAtlas.Core.relabelReflIso_groupEquiv_apply`,
`TauCeti.ImplicitAtlas.Core.relabelRelabelIso_groupEquiv_apply` and their analogues instead
send `x` to `cast h x`, for `h` the equality of indices given by `Function.Embedding.refl_apply`
or `Function.Embedding.trans_apply`; this term has the type that the terms around it expect, so
`simp only` with these lemmas removes the identity factors from composites. Those for
`relabelReflIso` are simp lemmas. Those for `relabelRelabelIso` are not: `simp` rewrites
`(g.trans f) α` to `f (g α)` in the type of their left sides, so it would never use them.

For an equivalence `e : A' ≃ A` of index types, relabelling a core along `e` and then back along
`e.symm` gives a core isomorphic to `𝒜` (`TauCeti.ImplicitAtlas.Core.relabelRelabelSymmIso`). It is
built from the three isomorphisms above; the covering hypotheses of both relabellings hold since
`e` and `e.symm` are onto (`TauCeti.ImplicitAtlas.Core.iUnion_footprint_map_of_surjective`). Tau
Ceti has no relabelling along an equivalence.

The boundary atlas of the relabelling is the relabelling of the boundary atlas, up to the
isomorphism `TauCeti.ImplicitAtlasWithBoundary.boundaryAtlasRelabelIso`, whose pieces are
identities. The two cores agree by definition, but an equality between them cannot be stated in
this module: their types differ in their actions, `restrictAct` after `relabelAct` in one and the
reverse in the other, which agree only after unfolding Tau Ceti's definitions of these actions,
and Tau Ceti does not expose them to statements.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.relabel`: the relabelling of the core of an implicit atlas. Its
  definition is exposed, so that other files see that relabelling commutes with transport by
  definition.
* `TauCeti.ImplicitAtlas.Core.Iso.relabelCore`: the isomorphism of relabelled cores induced by an
  isomorphism of cores.
* `TauCeti.ImplicitAtlas.Core.relabelReflIso`, `TauCeti.ImplicitAtlas.Core.relabelRelabelIso`:
  relabelling a core along the identity and along a composite, up to isomorphism.
* `TauCeti.ImplicitAtlas.Core.relabelCongrIso`: relabellings of a core along equal embeddings
  are isomorphic.
* `TauCeti.ImplicitAtlas.Core.relabelRelabelSymmIso`: relabelling a core along an equivalence of
  index types and back, up to isomorphism.
* `TauCeti.ImplicitAtlasWithBoundary.relabel`: the relabelling of an implicit atlas with boundary.
* `TauCeti.ImplicitAtlasWithBoundary.restrict`: the subatlas on a set of indices.
* `TauCeti.ImplicitAtlasWithBoundary.boundaryAtlasRelabelIso`: the boundary atlas of the
  relabelling is isomorphic to the relabelling of the boundary atlas.

## Main results

* `TauCeti.ImplicitAtlas.toCore_relabel`,
  `TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary_relabel`: agreement with Tau Ceti's
  relabelling.
* `TauCeti.ImplicitAtlasWithBoundary.footprint_relabel`,
  `TauCeti.ImplicitAtlasWithBoundary.footprint_restrict`: the footprints of a relabelled atlas
  and of a subatlas are those of `𝒜`.
* `TauCeti.ImplicitAtlas.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabelKuranishi`: the extra
  obstruction `s_(J ∖ I)` of relabelled Kuranishi maps is `s_(f J ∖ f I)` with its coordinates
  relabelled along `J ∖ I ≃ f J ∖ f I`.
* `TauCeti.ImplicitAtlas.piCongrLeft_symm_kuranishiSdiff_relabelKuranishi`: the same, with the
  coordinates read through `Finset.sdiffMapEquiv`, as the local product models of the relabelling
  read them.
* `TauCeti.ImplicitAtlas.Core.transport_relabel`, `TauCeti.ImplicitAtlas.transport_relabel`,
  `TauCeti.ImplicitAtlasWithBoundary.transport_relabel`: relabelling commutes with transport along
  a homeomorphism of the base, by definition. The footprints `V_(f I)` of the transport cover the
  new base (`TauCeti.ImplicitAtlas.Core.iUnion_footprint_transport_map`,
  `TauCeti.ImplicitAtlasWithBoundary.iUnion_footprint_transport_map`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.2.1 and §5.2.
-/

public section

open Set Topology
open Finset hiding range

namespace TauCeti

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X]

namespace ImplicitAtlas.Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The **relabelling** of the core of an implicit atlas along an embedding `f : A' ↪ A` of index
types, when the regular footprints `V_(f I)` cover `X`. At `α ∈ A'` and finite `I ⊆ J ⊆ A'` its
group, obstruction space and Kuranishi map are `Γ_(f α)`, `E_(f α)` and `s_(f α)`, and its
thickening, regular locus and footprint map are `X_(f I)`, `X_(f I)^reg` and `ψ_(f I)(f J)`. -/
@[expose] noncomputable def relabel (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    ImplicitAtlas.Core (fun α ↦ Γ (f α)) (fun α ↦ E (f α)) (fun α ↦ ρ (f α))
      (fun I ↦ T (I.map f)) (relabelAct f act) X where
  baseHomeomorph := 𝒜.baseHomeomorph
  kuranishi := relabelKuranishi f 𝒜.kuranishi
  continuous_kuranishi I α := by
    rw [show relabelKuranishi f 𝒜.kuranishi I α = _ from
      funext (relabelKuranishi_apply f 𝒜.kuranishi I α)]
    exact 𝒜.continuous_kuranishi _ _
  kuranishi_act I α g x := by
    rw [relabelKuranishi_apply, relabelKuranishi_apply, relabelAct_apply, 𝒜.kuranishi_act,
      MulEquiv.piFinsetMap_apply_mk]
  regLocus I := 𝒜.regLocus (I.map f)
  isOpen_regLocus I := 𝒜.isOpen_regLocus _
  act_mem_regLocus I g x hx := by
    rw [relabelAct_apply]
    exact 𝒜.act_mem_regLocus _ _ x hx
  footprintMap I J h := 𝒜.footprintMap (map_subset_map.2 h) ∘
    Homeomorph.setCongr (kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J)
  continuous_footprintMap _ _ h :=
    (𝒜.continuous_footprintMap _).comp (Homeomorph.setCongr _).continuous
  footprintMap_act I J h g x hx := by
    simp only [Function.comp_apply, relabelAct_apply]
    exact (𝒜.footprintMap_act (map_subset_map.2 h) _ ⟨x.val, _⟩ _).trans
      (congrArg (fun γ ↦ act (I.map f) γ _) (MulEquiv.restrict₂_piFinsetMap Γ f h g))
  footprintMap_self I x := 𝒜.footprintMap_self _ x
  footprintMap_footprintMap I J K hIJ hJK x hx hx' :=
    𝒜.footprintMap_footprintMap (map_subset_map.2 hIJ) (map_subset_map.2 hJK) ⟨x.val, _⟩ _ _
  kuranishi_footprintMap I J h x α := by
    rw [relabelKuranishi_apply, relabelKuranishi_apply]
    exact 𝒜.kuranishi_footprintMap (map_subset_map.2 h) ⟨x.val, _⟩
      ⟨f α, mem_map_of_mem f α.property⟩
  isOpen_range_footprintMap I J h := by
    rw [(Homeomorph.setCongr _).surjective.range_comp]
    exact 𝒜.isOpen_range_footprintMap _
  range_footprintMap_inter I J₁ J₂ h₁ h₂ := by
    simp only [(Homeomorph.setCongr _).surjective.range_comp]
    rw [𝒜.range_footprintMap_inter]
    exact 𝒜.range_footprintMap_eq_of_eq _ _ (map_union J₁ J₂).symm
  footprintMap_mem_range_iff I J K hIJ hJK x := by
    simp only [(Homeomorph.setCongr _).surjective.range_comp]
    exact 𝒜.footprintMap_mem_range_iff (map_subset_map.2 hIJ) (map_subset_map.2 hJK) ⟨x.val, _⟩
  isQuotientMap_footprintMap I J h :=
    -- `ψ_IJ` is `ψ_(f I)(f J)` after a homeomorphism, so it is strict as `ψ_(f I)(f J)` is.
    (Homeomorph.setCongr _).isStrictMap_comp_iff.2 (𝒜.isQuotientMap_footprintMap _)
  footprintMap_eq_footprintMap_iff I J h x y := by
    let Φ := MulEquiv.piFinsetMap Γ f J
    refine (𝒜.footprintMap_eq_footprintMap_iff (map_subset_map.2 h) ⟨x.val, _⟩ ⟨y.val, _⟩).trans
      ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨Φ.symm g, ?_, ?_⟩, fun ⟨g, hg, hgx⟩ ↦ ⟨Φ g, ?_, ?_⟩⟩
    · rwa [← MulEquiv.restrict₂_piFinsetMap_eq_one_iff, MulEquiv.apply_symm_apply]
    · simpa [Φ, relabelAct_apply] using hgx
    · exact (MulEquiv.restrict₂_piFinsetMap_eq_one_iff Γ f h g).2 hg
    · rwa [relabelAct_apply] at hgx
  mem_regLocus_of_footprintMap_mem I J h x hx :=
    𝒜.mem_regLocus_of_footprintMap_mem (map_subset_map.2 h) ⟨x.val, _⟩ hx
  eq_one_of_act_eq I J h x hx g hg hgx :=
    (MulEquiv.piFinsetMap Γ f J).map_eq_one_iff.1 <|
      𝒜.eq_one_of_act_eq (map_subset_map.2 h) ⟨x.val, _⟩ hx _
        ((MulEquiv.restrict₂_piFinsetMap_eq_one_iff Γ f h g).2 hg)
        (by rwa [relabelAct_apply] at hgx)
  exists_footprintMap_eq y := by
    obtain ⟨I, hI⟩ := mem_iUnion.1 (hf.ge (mem_univ y))
    obtain ⟨x, hx, hxy⟩ := 𝒜.mem_footprint.1 hI
    exact ⟨I, ⟨x.val, (kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi ∅ I).symm ▸ x.property⟩,
      hx, hxy⟩

variable (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The base identification of the relabelled core is that of `𝒜`. -/
@[simp]
theorem baseHomeomorph_relabel : (𝒜.relabel f hf).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The Kuranishi maps of the relabelled core are `s_(f α) : X_(f J) → E_(f α)`. -/
@[simp]
theorem kuranishi_relabel : (𝒜.relabel f hf).kuranishi = relabelKuranishi f 𝒜.kuranishi :=
  (rfl)

/-- The regular loci of the relabelled core are `X_(f I)^reg`. -/
@[simp]
theorem regLocus_relabel (I : Finset A') : (𝒜.relabel f hf).regLocus I = 𝒜.regLocus (I.map f) :=
  (rfl)

/-- The zero sets of the relabelled core are those of `𝒜`: `Z_IJ = Z_(f I)(f J)`. -/
theorem kuranishiZeroSet_relabel (I J : Finset A') :
    kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
        (𝒜.relabel f hf).kuranishi I J =
      kuranishiZeroSet 𝒜.kuranishi (I.map f) (J.map f) := by
  rw [kuranishi_relabel]
  exact kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J

/-- The footprint maps of the relabelled core are those of `𝒜`: `ψ_IJ = ψ_(f I)(f J)`. -/
theorem footprintMap_relabel {I J : Finset A'} (h : I ⊆ J)
    (x : kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
      (𝒜.relabel f hf).kuranishi I J) :
    (𝒜.relabel f hf).footprintMap h x =
      𝒜.footprintMap (map_subset_map.2 h) ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩
          :=
  (rfl)

/-- The footprints of the relabelled core are those of `𝒜`: `V_I = V_(f I)`. -/
@[simp]
theorem footprint_relabel (I : Finset A') :
    (𝒜.relabel f hf).footprint I = 𝒜.footprint (I.map f) := by
  ext y
  simp only [mem_footprint]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf ∅ I ▸ x.property⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, (𝒜.kuranishiZeroSet_relabel f hf ∅ I).symm ▸ x.property⟩, hx, rfl⟩

omit [DecidableEq A'] in
/-- If the regular footprints `V_I` with `I` inside the range of the embedding `f : A' ↪ A` cover
`X`, then so do the footprints `V_(f I)` of the finite sets of indices `I` of `A'`: each such `I`
is the image under `f` of its preimage. -/
theorem iUnion_footprint_map_eq_univ
    (h : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ range f), 𝒜.footprint I = univ) :
    ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ :=
  eq_univ_of_forall fun y ↦ by
    obtain ⟨I, hIS, hy⟩ := mem_iUnion₂.1 (h.ge (mem_univ y))
    exact mem_iUnion.2 ⟨I.preimage f f.injective.injOn, by rwa [map_preimage_of_subset_range hIS]⟩

omit [DecidableEq A'] in
/-- If the regular footprints `V_I` with `I ⊆ S` cover `X`, then so do the footprints of the
finite sets of indices of `S`, mapped into `A`. -/
theorem iUnion_footprint_map_subtype_eq_univ {S : Set A}
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    ⋃ I : Finset S, 𝒜.footprint (I.map (.subtype (· ∈ S))) = univ :=
  𝒜.iUnion_footprint_map_eq_univ _ (by simpa using hS)

omit [DecidableEq A'] in
variable {f} in
/-- If the regular footprints `V_(f I)`, for finite `I ⊆ A'`, cover `X`, and every index in the
range of `f` is in the range of `g : A'' ↪ A`, then the footprints `V_(g J)`, for finite
`J ⊆ A''`, cover `X` too: each `f I` lies in the range of `g`, so this is a case of
`iUnion_footprint_map_eq_univ`. -/
theorem iUnion_footprint_map_eq_univ_of_range_subset {A'' : Type*} {g : A'' ↪ A}
    (hfg : range f ⊆ range g) (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    ⋃ J : Finset A'', 𝒜.footprint (J.map g) = univ :=
  𝒜.iUnion_footprint_map_eq_univ g <| eq_univ_of_forall fun y ↦ by
    obtain ⟨I, hy⟩ := mem_iUnion.1 (hf.ge (mem_univ y))
    exact mem_iUnion₂.2 ⟨I.map f, by rw [coe_map]; exact (image_subset_range _ _).trans hfg, hy⟩

omit [DecidableEq A'] in
/-- The regular footprints `V_(f I)` cover `X` when the embedding `f : A' ↪ A` is onto, since
every finite set of indices of `A` is then the image of one of `A'`. -/
theorem iUnion_footprint_map_of_surjective (hsurj : Function.Surjective f) :
    ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ :=
  𝒜.iUnion_footprint_map_eq_univ f (by simpa [hsurj.range_eq] using 𝒜.iUnion_footprint)

section Transport

variable {X' : Type*} [TopologicalSpace X'] (e : X ≃ₜ X')

omit [DecidableEq A'] in
include hf in
/-- The regular footprints `V_(f I)` of the transport along `e : X ≃ₜ X'` cover `X'` when those
of `𝒜` cover `X`, being their images under `e`. -/
theorem iUnion_footprint_transport_map :
    ⋃ I : Finset A', (𝒜.transport e).footprint (I.map f) = univ := by
  simp only [footprint_transport, ← image_iUnion, hf, image_univ, EquivLike.range_eq_univ]

/-- **Relabelling commutes with transport.** Relabelling the core along `f : A' ↪ A` and then
transporting it along `e : X ≃ₜ X'` gives the same core as transporting it along `e` and then
relabelling it along `f`. -/
theorem transport_relabel :
    (𝒜.relabel f hf).transport e =
      (𝒜.transport e).relabel f (𝒜.iUnion_footprint_transport_map f hf e) :=
  (rfl)

end Transport

section Iso

variable {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {Γ'' : A → Type*} [∀ α, Group (Γ'' α)] [∀ α, Finite (Γ'' α)]
  {E'' : A → Type*} [∀ α, NormedAddCommGroup (E'' α)] [∀ α, NormedSpace ℝ (E'' α)]
  [∀ α, FiniteDimensional ℝ (E'' α)] {ρ'' : ∀ α, Representation ℝ (Γ'' α) (E'' α)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ'' α) →* (T'' I ≃ₜ T'' I)}
  {𝒜} {𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ'' E'' ρ'' T'' act'' X}

/-- **Relabelling of cores is functorial in isomorphisms**: an isomorphism `Φ : 𝒜 ≅ 𝒜'` of cores
induces an isomorphism of the relabelled cores along `f`, with the pieces `σ_(f α)`, `L_(f α)`
and `Φ_(f I)`. -/
noncomputable def Iso.relabelCore (Φ : 𝒜.Iso 𝒜') :
    (𝒜.relabel f hf).Iso (𝒜'.relabel f (Φ.iUnion_footprint_eq_univ hf)) where
  groupEquiv α := Φ.groupEquiv (f α)
  obstructionEquiv α := Φ.obstructionEquiv (f α)
  obstructionEquiv_rep α := Φ.obstructionEquiv_rep (f α)
  thickeningHomeomorph I := Φ.thickeningHomeomorph (I.map f)
  thickeningHomeomorph_act I g x := by
    simp only [relabelAct_apply]
    rw [Φ.thickeningHomeomorph_act]
    congr 2
    ext ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    -- `⟨f a, hb⟩` is `⟨f a, mem_map_of_mem f ha⟩`, by proof irrelevance.
    exact congrArg (Φ.groupEquiv (f a)) (MulEquiv.piFinsetMap_apply_mk Γ f I g ⟨a, ha⟩) |>.trans
      (MulEquiv.piFinsetMap_apply_mk Γ' f I (fun α ↦ Φ.groupEquiv (f α) (g α)) ⟨a, ha⟩).symm
  -- `∅.map f` is `∅` by definition, so `Φ_(∅.map f)` is `Φ_∅`.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel, baseHomeomorph_relabel]
    exact Φ.baseHomeomorph_thickeningHomeomorph x
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, kuranishi_relabel, relabelKuranishi_apply, relabelKuranishi_apply]
    exact Φ.kuranishi_thickeningHomeomorph (I.map f) ⟨f α, mem_map_of_mem f α.property⟩ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel, regLocus_relabel]
    exact Φ.thickeningHomeomorph_mem_regLocus_iff (I.map f) x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel, footprintMap_relabel]
    exact Φ.footprintMap_thickeningHomeomorph (map_subset_map.2 h)
      ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩
      (𝒜'.kuranishiZeroSet_relabel f _ I J ▸ hx)

/-- Equal isomorphisms `Φ = Ψ` have equal relabellings. The type of `Φ.relabelCore f hf` depends
on `Φ` through a proof that the footprints cover `X`, so `simp` does not rewrite `Φ` inside it by
itself; this congruence lemma lets it do so, as the two types agree by proof irrelevance. -/
@[congr]
theorem Iso.relabelCore_congr {Φ Ψ : 𝒜.Iso 𝒜'} (h : Φ = Ψ) :
    Φ.relabelCore f hf = Ψ.relabelCore f hf := by
  subst h
  rfl

@[simp]
theorem Iso.relabelCore_groupEquiv (Φ : 𝒜.Iso 𝒜') (α : A') :
    (Φ.relabelCore f hf).groupEquiv α = Φ.groupEquiv (f α) :=
  (rfl)

@[simp]
theorem Iso.relabelCore_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (α : A') :
    (Φ.relabelCore f hf).obstructionEquiv α = Φ.obstructionEquiv (f α) :=
  (rfl)

@[simp]
theorem Iso.relabelCore_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (I : Finset A') :
    (Φ.relabelCore f hf).thickeningHomeomorph I = Φ.thickeningHomeomorph (I.map f) :=
  (rfl)

@[simp]
theorem Iso.relabelCore_refl : (Iso.refl 𝒜).relabelCore f hf = Iso.refl _ := by
  ext <;> simp

@[simp]
theorem Iso.relabelCore_symm (Φ : 𝒜.Iso 𝒜') :
    (Φ.relabelCore f hf).symm = Φ.symm.relabelCore f (Φ.iUnion_footprint_eq_univ hf) := by
  ext <;> simp

@[simp]
theorem Iso.relabelCore_trans (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') :
    (Φ.trans Ψ).relabelCore f hf =
      (Φ.relabelCore f hf).trans (Ψ.relabelCore f (Φ.iUnion_footprint_eq_univ hf)) := by
  ext <;> simp

end Iso

section Cast

/-! ### Thickenings at equal sets of indices

A relabelled core has thickenings at finite sets of indices such as `I.map (.refl A)` or
`(I.map g).map f`, which are equal to others, but not by definition; `Homeomorph.cast` identifies
the thickenings at equal finite sets of indices, and carries the data of `𝒜` at one to its data
at the other. -/

/-- The identifications `X_I ≃ₜ X_I'` and `X_J ≃ₜ X_J'` intertwine the footprint maps of `𝒜`. -/
theorem footprintMap_cast {I I' J J' : Finset A} (hI : I = I') (hJ : J = J') (h : I ⊆ J)
    (h' : I' ⊆ J') (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : Homeomorph.cast T hJ x ∈ kuranishiZeroSet 𝒜.kuranishi I' J') :
    𝒜.footprintMap h' ⟨Homeomorph.cast T hJ x, hx⟩ = Homeomorph.cast T hI (𝒜.footprintMap h x) := by
  subst hI hJ
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

end Cast

section RelabelIso

/-! ### Relabelling along the identity and along a composite -/

/-- **Relabelling along the identity** changes a core only up to isomorphism: the thickening
`X_(I.map (.refl A))` is identified with `X_I` by `Homeomorph.cast`, and the groups and
obstruction spaces are the same. -/
noncomputable def relabelReflIso :
    (𝒜.relabel (.refl A) (by simpa only [map_refl] using 𝒜.iUnion_footprint)).Iso 𝒜 where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph I := Homeomorph.cast T (map_refl (s := I))
  thickeningHomeomorph_act I g x := by
    refine ImplicitAtlas.cast_act _ _ _ (fun a _ ha' ↦ ?_) x
    exact MulEquiv.piFinsetMap_apply_mk Γ (.refl A) I g ⟨a, ha'⟩
  -- `∅.map (.refl A)` is `∅` by definition, so `Φ_∅` is `Homeomorph.cast T rfl`, the identity.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel]
    exact congrArg (fun e : T ∅ ≃ₜ T ∅ ↦ 𝒜.baseHomeomorph (e x)) (Homeomorph.cast_refl T _)
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, relabelKuranishi_apply]
    exact Homeomorph.apply_mk_cast T 𝒜.kuranishi _ α _ _ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel]
    exact Homeomorph.cast_mem_iff T 𝒜.regLocus _ x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel]
    exact 𝒜.footprintMap_cast _ _ _ h ⟨x.val, _⟩ hx

theorem relabelReflIso_groupEquiv (α : A) : 𝒜.relabelReflIso.groupEquiv α = MulEquiv.refl _ :=
  (rfl)

/-- The isomorphism of isotropy groups at `α` of `relabelReflIso` sends `x` to itself, read in
`Γ α` by a cast along `(Function.Embedding.refl A) α = α`. -/
@[simp]
theorem relabelReflIso_groupEquiv_apply (α : A) (x : Γ ((Function.Embedding.refl A) α)) :
    𝒜.relabelReflIso.groupEquiv α x =
      cast (congrArg Γ (Function.Embedding.refl_apply A α)) x :=
  (rfl)

@[simp]
theorem relabelReflIso_groupEquiv_symm_apply (α : A) (x : Γ α) :
    (𝒜.relabelReflIso.groupEquiv α).symm x =
      cast (congrArg Γ (Function.Embedding.refl_apply A α)).symm x :=
  (rfl)

theorem relabelReflIso_obstructionEquiv (α : A) :
    𝒜.relabelReflIso.obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

/-- The isomorphism of obstruction spaces at `α` of `relabelReflIso` sends `x` to itself, read
in `E α` by a cast along `(Function.Embedding.refl A) α = α`. -/
@[simp]
theorem relabelReflIso_obstructionEquiv_apply (α : A) (x : E ((Function.Embedding.refl A) α)) :
    𝒜.relabelReflIso.obstructionEquiv α x =
      cast (congrArg E (Function.Embedding.refl_apply A α)) x :=
  (rfl)

@[simp]
theorem relabelReflIso_obstructionEquiv_symm_apply (α : A) (x : E α) :
    (𝒜.relabelReflIso.obstructionEquiv α).symm x =
      cast (congrArg E (Function.Embedding.refl_apply A α)).symm x :=
  (rfl)

@[simp]
theorem relabelReflIso_thickeningHomeomorph (I : Finset A) :
    𝒜.relabelReflIso.thickeningHomeomorph I = Homeomorph.cast T (map_refl (s := I)) :=
  (rfl)

variable {A'' : Type*} [DecidableEq A''] (g : A'' ↪ A')

/-- **Relabellings of cores compose**: relabelling along `f` and then along `g` is relabelling
along the composite `g.trans f`, up to the identifications
`X_((I.map g).map f) ≃ₜ X_(I.map (g.trans f))` of `Homeomorph.cast`, the groups and obstruction
spaces being the same. -/
noncomputable def relabelRelabelIso (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ) :
    ((𝒜.relabel f hf).relabel g hg).Iso
      (𝒜.relabel (g.trans f) (by simpa only [footprint_relabel, map_map] using hg)) where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph I := Homeomorph.cast T (map_map g f I)
  thickeningHomeomorph_act I k x := by
    refine ImplicitAtlas.cast_act _ _ _ (fun b hb hb' ↦ ?_) x
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb'
    -- The coordinates at `f (g a) = (g.trans f) a` on both sides are `k ⟨a, ha⟩`.
    exact (MulEquiv.piFinsetMap_apply_mk Γ f (I.map g) _ ⟨g a, mem_map_of_mem g ha⟩).trans
      ((MulEquiv.piFinsetMap_apply_mk (fun α ↦ Γ (f α)) g I k ⟨a, ha⟩).trans
        (MulEquiv.piFinsetMap_apply_mk Γ (g.trans f) I k ⟨a, ha⟩).symm)
  -- `(∅.map g).map f` and `∅.map (g.trans f)` are both `∅` by definition, so `Φ_∅` is
  -- `Homeomorph.cast T rfl`, the identity.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel, baseHomeomorph_relabel, baseHomeomorph_relabel]
    exact congrArg (fun e : T ∅ ≃ₜ T ∅ ↦ 𝒜.baseHomeomorph (e x)) (Homeomorph.cast_refl T _)
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, kuranishi_relabel, kuranishi_relabel, relabelKuranishi_apply,
      relabelKuranishi_apply, relabelKuranishi_apply]
    exact Homeomorph.apply_mk_cast T 𝒜.kuranishi _ _ _ _ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel, regLocus_relabel, regLocus_relabel]
    exact Homeomorph.cast_mem_iff T 𝒜.regLocus _ x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel, footprintMap_relabel, footprintMap_relabel]
    exact 𝒜.footprintMap_cast _ _ _ _
      ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf (I.map g) (J.map g) ▸
        (𝒜.relabel f hf).kuranishiZeroSet_relabel g hg I J ▸ x.property⟩
      (𝒜.kuranishiZeroSet_relabel (g.trans f) _ I J ▸ hx)

variable (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ)

theorem relabelRelabelIso_groupEquiv (α : A'') :
    (𝒜.relabelRelabelIso f g hf hg).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

/-- The isomorphism of isotropy groups at `α` of `relabelRelabelIso` sends `x` to itself, read
in `Γ ((g.trans f) α)` by a cast along `f (g α) = (g.trans f) α`. It is not a simp lemma, since
`simp` rewrites `(g.trans f) α` to `f (g α)` in the type of its left side; use it with
`simp only`. -/
theorem relabelRelabelIso_groupEquiv_apply (α : A'') (x : Γ (f (g α))) :
    (𝒜.relabelRelabelIso f g hf hg).groupEquiv α x =
      cast (congrArg Γ (Function.Embedding.trans_apply g f α)).symm x :=
  (rfl)

theorem relabelRelabelIso_groupEquiv_symm_apply (α : A'') (x : Γ ((g.trans f) α)) :
    ((𝒜.relabelRelabelIso f g hf hg).groupEquiv α).symm x =
      cast (congrArg Γ (Function.Embedding.trans_apply g f α)) x :=
  (rfl)

theorem relabelRelabelIso_obstructionEquiv (α : A'') :
    (𝒜.relabelRelabelIso f g hf hg).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

/-- The isomorphism of obstruction spaces at `α` of `relabelRelabelIso` sends `x` to itself,
read in `E ((g.trans f) α)` by a cast along `f (g α) = (g.trans f) α`. It is not a simp lemma, for
the reason given at `relabelRelabelIso_groupEquiv_apply`. -/
theorem relabelRelabelIso_obstructionEquiv_apply (α : A'') (x : E (f (g α))) :
    (𝒜.relabelRelabelIso f g hf hg).obstructionEquiv α x =
      cast (congrArg E (Function.Embedding.trans_apply g f α)).symm x :=
  (rfl)

theorem relabelRelabelIso_obstructionEquiv_symm_apply (α : A'') (x : E ((g.trans f) α)) :
    ((𝒜.relabelRelabelIso f g hf hg).obstructionEquiv α).symm x =
      cast (congrArg E (Function.Embedding.trans_apply g f α)) x :=
  (rfl)

@[simp]
theorem relabelRelabelIso_thickeningHomeomorph (I : Finset A'') :
    (𝒜.relabelRelabelIso f g hf hg).thickeningHomeomorph I = Homeomorph.cast T (map_map g f I) :=
  (rfl)

variable {f} in
/-- **Relabellings of cores along equal embeddings** are isomorphic: for `f = f'`, the
isomorphism is the identity once `f'` is replaced by `f`, and its thickening homeomorphisms are
the identifications `X_(I.map f) ≃ₜ X_(I.map f')` of `Homeomorph.cast`
(`relabelCongrIso_thickeningHomeomorph`). -/
noncomputable def relabelCongrIso {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) :
    (𝒜.relabel f hf).Iso (𝒜.relabel f' hf') := by
  subst h
  exact Iso.refl _

variable {f} in
@[simp]
theorem relabelCongrIso_thickeningHomeomorph {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) (I : Finset A') :
    (𝒜.relabelCongrIso hf h hf').thickeningHomeomorph I =
      Homeomorph.cast T (congrArg (I.map ·) h) := by
  subst h
  rw [Homeomorph.cast_refl (X := T)]
  exact Iso.refl_thickeningHomeomorph _ I

variable {f} in
/-- The isomorphisms of isotropy groups of `relabelCongrIso` are the identifications
`Γ_(f α) ≃* Γ_(f' α)` of `MulEquiv.cast`. -/
@[simp]
theorem relabelCongrIso_groupEquiv {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) (α : A') :
    (𝒜.relabelCongrIso hf h hf').groupEquiv α =
      MulEquiv.cast (M := Γ) (congrArg (fun g : A' ↪ A ↦ g α) h) := by
  subst h
  ext x
  exact (DFunLike.congr_fun (Iso.refl_groupEquiv (𝒜.relabel f hf) α) x).trans (by simp)

variable {f} in
/-- The isomorphisms of obstruction spaces of `relabelCongrIso` are the identifications
`E_(f α) ≃ₗ[ℝ] E_(f' α)` of `LinearEquiv.cast`. -/
@[simp]
theorem relabelCongrIso_obstructionEquiv {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) (α : A') :
    (𝒜.relabelCongrIso hf h hf').obstructionEquiv α =
      LinearEquiv.cast (R := ℝ) (M := E) (congrArg (fun g : A' ↪ A ↦ g α) h) := by
  subst h
  ext x
  exact (LinearEquiv.congr_fun (Iso.refl_obstructionEquiv (𝒜.relabel f hf) α) x).trans (by simp)

variable (e : A' ≃ A)

/-- **Relabelling along an equivalence and back** changes a core only up to isomorphism: for
`e : A' ≃ A`, relabelling along `e` and then along `e.symm` gives a core indexed by `A` again,
whose thickening `X_((I.map e.symm).map e)` is identified with `X_I` by `Homeomorph.cast`
(`relabelRelabelSymmIso_thickeningHomeomorph`). It is `relabelRelabelIso`, followed by
`relabelCongrIso` along `e.symm.trans e = .refl A` and by `relabelReflIso`. -/
noncomputable def relabelRelabelSymmIso :
    ((𝒜.relabel e.toEmbedding (𝒜.iUnion_footprint_map_of_surjective _ e.surjective)).relabel
      e.symm.toEmbedding
        (iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).Iso 𝒜 :=
  (𝒜.relabelRelabelIso _ _ _ _).trans <|
    (𝒜.relabelCongrIso _ (Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding e) _).trans
      𝒜.relabelReflIso

/-- `relabelRelabelSymmIso` is `relabelRelabelIso`, then `relabelCongrIso`, then
`relabelReflIso`. -/
theorem relabelRelabelSymmIso_def :
    𝒜.relabelRelabelSymmIso e =
      (𝒜.relabelRelabelIso e.toEmbedding e.symm.toEmbedding
          (𝒜.iUnion_footprint_map_of_surjective _ e.surjective)
          (iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).trans
        ((𝒜.relabelCongrIso _ (Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding e)
          (by simpa only [map_refl] using 𝒜.iUnion_footprint)).trans 𝒜.relabelReflIso) :=
  (rfl)

@[simp]
theorem relabelRelabelSymmIso_thickeningHomeomorph (I : Finset A) :
    (𝒜.relabelRelabelSymmIso e).thickeningHomeomorph I =
      Homeomorph.cast T (e.finset_map_map_symm I) := by
  rw [relabelRelabelSymmIso_def, Iso.trans_thickeningHomeomorph, Iso.trans_thickeningHomeomorph,
    relabelRelabelIso_thickeningHomeomorph, relabelCongrIso_thickeningHomeomorph,
    relabelReflIso_thickeningHomeomorph, Homeomorph.cast_trans, Homeomorph.cast_trans]

end RelabelIso

end ImplicitAtlas.Core

/-- For finite `I, J ⊆ A'`, the extra obstruction `s_(J ∖ I)` of the relabelled Kuranishi maps
`TauCeti.ImplicitAtlas.relabelKuranishi f s`, with values in `∏_(α ∈ J ∖ I) E_(f α)`, is the extra
obstruction `s_(f J ∖ f I)` of `s`, read through the relabelling of coordinates
`LinearEquiv.piFinsetMap` followed by the identification `(J ∖ I).map f = f J ∖ f I`
(`Finset.map_sdiff`). -/
theorem ImplicitAtlas.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabelKuranishi
    (R : Type*) [Semiring R] {E : A → Type*} [∀ α, AddCommMonoid (E α)] [∀ α, Module R (E α)]
    {T : Finset A → Type*} (s : ∀ (J : Finset A) (α : J), T J → E α) (I J : Finset A')
    (y : T (J.map f)) :
    LinearEquiv.piFinsetCongr R E (map_sdiff J I)
        (LinearEquiv.piFinsetMap R E f (J \ I)
          (kuranishiSdiff (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
            (relabelKuranishi f s) I J y)) =
      kuranishiSdiff s (I.map f) (J.map f) y := by
  funext ⟨β, hβ⟩
  have hβ' : β ∈ (J \ I).map f := by rwa [map_sdiff]
  obtain ⟨α, hα, rfl⟩ := mem_map.1 hβ'
  rw [LinearEquiv.piFinsetCongr_apply]
  refine (LinearEquiv.piFinsetMap_apply_mk R E f (J \ I) _ hα hβ').trans ?_
  rw [kuranishiSdiff_apply, kuranishiSdiff_apply, relabelKuranishi_apply]

/-- For finite `I, J ⊆ A'`, the extra obstruction `s_(J ∖ I)` of the relabelled Kuranishi maps
`TauCeti.ImplicitAtlas.relabelKuranishi f s` is the extra obstruction `s_(f J ∖ f I)` of `s`, read
at `f α` for `α ∈ J ∖ I` through the bijection `Finset.sdiffMapEquiv f I J : J ∖ I ≃ f J ∖ f I`. -/
theorem ImplicitAtlas.piCongrLeft_symm_kuranishiSdiff_relabelKuranishi {E : A → Type*}
    [∀ α, TopologicalSpace (E α)] {T : Finset A → Type*} (s : ∀ (J : Finset A) (α : J), T J → E α)
    (I J : Finset A') (y : T (J.map f)) :
    (Homeomorph.piCongrLeft (Y := fun α : ↥(J.map f \ I.map f) ↦ E α)
        (sdiffMapEquiv f I J)).symm (kuranishiSdiff s (I.map f) (J.map f) y) =
      kuranishiSdiff (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
        (relabelKuranishi f s) I J y := by
  funext α
  rw [Homeomorph.piCongrLeft_symm_apply, kuranishiSdiff_apply, relabelKuranishi_apply]
  simp only [kuranishiSdiff_apply]
  -- The two sides live in `E ↑(sdiffMapEquiv f I J α)` and `E (f α)`, which agree only by the
  -- definition of `Finset.sdiffMapEquiv`, so `Finset.coe_sdiffMapEquiv_apply` cannot rewrite
  -- the index here.
  rfl

/-- The core of Tau Ceti's relabelling of an implicit atlas is the relabelling of its core. -/
theorem ImplicitAtlas.toCore_relabel {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (𝒜.relabel f hf).toCore = 𝒜.toCore.relabel f hf :=
  (rfl)

/-- **Relabelling commutes with transport.** Relabelling an implicit atlas along `f : A' ↪ A`
and then transporting it along `e : X ≃ₜ X'` gives the same atlas as transporting it along `e`
and then relabelling it along `f`. -/
theorem ImplicitAtlas.transport_relabel {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) {X' : Type*} [TopologicalSpace X']
    (e : X ≃ₜ X') :
    (𝒜.relabel f hf).transport e =
      (𝒜.transport e).relabel f (𝒜.toCore.iUnion_footprint_transport_map f hf e) :=
  ImplicitAtlas.toCore_injective (rfl)

namespace ImplicitAtlasWithBoundary

variable {bd : Set X} {d : ℤ} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The **relabelling** of an implicit atlas with boundary along an embedding `f : A' ↪ A` of
index types, when the regular footprints `V_(f I)` cover `X`: the relabelled core
`TauCeti.ImplicitAtlas.Core.relabel`, with boundaries `∂X_(f I)`, on the same space `X` with the
same boundary `∂X`. Its local product models at `I ⊆ J` are those of `𝒜` at `f I ⊆ f J`.

Its core is `𝒜.toCore.relabel f hf` by definition (`toCore_relabel`), and the definition is
`implicit_reducible`, so that this holds also when implicit arguments are compared: `simp` can then
rewrite an isomorphism of the cores of relabelled atlases by one of relabelled cores. -/
@[expose, implicit_reducible]
noncomputable def relabel (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    ImplicitAtlasWithBoundary (fun α ↦ Γ (f α)) (fun α ↦ E (f α)) (fun α ↦ ρ (f α))
      (fun I ↦ T (I.map f)) (ImplicitAtlas.relabelAct f act) X bd d where
  toCore := 𝒜.toCore.relabel f hf
  boundary I := 𝒜.boundary (I.map f)
  isClosed_boundary I := 𝒜.isClosed_boundary _
  act_mem_boundary I g x hx := by
    rw [ImplicitAtlas.relabelAct_apply]
    exact 𝒜.act_mem_boundary _ _ x hx
  boundary_empty := by
    rw [ImplicitAtlas.Core.baseHomeomorph_relabel]
    exact 𝒜.boundary_empty
  footprintMap_mem_boundary_iff I J h x := by
    rw [ImplicitAtlas.Core.footprintMap_relabel]
    exact 𝒜.footprintMap_mem_boundary_iff (map_subset_map.2 h) _
  exists_openPartialHomeomorph I J h x hx := by
    let Ψ := Homeomorph.piCongrLeft (Y := fun α : ↥(J.map f \ I.map f) ↦ E α)
      (sdiffMapEquiv f I J)
    rcases 𝒜.exists_openPartialHomeomorph (map_subset_map.2 h) ⟨x.val, _⟩ hx with
      ⟨n, hn, e, hxe, hbd, he⟩ | ⟨n, hn, e, hxe, hbd, he⟩
    · exact Or.inl ⟨n, by rw [hn, sum_map], e.transHomeomorph ((Homeomorph.refl _).prodCongr
        Ψ.symm), hxe, hbd, fun y hy ↦ (congrArg Ψ.symm (he y hy)).trans
          (ImplicitAtlas.piCongrLeft_symm_kuranishiSdiff_relabelKuranishi f _ I J y)⟩
    · exact Or.inr ⟨n, by rw [hn, sum_map], e.transHomeomorph ((Homeomorph.refl _).prodCongr
        Ψ.symm), hxe, hbd, fun y hy ↦ (congrArg Ψ.symm (he y hy)).trans
          (ImplicitAtlas.piCongrLeft_symm_kuranishiSdiff_relabelKuranishi f _ I J y)⟩

variable (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The core of the relabelling is the relabelling of the core. -/
theorem toCore_relabel : (𝒜.relabel f hf).toCore = 𝒜.toCore.relabel f hf :=
  (rfl)

/-- The base identification of the relabelled atlas is that of `𝒜`. -/
@[simp]
theorem baseHomeomorph_relabel : (𝒜.relabel f hf).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The Kuranishi maps of the relabelled atlas are `s_(f α) : X_(f J) → E_(f α)`. -/
@[simp]
theorem kuranishi_relabel :
    (𝒜.relabel f hf).kuranishi = ImplicitAtlas.relabelKuranishi f 𝒜.kuranishi :=
  (rfl)

/-- The regular loci of the relabelled atlas are `X_(f I)^reg`. -/
@[simp]
theorem regLocus_relabel (I : Finset A') : (𝒜.relabel f hf).regLocus I = 𝒜.regLocus (I.map f) :=
  (rfl)

/-- The zero sets of the relabelled atlas are those of `𝒜`: `Z_IJ = Z_(f I)(f J)`. -/
theorem kuranishiZeroSet_relabel (I J : Finset A') :
    kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
        (𝒜.relabel f hf).kuranishi I J =
      kuranishiZeroSet 𝒜.kuranishi (I.map f) (J.map f) := by
  rw [kuranishi_relabel]
  exact ImplicitAtlas.kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J

/-- The footprint maps of the relabelled atlas are those of `𝒜`: `ψ_IJ = ψ_(f I)(f J)`. -/
theorem footprintMap_relabel {I J : Finset A'} (h : I ⊆ J)
    (x : kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
      (𝒜.relabel f hf).kuranishi I J) :
    (𝒜.relabel f hf).footprintMap h x =
      𝒜.footprintMap (map_subset_map.2 h)
        ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩ :=
  (rfl)

/-- The boundaries of the relabelled atlas are `∂X_(f I)`. -/
@[simp]
theorem boundary_relabel (I : Finset A') : (𝒜.relabel f hf).boundary I = 𝒜.boundary (I.map f) :=
  (rfl)

/-- The footprints of the relabelled atlas are those of `𝒜`: `V_I = V_(f I)`. -/
@[simp]
theorem footprint_relabel (I : Finset A') :
    (𝒜.relabel f hf).footprint I = 𝒜.footprint (I.map f) := by
  rw [toCore_relabel, ImplicitAtlas.Core.footprint_relabel]

omit [DecidableEq A'] in
include hf in
/-- The regular footprints of the boundary atlas, indexed through `f`, cover `∂X` when those of
`𝒜` cover `X`. -/
theorem iUnion_footprint_boundaryAtlas_map :
    ⋃ I : Finset A', 𝒜.boundaryAtlas.footprint (I.map f) = univ := by
  simp only [footprint_boundaryAtlas, ← preimage_iUnion, hf, Set.preimage_univ]

section Transport

variable {X' : Type*} [TopologicalSpace X'] (e : X ≃ₜ X') {bd' : Set X'} (hbd : bd = e ⁻¹' bd')

omit [DecidableEq A'] in
include hf in
/-- The regular footprints `V_(f I)` of the transport along `e : X ≃ₜ X'` cover `X'` when those
of `𝒜` cover `X`, being their images under `e`. -/
theorem iUnion_footprint_transport_map :
    ⋃ I : Finset A', (𝒜.transport e hbd).footprint (I.map f) = univ := by
  rw [toCore_transport]
  exact 𝒜.toCore.iUnion_footprint_transport_map f hf e

/-- **Relabelling commutes with transport.** Relabelling the atlas along `f : A' ↪ A` and then
transporting it along `e : X ≃ₜ X'` gives the same atlas as transporting it along `e` and then
relabelling it along `f`. -/
theorem transport_relabel :
    (𝒜.relabel f hf).transport e hbd =
      (𝒜.transport e hbd).relabel f (𝒜.iUnion_footprint_transport_map f hf e hbd) :=
  (rfl)

end Transport

/-- **The boundary atlas of the relabelling is the relabelling of the boundary atlas**, up to the
isomorphism whose pieces are identities: both have thickenings `∂X_(f I)`, and the same Kuranishi
maps, regular loci and footprint maps. -/
noncomputable def boundaryAtlasRelabelIso :
    (𝒜.relabel f hf).boundaryAtlas.toCore.Iso
      (𝒜.boundaryAtlas.relabel f (𝒜.iUnion_footprint_boundaryAtlas_map f hf)).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph
    (fun I ↦ Homeomorph.setCongr (𝒜.boundary_relabel f hf I))
    (fun I g x ↦ by
      ext
      simp [ImplicitAtlas.relabelAct_apply])
    (fun x ↦ by
      ext
      rw [ImplicitAtlas.baseHomeomorph_relabel]
      exact (coe_baseHomeomorph_boundaryAtlas 𝒜 _).trans
        (coe_baseHomeomorph_boundaryAtlas (𝒜.relabel f hf) x).symm)
    (fun I α x ↦ by simp) (fun I x ↦ by simp)
    fun I J h x hx ↦ by
      ext
      simp [ImplicitAtlas.footprintMap_relabel, footprintMap_relabel]

/-- The pieces `Φ_I` of `boundaryAtlasRelabelIso` are the identity of `∂X_(f I)`. -/
@[simp]
theorem coe_boundaryAtlasRelabelIso_thickeningHomeomorph (I : Finset A')
    (x : (𝒜.relabel f hf).boundary I) :
    ((𝒜.boundaryAtlasRelabelIso f hf).thickeningHomeomorph I x : T (I.map f)) = x :=
  by simp [boundaryAtlasRelabelIso]

@[simp]
theorem boundaryAtlasRelabelIso_groupEquiv (α : A') :
    (𝒜.boundaryAtlasRelabelIso f hf).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

@[simp]
theorem boundaryAtlasRelabelIso_obstructionEquiv (α : A') :
    (𝒜.boundaryAtlasRelabelIso f hf).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

end ImplicitAtlasWithBoundary

/-- **Agreement with Tau Ceti's relabelling.** For an implicit atlas without boundary, Tau Ceti's
relabelling, viewed as an atlas with empty boundary, is the relabelling of the atlas with empty
boundary. -/
@[simp]
theorem ImplicitAtlas.toImplicitAtlasWithBoundary_relabel {d : ℤ}
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (𝒜.relabel f hf).toImplicitAtlasWithBoundary =
      𝒜.toImplicitAtlasWithBoundary.relabel f (by simpa using hf) := by
  refine ImplicitAtlasWithBoundary.ext ?_ fun I ↦ ?_
  · rw [ImplicitAtlasWithBoundary.toCore_relabel,
      (𝒜.relabel f hf).toCore_toImplicitAtlasWithBoundary, toCore_relabel]
    congr 1
    exact 𝒜.toCore_toImplicitAtlasWithBoundary.symm
  · simp

namespace ImplicitAtlasWithBoundary

variable {bd : Set X} {d : ℤ} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The **subatlas** of an implicit atlas with boundary on a set `S` of indices, when the regular
footprints `V_I` with `I ⊆ S` cover `X`: the relabelling along the inclusion `S ↪ A`. -/
@[expose] noncomputable def restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    ImplicitAtlasWithBoundary (fun α : S ↦ Γ α) (fun α : S ↦ E α) (fun α : S ↦ ρ α)
      (fun I ↦ T (I.map (.subtype (· ∈ S))))
      (ImplicitAtlas.relabelAct (.subtype (· ∈ S)) act) X bd d :=
  𝒜.relabel (.subtype (· ∈ S)) (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS)

/-- The subatlas on `S` is the relabelling of `𝒜` along the inclusion `S ↪ A`. -/
theorem restrict_eq_relabel (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ)
    (hS' : ⋃ I : Finset S, 𝒜.footprint (I.map (.subtype (· ∈ S))) = univ) :
    𝒜.restrict S hS = 𝒜.relabel (.subtype (· ∈ S)) hS' :=
  (rfl)

/-- The boundaries of the subatlas on `S` are those of `𝒜`. -/
@[simp]
theorem boundary_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (𝒜.restrict S hS).boundary I = 𝒜.boundary (I.map (.subtype (· ∈ S))) :=
  (rfl)

/-- The footprints of the subatlas on `S` are those of `𝒜`. -/
@[simp]
theorem footprint_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (𝒜.restrict S hS).footprint I = 𝒜.footprint (I.map (.subtype (· ∈ S))) :=
  footprint_relabel ..

/-- The core of the subatlas on `S` is the relabelling of the core along `S ↪ A`. -/
theorem toCore_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).toCore =
      𝒜.toCore.relabel (.subtype (· ∈ S)) (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS) :=
  (rfl)

/-- The base identification of the subatlas on `S` is that of `𝒜`. -/
@[simp]
theorem baseHomeomorph_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The Kuranishi maps of the subatlas on `S` are those of `𝒜` at the indices in `S`. -/
@[simp]
theorem kuranishi_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).kuranishi =
      ImplicitAtlas.relabelKuranishi (.subtype (· ∈ S)) 𝒜.kuranishi :=
  (rfl)

/-- The regular loci of the subatlas on `S` are those of `𝒜`. -/
@[simp]
theorem regLocus_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (𝒜.restrict S hS).regLocus I = 𝒜.regLocus (I.map (.subtype (· ∈ S))) :=
  (rfl)

/-- The zero sets of the subatlas on `S` are those of `𝒜`. -/
theorem kuranishiZeroSet_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I J : Finset S) :
    kuranishiZeroSet (T := fun J ↦ T (J.map (.subtype (· ∈ S)))) (E := fun α : S ↦ E α)
        (𝒜.restrict S hS).kuranishi I J =
      kuranishiZeroSet 𝒜.kuranishi (I.map (.subtype (· ∈ S))) (J.map (.subtype (· ∈ S))) :=
  kuranishiZeroSet_relabel ..

/-- The footprint maps of the subatlas on `S` are those of `𝒜`. -/
theorem footprintMap_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) {I J : Finset S}
    (h : I ⊆ J)
    (x : kuranishiZeroSet (T := fun J ↦ T (J.map (.subtype (· ∈ S)))) (E := fun α : S ↦ E α)
      (𝒜.restrict S hS).kuranishi I J) :
    (𝒜.restrict S hS).footprintMap h x =
      𝒜.footprintMap (map_subset_map.2 h) ⟨x.val, 𝒜.kuranishiZeroSet_restrict S hS I J ▸ x.property⟩
          :=
  (rfl)

end ImplicitAtlasWithBoundary

end TauCeti

end
