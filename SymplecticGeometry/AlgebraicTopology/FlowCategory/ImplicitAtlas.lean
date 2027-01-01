/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Map
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex
public import SymplecticGeometry.Order.Interval.Set.OrderIso
public import SymplecticGeometry.Topology.Homeomorph.Subtype.RestrictPreimage
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.CastDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Comap
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.CastDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.TopStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.TopStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.TopStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Transport
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Prod
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Relabel
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
public import SymplecticGeometry.Topology.Stratification.CornerChart
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iso
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic

/-!
# Implicit atlases on a flow category diagram

An implicit atlas on a flow category diagram `D` [Pardon2016, Definition 7.2.4] gives an index
set `Abar t` to every triple `t`, and, for every triple `t` and every stratum `s` of `D` at `t`, a
cell-like stratified implicit atlas with boundary on the closed stratum `X t ^≤ s`, whose
index set `Stratum.atlasIndex Abar s` collects the index sets of the factors of the strata above
`s`. These atlases are related by three compatibilities: for a larger stratum, for a face map and
for a product map, the smaller atlas is the subatlas of the larger one on the smaller index set.

## Main definitions

* `SymplecticGeometry.Stratum.atlasDim s`: the dimension `gr q - gr p + n - 1 - codim s` of the
  atlas over a stratum `s` of a triple `(σ, p, q)` of dimension `n`, with its behaviour under
  faces (`Stratum.atlasDim_face`), products (`Stratum.atlasDim_prod`) and `Stratum.map`
  (`Stratum.atlasDim_map`).
* `FlowCategoryDiagram.ImplicitAtlas D k`: an implicit atlas on `D`, with orientation data over
  the commutative ring `k`. For every triple `t` and stratum `s` of `D` it has an atlas
  `atlas t s` on `X t ^≤ s`, with boundary the points whose stratum is not `s`, of dimension
  `atlasDim s`, a cell-like stratification `strat t s` of it by the strata below `s` whose base
  stratification is that of `D` (`baseStratum_strat`), the corner charts of the local model
  (`isCornerChartedOn_regLocus`), orientation data `orientation t s` that agree with the model at
  the top stratum (`orientation_model`), and the three compatibilities `isoLE`, `isoFace` and
  `isoProd`, isomorphisms of cell-like stratified atlases.
* `FlowCategoryDiagram.ImplicitAtlas.empty`: the implicit atlas on the empty diagram.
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
  (`isoLE_restrict_orderIso`, `isoFace_restrict_orderIso`, `isoProd_restrict_orderIso`).
* `FlowCategoryDiagram.ImplicitAtlas.pullbackAtlas 𝒜 f s`, `pullbackStrat` and
  `pullbackOrientation`: for a map `f : Y ⟶ Z` and a stratum `s` of `D.pullback f`, the atlas, its
  cell-like stratification and its orientation data over `s`, those of `𝒜` over the image of `s`
  (`FlowModule.strataPullbackOrderIso`) relabelled along `FlowModule.strataPullbackAtlasIndexEquiv`,
  with their poset changed along `FlowModule.iicPullbackOrderIso` and moved to the closed stratum
  of `s` along `pullbackHomeomorph`. They satisfy the conditions of an implicit atlas on
  `D.pullback f` over each stratum (`baseStratum_pullbackStrat`,
  `isCornerChartedOn_regLocus_pullback`, `pullbackOrientation_model`).
* `FlowCategoryDiagram.ImplicitAtlas.restrictUnivStratIso`: over each stratum, the cell-like
  stratified atlas of the restriction of `𝒜` to all of its indices is isomorphic to that of `𝒜`;
  `FlowCategoryDiagram.ImplicitAtlas.restrictRestrictStratIso`: that of a restriction of a
  restriction is isomorphic to that of one restriction, to the images of the indices. The index
  sets differ by an equivalence, along which the left side is relabelled back; the order
  isomorphisms are the identity.

## Implementation notes

The three compatibilities are isomorphisms of cell-like stratified atlases
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso`), which compare atlases with the
same index type on the same space. On the side of the smaller atlas it is the atlas of the larger
index set relabelled along the inclusion of index sets (`atlasIndex.inclusion`,
`atlasIndex.faceInclusion`, `atlasIndex.prodInclusion`), which needs the regular footprints of the
smaller index set to cover the space (`iUnion_footprint_inclusion` and its neighbours). On the
other side it is, for a larger stratum `s'`, the restriction of the atlas of `s'` to the closed
stratum of `s` (`restrictCellLikeStratification`), and for a face and a product map, the atlas of
the face, or the product atlas (`CellLikeStratification.prod`); each is transported to the space
of the larger atlas along the homeomorphisms of closed strata `restrictHomeomorph`,
`FlowCategoryDiagram.faceHomeomorph` and `FlowCategoryDiagram.prodHomeomorph`.

The compatibilities of the restriction are those of `𝒜`, relabelled along
`Stratum.atlasIndex.restrict` (`CellLikeStratification.Iso.relabel`) and composed with the
isomorphisms that say that relabelling commutes with restriction to a closed stratum, with
transport and with products (`restrictCellLikeStratificationRelabelIso`, `transport_relabel`,
`relabelProdIso`), and that two successive relabellings are one (`relabelRelabelIso`), the
embeddings of index sets agreeing by `Stratum.atlasIndex.inclusion_trans_restrict` and its
neighbours. The covering axiom `Covers` asks for the footprints over every stratum; the
footprints that the three compatibilities relabel along then cover too
(`iUnion_footprint_restrict_inclusion` and its neighbours), as isomorphic atlases have the same
footprints. The index sets of the restriction carry the classical decidable equality that the
structure puts on index sets (`decidableEqSubIndex`, and `decidableEqRestrictSubIndex` for the
index sets of a restriction of a restriction). These are scoped instances: other files that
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

All the atlases of a triple and a stratum live in one universe `w`, with the coefficient ring of
the orientation data, as the orientation data
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation` ask; so does the diagram.
The isotropy groups, obstruction spaces and thickenings depend on the triple and the stratum, not
only on the index: the compatibilities identify those of the different atlases, as Pardon's
isomorphisms of atlases do.

The local model and the orientation data are the fields of Decision 6 of
`design/flow-category-diagrams.md`. Each thickening is charted, on its regular locus, by corners
`[0,∞)^G × ℝ^N` (`IsCornerChartedOn`), with one corner coordinate for each stratum that covers
the stratum of the point. The orientation data are asked to be those of the model at the top stratum
only: the line of the top stratum has a generator `b` such that, once `k ⊗ o_⊤` is identified
with `k` by `b` (`Module.Basis.baseChangeIsoSelf`), the isomorphism `normalIso I ⊤` of the top
stratum is the identification `regStratumIicOrientationIso` of the orientation sheaf of the closed
top stratum with that of the regular locus.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Set TauCeti TauCeti.ImplicitAtlasWithBoundary TensorProduct

universe w v u

namespace SymplecticGeometry

/-! ### The dimension of the atlas over a stratum -/

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t : Triple P}

/-- The dimension of the atlas over a stratum `s` of a triple `t = (σ, p, q)` of dimension `n`:
`gr q - gr p + n - 1 - codim s`. -/
def atlasDim (s : Stratum t) : ℤ := P.gr t.q - P.gr t.p + t.n - 1 - s.codim

lemma atlasDim_def (s : Stratum t) : s.atlasDim = P.gr t.q - P.gr t.p + t.n - 1 - s.codim :=
  (rfl)

/-- The face of a stratum along a face map has the same atlas dimension: the triple loses one
vertex and the stratum gains one codimension. -/
@[simp]
lemma atlasDim_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') :
    (s.face h).atlasDim = s.atlasDim := by
  have hn := h.n_eq
  obtain ⟨h₀, h₁, rfl⟩ := (Triple.isFace_iff ..).1 h
  rw [atlasDim_def, atlasDim_def, codim_face, Triple.gr_p_face, Triple.gr_q_face]
  push_cast
  omega

/-- The atlas dimension of a product of strata is the sum of those of the factors. -/
@[simp]
lemma atlasDim_prod {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prod h s₁ s₂).atlasDim = s₁.atlasDim + s₂.atlasDim := by
  have hn := h.n_eq
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := (Triple.isProd_iff ..).1 h
  rw [atlasDim_def, atlasDim_def, atlasDim_def, codim_prod, Triple.gr_p_prodLeft,
    Triple.gr_q_prodLeft, Triple.gr_p_prodRight, Triple.gr_q_prodRight]
  push_cast [← hn]
  ring

/-- The image of a stratum under `Stratum.map f` has the same atlas dimension: `Triple.map f`
keeps the dimension and the gradings of the generators, and `Stratum.map f` the codimension.
The equality is not definitional, since `Triple.map f` transports the generators. -/
@[simp]
lemma atlasDim_map {Y : SemiSSet.{u}} {f : Y ⟶ Z} {t : Triple (P.pullback f)} (s : Stratum t) :
    (s.map f).atlasDim = s.atlasDim := by
  simp [atlasDim_def]

end Stratum

/-! ### The atlas dimension along the strata of a pullback -/

namespace FlowModule

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] {f : Y ⟶ Z} {W : FlowModule P C} {empty : C → Prop}
  {t : Triple (P.pullback f)} (s : (W.pullback f).strata empty t)

variable (Abar : Triple P → Type*) in
/-- The identification of index sets `Stratum.atlasIndex.mapEquiv` at a stratum `s` of the
pullback, with its target written as the index set over the image of `s` under
`FlowModule.strataPullbackOrderIso`. The two targets are the same type, but only once
`FlowModule.strataPullbackOrderIso` is unfolded, so the relabellings of the atlases over that
image are stated along this equivalence. -/
def strataPullbackAtlasIndexEquiv :
    Stratum.atlasIndex (fun u ↦ Abar (u.map f)) s.val ≃
      Stratum.atlasIndex Abar (W.strataPullbackOrderIso f empty t s).val :=
  Stratum.atlasIndex.mapEquiv f Abar s.val

variable (Abar : Triple P → Type*) in
lemma strataPullbackAtlasIndexEquiv_def :
    strataPullbackAtlasIndexEquiv s Abar = Stratum.atlasIndex.mapEquiv f Abar s.val :=
  (rfl)

/-- The atlas dimension of the image of a stratum `s` of the pullback under
`FlowModule.strataPullbackOrderIso` is that of `s`. -/
lemma atlasDim_strataPullbackOrderIso :
    (W.strataPullbackOrderIso f empty t s).val.atlasDim = s.val.atlasDim := by
  rw [coe_strataPullbackOrderIso_apply, Stratum.atlasDim_map]

/-- The order isomorphism `FlowModule.iicPullbackOrderIso s` keeps the atlas dimension. -/
lemma atlasDim_iicPullbackOrderIso (r : Iic s) :
    (iicPullbackOrderIso s r).val.val.atlasDim = r.val.val.atlasDim := by
  rw [coe_coe_iicPullbackOrderIso_apply, Stratum.atlasDim_map]

end FlowModule

/-! ### Supporting constructions -/

namespace FlowCategoryDiagram

section supporting

variable {Z : SemiSSet.{u}} {D : FlowCategoryDiagram.{w, v, u} Z} {t : Triple D.P}

section restrict

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)} {s s' : D.strata t} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act (D.stratum t ⁻¹' Iic s')
    (closedStratumBoundary s') d} {dim : Iic s' → ℤ} {bdS : LowerSet (Iic s')}
  {σ : 𝒜.CellLikeStratification (Iic s') dim bdS}

/-- For strata `s ≤ s'` and a cell-like stratification `σ` of an atlas on `X t ^≤ s'` whose base
stratification is that of `D`, the base of the restricted atlas of `σ` to the stratum `s`
(`CellLikeStratification.restrictAtlas`) is homeomorphic to `X t ^≤ s`, by the map that keeps
each point of `X t`. -/
noncomputable def restrictHomeomorph
    (hσ : σ.baseStratum = (Iic s').restrictPreimage (D.stratum t)) (h : s ≤ s') :
    (σ.baseStratum ⁻¹' Iic ⟨s, h⟩) ≃ₜ (D.stratum t ⁻¹' Iic s) :=
  (Homeomorph.setCongr (congrArg (· ⁻¹' Iic ⟨s, h⟩) hσ)).trans
    (Homeomorph.Set.restrictPreimageIic (D.stratum t) h)

/-- `restrictHomeomorph` keeps each point of `X t`. -/
@[simp]
lemma coe_restrictHomeomorph_apply
    (hσ : σ.baseStratum = (Iic s').restrictPreimage (D.stratum t)) (h : s ≤ s')
    (x : σ.baseStratum ⁻¹' Iic ⟨s, h⟩) :
    (restrictHomeomorph hσ h x : D.X.obj t) = x.val.val := by
  simp [restrictHomeomorph]

/-- `restrictHomeomorph` carries the boundary of the restricted atlas, the points whose stratum
is not `s`, onto the boundary `closedStratumBoundary s` of `X t ^≤ s`. -/
lemma boundary_eq_preimage_restrictHomeomorph
    (hσ : σ.baseStratum = (Iic s').restrictPreimage (D.stratum t)) (h : s ≤ s') :
    Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio ⟨s, h⟩) =
      restrictHomeomorph hσ h ⁻¹' closedStratumBoundary s := by
  ext x
  simp [hσ]

end restrict

/-- The dimension of the top stratum `s` of the poset of the strata below `s` is `atlasDim s`. -/
lemma atlasDim_top (s : D.strata t) :
    (⊤ : Iic s).val.val.atlasDim = s.val.atlasDim :=
  (rfl)

end supporting

/-! ### Implicit atlases on a diagram -/

variable {Z : SemiSSet.{w}}

open Classical in
/-- An **implicit atlas on a flow category diagram** `D` [Pardon2016, Definition 7.2.4], with
orientation data over a commutative ring `k`: index sets `Abar t` for every triple `t`, and for
every triple `t` and stratum `s` of `D` at `t`

* an implicit atlas with boundary `atlas t s` on the closed stratum `X t ^≤ s`, with index set
  `Stratum.atlasIndex Abar s`, boundary the points whose stratum is not `s`, and dimension
  `gr q - gr p + n - 1 - codim s` (`Stratum.atlasDim`);
* a cell-like stratification `strat t s` of it by the strata below `s`, with the dimensions
  `atlasDim` and the boundary faces the strata other than `s`, whose base stratification is the
  stratification of `X t ^≤ s` by `D` (`baseStratum_strat`);
* corner charts on the regular loci, modelled on `[0,∞)^G × ℝ^N` with `G` the set of strata
  that cover the stratum of the charted point
  (`isCornerChartedOn_regLocus`);
* orientation data `orientation t s` which, at the top stratum `s`, are those of the model: the
  line of the top stratum has a generator `b`, and once `k ⊗ o_⊤` is identified with `k` by `b`
  (`Module.Basis.baseChangeIsoSelf`), `normalIso I ⊤` is the identification
  `regStratumIicOrientationIso` of the orientation sheaves of the closed top stratum and of the
  regular locus (`orientation_model`);

such that

1. for strata `s ≤ s'`, the restriction of the atlas of `s'` to `X t ^≤ s` is isomorphic to the
   atlas of `s` relabelled along the inclusion of index sets (`isoLE`);
2. for a face map `h : t.IsFace k t'` and a stratum `s` of `D` at `t'`, the atlas of `s`,
   transported along the face map, is isomorphic to the atlas of `s.face h` relabelled along
   `atlasIndex.faceInclusion` (`isoFace`);
3. for a product map `h : t.IsProd t₁ t₂` and strata `s₁`, `s₂`, the product of the atlases of
   `s₁` and `s₂`, transported along the product map, is isomorphic to the atlas of
   `Stratum.prod h s₁ s₂` relabelled along `atlasIndex.prodInclusion` (`isoProd`).

The relabellings ask that the regular footprints of the smaller index sets cover the space
(`iUnion_footprint_inclusion`, `iUnion_footprint_faceInclusion`,
`iUnion_footprint_prodInclusion`).

Milestone: *Implicit atlas on a flow category diagram* (`3CR0Y`, `WS54T@1`), the atlases. -/
@[ext]
structure ImplicitAtlas (D : FlowCategoryDiagram.{w, w, w} Z) (k : Type w) [CommRing k] where
  /-- The index set of a triple. -/
  Abar : Triple D.P → Type w
  /-- The isotropy groups of the atlas over a stratum. -/
  Γ (t : Triple D.P) (s : D.strata t) : Stratum.atlasIndex Abar s.val → Type w
  [group (t : Triple D.P) (s : D.strata t) (α) : Group (Γ t s α)]
  [finite (t : Triple D.P) (s : D.strata t) (α) : Finite (Γ t s α)]
  /-- The obstruction spaces of the atlas over a stratum. -/
  E (t : Triple D.P) (s : D.strata t) : Stratum.atlasIndex Abar s.val → Type w
  [normedAddCommGroup (t : Triple D.P) (s : D.strata t) (α) : NormedAddCommGroup (E t s α)]
  [normedSpace (t : Triple D.P) (s : D.strata t) (α) : NormedSpace ℝ (E t s α)]
  [finiteDimensional (t : Triple D.P) (s : D.strata t) (α) : FiniteDimensional ℝ (E t s α)]
  /-- The representations of the isotropy groups on the obstruction spaces. -/
  ρ (t : Triple D.P) (s : D.strata t) (α) : Representation ℝ (Γ t s α) (E t s α)
  /-- The thickenings of the atlas over a stratum. -/
  T (t : Triple D.P) (s : D.strata t) : Finset (Stratum.atlasIndex Abar s.val) → Type w
  [topologicalSpace (t : Triple D.P) (s : D.strata t) (I) : TopologicalSpace (T t s I)]
  [t2Space (t : Triple D.P) (s : D.strata t) (I) : T2Space (T t s I)]
  /-- The actions of the isotropy groups on the thickenings. -/
  act (t : Triple D.P) (s : D.strata t) (I : Finset (Stratum.atlasIndex Abar s.val)) :
    ((α : I) → Γ t s α) →* (T t s I ≃ₜ T t s I)
  /-- The atlas over a stratum `s`, on the closed stratum `X t ^≤ s`, with boundary the points
  whose stratum is not `s`, of dimension `atlasDim s`. -/
  atlas (t : Triple D.P) (s : D.strata t) :
    ImplicitAtlasWithBoundary (Γ t s) (E t s) (ρ t s) (T t s) (act t s) (D.stratum t ⁻¹' Iic s)
      (closedStratumBoundary s) s.val.atlasDim
  /-- The cell-like stratification of the atlas over `s` by the strata below `s`. -/
  strat (t : Triple D.P) (s : D.strata t) :
    (atlas t s).CellLikeStratification (Iic s) (fun s' ↦ s'.val.val.atlasDim)
      (LowerSet.Iio ⊤)
  /-- The base stratification of `strat t s` is the stratification of `X t ^≤ s` by `D`. -/
  baseStratum_strat (t : Triple D.P) (s : D.strata t) :
    (strat t s).baseStratum = (Iic s).restrictPreimage (D.stratum t)
  /-- The local model: the regular locus of each thickening has corner charts, modelled on
  `[0,∞)^G × ℝ^N` with `G` the set of strata that cover the stratum of the charted point. -/
  isCornerChartedOn_regLocus (t : Triple D.P) (s : D.strata t)
    (I : Finset (Stratum.atlasIndex Abar s.val)) :
    IsCornerChartedOn ((strat t s).stratum I) ((atlas t s).regLocus I)
      ((atlas t s).regLocusDim I)
  /-- The orientation data of the atlas over `s`, over `k`. -/
  orientation (t : Triple D.P) (s : D.strata t) : (strat t s).Orientation k
  /-- At the top stratum the orientation data are those of the model: the line of `⊤` has a
  generator `b` such that, with `k ⊗ o_⊤` identified with `k` by `b` (`baseChangeIsoSelf`),
  `normalIso I ⊤` is `regStratumIicOrientationIso` (`Orientation.IsModelAt`). -/
  orientation_model (t : Triple D.P) (s : D.strata t) :
    (orientation t s).IsModelAt (atlasDim_top s)
  /-- For strata `s ≤ s'`, the regular footprints of the index sets over `s'` cover `X t ^≤ s`. -/
  iUnion_footprint_inclusion {t : Triple D.P} {s s' : D.strata t} (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex Abar s'.val),
      (atlas t s).footprint (I.map (Stratum.atlasIndex.inclusion Abar h)) = univ
  /-- Compatibility 1: for strata `s ≤ s'`, the restriction of the atlas of `s'` to `X t ^≤ s` is
  the atlas of `s` relabelled along the inclusion of index sets. -/
  isoLE {t : Triple D.P} {s s' : D.strata t} (h : s ≤ s') :
    (((strat t s').restrictCellLikeStratification ⟨s, h⟩).transport
        (restrictHomeomorph (baseStratum_strat t s') h)
        (boundary_eq_preimage_restrictHomeomorph (baseStratum_strat t s') h)).Iso
      ((strat t s).relabel (Stratum.atlasIndex.inclusion Abar h) (iUnion_footprint_inclusion h))
  /-- For a face map and a stratum `s` of the face, the regular footprints of the index sets over
  `s` cover the closed stratum of `s.face h`. -/
  iUnion_footprint_faceInclusion {t t' : Triple D.P} {k : ℕ} (h : t.IsFace k t')
    (s : D.strata t') :
    ⋃ I : Finset (Stratum.atlasIndex Abar s.val),
      (atlas t ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).footprint
        (I.map (Stratum.atlasIndex.faceInclusion Abar h s.val)) = univ
  /-- Compatibility 2: for a face map `h` and a stratum `s` of the face, the atlas of `s`,
  transported along the face map, is the atlas of `s.face h` relabelled along the inclusion of
  index sets. -/
  isoFace {t t' : Triple D.P} {k : ℕ} (h : t.IsFace k t') (s : D.strata t') :
    ((strat t' s).transport (D.faceHomeomorph h s)
        (D.boundary_eq_preimage_faceHomeomorph h s)).Iso
      ((strat t ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).relabel
        (Stratum.atlasIndex.faceInclusion Abar h s.val) (iUnion_footprint_faceInclusion h s))
  /-- For a product map and strata `s₁`, `s₂`, the regular footprints of the index sets over
  `s₁` and `s₂` cover the closed stratum of `Stratum.prod h s₁ s₂`. -/
  iUnion_footprint_prodInclusion {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) :
    ⋃ I : Finset (Stratum.atlasIndex Abar s₁.val ⊕ Stratum.atlasIndex Abar s₂.val),
      (atlas t (FlowModule.strataProdMk h s₁ s₂)).footprint
        (I.map (Stratum.atlasIndex.prodInclusion Abar h s₁.val s₂.val)) = univ
  /-- Compatibility 3: for a product map `h` and strata `s₁`, `s₂`, the product of the atlases of
  `s₁` and `s₂`, transported along the product map, is the atlas of `Stratum.prod h s₁ s₂`
  relabelled along the inclusion of index sets. -/
  isoProd {t t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    (((strat t₁ s₁).prod (strat t₂ s₂)).transport (D.prodHomeomorph h s₁ s₂)
        (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).Iso
      ((strat t (FlowModule.strataProdMk h s₁ s₂)).relabel
        (Stratum.atlasIndex.prodInclusion Abar h s₁.val s₂.val)
        (iUnion_footprint_prodInclusion h s₁ s₂))

namespace ImplicitAtlas

attribute [instance] group finite normedAddCommGroup normedSpace finiteDimensional topologicalSpace
  t2Space

variable (Z) in
/-- The implicit atlas on the empty diagram `FlowCategoryDiagram.empty Z`, which has no triples,
over any commutative ring. -/
noncomputable def empty (k : Type w) [CommRing k] :
    (FlowCategoryDiagram.empty.{w, w, w} Z).ImplicitAtlas k where
  Abar _ := PEmpty
  Γ t := t.p.elim
  group t := t.p.elim
  finite t := t.p.elim
  E t := t.p.elim
  normedAddCommGroup t := t.p.elim
  normedSpace t := t.p.elim
  finiteDimensional t := t.p.elim
  ρ t := t.p.elim
  T t := t.p.elim
  topologicalSpace t := t.p.elim
  t2Space t := t.p.elim
  act t := t.p.elim
  atlas t := t.p.elim
  strat t := t.p.elim
  baseStratum_strat t := t.p.elim
  isCornerChartedOn_regLocus t := t.p.elim
  orientation t := t.p.elim
  orientation_model t := t.p.elim
  iUnion_footprint_inclusion {t} := t.p.elim
  isoLE {t} := t.p.elim
  iUnion_footprint_faceInclusion {t} := t.p.elim
  isoFace {t} := t.p.elim
  iUnion_footprint_prodInclusion {t} := t.p.elim
  isoProd {t} := t.p.elim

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
  have := (𝒜.isoProd h s₁ s₂).toIso.iUnion_footprint_eq_univ
    (s := fun I : Finset (Stratum.atlasIndex (fun T ↦ B T) s₁.val ⊕
        Stratum.atlasIndex (fun T ↦ B T) s₂.val) ↦
      I.map ((Stratum.atlasIndex.restrict 𝒜.Abar B s₁.val).sumMap
        (Stratum.atlasIndex.restrict 𝒜.Abar B s₂.val)))
    (((𝒜.atlas t₁ s₁).prod (𝒜.atlas t₂ s₂)).iUnion_footprint_transport_map _
      (iUnion_footprint_map_sumMap_eq_univ _ _ _ _ (hB.iUnion_footprint_eq_univ t₁ s₁)
        (hB.iUnion_footprint_eq_univ t₂ s₂)) _ _)
  simpa only [footprint_relabel, Finset.map_map, Stratum.atlasIndex.prodInclusion_trans_restrict]
    using this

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
      (CellLikeStratification.Iso.ofEq (CellLikeStratification.transport_relabel
        (σ'.restrictCellLikeStratification ⟨s, h⟩) ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' ⟨s, h⟩) e hbd)).trans <|
      ((𝒜.isoLE h).relabel ι' ((σ'.restrictAtlas ⟨s, h⟩).iUnion_footprint_transport_map ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' ⟨s, h⟩) e hbd)).trans <|
      (𝒜.strat t s).relabelRelabelCongrIso _ _ (hB.iUnion_footprint_eq_univ t s) _
        (Stratum.atlasIndex.inclusion_trans_restrict h).symm
  iUnion_footprint_faceInclusion h s := iUnion_footprint_restrict_faceInclusion hB h s
  isoFace {t t'} _ h s :=
    (CellLikeStratification.Iso.ofEq (CellLikeStratification.transport_relabel (𝒜.strat t' s)
      (Stratum.atlasIndex.restrict 𝒜.Abar B s.val) (hB.iUnion_footprint_eq_univ t' s)
      (D.faceHomeomorph h s)
      (D.boundary_eq_preimage_faceHomeomorph h s))).trans <|
    ((𝒜.isoFace h s).relabel _ _).trans <|
      (𝒜.strat _ _).relabelRelabelCongrIso _ _ (hB.iUnion_footprint_eq_univ _ _) _
        (Stratum.atlasIndex.faceInclusion_trans_restrict h s.val).symm
  iUnion_footprint_prodInclusion h s₁ s₂ := iUnion_footprint_restrict_prodInclusion hB h s₁ s₂
  isoProd {t t₁ t₂} h s₁ s₂ :=
    let h₁ := hB.iUnion_footprint_eq_univ t₁ s₁
    let h₂ := hB.iUnion_footprint_eq_univ t₂ s₂
    let hprod := iUnion_footprint_map_sumMap_eq_univ _ _ _ _ h₁ h₂
    ((CellLikeStratification.relabelProdIso _ _ (𝒜.strat t₁ s₁) (𝒜.strat t₂ s₂) h₁ h₂
        hprod).symm.transport
        (D.prodHomeomorph h s₁ s₂) (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)
        (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).trans <|
      (CellLikeStratification.Iso.ofEq (CellLikeStratification.transport_relabel
        ((𝒜.strat t₁ s₁).prod (𝒜.strat t₂ s₂))
        ((Stratum.atlasIndex.restrict 𝒜.Abar B s₁.val).sumMap
          (Stratum.atlasIndex.restrict 𝒜.Abar B s₂.val))
        hprod (D.prodHomeomorph h s₁ s₂)
        (D.boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂))).trans <|
      ((𝒜.isoProd h s₁ s₂).relabel _
        (((𝒜.atlas t₁ s₁).prod (𝒜.atlas t₂ s₂)).iUnion_footprint_transport_map _ hprod _
          _)).trans <|
      (𝒜.strat t _).relabelRelabelCongrIso _ _ (hB.iUnion_footprint_eq_univ t _) _
        (Stratum.atlasIndex.prodInclusion_trans_restrict h s₁.val s₂.val).symm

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
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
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
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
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
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans ((symm_orderIso _).trans
    ((congrArg OrderIso.symm (relabelProdIso_orderIso ..)).trans (OrderIso.symm_refl _))))).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (relabel_orderIso ..)).trans
  apply (congrArg (OrderIso.trans _ ·) (relabelRelabelCongrIso_orderIso ..)).trans
  exact OrderIso.trans_refl _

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

end restrict

/-! ### The atlases of the pullback over each stratum -/

section pullback

open FlowModule (strataPullbackAtlasIndexEquiv atlasDim_strataPullbackOrderIso
  atlasDim_iicPullbackOrderIso)

variable {Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t : Triple (D.pullback f).P}
  (s : (D.pullback f).strata t)

open Classical in
/-- The regular footprints of the atlas of `𝒜` over the image `s'` of a stratum `s` of the
pullback cover its base at the finite sets of indices of the pullback over `s`, which
`strataPullbackAtlasIndexEquiv` identifies with the indices of `𝒜` over `s'`. -/
lemma iUnion_footprint_pullback :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val),
      (𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).footprint
        (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding) = univ :=
  ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _)

open Classical in
/-- The **atlas of the pullback** of `𝒜` along `f` over a stratum `s` of `D.pullback f` at `t`:
the atlas of `𝒜` over the image `s'` of `s` (`FlowModule.strataPullbackOrderIso`), relabelled
along the identification `strataPullbackAtlasIndexEquiv` of the index sets, with its dimension
`atlasDim s'` written as `atlasDim s` (`Stratum.atlasDim_map`), and transported to the closed
stratum of `s` along the inverse of `pullbackHomeomorph s`, which keeps each point. -/
@[reducible, expose]
noncomputable def pullbackAtlas :
    ImplicitAtlasWithBoundary
      (fun a ↦ 𝒜.Γ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun a ↦ 𝒜.E (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun a ↦ 𝒜.ρ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun I ↦ 𝒜.T (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding))
      (TauCeti.ImplicitAtlas.relabelAct (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding
        (𝒜.act (t.map f) (D.X.strataPullbackOrderIso f _ t s)))
      ((D.pullback f).stratum t ⁻¹' Iic s) (closedStratumBoundary s) s.val.atlasDim :=
  (((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).castDim (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackAtlas_def :
    𝒜.pullbackAtlas f s =
      (((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The **cell-like stratification of the atlas of the pullback** over a stratum `s`: that of `𝒜`
over the image `s'` of `s`, relabelled as the atlas is, with its poset of strata below `s'`
replaced by that of the strata below `s` along `FlowModule.iicPullbackOrderIso s`, and carried
along the change of dimension and the transport of `pullbackAtlas`. -/
@[reducible, expose]
noncomputable def pullbackStrat :
    (𝒜.pullbackAtlas f s).CellLikeStratification (Iic s) (fun r ↦ r.val.val.atlasDim)
      (LowerSet.Iio ⊤) :=
  ((((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
      (atlasDim_iicPullbackOrderIso s)
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
      (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackStrat_def :
    𝒜.pullbackStrat f s =
      ((((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
          (atlasDim_iicPullbackOrderIso s)
          (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The **orientation data of the atlas of the pullback** over a stratum `s`: those of `𝒜` over
the image of `s`, carried along the relabelling, the change of poset, the change of dimension and
the transport of `pullbackStrat`. -/
@[expose]
noncomputable def pullbackOrientation : (𝒜.pullbackStrat f s).Orientation k :=
  ((((𝒜.orientation (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
      (atlasDim_iicPullbackOrderIso s)
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
      (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackOrientation_def :
    𝒜.pullbackOrientation f s =
      ((((𝒜.orientation (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
          (atlasDim_iicPullbackOrderIso s)
          (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The base stratification of `pullbackStrat` is the stratification of the closed stratum of `s`
by the strata of `D.pullback f`. -/
theorem baseStratum_pullbackStrat :
    (𝒜.pullbackStrat f s).baseStratum = (Iic s).restrictPreimage ((D.pullback f).stratum t) := by
  ext y : 1
  rw [pullbackStrat_def, CellLikeStratification.baseStratum_transport,
    CellLikeStratification.baseStratum_castDim, CellLikeStratification.baseStratum_comap,
    CellLikeStratification.baseStratum_relabel, 𝒜.baseStratum_strat, Homeomorph.symm_symm,
    restrictPreimage_pullbackHomeomorph_apply, OrderIso.symm_apply_apply]

open Classical in
/-- The regular loci of the atlas of the pullback have corner charts for `pullbackStrat`: those of
the atlas of `𝒜` over the image of `s`. -/
theorem isCornerChartedOn_regLocus_pullback
    (I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)) :
    IsCornerChartedOn ((𝒜.pullbackStrat f s).stratum I) ((𝒜.pullbackAtlas f s).regLocus I)
      ((𝒜.pullbackAtlas f s).regLocusDim I) := by
  rw [pullbackStrat_def, CellLikeStratification.stratum_transport, pullbackAtlas_def,
    regLocusDim_transport, toCore_transport, ImplicitAtlas.Core.regLocus_transport,
    CellLikeStratification.isCornerChartedOn_regLocus_castDim_iff,
    CellLikeStratification.isCornerChartedOn_stratum_comap_iff,
    CellLikeStratification.isCornerChartedOn_regLocus_relabel_iff]
  exact 𝒜.isCornerChartedOn_regLocus _ _ _

open Classical in
/-- At the top stratum, the orientation data `pullbackOrientation` are those of the model, as
those of `𝒜` are. -/
theorem pullbackOrientation_model :
    (𝒜.pullbackOrientation f s).IsModelAt (atlasDim_top s) := by
  -- the model condition of `𝒜` at the top stratum, read at the image of the top stratum of the
  -- strata below `s`, which is the top stratum only up to `map_top`
  have key : ∀ (r : Iic (D.X.strataPullbackOrderIso f _ t s)) (_ : r = ⊤)
      (hr : r.val.val.atlasDim = (D.X.strataPullbackOrderIso f _ t s).val.atlasDim),
      (𝒜.orientation (t.map f) _).IsModelAt hr := by
    rintro r rfl _
    exact 𝒜.orientation_model _ _
  have hd := (atlasDim_iicPullbackOrderIso s ⊤).trans
    ((atlasDim_top s).trans (atlasDim_strataPullbackOrderIso s).symm)
  have h := (((key _ (map_top _) hd).relabel
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding (𝒜.iUnion_footprint_pullback f s)).comap
    (FlowModule.iicPullbackOrderIso s) (atlasDim_iicPullbackOrderIso s)
    (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top]) (t' := ⊤)
    ((atlasDim_top s).trans (atlasDim_strataPullbackOrderIso s).symm)).castDim
    (atlasDim_strataPullbackOrderIso s)
  exact (CellLikeStratification.Orientation.isModelAt_iff _ _).2 <|
    ((CellLikeStratification.Orientation.isModelAt_iff _ _).1 h).imp fun b hb I ↦
      (CellLikeStratification.Orientation.normalIso_transport_eq_iff _ _ _ _ _ _).2 (hb I)

/-! ### The first compatibility of the pullback -/

open Classical in
/-- For strata `s ≤ s'` of `D.pullback f`, the regular footprints of the relabelled atlas of `𝒜`
over the image of `s` cover its base at the finite sets of indices of the pullback over `s'`:
through `Stratum.atlasIndex.mapEquiv_inclusion`, these are the finite sets of indices of `𝒜` over
the image of `s'`, whose footprints cover by `iUnion_footprint_inclusion`. -/
theorem iUnion_footprint_relabel_pullback_inclusion {s s' : (D.pullback f).strata t}
    (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s'.val),
      ((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).footprint
        (I.map (Stratum.atlasIndex.inclusion _ h)) = univ := by
  simp only [footprint_relabel, Finset.map_map]
  refine (𝒜.atlas _ _).iUnion_footprint_map_eq_univ_of_range_subset ?_
    (𝒜.iUnion_footprint_inclusion ((D.X.strataPullbackOrderIso f _ t).monotone h))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (strataPullbackAtlasIndexEquiv s' 𝒜.Abar).surjective x
  exact ⟨y, Stratum.atlasIndex.mapEquiv_inclusion h y⟩

open Classical in
/-- For strata `s ≤ s'` of `D.pullback f`, the regular footprints of the atlas of the pullback
over `s`, at the finite sets of indices over `s'`, cover the closed stratum of `s`. -/
theorem iUnion_footprint_pullbackAtlas_inclusion {s s' : (D.pullback f).strata t} (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s'.val),
      (𝒜.pullbackAtlas f s).footprint (I.map (Stratum.atlasIndex.inclusion _ h)) = univ :=
  iUnion_footprint_transport_map _ _
    (by simpa only [footprint_castDim] using 𝒜.iUnion_footprint_relabel_pullback_inclusion f h) _ _

open Classical CellLikeStratification in
/-- The **first compatibility of the pullback**: for strata `s ≤ s'` of `D.pullback f`, the
restriction of `pullbackStrat f s'` to the closed stratum of `s`, transported along
`restrictHomeomorph`, is isomorphic to `pullbackStrat f s` relabelled along the inclusion of index
sets. With `r ≤ r'` the images of `s ≤ s'` (`FlowModule.strataPullbackOrderIso`), it is the
compatibility `isoLE` of `𝒜` for `r ≤ r'`, relabelled along `strataPullbackAtlasIndexEquiv` and
transported along `pullbackHomeomorph s`, composed on the left with the isomorphisms that move the
restriction inside the transport (`restrictCellLikeStratificationTransportIso`), undo the change
of dimension and of poset (`Iso.restrictOfEq` of `castDimIso` and `comapIso`) and move the
relabelling out of the restriction (`restrictCellLikeStratificationRelabelIso`), and on the right
with the identification of the two composite relabellings (`relabelRelabelCongrIso`, along
`Stratum.atlasIndex.mapEquiv_inclusion`) and the inverses of `castDimIso` and `comapIso`. -/
noncomputable def pullbackIsoLE {s s' : (D.pullback f).strata t} (h : s ≤ s') :
    (((𝒜.pullbackStrat f s').restrictCellLikeStratification ⟨s, h⟩).transport
        (restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h)
        (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h)).Iso
      ((𝒜.pullbackStrat f s).relabel (Stratum.atlasIndex.inclusion _ h)
        (𝒜.iUnion_footprint_pullbackAtlas_inclusion f h)) := by
  have hr := (D.X.strataPullbackOrderIso f _ t).monotone h
  -- instance search does not find this one under the transports below
  have : Finite (Iic s') := inferInstance
  let σ' := 𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s')
  let ι' := (strataPullbackAtlasIndexEquiv s' 𝒜.Abar).toEmbedding
  let hs' := 𝒜.iUnion_footprint_pullback f s'
  let σ₀' := ((σ'.relabel ι' hs').comap (FlowModule.iicPullbackOrderIso s')
    (atlasDim_iicPullbackOrderIso s')
    (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
    (atlasDim_strataPullbackOrderIso s')
  let Φ := (((σ'.relabel ι' hs').comap (FlowModule.iicPullbackOrderIso s')
    (atlasDim_iicPullbackOrderIso s')
    (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDimIso
    (atlasDim_strataPullbackOrderIso s')).trans <| (σ'.relabel ι' hs').comapIso
      (FlowModule.iicPullbackOrderIso s') (atlasDim_iicPullbackOrderIso s')
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])
  let σ := 𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)
  let ι := (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding
  let hs := 𝒜.iUnion_footprint_pullback f s
  let Ψ := (((σ.relabel ι hs).comap (FlowModule.iicPullbackOrderIso s)
    (atlasDim_iicPullbackOrderIso s)
    (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDimIso
    (atlasDim_strataPullbackOrderIso s)).trans <| (σ.relabel ι hs).comapIso
      (FlowModule.iicPullbackOrderIso s) (atlasDim_iicPullbackOrderIso s)
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])
  let p := (pullbackHomeomorph s).symm
  let hp := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s
  let e' := restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h
  let hbd' := boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h
  let e := restrictHomeomorph (𝒜.baseStratum_strat (t.map f) _) hr
  have ht : Φ.orderIso (⟨s, h⟩ : Iic s') = ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩ := by
    rw [Iso.trans_orderIso, castDimIso_orderIso, comapIso_orderIso, OrderIso.refl_trans]
    exact Subtype.ext (Subtype.ext (FlowModule.coe_coe_iicPullbackOrderIso_apply ..))
  -- the closed stratum of the image of `s` in the relabelled stratification over the image of
  -- `s'`, identified with that of `s` in the pullback; it keeps each point
  let g := (Homeomorph.setCongr (σ'.preimage_baseStratum_relabel_Iic ι' hs'
    ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩)).trans
    (e.trans p)
  refine ((σ₀'.restrictCellLikeStratificationTransportIso (pullbackHomeomorph s').symm
      (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s') ⟨s, h⟩).transport
      e' hbd' hbd').trans <|
    (Iso.transportCongr (σ₀'.restrictCellLikeStratification (⟨s, h⟩ : Iic s'))
      (((pullbackHomeomorph s').symm.sets (σ₀'.preimage_baseStratum_transport_Iic
        (pullbackHomeomorph s').symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s')
        ⟨s, h⟩)).trans e') ?_
      (e' := (Homeomorph.setCongr (Φ.preimage_baseStratum_Iic_of_eq ht)).trans g)
      ?_ ?_).trans <|
    ((Φ.restrictOfEq ht).transport g (bdY := closedStratumBoundary s)
      (bdY' := closedStratumBoundary s) ?_ ?_).trans <|
    ((σ'.restrictCellLikeStratificationRelabelIso ι' hs'
      ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩).transport
      (e.trans p) (bdY := closedStratumBoundary s) (bdY' := closedStratumBoundary s) ?_ ?_).trans <|
    (Iso.ofEq ?_).trans <|
    (((𝒜.isoLE hr).relabel ι' ?_).transport p (bdY := closedStratumBoundary s)
      (bdY' := closedStratumBoundary s) ?_ ?_).trans <|
    ((σ.relabelRelabelCongrIso (g := ι') (g' := Stratum.atlasIndex.inclusion _ h)
      (𝒜.iUnion_footprint_inclusion hr) ?_ hs ?_
      (Function.Embedding.ext fun y ↦ (Stratum.atlasIndex.mapEquiv_inclusion h y).symm)).transport
      p (bdY := closedStratumBoundary s) (bdY' := closedStratumBoundary s) ?_ ?_).trans <|
    ((Ψ.symm.relabel (Stratum.atlasIndex.inclusion _ h) ?_).transport p
      (bdY := closedStratumBoundary s) (bdY' := closedStratumBoundary s) ?_ ?_).trans
      (Iso.ofEq ?_)
  · exact (σ₀'.preimage_restrictAtlas_transport_boundary _ _ _).trans (congrArg (_ ⁻¹' ·) hbd')
  · -- every homeomorphism on either side keeps each point
    refine Homeomorph.ext fun x ↦ Subtype.ext ?_
    refine (coe_restrictHomeomorph_apply (𝒜.baseStratum_pullbackStrat f s') h _).trans ?_
    refine Eq.trans ?_ (coe_pullbackHomeomorph_symm_apply s _).symm
    refine Eq.trans ?_ (coe_restrictHomeomorph_apply (𝒜.baseStratum_strat (t.map f) _) hr _).symm
    simp [Homeomorph.setCongr_apply]
  · exact (Φ.preimage_restrictAtlas_boundary_of_eq ht).trans (congrArg (_ ⁻¹' ·)
      ((σ'.preimage_restrictAtlas_relabel_boundary ι' hs' _).trans (congrArg (_ ⁻¹' ·)
        ((boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
          (congrArg (e ⁻¹' ·) hp)))))
  · exact (σ'.preimage_restrictAtlas_relabel_boundary ι' hs' _).trans (congrArg (_ ⁻¹' ·)
      ((boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
        (congrArg (e ⁻¹' ·) hp)))
  · exact (σ'.preimage_restrictAtlas_relabel_boundary ι' hs' _).trans (congrArg (_ ⁻¹' ·)
      ((boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
        (congrArg (e ⁻¹' ·) hp)))
  · exact (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
      (congrArg (e ⁻¹' ·) hp)
  · exact (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
      (congrArg (e ⁻¹' ·) hp)
  · exact (CellLikeStratification.transport_relabel
        (σ'.restrictCellLikeStratification ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩) ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) (e.trans p)
        ((boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr).trans
          (congrArg (e ⁻¹' ·) hp))).trans
      (CellLikeStratification.transport_relabel
        ((σ'.restrictCellLikeStratification ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩).transport e
          (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr)) ι'
        ((σ'.restrictAtlas _).iUnion_footprint_transport_map ι'
          (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) _ _) p hp).symm
  · exact (σ'.restrictAtlas _).iUnion_footprint_transport_map ι'
      (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) _ _
  · exact hp
  · exact hp
  · exact ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _)
  · exact 𝒜.iUnion_footprint_relabel_pullback_inclusion f h
  · exact hp
  · exact hp
  · exact 𝒜.iUnion_footprint_relabel_pullback_inclusion f h
  · exact hp
  · exact hp
  · exact CellLikeStratification.transport_relabel _ _ _ _ _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of `pullbackIsoLE`: for strata `s ≤ s'` of `D.pullback f` and a stratum
`x` below `⟨s, h⟩` among the strata below `s'`, the image of `x` under the order isomorphism of
`pullbackIsoLE f h`, sent along `FlowModule.iicPullbackOrderIso s` to a stratum of `D`, is the
image under the order isomorphism of `𝒜.isoLE` (for the images of `s ≤ s'`) of the image of `x`
along `FlowModule.iicPullbackOrderIso s'`. -/
theorem iicPullbackOrderIso_pullbackIsoLE_orderIso_apply {s s' : (D.pullback f).strata t}
    (h : s ≤ s') (x : Iic (⟨s, h⟩ : Iic s')) :
    FlowModule.iicPullbackOrderIso s ((𝒜.pullbackIsoLE f h).orderIso x) =
      (𝒜.isoLE ((D.X.strataPullbackOrderIso f _ t).monotone h)).orderIso
        ⟨FlowModule.iicPullbackOrderIso s' x.val,
          ((FlowModule.iicPullbackOrderIso s').monotone x.property).trans_eq
            (Subtype.ext (Subtype.ext (FlowModule.coe_coe_iicPullbackOrderIso_apply ..)))⟩ := by
  unfold pullbackIsoLE
  extract_lets hr _ σ' ι' hs' σ₀' Φ σ ι hs Ψ p hp e' hbd' e ht g
  have hΦ : Φ.orderIso = FlowModule.iicPullbackOrderIso s' := by
    rw [trans_orderIso, castDimIso_orderIso, comapIso_orderIso, OrderIso.refl_trans]
  have hΨ : Ψ.orderIso = FlowModule.iicPullbackOrderIso s := by
    rw [trans_orderIso, castDimIso_orderIso, comapIso_orderIso, OrderIso.refl_trans]
  refine (congrArg (fun φ ↦ FlowModule.iicPullbackOrderIso s (φ x)) (?_ :
    _ = (Φ.restrictOfEq ht).orderIso.trans ((𝒜.isoLE hr).orderIso.trans Ψ.orderIso.symm))).trans ?_
  · apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (restrictCellLikeStratificationTransportIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transportCongr_orderIso ..)).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transport_orderIso ..)).trans
    refine congrArg (OrderIso.trans _) ?_
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (restrictCellLikeStratificationRelabelIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (relabel_orderIso ..))).trans
    refine congrArg (OrderIso.trans _) ?_
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (relabelRelabelCongrIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans _ ·) (ofEq_orderIso _)).trans
    apply (OrderIso.trans_refl _).trans
    exact (transport_orderIso ..).trans ((relabel_orderIso ..).trans (symm_orderIso _))
  · rw [OrderIso.trans_apply, OrderIso.trans_apply, hΨ, OrderIso.apply_symm_apply]
    congr 1
    exact Subtype.ext ((Φ.coe_restrictOfEq_orderIso_apply ht x).trans (by rw [hΦ]))

end pullback

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
