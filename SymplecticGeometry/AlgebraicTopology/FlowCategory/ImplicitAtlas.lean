/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
public import SymplecticGeometry.Topology.Homeomorph.Subtype.RestrictPreimage
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
public import SymplecticGeometry.Topology.Stratification.CornerChart
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod

/-!
# Implicit atlases on a flow category diagram

An implicit atlas on a flow category diagram `D` [Pardon2016, Definition 7.2.2] gives an index
set `Abar t` to every triple `t`, and, for every triple `t` and every stratum `s` of `D` at `t`, an
implicit atlas with boundary and cell-like stratification on the closed stratum `X t ^≤ s`, whose
index set `Stratum.atlasIndex Abar s` collects the index sets of the factors of the strata above
`s`. These atlases are related by three compatibilities: for a larger stratum, for a face map and
for a product map, the smaller atlas is the subatlas of the larger one on the smaller index set.

## Main definitions

* `SymplecticGeometry.Stratum.atlasDim s`: the dimension `gr q - gr p + n - 1 - codim s` of the
  atlas over a stratum `s` of a triple `(σ, p, q)` of dimension `n`, with its behaviour under
  faces (`Stratum.atlasDim_face`) and products (`Stratum.atlasDim_prod`).
* `FlowCategoryDiagram.ImplicitAtlas D k`: an implicit atlas on `D`, with orientation data over
  the commutative ring `k`. For every triple `t` and stratum `s` of `D` it has an atlas
  `atlas t s` on `X t ^≤ s`, with boundary the points whose stratum is not `s`, of dimension
  `atlasDim s`, a cell-like stratification `strat t s` of it by the strata below `s` whose base
  stratification is that of `D` (`baseStratum_strat`), the corner charts of the local model
  (`isCornerChartedOn_regLocus`), orientation data `orientation t s` that agree with the model at
  the top stratum (`orientation_model`), and the three compatibilities `isoLE`, `isoFace` and
  `isoProd`, isomorphisms of cell-like stratified atlases.
* `FlowCategoryDiagram.ImplicitAtlas.empty`: the implicit atlas on the empty diagram.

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

All the atlases of a triple and a stratum live in one universe `w`, with the coefficient ring of
the orientation data, as the orientation data
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation` ask; so does the diagram.
The isotropy groups, obstruction spaces and thickenings depend on the triple and the stratum, not
only on the index: the compatibilities identify those of the different atlases, as Pardon's
isomorphisms of atlases do.

The local model and the orientation data are the fields of Decision 6 of
`design/flow-category-diagrams.md`. Near a point of the stratum `s'`, the stratification is that
of `[0,∞)^G × ℝ^N`, where `G` is the set of the strata that cover `s'` below `s`
(`IsCornerChartedOn`). The orientation data are asked to be those of the model at the top stratum
only: the line of the top stratum has a generator `b` such that, once `k ⊗ o_⊤` is identified
with `k` by `b` (`Orientation.topLineIsoUnit`), the isomorphism `normalIso I ⊤` of the top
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
lemma atlasDim_prod {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prod h s₁ s₂).atlasDim = s₁.atlasDim + s₂.atlasDim := by
  have hn := h.n_eq
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := (Triple.isProd_iff ..).1 h
  rw [atlasDim_def, atlasDim_def, atlasDim_def, codim_prod, Triple.gr_p_prodLeft,
    Triple.gr_q_prodLeft, Triple.gr_p_prodRight, Triple.gr_q_prodRight]
  push_cast [← hn]
  ring

end Stratum

/-! ### Supporting constructions -/

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {t : Triple D.P}

/-- The boundary of the closed stratum `X t ^≤ s`: the points whose stratum is not `s`. -/
abbrev closedStratumBoundary (s : D.strata t) : Set (D.stratum t ⁻¹' Iic s) :=
  (Iic s).restrictPreimage (D.stratum t) ⁻¹' Iio ⟨s, self_mem_Iic⟩

section restrict

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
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
  simp [hσ, ← Subtype.coe_lt_coe]

end restrict

/-- The product homeomorphism `prodHomeomorph h s₁ s₂` carries the boundary of the product of the
closed strata, the pairs of which one point is on the boundary, onto the boundary of the closed
stratum of the product. -/
lemma boundary_prod_eq_preimage_prodHomeomorph {t₁ t₂ : Triple D.P} (h : t.IsProd t₁ t₂)
    (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    closedStratumBoundary s₁ ×ˢ univ ∪ univ ×ˢ closedStratumBoundary s₂ =
      D.prodHomeomorph h s₁ s₂ ⁻¹' closedStratumBoundary (FlowModule.strataProdMk h s₁ s₂) := by
  rw [closedStratumBoundary, preimage_prodHomeomorph_Iio]
  ext x
  simp [← Subtype.coe_lt_coe]

/-- The dimension of the top stratum `s` of the poset of the strata below `s` is `atlasDim s`. -/
lemma atlasDim_top (s : D.strata t) :
    (⊤ : Iic s).val.val.atlasDim = s.val.atlasDim :=
  (rfl)

/-! ### Implicit atlases on a diagram -/

open Classical in
/-- An **implicit atlas on a flow category diagram** `D` [Pardon2016, Definition 7.2.2], with
orientation data over a commutative ring `k`: index sets `Abar t` for every triple `t`, and for
every triple `t` and stratum `s` of `D` at `t`

* an implicit atlas with boundary `atlas t s` on the closed stratum `X t ^≤ s`, with index set
  `Stratum.atlasIndex Abar s`, boundary the points whose stratum is not `s`, and dimension
  `gr q - gr p + n - 1 - codim s` (`Stratum.atlasDim`);
* a cell-like stratification `strat t s` of it by the strata below `s`, with the dimensions
  `atlasDim` and the boundary faces the strata other than `s`, whose base stratification is the
  stratification of `X t ^≤ s` by `D` (`baseStratum_strat`);
* corner charts on the regular loci: near each point, the stratification is that of
  `[0,∞)^G × ℝ^N` for the set `G` of the strata covering the stratum of the point
  (`isCornerChartedOn_regLocus`);
* orientation data `orientation t s` which, at the top stratum `s`, are those of the model: the
  line of the top stratum has a generator `b`, and once `k ⊗ o_⊤` is identified with `k` by `b`
  (`Orientation.topLineIsoUnit`), `normalIso I ⊤` is the identification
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
  /-- The local model: near every point of the regular locus of a thickening, the stratification
  is that of `[0,∞)^G × ℝ^N`, for the set `G` of the strata covering the stratum of the point. -/
  isCornerChartedOn_regLocus (t : Triple D.P) (s : D.strata t)
    (I : Finset (Stratum.atlasIndex Abar s.val)) :
    IsCornerChartedOn ((strat t s).stratum I) ((atlas t s).regLocus I)
      ((atlas t s).regLocusDim I)
  /-- The orientation data of the atlas over `s`, over `k`. -/
  orientation (t : Triple D.P) (s : D.strata t) : (strat t s).Orientation k
  /-- At the top stratum the orientation data are those of the model: the line of `⊤` has a
  generator `b` such that, with `k ⊗ o_⊤` identified with `k` by `b` (`topLineIsoUnit`),
  `normalIso I ⊤` is `regStratumIicOrientationIso`. -/
  orientation_model (t : Triple D.P) (s : D.strata t) :
    ∃ b : Module.Basis Unit ℤ ((orientation t s).line ⊤), ∀ I, (orientation t s).normalIso I ⊤ =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit ((orientation t s).topLineIsoUnit (k := k) b)).app _ ≪≫
        (strat t s).regStratumIicOrientationIso I k (atlasDim_top s)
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
    ((strat t' s).transport (D.faceHomeomorph h s) (D.preimage_faceHomeomorph_Iio h s).symm).Iso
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
        (boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).Iso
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

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
