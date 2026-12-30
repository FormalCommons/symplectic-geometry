/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Shrinking
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Basic

/-!
# The partial virtual complexes of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`). Its embedding of deformation spaces
`D^{𝒜'}_(I,J,B) → D^𝒜_(I,J,B)`, `(e, t, x) ↦ (e, t, ι_J x)`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding`), is an equivariant map of pairs
over the same subsets of `X`. This file passes it to the deformation pairs and to the partial
virtual complexes (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`).

* **The deformation pairs.** For a subset `K ⊆ X`, the embedding maps the pair
  `(D^{𝒜'}, D^{𝒜'} ∖ Z_K)` to `(D^𝒜, D^𝒜 ∖ Z_K)`, equivariantly for `Γ_B`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairHom`). It commutes with the restrictions
  along inclusions of supports
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairRestriction_comp_deformationPairHom`) and
  with the comparisons behind the interval arrows
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairHom_comp_deformationPairArrow`).
* **The partial virtual complexes.** Taking invariant relative chains, it induces, for every `d`,
  a map of K-presheaves on `X` from the partial virtual complex `R^{𝒜'}_IJ` to `R^𝒜_IJ`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`). Both atlases live on the same
  space, so no pullback of K-presheaves enters. It commutes with the comparisons of partial
  virtual complexes and with the weighted interval arrows
  (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_comp_partialVirtualComplexMap`,
  `TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_comp_partialVirtualComplexArrow`),
  with the same weights `|Γ_(J ∖ J')|⁻¹`, since the groups of `𝒜'` are those of `𝒜`.
* **Functoriality.** The maps of deformation pairs and of partial virtual complexes of the
  identity shrinking are identities, and those of a composite `S'.trans S` are the composites
  (`TauCeti.ImplicitAtlas.Core.Shrinking.refl_partialVirtualComplexHom`,
  `TauCeti.ImplicitAtlas.Core.Shrinking.trans_partialVirtualComplexHom`), since the embeddings of
  deformation spaces are.
* **The physical boundaries.** For a shrinking of atlases with boundary
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking`), `∂X'_J = ι_J⁻¹(∂X_J)`, so the embedding of
  deformation spaces maps the physical boundary `∂ₓD^{𝒜'}` into `∂ₓD^𝒜`, and exactly onto the
  points of its image that lie on `∂ₓD^𝒜`
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.deformationEmbedding_mem_deformationBoundary_iff`).
  It gives the embedding of physical boundaries
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.deformationBoundaryEmbedding`) and a map of the
  physical boundary pairs (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.boundaryPairHom`), an
  instance of the map of pairs along supports `TauCeti.ImplicitAtlas.supportPairPresheafHom`,
  compatible with the inclusions in the deformation pairs and with the comparisons.
* **The boundary and absolute partial complexes.** Taking invariant chains gives the map of
  boundary partial complexes `N'^{𝒜'}_IJ ⟶ N'^𝒜_IJ`
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.boundaryPartialComplexHom`), which commutes with
  the inclusions of the boundary chains `i_*` and with the interval arrows. The induced maps of
  mapping cones are the maps of absolute partial complexes
  `cone (i_*)^{𝒜'}_IJ ⟶ cone (i_*)^𝒜_IJ`
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.absolutePartialVirtualComplexHom`), which extend the
  maps of relative partial complexes through the restrictions `R_IJ ⟶ cone (i_*)_IJ` and commute
  with the interval arrows.

The coefficients are the orientation lines of the obstruction spaces, as in
`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`.

The definitions and proofs adapt those of Tau Ceti's inclusion of the partial virtual complexes of
a restricted atlas, all in the namespace `TauCeti.ImplicitAtlas.Core` of
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`: `deformationPairInclusion`,
`deformationPairRestriction_comp_deformationPairInclusion`,
`deformationPairInclusion_comp_deformationPairArrow`, `partialVirtualComplexInclusion` and its
commutation lemmas
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap` and
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow`. Those on the
physical boundaries follow Tau Ceti's comparisons of the boundary pieces, in the namespace
`TauCeti.ImplicitAtlasWithBoundary` of `TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`:
`boundaryPairInclusion`, `boundaryPairArrow`,
`boundaryPairArrow_app_comp_boundaryPairInclusion_app`,
`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`,
`absolutePartialVirtualComplexArrow` and
`partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5 and 4.2.6 (the
  partial virtual complexes and their interval arrows) and Section 5.2 [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core.Shrinking

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-! ### The deformation pairs -/

/-- An equation between points of `D_(I,J,B)`, read in the ambient space of Tau Ceti's deformation
pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)`, is one in `D_(I,J,B)`. As a `simp` lemma it retypes such an
equation, so that `simp` closes it once its two sides agree: `simp` closes a goal `a = a` only
in a type that it sees without unfolding the deformation pair. -/
@[simp]
theorem _root_.TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_fst_eq_iff (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (Y : SingleObj ((α : B) → Γ α))
    (a b : 𝒜.deformationSpace I hJB) :
    Eq (α := ((𝒜.deformationPairFunctor I hJB K).obj Y).fst) a b ↔ a = b :=
  Iff.rfl

/-- **The map of deformation pairs** `(D^{𝒜'}_(I,J,B), D^{𝒜'}_(I,J,B) ∖ Z_K) ⟶
(D^𝒜_(I,J,B), D^𝒜_(I,J,B) ∖ Z_K)` of a shrinking, for a subset `K ⊆ X`, induced by the embedding
of deformation spaces. It is equivariant for `Γ_B`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationAction`), and a point
outside `Z_K` goes to a point outside `Z_K`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_mem_deformationSupport_iff`). -/
def deformationPairHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    𝒜'.deformationPairFunctor I hJB K ⟶ 𝒜.deformationPairFunctor I hJB K :=
  SingleObj.natTrans (TopPair.ofSubsetMap (TopCat.ofHom (S.deformationEmbedding I hJB))
    fun p hp h ↦ hp ((S.deformationEmbedding_mem_deformationSupport_iff p).1 h)) fun g ↦ by
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun p ↦ S.deformationEmbedding_deformationAction g p)

/-- **Extensionality for maps out of a deformation pair**: two maps of pairs out of
`(D_(I,J,B), D_(I,J,B) ∖ Z_K)` are equal once their maps of ambient spaces agree at each point of
`D_(I,J,B)`. The points are those of the deformation space, not of the ambient space of the pair,
which is `D_(I,J,B)` only by unfolding the deformation pair functor, so that `simp` lemmas about
points of `D_(I,J,B)` apply to them. -/
theorem _root_.TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_hom_ext (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (y : SingleObj ((α : B) → Γ α)) {Q : TopPair.{u}}
    {f g : (𝒜.deformationPairFunctor I hJB K).obj y ⟶ Q}
    (h : ∀ p : 𝒜.deformationSpace I hJB, TopPair.Hom.fst f p = TopPair.Hom.fst g p) : f = g :=
  TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ h)

/-- The identity of a deformation pair is the identity at each point of `D_(I,J,B)`. It is not a
`simp` lemma, since `simp` first rewrites its left side by `TopPair.Hom.fst_id`; it is meant for
`simp [-TopPair.Hom.fst_id, deformationPairFunctor_obj_id_fst_apply]` after
`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_hom_ext`, where the point does not have
the type that `ConcreteCategory.id_apply` asks for. -/
theorem _root_.TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_id_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst (𝟙 ((𝒜.deformationPairFunctor I hJB K).obj y)) p) p :=
  rfl

/-- A composite of maps of pairs out of a deformation pair through another deformation pair,
at a point of `D^{𝒜'}_(I,J,B)`, with the intermediate point read in `D^𝒜_(I,J,B)`. It is not a
`simp` lemma, since `simp` first rewrites its left side by `TopPair.Hom.fst_comp`; it is meant for
`simp [-TopPair.Hom.fst_comp, deformationPairFunctor_obj_comp_fst_apply]`, where the points do not
have the types that `ConcreteCategory.comp_apply` asks for. -/
theorem _root_.TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_comp_fst_apply
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (y : SingleObj ((α : B) → Γ α))
    {Q : TopPair.{u}}
    (f : (𝒜'.deformationPairFunctor I hJB K).obj y ⟶ (𝒜.deformationPairFunctor I hJB K).obj y)
    (g : (𝒜.deformationPairFunctor I hJB K).obj y ⟶ Q) (p : 𝒜'.deformationSpace I hJB) :
    TopPair.Hom.fst (f ≫ g) p =
      TopPair.Hom.fst g (TopPair.Hom.fst f p : 𝒜.deformationSpace I hJB) :=
  rfl

/-- The map of deformation pairs is the embedding of deformation spaces. -/
@[simp]
theorem deformationPairHom_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X) (y : SingleObj ((α : B) → Γ α)) (p : 𝒜'.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB) (TopPair.Hom.fst ((S.deformationPairHom I hJB K).app y) p)
      (S.deformationEmbedding I hJB p) :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜'.deformationSpace I hJB)) _ _ p

variable (𝒜) in
/-- The map of deformation pairs of the identity shrinking is the identity. -/
@[simp]
theorem refl_deformationPairHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    (refl 𝒜).deformationPairHom I hJB K = 𝟙 _ := by
  refine NatTrans.ext (funext fun y ↦ deformationPairFunctor_obj_hom_ext I hJB K y fun p ↦ ?_)
  simp [-TopPair.Hom.fst_id, deformationPairFunctor_obj_id_fst_apply]

/-- The map of deformation pairs of a composite of shrinkings is the composite of their maps. -/
@[simp]
theorem trans_deformationPairHom {T'' : Finset A → Type u} [∀ I, TopologicalSpace (T'' I)]
    [∀ I, T2Space (T'' I)] {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
    {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X} (S' : 𝒜''.Shrinking 𝒜') (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    (S'.trans S).deformationPairHom I hJB K =
      S'.deformationPairHom I hJB K ≫ S.deformationPairHom I hJB K := by
  refine NatTrans.ext (funext fun y ↦ deformationPairFunctor_obj_hom_ext I hJB K y fun p ↦ ?_)
  simp [-TopPair.Hom.fst_comp, deformationPairFunctor_obj_comp_fst_apply]

/-- **The map of deformation pairs commutes with the restrictions** of the deformation pairs along
an inclusion of supports `K ⊆ L`: both composites are induced by the embedding of deformation
spaces. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairHom (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K L : Set X} (h : K ⊆ L) :
    𝒜'.deformationPairRestriction I hJB h ≫ S.deformationPairHom I hJB K =
      S.deformationPairHom I hJB L ≫ 𝒜.deformationPairRestriction I hJB h := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairRestriction_app,
    deformationPairRestriction_app]
  -- Both composites have ambient map `deformationEmbedding`, since the restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- **The map of deformation pairs commutes with the comparisons** of deformation pairs
`D_(I,J,B) → D_(I',J',B)` (`TauCeti.ImplicitAtlas.Core.deformationPairArrow`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationMap`).
-/
@[reassoc]
theorem deformationPairHom_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    S.deformationPairHom I hJB K ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      𝒜'.deformationPairArrow hII' hI'J' hJ'J hJB K ≫
        S.deformationPairHom I' (hJ'J.trans hJB) K := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairArrow_app, deformationPairArrow_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
    (S.deformationEmbedding_deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0).symm)

/-! ### The partial virtual complexes -/

section Complexes

variable (k : Type u) [CommRing k] (d : ℤ)

/-- **The map of partial virtual complexes** `R^{𝒜'}_IJ ⟶ R^𝒜_IJ` of a shrinking, a map of
K-presheaves on `X`: on a compact set `K ⊆ X`, the map of invariant relative chains
`C_(d + m_B - q)(D^{𝒜'}, D^{𝒜'} ∖ Z_K; o_(E_B)^∨)^(Γ_B) →
C_(d + m_B - q)(D^𝒜, D^𝒜 ∖ Z_K; o_(E_B)^∨)^(Γ_B)` induced by the map of deformation pairs. Both
complexes are formed with the same virtual dimension `d`. -/
def partialVirtualComplexHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜'.partialVirtualComplex k d I hJB ⟶ 𝒜.partialVirtualComplex k d I hJB where
  app K := (invariantChainsFunctor ρ k B _).map (S.deformationPairHom I hJB K.unop)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans (F.congr_map ?_) (F.map_comp _ _))
    rw [deformationPairPresheaf_map, deformationPairPresheaf_map]
    exact S.deformationPairRestriction_comp_deformationPairHom I hJB _

variable {k d}

/-- The component at `K` of the map of partial virtual complexes is the map of invariant relative
chains induced by the map of the deformation pairs of `K`. -/
theorem partialVirtualComplexHom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (S.partialVirtualComplexHom k d I hJB).app K =
      (invariantChainsFunctor ρ k B _).map (S.deformationPairHom I hJB K.unop) :=
  (rfl)

variable (𝒜 k d) in
/-- The map of partial virtual complexes of the identity shrinking is the identity. -/
@[simp]
theorem refl_partialVirtualComplexHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (refl 𝒜).partialVirtualComplexHom k d I hJB = 𝟙 _ := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [partialVirtualComplexHom_app, refl_deformationPairHom, NatTrans.id_app]
  exact (invariantChainsFunctor ρ k B _).map_id _

/-- The map of partial virtual complexes of a composite of shrinkings is the composite of their
maps. -/
@[simp]
theorem trans_partialVirtualComplexHom {T'' : Finset A → Type u} [∀ I, TopologicalSpace (T'' I)]
    [∀ I, T2Space (T'' I)] {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
    {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X} (S' : 𝒜''.Shrinking 𝒜') (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    (S'.trans S).partialVirtualComplexHom k d I hJB =
      S'.partialVirtualComplexHom k d I hJB ≫ S.partialVirtualComplexHom k d I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, partialVirtualComplexHom_app, partialVirtualComplexHom_app,
    partialVirtualComplexHom_app, trans_deformationPairHom]
  exact (invariantChainsFunctor ρ k B _).map_comp _ _

/-- **The map of partial virtual complexes commutes with their comparisons** `R_IJ ⟶ R_I'J'`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`), for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem partialVirtualComplexHom_comp_partialVirtualComplexMap {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.partialVirtualComplexHom k d I hJB ≫ 𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB =
      𝒜'.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB ≫
        S.partialVirtualComplexHom k d I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexMap_app,
    partialVirtualComplexMap_app, partialVirtualComplexHom_app, partialVirtualComplexHom_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map (S.deformationPairHom_comp_deformationPairArrow hII' hI'J' hJ'J hJB _)

/-- **The map of partial virtual complexes commutes with the interval arrows**
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`): it commutes with the comparisons, and
the weights `|Γ_(J ∖ J')|⁻¹` are the same, since the groups of `𝒜'` are those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexHom_comp_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.partialVirtualComplexHom k d I hJB ≫
        𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB =
      𝒜'.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB ≫
        S.partialVirtualComplexHom k d I' (hJ'J.trans hJB) := by
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def, Linear.comp_smul,
    Linear.smul_comp, partialVirtualComplexHom_comp_partialVirtualComplexMap]

end Complexes

end TauCeti.ImplicitAtlas.Core.Shrinking

/-! ### The physical boundaries and the absolute partial complexes -/

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)

/-- **The embedding of deformation spaces of a shrinking of atlases with boundary respects the
physical boundaries**: the image `(e, t, ι_J x)` of a point `(e, t, x)` lies on `∂ₓD^𝒜` exactly
when `(e, t, x)` lies on `∂ₓD^{𝒜'}`, since `∂X'_J = ι_J⁻¹(∂X_J)`. -/
theorem deformationEmbedding_mem_deformationBoundary_iff {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜'.deformationSpace I hJB) :
    S.deformationEmbedding I hJB p ∈ 𝒜.deformationBoundary I hJB ↔
      p ∈ 𝒜'.deformationBoundary I hJB := by
  rw [mem_deformationBoundary, mem_deformationBoundary,
    Core.Shrinking.val_deformationEmbedding_apply, S.thickeningMap_mem_boundary_iff]

/-- **The embedding of physical boundaries** `∂ₓD^{𝒜'}_(I,J,B) → ∂ₓD^𝒜_(I,J,B)` of a shrinking of
atlases with boundary: the embedding of deformation spaces `(e, t, x) ↦ (e, t, ι_J x)`
restricted to the physical boundaries. -/
def deformationBoundaryEmbedding (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C(𝒜'.deformationBoundary I hJB, 𝒜.deformationBoundary I hJB) where
  toFun p := ⟨S.deformationEmbedding I hJB p.val,
    (S.deformationEmbedding_mem_deformationBoundary_iff p.val).2 p.property⟩
  continuous_toFun :=
    ((S.deformationEmbedding I hJB).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The embedding of physical boundaries is the embedding of deformation spaces. -/
@[simp]
theorem coe_deformationBoundaryEmbedding_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜'.deformationBoundary I hJB) :
    (S.deformationBoundaryEmbedding I hJB p : 𝒜.deformationSpace I hJB) =
      S.deformationEmbedding I hJB p.val :=
  (rfl)

/-- **The embedding of physical boundaries commutes with the comparison maps of physical boundary
pieces** (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
theorem deformationBoundaryEmbedding_deformationBoundaryMap {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (p : 𝒜'.deformationBoundary I hJB) :
    S.deformationBoundaryEmbedding I' (hJ'J.trans hJB)
        (𝒜'.deformationBoundaryMap hII' hI'J' hJ'J hJB p) =
      𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB (S.deformationBoundaryEmbedding I hJB p) :=
  Subtype.ext <| by
    rw [coe_deformationBoundaryEmbedding_apply, coe_deformationBoundaryMap_apply,
      coe_deformationBoundaryMap_apply, coe_deformationBoundaryEmbedding_apply]
    exact S.deformationEmbedding_deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p.val 0

/-- An equation between points of `∂ₓD`, read in the ambient space of Tau Ceti's physical boundary
pair `(∂ₓD, ∂ₓD ∖ Z_K)`, is one in `∂ₓD`, as in
`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_fst_eq_iff`. -/
@[simp]
theorem _root_.TauCeti.ImplicitAtlasWithBoundary.boundaryPairPresheaf_obj_obj_fst_eq_iff
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) (a b : 𝒜.deformationBoundary I hJB) :
    Eq (α := (((𝒜.boundaryPairPresheaf I hJB).obj K).obj Y).fst) a b ↔ a = b :=
  Iff.rfl

/-- The embedding of physical boundaries maps the complement of `Z_K ∩ ∂ₓD^{𝒜'}` into the
complement of `Z_K ∩ ∂ₓD^𝒜`. -/
theorem mapsTo_deformationBoundaryEmbedding_compl_boundarySupportHom (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    Set.MapsTo (S.deformationBoundaryEmbedding I hJB) (𝒜'.boundarySupportHom I hJB K)ᶜ
      (𝒜.boundarySupportHom I hJB K)ᶜ := fun p hp h ↦ by
  rw [Set.mem_compl_iff, boundarySupportHom_apply, Set.mem_preimage] at hp
  rw [boundarySupportHom_apply, Set.mem_preimage] at h
  exact hp ((S.deformationEmbedding_mem_deformationSupport_iff p.val).1 h)

/-- **The map of physical boundary pairs** `(∂ₓD^{𝒜'}, ∂ₓD^{𝒜'} ∖ Z_K) ⟶ (∂ₓD^𝒜, ∂ₓD^𝒜 ∖ Z_K)` of
a shrinking of atlases with boundary, induced by the embedding of physical boundaries: it is
equivariant for `Γ_B` and natural in the compact set `K ⊆ X`. It is the map of pairs along
supports (`TauCeti.ImplicitAtlas.supportPairPresheafHom`) induced by the embedding. -/
def boundaryPairHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜'.boundaryPairPresheaf I hJB ⟶ 𝒜.boundaryPairPresheaf I hJB :=
  supportPairPresheafHom (S.deformationBoundaryEmbedding I hJB)
    (fun g p ↦ Subtype.ext (S.deformationEmbedding_deformationAction g p.val))
    (S.mapsTo_deformationBoundaryEmbedding_compl_boundarySupportHom I hJB)

/-- The components of the map of physical boundary pairs are the maps of pairs induced by the
embedding of physical boundaries. -/
theorem boundaryPairHom_app_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((S.boundaryPairHom I hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom (S.deformationBoundaryEmbedding I hJB))
        (S.mapsTo_deformationBoundaryEmbedding_compl_boundarySupportHom I hJB K.unop) :=
  supportPairPresheafHom_app_app ..

/-- The map of physical boundary pairs is the embedding of physical boundaries. -/
@[simp]
theorem boundaryPairHom_app_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜'.deformationBoundary I hJB) :
    Eq (α := 𝒜.deformationBoundary I hJB)
      (TopPair.Hom.fst (((S.boundaryPairHom I hJB).app K).app Y) p)
      (S.deformationBoundaryEmbedding I hJB p) :=
  supportPairPresheafHom_app_app_fst_apply ..

/-- **The map of physical boundary pairs commutes with the inclusions of the physical boundaries**
in the deformation pairs: on the physical boundary, the map of deformation pairs
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairHom`) is the map of physical boundary
pairs. -/
theorem boundaryPairHom_app_comp_boundaryPairInclusion_app (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (S.boundaryPairHom I hJB).app K ≫ (𝒜.boundaryPairInclusion I hJB).app K =
      (𝒜'.boundaryPairInclusion I hJB).app K ≫ S.deformationPairHom I hJB K.unop := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  -- The second composite passes through `(deformationPairPresheaf I hJB).obj K`, which is the
  -- domain `deformationPairFunctor I hJB K.unop` of `deformationPairHom` only by definition, so
  -- its `NatTrans.comp_app` is given its arguments explicitly.
  rw [NatTrans.comp_app, NatTrans.comp_app ((𝒜'.boundaryPairInclusion I hJB).app K)
    (S.deformationPairHom I hJB K.unop), TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
  refine (ConcreteCategory.comp_apply _ _ p).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ p).symm)
  -- Both sides are `(e, t, ι_J x)`. The goal is well typed only up to unfolding the deformation
  -- pairs, so `rw` cannot act on it, and the steps are chained as terms.
  exact (congrArg _ (S.boundaryPairHom_app_app_fst_apply I hJB K Y p)).trans
    ((boundaryPairInclusion_app_app_fst_apply _ I hJB K Y _).trans
      ((S.coe_deformationBoundaryEmbedding_apply p).trans
        ((S.deformationPairHom_app_fst_apply I hJB K.unop Y p.val).symm.trans
          (congrArg _ (boundaryPairInclusion_app_app_fst_apply _ I hJB K Y p).symm))))

/-- `Shrinking.boundaryPairHom_app_comp_boundaryPairInclusion_app`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the right side is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ h`.
theorem boundaryPairHom_app_comp_boundaryPairInclusion_app_assoc (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {F : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}}
    (h : 𝒜.deformationPairFunctor I hJB K.unop ⟶ F) :
    (S.boundaryPairHom I hJB).app K ≫ (𝒜.boundaryPairInclusion I hJB).app K ≫ h =
      (𝒜'.boundaryPairInclusion I hJB).app K ≫ S.deformationPairHom I hJB K.unop ≫ h := by
  apply reassoc_of% @boundaryPairHom_app_comp_boundaryPairInclusion_app

/-- **The map of physical boundary pairs commutes with their comparisons**
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`), for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem boundaryPairHom_comp_boundaryPairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.boundaryPairHom I hJB ≫ 𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB =
      𝒜'.boundaryPairArrow hII' hI'J' hJ'J hJB ≫ S.boundaryPairHom I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun Y ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    boundaryPairArrow_app_app, boundaryPairArrow_app_app, boundaryPairHom_app_app,
    boundaryPairHom_app_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
    (S.deformationBoundaryEmbedding_deformationBoundaryMap hII' hI'J' hJ'J hJB p).symm)

section Complexes

variable (k : Type u) [CommRing k]

/-- **The map of boundary partial complexes** `N'^{𝒜'}_IJ ⟶ N'^𝒜_IJ` of a shrinking of atlases with
boundary, a map of K-presheaves on `X`: on a compact set `K`, the map of invariant relative chains
of the physical boundary pairs induced by the map of physical boundary pairs. -/
def boundaryPartialComplexHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜'.boundaryPartialComplex k I hJB ⟶ 𝒜.boundaryPartialComplex k I hJB :=
  Functor.whiskerRight (S.boundaryPairHom I hJB) _

variable {k}

/-- The component at `K` of the map of boundary partial complexes is the map of invariant chains
induced by the map of the physical boundary pairs of `K`. -/
theorem boundaryPartialComplexHom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (S.boundaryPartialComplexHom k I hJB).app K =
      (invariantChainsFunctor ρ k B _).map ((S.boundaryPairHom I hJB).app K) :=
  (rfl)

/-- **The map of boundary partial complexes commutes with the inclusions of the boundary chains**
`i_* : N'_IJ ⟶ R_IJ` (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexInclusion`): it is
the map of partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`) on the boundary chains. -/
@[reassoc]
theorem boundaryPartialComplexHom_comp_boundaryPartialComplexInclusion (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    S.boundaryPartialComplexHom k I hJB ≫ 𝒜.boundaryPartialComplexInclusion k I hJB =
      𝒜'.boundaryPartialComplexInclusion k I hJB ≫ S.partialVirtualComplexHom k d I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialComplexHom_app,
    boundaryPartialComplexInclusion_app, boundaryPartialComplexInclusion_app,
    Core.Shrinking.partialVirtualComplexHom_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map (S.boundaryPairHom_app_comp_boundaryPairInclusion_app I hJB K)

/-- **The map of boundary partial complexes commutes with their comparisons**
`N'_IJ ⟶ N'_I'J'` (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem boundaryPartialComplexHom_comp_boundaryPartialComplexMap {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.boundaryPartialComplexHom k I hJB ≫ 𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB =
      𝒜'.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB ≫
        S.boundaryPartialComplexHom k I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialComplexMap_app,
    boundaryPartialComplexMap_app, boundaryPartialComplexHom_app, boundaryPartialComplexHom_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map
    (NatTrans.congr_app (S.boundaryPairHom_comp_boundaryPairArrow hII' hI'J' hJ'J hJB) K)

/-- **The map of boundary partial complexes commutes with their interval arrows**
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexArrow`): it commutes with the
comparisons, and the weights `|Γ_(J ∖ J')|⁻¹` are the same for both atlases. -/
@[reassoc]
theorem boundaryPartialComplexHom_comp_boundaryPartialComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.boundaryPartialComplexHom k I hJB ≫
        𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB =
      𝒜'.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB ≫
        S.boundaryPartialComplexHom k I' (hJ'J.trans hJB) := by
  rw [boundaryPartialComplexArrow_def, boundaryPartialComplexArrow_def, Linear.comp_smul,
    Linear.smul_comp, boundaryPartialComplexHom_comp_boundaryPartialComplexMap]

variable (k)

/-- **The map of absolute partial virtual complexes** `cone (i_*)^{𝒜'}_IJ ⟶ cone (i_*)^𝒜_IJ` of a
shrinking of atlases with boundary, a map of K-presheaves on `X`: on a compact set `K`, the map of
mapping cones induced by the maps of boundary and of relative partial complexes, which commute
with the inclusions of the boundary chains
(`boundaryPartialComplexHom_comp_boundaryPartialComplexInclusion`). -/
def absolutePartialVirtualComplexHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜'.absolutePartialVirtualComplex k I hJB ⟶ 𝒜.absolutePartialVirtualComplex k I hJB where
  app K := CochainComplex.mappingCone.map _ _ ((S.boundaryPartialComplexHom k I hJB).app K)
    ((S.partialVirtualComplexHom k d I hJB).app K)
    (NatTrans.congr_app
      (S.boundaryPartialComplexHom_comp_boundaryPartialComplexInclusion I hJB) K).symm
  naturality K L h := by
    -- Both composites are the map of mapping cones induced by the composite squares.
    rw [absolutePartialVirtualComplex_map, absolutePartialVirtualComplex_map]
    refine (CochainComplex.mappingCone.map_comp ..).symm.trans
      (Eq.trans ?_ (CochainComplex.mappingCone.map_comp ..))
    congr 1 <;> exact NatTrans.naturality _ _

variable {k}

/-- On a compact set `K`, the map of absolute partial virtual complexes is the map of mapping
cones induced by the maps of boundary and of relative partial complexes. -/
theorem absolutePartialVirtualComplexHom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (S.absolutePartialVirtualComplexHom k I hJB).app K =
      CochainComplex.mappingCone.map _ _ ((S.boundaryPartialComplexHom k I hJB).app K)
        ((S.partialVirtualComplexHom k d I hJB).app K)
        (NatTrans.congr_app
          (S.boundaryPartialComplexHom_comp_boundaryPartialComplexInclusion I hJB) K).symm :=
  (rfl)

/-- **The map of absolute partial complexes extends the map of relative partial complexes**: the
restriction `R_IJ ⟶ cone (i_*)_IJ` from the relative to the absolute partial complex
(`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexToAbsolute`) commutes with the maps of a
shrinking. -/
@[reassoc]
theorem partialVirtualComplexHom_comp_partialVirtualComplexToAbsolute (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    S.partialVirtualComplexHom k d I hJB ≫ 𝒜.partialVirtualComplexToAbsolute k I hJB =
      𝒜'.partialVirtualComplexToAbsolute k I hJB ≫ S.absolutePartialVirtualComplexHom k I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexToAbsolute_app,
    partialVirtualComplexToAbsolute_app, absolutePartialVirtualComplexHom_app]
  exact (CochainComplex.mappingCone.inr_desc _ _ _ _).symm

/-- **The map of absolute partial complexes commutes with their interval arrows**
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexArrow`), as the maps of boundary
and of relative partial complexes do. -/
@[reassoc]
theorem absolutePartialVirtualComplexHom_comp_absolutePartialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    S.absolutePartialVirtualComplexHom k I hJB ≫
        𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB =
      𝒜'.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB ≫
        S.absolutePartialVirtualComplexHom k I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, absolutePartialVirtualComplexHom_app,
    absolutePartialVirtualComplexHom_app, absolutePartialVirtualComplexArrow_app,
    absolutePartialVirtualComplexArrow_app]
  refine (CochainComplex.mappingCone.map_comp ..).symm.trans
    (Eq.trans ?_ (CochainComplex.mappingCone.map_comp ..))
  congr 1
  · exact NatTrans.congr_app
      (S.boundaryPartialComplexHom_comp_boundaryPartialComplexArrow hΓ hII' hI'J' hJ'J hJB) K
  · exact NatTrans.congr_app (S.partialVirtualComplexHom_comp_partialVirtualComplexArrow hΓ
      hII' hI'J' hJ'J hJB) K

end Complexes

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
