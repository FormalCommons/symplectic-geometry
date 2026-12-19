/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Shrinking
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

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

The coefficients are the orientation lines of the obstruction spaces, as in
`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`.

The definitions and proofs adapt those of Tau Ceti's inclusion of the partial virtual complexes of
a restricted atlas: `TauCeti.ImplicitAtlas.Core.deformationPairInclusion`,
`TauCeti.ImplicitAtlas.Core.deformationPairRestriction_comp_deformationPairInclusion`,
`TauCeti.ImplicitAtlas.Core.deformationPairInclusion_comp_deformationPairArrow`,
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion` and its commutation lemmas
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_pullback_map_
partialVirtualComplexMap` and `TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_
pullback_map_partialVirtualComplexArrow`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`).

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

/-- **The map of deformation pairs** `(D^{𝒜'}_(I,J,B), D^{𝒜'}_(I,J,B) ∖ Z_K) ⟶
(D^𝒜_(I,J,B), D^𝒜_(I,J,B) ∖ Z_K)` of a shrinking, for a subset `K ⊆ X`, induced by the embedding
of deformation spaces. It is equivariant for `Γ_B`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationAction`), and a point
outside `Z_K` goes to a point outside `Z_K`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_mem_deformationSupport_iff`). -/
def deformationPairHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    𝒜'.deformationPairFunctor I hJB K ⟶ 𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap (TopCat.ofHom (S.deformationEmbedding I hJB))
    fun p hp h ↦ hp ((S.deformationEmbedding_mem_deformationSupport_iff p).1 h)
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun p ↦ S.deformationEmbedding_deformationAction g p)

/-- The map of deformation pairs is the embedding of deformation spaces. -/
@[simp]
theorem deformationPairHom_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X) (y : SingleObj ((α : B) → Γ α)) (p : 𝒜'.deformationSpace I hJB) :
    TopPair.Hom.fst ((S.deformationPairHom I hJB K).app y) p = S.deformationEmbedding I hJB p :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜'.deformationSpace I hJB)) _ _ p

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

end
