/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Reindex

/-!
# Tau Ceti's two models of the boundary partial complexes agree

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `(X, ∂X)`, and let
`I ⊆ J ⊆ B` be finite sets of indices, `m_B = dim E_B`. Tau Ceti builds the boundary chains of
`𝒜` (Pardon, Definition 4.2.5) in two ways:

* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex` takes, on a compact set
  `K ⊆ X`, the partial virtual complex of the boundary atlas `𝒜.boundaryAtlas` at `K ∩ ∂X`:
  the invariant chains of the pair `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X))` on the deformation space `D^∂` of
  the boundary atlas, in cochain degrees `(d - 1) + m_B - •`;
* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex` takes the invariant chains of the
  pair `(∂ₓD, ∂ₓD ∖ Z_K)` on the physical boundary `∂ₓD ⊆ D_(I,J,B)`, in cochain degrees
  `d + m_B - •`.

This file identifies the first with the shift by `1` of the second, as K-presheaves of cochain
complexes.

* `deformationBoundaryHomeomorph`: the inclusion `D^∂ → D_(I,J,B)`
  (`deformationBoundaryInclusion`), a closed embedding onto `∂ₓD`, as a homeomorphism
  `D^∂ ≃ₜ ∂ₓD`, which is `Γ_B`-equivariant (`deformationBoundaryHomeomorph_smul`).
* `boundaryDeformationPairIso`: the induced isomorphism of `Γ_B`-equivariant pairs between
  `K ↦ (D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X))` and `K ↦ (∂ₓD, ∂ₓD ∖ Z_K)` (`boundaryPairPresheaf`), natural in
  `K`. Followed by the inclusion `∂ₓD ⊆ D_(I,J,B)` (`boundaryPairInclusion`), it is the inclusion
  of the boundary deformation pairs `deformationBoundaryPairInclusion`
  (`boundaryDeformationPairIso_hom_app_comp_boundaryPairInclusion_app`).
* `boundaryPartialVirtualComplexIso`: the isomorphism of K-presheaves
  `boundaryPartialVirtualComplex ≅ boundaryPartialComplex ⋙ shiftFunctor _ 1`, the image of
  `boundaryDeformationPairIso` under the invariant chains, followed by Tau Ceti's reindexing of
  the invariant chains `TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso` with shift `-1`.
  In cochain degree `q` it is `(-1)^(q + 1)` times the map of invariant chains of dimension
  `d - 1 + m_B - q` (`boundaryPartialVirtualComplexIso_hom_app_f`). The sign is that of
  the reindexing (`invariantChainsFunctorReindexIso_hom_app_f`), which matches the differential
  of the shift, negated in Mathlib's convention, with that of the complex in the lower degrees.

These isomorphisms respect the interval structure and the boundary chain maps.

* `boundaryDeformationPairIso_hom_app_comp_boundaryPairArrow_app`: the isomorphism of pairs
  carries the comparison of deformation pairs of the boundary atlas to `boundaryPairArrow`, since
  `deformationBoundaryInclusion` commutes with the comparison maps
  (`deformationBoundaryInclusion_deformationMap`). Its proof follows Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryPairInclusion_comp_deformationPairArrow`.
* `boundaryPartialVirtualDiagramIso`: the isomorphism of interval diagrams from Tau Ceti's
  `boundaryPartialVirtualDiagram` to `boundaryPartialComplexDiagram` followed by the shift by `1`
  on each value. Its components are `boundaryPartialVirtualComplexIso`, which carries the interval
  arrows of the boundary atlas in dimension `d - 1` to the shifts of `boundaryPartialComplexArrow`
  (`boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexArrow_app`): both carry
  the weight `|Γ_(J ∖ J')|⁻¹`.
* `boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom`: under this
  isomorphism and the reindexing of the partial virtual diagram from dimension `d - 1` to the
  shift by `1` of dimension `d` (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`),
  Tau Ceti's boundary chain maps `boundaryPartialVirtualDiagramι` are the shift by `1` of the
  inclusion of the boundary chains `boundaryPartialComplexDiagramInclusion`. The square has no
  sign, as both reindexings are that of the invariant chains with shift `-1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  (the boundary partial complexes) and 4.2.6 (their interval arrows).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set Topology

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The deformation spaces of the boundary atlas and the physical boundary -/

/-- **The deformation space of the boundary atlas is the physical boundary**: the inclusion
`D^∂_(I,J,B) → D_(I,J,B)` (`deformationBoundaryInclusion`), a closed embedding with image
`∂ₓD_(I,J,B)`, as a homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)`. -/
def deformationBoundaryHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryAtlas.deformationSpace I hJB ≃ₜ 𝒜.deformationBoundary I hJB :=
  ((𝒜.isClosedEmbedding_deformationBoundaryInclusion I hJB).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (𝒜.range_deformationBoundaryInclusion I hJB))

/-- The homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)`, read in `D_(I,J,B)`, is the inclusion
`deformationBoundaryInclusion`. -/
@[simp]
theorem coe_deformationBoundaryHomeomorph_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    (𝒜.deformationBoundaryHomeomorph I hJB p : 𝒜.deformationSpace I hJB) =
      𝒜.deformationBoundaryInclusion I hJB p :=
  (rfl)

/-- The homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)` is `Γ_B`-equivariant. -/
theorem deformationBoundaryHomeomorph_smul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    𝒜.deformationBoundaryHomeomorph I hJB (g • p) =
      g • 𝒜.deformationBoundaryHomeomorph I hJB p :=
  Subtype.ext ((deformationBoundaryInclusion_deformationAction g p).trans
    (deformationSpace_smul_def g _).symm)

/-- The inclusion `D^∂_(I,J,B) → D_(I,J,B)` sends the inverse of the homeomorphism
`D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)` at a point of `∂ₓD_(I,J,B)` back to that point. -/
@[simp]
theorem deformationBoundaryInclusion_deformationBoundaryHomeomorph_symm_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (q : 𝒜.deformationBoundary I hJB) :
    𝒜.deformationBoundaryInclusion I hJB ((𝒜.deformationBoundaryHomeomorph I hJB).symm q) =
      q.val := by
  rw [← coe_deformationBoundaryHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)` sends a point into the support
`Z_K ∩ ∂ₓD` of a compact set `K ⊆ X` exactly when the point lies in the support of `K ∩ ∂X` for
the boundary atlas. -/
theorem deformationBoundaryHomeomorph_mem_boundarySupportHom_iff (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    𝒜.deformationBoundaryHomeomorph I hJB p ∈ 𝒜.boundarySupportHom I hJB K ↔
      p ∈ 𝒜.boundaryAtlas.deformationSupport I hJB
        (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K : Set bd) := by
  rw [boundarySupportHom_apply, mem_preimage, coe_deformationBoundaryHomeomorph_apply,
    deformationBoundaryInclusion_mem_deformationSupport_iff, Compacts.coe_properPreimage,
    Compacts.carrier_eq_coe]

/-! ### The pairs -/

/-- **The boundary deformation pair of `K` is the physical boundary pair of `K`**: for a compact
set `K ⊆ X`, the homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)` induces an isomorphism of
`Γ_B`-equivariant pairs `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X)) ≅ (∂ₓD, ∂ₓD ∖ Z_K)`. -/
def boundaryDeformationPairFunctorIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.boundaryAtlas.deformationPairFunctor I hJB
        (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K) ≅
      (𝒜.boundaryPairPresheaf I hJB).obj (op K) :=
  NatIso.ofComponents (fun _ ↦ TopPair.ofSubsetIso (𝒜.deformationBoundaryHomeomorph I hJB)
      fun p ↦ (𝒜.deformationBoundaryHomeomorph_mem_boundarySupportHom_iff I hJB K p).not.symm)
    fun g ↦ by
      rw [TopPair.ofSubsetIso_hom]
      refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _
        fun p ↦ ?_) ..
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact 𝒜.deformationBoundaryHomeomorph_smul I hJB g p

/-- The components of the isomorphism of pairs of `K` are the maps of pairs induced by the
homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)`. -/
theorem boundaryDeformationPairFunctorIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.boundaryDeformationPairFunctorIso I hJB K).hom.app Y =
      TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationBoundaryHomeomorph I hJB).toContinuousMap)
        fun p hp ↦
          (𝒜.deformationBoundaryHomeomorph_mem_boundarySupportHom_iff I hJB K p).not.2 hp :=
  TopPair.ofSubsetIso_hom _ _

/-- **The boundary deformation pairs are the physical boundary pairs**: the isomorphism of
`Γ_B`-equivariant pairs `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X)) ≅ (∂ₓD, ∂ₓD ∖ Z_K)` induced by the
homeomorphism `D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)`, natural in the compact set `K ⊆ X`. Its source is the
K-presheaf of deformation pairs of the boundary atlas pushed forward along `∂X ⊆ X`, its target
`boundaryPairPresheaf`. -/
def boundaryDeformationPairIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).functor.op ⋙
        𝒜.boundaryAtlas.deformationPairPresheaf I hJB ≅ 𝒜.boundaryPairPresheaf I hJB :=
  NatIso.ofComponents (fun K ↦ 𝒜.boundaryDeformationPairFunctorIso I hJB K.unop) fun h ↦ by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, boundaryDeformationPairFunctorIso_hom_app,
      boundaryDeformationPairFunctorIso_hom_app]
    -- Both composites have ambient map the homeomorphism, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The component at `K` of the isomorphism of the K-presheaves of pairs is the isomorphism of the
pairs of `K`. -/
theorem boundaryDeformationPairIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryDeformationPairIso I hJB).hom.app K =
      (𝒜.boundaryDeformationPairFunctorIso I hJB K.unop).hom :=
  NatIso.ofComponents_hom_app _ _ _

-- Only the `_assoc` form is `@[simp]`: the type of the right-hand side agrees with the type of
-- the equation only after unfolding definitions, not reducibly, so rewriting with this form
-- leaves a goal `a = a` that simp does not close.
/-- **The isomorphism of pairs followed by the inclusion of the physical boundary is the inclusion
of the boundary deformation pairs**: on a compact set `K ⊆ X`, composing
`(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X)) ≅ (∂ₓD, ∂ₓD ∖ Z_K)` with the inclusion
`(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D, D ∖ Z_K)` (`boundaryPairInclusion`) gives
`deformationBoundaryPairInclusion`. -/
@[reassoc]
theorem boundaryDeformationPairIso_hom_app_comp_boundaryPairInclusion_app (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryDeformationPairIso I hJB).hom.app K ≫ (𝒜.boundaryPairInclusion I hJB).app K =
      𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
        (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
        (Compacts.coe_properPreimage _ _).superset := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ ?_))
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    boundaryDeformationPairIso_hom_app, boundaryDeformationPairFunctorIso_hom_app]
  -- `rw` cannot rewrite inside the remaining maps of pairs, whose types are the values of the pair
  -- functors only up to unfolding; the equalities are composed as terms instead.
  exact (boundaryPairInclusion_app_app_fst_apply 𝒜 I hJB K Y _).trans
    ((congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ p)).trans
      (deformationBoundaryPairInclusion_app_fst_apply 𝒜 I hJB _ Y p).symm)

attribute [simp] boundaryDeformationPairIso_hom_app_comp_boundaryPairInclusion_app_assoc

/-- **The isomorphism of pairs commutes with the comparisons of pairs**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a compact set `K ⊆ X`: the comparison of deformation pairs of the
boundary atlas at `K ∩ ∂X` corresponds, under `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X)) ≅ (∂ₓD, ∂ₓD ∖ Z_K)`, to
the comparison of the physical boundary pairs `boundaryPairArrow`, since the inclusion
`D^∂ → D` commutes with the comparison maps (`deformationBoundaryInclusion_deformationMap`). -/
@[reassoc]
theorem boundaryDeformationPairIso_hom_app_comp_boundaryPairArrow_app {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    𝒜.boundaryAtlas.deformationPairArrow hII' hI'J' hJ'J hJB
          (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop) ≫
        (𝒜.boundaryDeformationPairIso I' (hJ'J.trans hJB)).hom.app K =
      (𝒜.boundaryDeformationPairIso I hJB).hom.app K ≫
        (𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  -- The source of the isomorphism of pairs is the deformation pair of the boundary atlas only by
  -- definition (`deformationPairPresheaf_obj`), so `NatTrans.comp_app` is applied as a term.
  refine (NatTrans.comp_app _ _ Y).trans (Eq.trans ?_ (NatTrans.comp_app _ _ Y).symm)
  rw [deformationPairArrow_app, boundaryDeformationPairIso_hom_app,
    boundaryDeformationPairIso_hom_app, boundaryDeformationPairFunctorIso_hom_app,
    boundaryDeformationPairFunctorIso_hom_app, boundaryPairArrow_app_app]
  -- Both composites have ambient map `p ↦ (e, t, ψ_J'J(x))` on `D^∂`, read in `D`.
  refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _
    fun p ↦ Subtype.ext ?_)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact (deformationBoundaryInclusion_deformationMap p 0).trans
    ((congrArg (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl · 0)
      (𝒜.coe_deformationBoundaryHomeomorph_apply I hJB p).symm).trans
    (coe_deformationBoundaryMap_apply hII' hI'J' hJ'J hJB _).symm)

/-! ### The boundary partial complexes -/

section Complexes

variable (k : Type u) [CommRing k]

/-- **The boundary partial complex is the shift of Tau Ceti's boundary complex** on the physical
boundary: for `I ⊆ J ⊆ B`, the isomorphism of K-presheaves on `X`
`N_IJ ≅ N'_IJ[1]` between `boundaryPartialVirtualComplex`, the invariant chains of the
deformation pairs of the boundary atlas at `K ∩ ∂X` in cochain degrees `(d - 1) + m_B - •`, and
the shift by `1` of `boundaryPartialComplex`, the invariant chains of `(∂ₓD, ∂ₓD ∖ Z_K)` in
cochain degrees `d + m_B - •`. It is the image of `boundaryDeformationPairIso` under the invariant
chains, followed by the reindexing `invariantChainsFunctorReindexIso` with shift `-1`. That
reindexing carries the factor `(-1).negOnePow = -1`, and Mathlib's shift negates the differential;
in cochain degree `q` the isomorphism is `(-1)^(q + 1)` times the map of invariant chains
(`boundaryPartialVirtualComplexIso_hom_app_f`). -/
def boundaryPartialVirtualComplexIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPartialVirtualComplex k I hJB ≅
      𝒜.boundaryPartialComplex k I hJB ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) :=
  Functor.isoWhiskerRight (𝒜.boundaryDeformationPairIso I hJB)
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≪≫
    Functor.isoWhiskerLeft (𝒜.boundaryPairPresheaf I hJB)
      (invariantChainsFunctorReindexIso ρ k B (-1) (by ring))

/-- The component at `K` of the isomorphism `N_IJ ≅ N'_IJ[1]` is the map of invariant chains
induced by the isomorphism of pairs of `K`, followed by the reindexing of the invariant chains of
`(∂ₓD, ∂ₓD ∖ Z_K)`. -/
theorem boundaryPartialVirtualComplexIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexIso k I hJB).hom.app K =
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          ((𝒜.boundaryDeformationPairIso I hJB).hom.app K) ≫
        (invariantChainsFunctorReindexIso ρ k B (-1) (by ring)).hom.app
          ((𝒜.boundaryPairPresheaf I hJB).obj K) :=
  (rfl)

/-- **The sign of the isomorphism `N_IJ ≅ N'_IJ[1]` in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` is `(-1)^(q + 1)` times the composite of the
identification of the term of degree `q` of `N_IJ(K)` with the invariant chains of dimension `i`
of `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X))`, the map induced on them by the homeomorphism
`D^∂_(I,J,B) ≃ₜ ∂ₓD_(I,J,B)`, and the identification of the invariant chains of dimension `i` of
`(∂ₓD, ∂ₓD ∖ Z_K)` with the term of degree `q + 1` of `N'_IJ(K)`, which is the term of degree `q`
of its shift. As for Tau Ceti's `virtualComplexReindexIso_hom_app_f`, the sign is that of the
reindexing of the invariant chains (`invariantChainsFunctorReindexIso_hom_app_f`). -/
theorem boundaryPartialVirtualComplexIso_hom_app_f (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + 1) :
    ((𝒜.boundaryPartialVirtualComplexIso k I hJB).hom.app K).f q =
      (q + 1).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (𝒜.boundaryAtlas.deformationPairFunctor I hJB
              (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
                K.unop)))).extendXIso _ hq).hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryDeformationPairIso I hJB).hom.app K))).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryPairPresheaf I hJB).obj K))).extendXIso _ hq').inv) := by
  have hq'' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i =
      q + -(-1) := by rw [hq', neg_neg]
  have hsign : ((-1) * (q - -1)).negOnePow = (q + 1).negOnePow := by
    rw [neg_one_mul, Int.negOnePow_neg, sub_neg_eq_add]
  rw [boundaryPartialVirtualComplexIso_hom_app, HomologicalComplex.comp_f,
    invariantChainsFunctor_map, HomologicalComplex.extendMap_f _ _ hq,
    invariantChainsFunctorReindexIso_hom_app_f ρ k B (-1) _ _ hq hq'', hsign]
  refine (Linear.comp_units_smul _ _ _).trans (congrArg _ ?_)
  -- The values of the invariant chains are the extensions of the limits by definition
  -- (`invariantChainsFunctor_obj`), which `rw` cannot see through.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))))

variable {k}

/-- **The comparison of the boundary chains commutes with the comparisons of partial complexes**,
for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a compact set `K ⊆ X`: the isomorphism `N_IJ ≅ N'_IJ[1]` carries the
comparison of partial virtual complexes of the boundary atlas, in dimension `d - 1` at
`K ∩ ∂X`, to the shift of the comparison of the boundary partial complexes
`boundaryPartialComplexMap`. -/
@[reassoc]
theorem boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexMap_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryAtlas.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexIso k I' (hJ'J.trans hJB)).hom.app K =
      (𝒜.boundaryPartialVirtualComplexIso k I hJB).hom.app K ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).map
          ((𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB).app K) := by
  rw [partialVirtualComplexMap_app, boundaryPartialVirtualComplexIso_hom_app,
    boundaryPartialVirtualComplexIso_hom_app, boundaryPartialComplexMap_app]
  -- The source of the comparison is the invariant chains of the deformation pairs of the boundary
  -- atlas, the source of the isomorphism of pairs only by definition
  -- (`deformationPairPresheaf_obj`), so the composites are rearranged as terms rather than by `rw`.
  let F := invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  exact (F.map_comp_assoc _ _ _).symm.trans ((congrArg (F.map · ≫ _)
    (𝒜.boundaryDeformationPairIso_hom_app_comp_boundaryPairArrow_app hII' hI'J' hJ'J hJB K)).trans
      ((F.map_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((invariantChainsFunctorReindexIso ρ k B (-1) _).hom.naturality _)).trans
          (Category.assoc _ _ _).symm)))

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The comparison of the boundary chains commutes with the interval arrows**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a compact set `K ⊆ X`: the isomorphism `N_IJ ≅ N'_IJ[1]` carries the
interval arrow of the boundary atlas, in dimension `d - 1` at `K ∩ ∂X`, to the shift of the
interval arrow `boundaryPartialComplexArrow`. Both carry the weight `|Γ_(J ∖ J')|⁻¹`, and their
comparisons correspond by
`boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexMap_app`. -/
@[reassoc]
theorem boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexArrow_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexIso k I' (hJ'J.trans hJB)).hom.app K =
      (𝒜.boundaryPartialVirtualComplexIso k I hJB).hom.app K ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).map
          ((𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K) := by
  rw [partialVirtualComplexArrow_def, boundaryPartialComplexArrow_def, NatTrans.app_smul,
    NatTrans.app_smul, Functor.map_smul]
  exact (Linear.smul_comp ..).trans ((congrArg (_ • ·)
    (𝒜.boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexMap_app hII' hI'J'
      hJ'J hJB K)).trans (Linear.comp_smul ..).symm)

/-- **The comparison of the boundary chains commutes with the boundary chain maps**, for
`I ⊆ J ⊆ B` and a compact set `K ⊆ X`: the boundary chain map `N_IJ ⟶ R_IJ^(d-1)`
(`boundaryPartialVirtualComplexι`), followed by the reindexing `R_IJ^(d-1) ≅ R_IJ^d[1]`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`), is the isomorphism
`N_IJ ≅ N'_IJ[1]` followed by the shift of the inclusion of the boundary chains
`i_* : N'_IJ ⟶ R_IJ^d`. There is no sign: both reindexings are that of the invariant chains with
shift `-1`. -/
@[reassoc]
theorem boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexReindexIso_hom_app
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (𝒜.partialVirtualComplexReindexIso k I hJB (-1) (sub_eq_add_neg d 1).symm).hom.app K =
      (𝒜.boundaryPartialVirtualComplexIso k I hJB).hom.app K ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).map
          ((𝒜.boundaryPartialComplexInclusion k I hJB).app K) := by
  rw [boundaryPartialVirtualComplexι_app, partialVirtualComplexReindexIso_hom_app,
    boundaryPartialVirtualComplexIso_hom_app, boundaryPartialComplexInclusion_app]
  -- As in `boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexMap_app`, the
  -- composites are rearranged as terms.
  let F := invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  exact (congrArg (F.map · ≫ _)
    (𝒜.boundaryDeformationPairIso_hom_app_comp_boundaryPairInclusion_app I hJB K).symm).trans
      ((F.map_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((invariantChainsFunctorReindexIso ρ k B (-1) _).hom.naturality _)).trans
          (Category.assoc _ _ _).symm))

end Complexes

/-! ### The interval diagrams -/

section Diagrams

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The diagram of boundary partial complexes is the shift of Tau Ceti's boundary diagram**: for
a finite set `B` of indices, the isomorphism of interval diagrams from
`boundaryPartialVirtualDiagram`, the partial virtual complexes of the boundary atlas in dimension
`d - 1` pushed forward along `∂X ⊆ X`, to the diagram of boundary partial complexes
`boundaryPartialComplexDiagram` followed by the shift by `1` on each value. On each interval
`I ⊆ J` it is `boundaryPartialVirtualComplexIso`, which commutes with the weighted interval arrows
(`boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexArrow_app`). -/
def boundaryPartialVirtualDiagramIso :
    𝒜.boundaryPartialVirtualDiagram k hΓ B ≅
      𝒜.boundaryPartialComplexDiagram k hΓ B ⋙
        (Functor.whiskeringRight _ _ _).obj
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) :=
  NatIso.ofComponents
    (fun x ↦ 𝒜.boundaryPartialVirtualComplexIso k x.unop.fst.val x.unop.snd.property)
    fun f ↦ NatTrans.ext (funext fun K ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialVirtualDiagram_map_app]
      exact boundaryPartialVirtualComplexIso_hom_app_comp_boundaryPartialComplexArrow_app 𝒜 hΓ
        _ _ _ _ K)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of `boundaryPartialVirtualDiagramIso` at an interval `I ⊆ J` is the isomorphism
`N_IJ ≅ N'_IJ[1]`. -/
theorem boundaryPartialVirtualDiagramIso_hom_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property ⟶
        𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
      ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom.app x)
      (𝒜.boundaryPartialVirtualComplexIso k x.unop.fst.val x.unop.snd.property).hom :=
  (rfl)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of the inverse of `boundaryPartialVirtualDiagramIso` at an interval `I ⊆ J` is
the inverse of the isomorphism `N_IJ ≅ N'_IJ[1]`. -/
theorem boundaryPartialVirtualDiagramIso_inv_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) ⟶
        𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property)
      ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).inv.app x)
      (𝒜.boundaryPartialVirtualComplexIso k x.unop.fst.val x.unop.snd.property).inv :=
  (rfl)

/-- **The boundary chain maps are the shifted inclusions of the boundary chains**, as maps of
interval diagrams: Tau Ceti's `boundaryPartialVirtualDiagramι`, into the partial virtual diagram
of dimension `d - 1`, followed by its reindexing to the shift by `1` of the partial virtual
diagram of dimension `d` (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`), is
`boundaryPartialVirtualDiagramIso` followed by the shift by `1` of the inclusion of the boundary
chains `boundaryPartialComplexDiagramInclusion`. The square holds without a sign. -/
@[reassoc]
theorem boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom :
    𝒜.boundaryPartialVirtualDiagramι k hΓ B ≫
        (𝒜.partialVirtualDiagramReindexIso k hΓ B (-1) (sub_eq_add_neg d 1).symm).hom =
      (𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom ≫
        Functor.whiskerRight (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)
          ((Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))) := by
  refine NatTrans.ext (funext fun x ↦ NatTrans.ext (funext fun K ↦ ?_))
  simp only [NatTrans.comp_app, boundaryPartialVirtualDiagramι_app,
    partialVirtualDiagramReindexIso_hom_app, boundaryPartialVirtualDiagramIso_hom_app,
    Functor.whiskerRight_app, boundaryPartialComplexDiagramInclusion_app]
  exact boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexReindexIso_hom_app (k := k) 𝒜
    _ _ K

end Diagrams

end TauCeti.ImplicitAtlasWithBoundary
