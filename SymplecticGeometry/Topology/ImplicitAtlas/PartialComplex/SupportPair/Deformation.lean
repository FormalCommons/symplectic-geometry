/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Basic

/-!
# Maps of deformation pairs along supports, and the interval arrows

Let `𝒜₁` and `𝒜₂` be implicit atlases on spaces `X₁` and `X₂`, with the same isotropy groups and
obstruction spaces, and let `φ₁ : Compacts X →o Compacts X₁` and `φ₂ : Compacts X →o Compacts X₂`
be monotone maps of compact sets, from those of a third space `X`. A `Γ_B`-equivariant continuous
map `f : D^{𝒜₁}_(I,J,B) → D^{𝒜₂}_(I,J,B)` that maps the complement of `Z_(φ₁ K)` into that of
`Z_(φ₂ K)` for every compact set `K ⊆ X` induces a map of K-presheaves on `X` of pairs along
supports, `K ↦ (D^{𝒜₁}, D^{𝒜₁} ∖ Z_(φ₁ K)) ⟶ (D^{𝒜₂}, D^{𝒜₂} ∖ Z_(φ₂ K))`
(`TauCeti.ImplicitAtlas.Core.deformationPairPresheafHom`, an instance of
`TauCeti.ImplicitAtlas.supportPairPresheafHom` for these supports), and, on invariant chains, a
map between the partial virtual complexes `R^{𝒜₁}_IJ` and `R^{𝒜₂}_IJ` read along `φ₁` and `φ₂`.
Three maps of the library have this form: the map of a shrinking (`φ₁ = φ₂ = id`), the inclusion
of a restricted atlas pushed forward along a closed set (`φ₁` the preimage, `φ₂ = id`), and the
inclusion of nested closed strata (both preimages).

This file states once how these maps meet the comparisons of deformation pairs and of partial
virtual complexes, for maps `f` at `(I, J, B)` and `f'` at `(I', J', B)` that commute with the
comparison maps of deformation spaces (with no new obstruction coordinates). All its results are in
the namespace `TauCeti.ImplicitAtlas.Core`:

* the map of deformation pairs along `φ₁` and `φ₂` (`deformationPairPresheafHom`), which names
  the supports once, so that its users need not write them out, its components, read between the
  deformation pairs (`deformationPairPresheafHom_app_app`), and its identities and composites
  (`deformationPairPresheafHom_eq_id`,
  `deformationPairPresheafHom_comp_deformationPairPresheafHom_of_comp_eq`);
* its commutation with the comparisons of deformation pairs
  (`deformationPairPresheafHom_app_comp_deformationPairArrow`);
* the commutation of the induced maps of invariant chains with the comparisons of partial virtual
  complexes and with the interval arrows
  (`whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexMap_app`,
  `whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexArrow_app`),
  with the same weights `|Γ_(J ∖ J')|⁻¹` on both sides, since both atlases have the same groups.

The proofs follow those of Tau Ceti's inclusion of the partial virtual complexes of a restricted
atlas, in the namespace `TauCeti.ImplicitAtlas.Core` of
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`:
`deformationPairInclusion_comp_deformationPairArrow`,
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap` and
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow`, for any such map `f`
in place of the inclusion of deformation spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes and their interval arrows).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ : Finset A → Type u} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {T₂ : Finset A → Type u} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X X₁ X₂ : Type u} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]
  {𝒜₁ : ImplicitAtlas.Core Γ E ρ T₁ act₁ X₁} {𝒜₂ : ImplicitAtlas.Core Γ E ρ T₂ act₂ X₂}
  {φ₁ : Compacts (TopCat.of X) →o Compacts (TopCat.of X₁)}
  {φ₂ : Compacts (TopCat.of X) →o Compacts (TopCat.of X₂)}

variable (φ₁ φ₂) in
/-- **The map of deformation pairs along `φ₁` and `φ₂`.** An equivariant continuous map
`f : D^{𝒜₁}_(I,J,B) → D^{𝒜₂}_(I,J,B)` that maps the complement of `Z_(φ₁ K)` into that of
`Z_(φ₂ K)` for every compact set `K ⊆ X` induces the map of K-presheaves on `X`
`K ↦ (D^{𝒜₁}, D^{𝒜₁} ∖ Z_(φ₁ K)) ⟶ (D^{𝒜₂}, D^{𝒜₂} ∖ Z_(φ₂ K))`: the map of pairs along the
supports `K ↦ Z_(φ₁ K)` and `K ↦ Z_(φ₂ K)` (`TauCeti.ImplicitAtlas.supportPairPresheafHom`)
induced by `f`. -/
def deformationPairPresheafHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ) :
    supportPairPresheaf (𝒜₁.deformationSpace I hJB) ((𝒜₁.deformationSupportHom I hJB).comp φ₁)
        (fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₁ K)) ⟶
      supportPairPresheaf (𝒜₂.deformationSpace I hJB) ((𝒜₂.deformationSupportHom I hJB).comp φ₂)
        (fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₂ K)) :=
  supportPairPresheafHom f hf hfZ

/-- The map of deformation pairs along `φ₁` and `φ₂` is the map of pairs along the supports
`K ↦ Z_(φ₁ K)` and `K ↦ Z_(φ₂ K)` induced by `f`. -/
theorem deformationPairPresheafHom_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ) :
    deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ =
      supportPairPresheafHom (Z := (𝒜₁.deformationSupportHom I hJB).comp φ₁)
        (hZ := fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₁ K))
        (Z' := (𝒜₂.deformationSupportHom I hJB).comp φ₂)
        (hZ' := fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₂ K))
        f hf hfZ :=
  (rfl)

/-- The components of the map of deformation pairs along `φ₁` and `φ₂`, read as maps between the
deformation pairs of `φ₁ K` and `φ₂ K`, are the maps of pairs induced by `f`. -/
-- Stated in the type of the deformation pairs: the values of `supportPairPresheaf` are those pairs
-- only by definition, so `rw` could not use `supportPairPresheafHom_app_app` in goals about them.
theorem deformationPairPresheafHom_app_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (W : SingleObj ((α : B) → Γ α)) :
    Eq (α := (𝒜₁.deformationPairFunctor I hJB (φ₁ K.unop)).obj W ⟶
        (𝒜₂.deformationPairFunctor I hJB (φ₂ K.unop)).obj W)
      (((deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ).app K).app W)
      (TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop)) := by
  rw [deformationPairPresheafHom_def]
  exact supportPairPresheafHom_app_app ..

/-- The map of deformation pairs along `φ₁` and `φ₂` is `f`. -/
@[simp]
theorem deformationPairPresheafHom_app_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (W : SingleObj ((α : B) → Γ α))
    (p : 𝒜₁.deformationSpace I hJB) :
    -- Stated in the type of the right side, as `supportPairPresheafHom_app_app_fst_apply` is. The
    -- pairs are `no_index`: their types mention `Compacts (TopCat.of X)`, which `simp` reduces to
    -- `Compacts X` before it tries this lemma, so indexed pairs would no longer match.
    Eq (α := 𝒜₂.deformationSpace I hJB)
      (TopPair.Hom.fst (X := no_index _) (Y := no_index _)
        (((deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ).app K).app W) p)
      (f p) := by
  rw [deformationPairPresheafHom_def]
  exact supportPairPresheafHom_app_app_fst_apply ..

/-- **The identity map of deformation pairs.** The map of deformation pairs along `φ₁` and `φ₁`
induced by an equivariant continuous map of `D^{𝒜₁}_(I,J,B)` equal to the identity is the
identity. -/
theorem deformationPairPresheafHom_eq_id {I : Finset A} {J B : Finset A} {hJB : J ⊆ B}
    {f : C(𝒜₁.deformationSpace I hJB, 𝒜₁.deformationSpace I hJB)}
    {hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p}
    {hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ} (h : f = ContinuousMap.id _) :
    deformationPairPresheafHom φ₁ φ₁ I hJB f hf hfZ = 𝟙 _ := by
  rw [deformationPairPresheafHom_def]
  exact supportPairPresheafHom_eq_id h

/-- **Maps of deformation pairs compose.** The map of deformation pairs along `φ₁` and `φ₂`
induced by `f`, followed by the one along `φ₂` and `φ₃` induced by `f'`, is the map along `φ₁`
and `φ₃` induced by any equivariant continuous map `f'' = f' ∘ f`. -/
@[reassoc]
theorem deformationPairPresheafHom_comp_deformationPairPresheafHom_of_comp_eq
    {T₃ : Finset A → Type u} [∀ I, TopologicalSpace (T₃ I)] [∀ I, T2Space (T₃ I)]
    {act₃ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₃ I ≃ₜ T₃ I)} {X₃ : Type u}
    [TopologicalSpace X₃] {𝒜₃ : ImplicitAtlas.Core Γ E ρ T₃ act₃ X₃}
    {φ₃ : Compacts (TopCat.of X) →o Compacts (TopCat.of X₃)} {I J B : Finset A} {hJB : J ⊆ B}
    {f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB)}
    {hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p}
    {hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ}
    {f' : C(𝒜₂.deformationSpace I hJB, 𝒜₃.deformationSpace I hJB)}
    {hf' : ∀ (g : (α : B) → Γ α) p, f' (g • p) = g • f' p}
    {hfZ' : ∀ K, Set.MapsTo f' (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ
      (𝒜₃.deformationSupportHom I hJB (φ₃ K))ᶜ}
    {f'' : C(𝒜₁.deformationSpace I hJB, 𝒜₃.deformationSpace I hJB)}
    {hf'' : ∀ (g : (α : B) → Γ α) p, f'' (g • p) = g • f'' p}
    {hfZ'' : ∀ K, Set.MapsTo f'' (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₃.deformationSupportHom I hJB (φ₃ K))ᶜ} (h : f'.comp f = f'') :
    deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ ≫
        deformationPairPresheafHom φ₂ φ₃ I hJB f' hf' hfZ' =
      deformationPairPresheafHom φ₁ φ₃ I hJB f'' hf'' hfZ'' := by
  rw [deformationPairPresheafHom_def, deformationPairPresheafHom_def,
    deformationPairPresheafHom_def]
  exact supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq h

/-- **Maps of pairs along supports commute with the comparisons of deformation pairs.** Let `f`
and `f'` be equivariant continuous maps from the deformation spaces of `𝒜₁` to those of `𝒜₂`, at
`(I, J, B)` and at `(I', J', B)` for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, that map the complements of the
supports `Z_(φ₁ K)` into those of `Z_(φ₂ K)`, and that commute with the comparison maps of
deformation spaces (`TauCeti.ImplicitAtlas.Core.deformationMap`, with no new obstruction
coordinates). Then the maps of pairs that they induce commute with the comparisons of deformation
pairs (`TauCeti.ImplicitAtlas.Core.deformationPairArrow`) of `φ₁ K` and of `φ₂ K`. -/
theorem deformationPairPresheafHom_app_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    (f' : C(𝒜₁.deformationSpace I' (hJ'J.trans hJB), 𝒜₂.deformationSpace I' (hJ'J.trans hJB)))
    (hf' : ∀ (g : (α : B) → Γ α) p, f' (g • p) = g • f' p)
    (hfZ' : ∀ K, Set.MapsTo f' (𝒜₁.deformationSupportHom I' (hJ'J.trans hJB) (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I' (hJ'J.trans hJB) (φ₂ K))ᶜ)
    (hff' : ∀ p, f' (𝒜₁.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      𝒜₂.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl (f p) 0)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ).app K ≫
        𝒜₂.deformationPairArrow hII' hI'J' hJ'J hJB (φ₂ K.unop) =
      𝒜₁.deformationPairArrow hII' hI'J' hJ'J hJB (φ₁ K.unop) ≫
        (deformationPairPresheafHom φ₁ φ₂ I' (hJ'J.trans hJB) f' hf' hfZ').app K := by
  refine NatTrans.ext (funext fun W ↦ ?_)
  -- The values of the K-presheaves of pairs along supports are the deformation pairs only by
  -- definition, so `rw` cannot apply `NatTrans.comp_app` to the goal; it is applied as a term.
  refine (NatTrans.comp_app _ _ W).trans (Eq.trans ?_ (NatTrans.comp_app _ _ W).symm)
  rw [deformationPairArrow_app, deformationPairArrow_app, deformationPairPresheafHom_app_app,
    deformationPairPresheafHom_app_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (ConcreteCategory.hom_ext _ _ fun p ↦ (hff' p).symm)

variable (k : Type u) [CommRing k] (d : ℤ)

/-- **Maps of invariant chains along supports commute with the comparisons of partial virtual
complexes.** For `f` and `f'` as in
`deformationPairPresheafHom_app_comp_deformationPairArrow`, the maps of invariant relative chains
that they induce, from `R^{𝒜₁}_IJ(φ₁ K)` to `R^{𝒜₂}_IJ(φ₂ K)`
and from `R^{𝒜₁}_I'J'(φ₁ K)` to `R^{𝒜₂}_I'J'(φ₂ K)`, commute with the comparisons of partial
virtual complexes (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`) at `φ₁ K` and at
`φ₂ K`. -/
@[reassoc]
theorem whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexMap_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    (f' : C(𝒜₁.deformationSpace I' (hJ'J.trans hJB), 𝒜₂.deformationSpace I' (hJ'J.trans hJB)))
    (hf' : ∀ (g : (α : B) → Γ α) p, f' (g • p) = g • f' p)
    (hfZ' : ∀ K, Set.MapsTo f' (𝒜₁.deformationSupportHom I' (hJ'J.trans hJB) (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I' (hJ'J.trans hJB) (φ₂ K))ᶜ)
    (hff' : ∀ p, f' (𝒜₁.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      𝒜₂.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl (f p) 0)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (Functor.whiskerRight (deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ)
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K ≫
        (𝒜₂.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app (.op (φ₂ K.unop)) =
      (𝒜₁.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app (.op (φ₁ K.unop)) ≫
        (Functor.whiskerRight
          (deformationPairPresheafHom φ₁ φ₂ I' (hJ'J.trans hJB) f' hf' hfZ')
          (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K := by
  rw [Functor.whiskerRight_app, Functor.whiskerRight_app, partialVirtualComplexMap_app,
    partialVirtualComplexMap_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map (deformationPairPresheafHom_app_comp_deformationPairArrow hII' hI'J' hJ'J hJB
    f hf hfZ f' hf' hfZ' hff' K)

/-- **Maps of invariant chains along supports commute with the interval arrows.** For `f` and
`f'` as in `deformationPairPresheafHom_app_comp_deformationPairArrow`, the maps of invariant
relative chains that they induce commute with the interval arrows
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`) at `φ₁ K` and at `φ₂ K`: they commute
with the comparisons, and the weights `|Γ_(J ∖ J')|⁻¹` are the same, since both atlases have the
same isotropy groups. -/
@[reassoc]
theorem whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexArrow_app
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    (f' : C(𝒜₁.deformationSpace I' (hJ'J.trans hJB), 𝒜₂.deformationSpace I' (hJ'J.trans hJB)))
    (hf' : ∀ (g : (α : B) → Γ α) p, f' (g • p) = g • f' p)
    (hfZ' : ∀ K, Set.MapsTo f' (𝒜₁.deformationSupportHom I' (hJ'J.trans hJB) (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I' (hJ'J.trans hJB) (φ₂ K))ᶜ)
    (hff' : ∀ p, f' (𝒜₁.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      𝒜₂.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl (f p) 0)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (Functor.whiskerRight (deformationPairPresheafHom φ₁ φ₂ I hJB f hf hfZ)
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K ≫
        (𝒜₂.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app (.op (φ₂ K.unop)) =
      (𝒜₁.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app (.op (φ₁ K.unop)) ≫
        (Functor.whiskerRight
          (deformationPairPresheafHom φ₁ φ₂ I' (hJ'J.trans hJB) f' hf' hfZ')
          (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K := by
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def, NatTrans.app_smul,
    NatTrans.app_smul]
  -- The source of the comparison at `φ₂ K` is the target of the map of invariant chains only by
  -- definition, so `rw` cannot apply `Linear.comp_smul` and `Linear.smul_comp`; they are terms.
  exact (Linear.comp_smul ..).trans ((congrArg (_ • ·)
    (whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexMap_app k d hII' hI'J'
      hJ'J hJB f hf hfZ f' hf' hfZ' hff' K)).trans (Linear.smul_comp ..).symm)

end TauCeti.ImplicitAtlas.Core

end
