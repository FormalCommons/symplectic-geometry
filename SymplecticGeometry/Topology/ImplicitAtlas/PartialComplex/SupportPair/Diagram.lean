/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Reindex
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Deformation

/-!
# Maps of partial virtual diagrams along supports, and the reindexing

Let `𝒜₁` and `𝒜₂` be implicit atlases on `X₁` and `X₂`, with the same isotropy groups and
obstruction spaces, and let `φ₁ : Compacts X →o Compacts X₁` and `φ₂ : Compacts X →o Compacts X₂`
be monotone maps of compact sets, as in
`SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Deformation`. A family of
`Γ_B`-equivariant continuous maps `f_(I,J) : D^{𝒜₁}_(I,J,B) → D^{𝒜₂}_(I,J,B)`, one for each
interval `I ⊆ J ⊆ B`, which map the complements of the supports `Z_(φ₁ K)` into those of
`Z_(φ₂ K)` and commute with the comparison maps of deformation spaces, induces maps of partial
virtual complexes `R^{𝒜₁}_IJ ∘ φ₁ ⟶ R^{𝒜₂}_IJ ∘ φ₂` that commute with the interval arrows
(`whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexArrow_app`). This file assembles
them into a map of interval diagrams, once for all such families. All its results are in the
namespace `TauCeti.ImplicitAtlas.Core`:

* `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramSupportHom`: the map of interval diagrams of
  partial virtual complexes, from the diagram of `𝒜₁` read along `φ₁` to that of `𝒜₂` read along
  `φ₂`, and its components (`partialVirtualDiagramSupportHom_app_app`);
* its compatibility with the reindexing along the virtual dimension, on each partial complex
  (`whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexReindexIso_hom_app`) and on
  the diagrams (`partialVirtualDiagramSupportHom_comp_partialVirtualDiagramReindexIso_hom_app_app`),
  by the naturality of Tau Ceti's `TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`.

The map of interval diagrams of a shrinking
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom`) is the case `φ₁ = φ₂ = id`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes and their interval arrows).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module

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
  (k : Type u) [CommRing k]

/-! ### Reindexing a map of partial virtual complexes -/

/-- **Maps of invariant chains along supports commute with the reindexing along the virtual
dimension.** For a `Γ_B`-equivariant continuous map `f : D^{𝒜₁}_(I,J,B) → D^{𝒜₂}_(I,J,B)` that
maps the complement of `Z_(φ₁ K)` into that of `Z_(φ₂ K)` for every `K`, and `d + n = d'`, the
map of invariant
relative chains from `R^{𝒜₁}_IJ(φ₁ K)` to `R^{𝒜₂}_IJ(φ₂ K)` formed in dimension `d'`, followed by
the reindexing `R^{𝒜₂(d')}_IJ ≅ R^{𝒜₂(d)}_IJ[-n]` at `φ₂ K`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`), is the reindexing at `φ₁ K`
followed by the shift by `-n` of the map formed in dimension `d`. -/
@[reassoc]
theorem whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexReindexIso_hom_app
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
    (hf : ∀ (g : (α : B) → Γ α) p, f (g • p) = g • f p)
    (hfZ : ∀ K, Set.MapsTo f (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (Functor.whiskerRight
        (supportPairPresheafHom (Z := (𝒜₁.deformationSupportHom I hJB).comp φ₁)
          (hZ := fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₁ K))
          (Z' := (𝒜₂.deformationSupportHom I hJB).comp φ₂)
          (hZ' := fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₂ K))
          f hf hfZ)
        (invariantChainsFunctor ρ k B (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K ≫
        (𝒜₂.partialVirtualComplexReindexIso k I hJB n h).hom.app (op (φ₂ K.unop)) =
      (𝒜₁.partialVirtualComplexReindexIso k I hJB n h).hom.app (op (φ₁ K.unop)) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          ((Functor.whiskerRight
            (supportPairPresheafHom (Z := (𝒜₁.deformationSupportHom I hJB).comp φ₁)
              (hZ := fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₁ K))
              (Z' := (𝒜₂.deformationSupportHom I hJB).comp φ₂)
              (hZ' := fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom I hJB g (φ₂ K))
              f hf hfZ)
            (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K) := by
  rw [Functor.whiskerRight_app, Functor.whiskerRight_app, partialVirtualComplexReindexIso_hom_app,
    partialVirtualComplexReindexIso_hom_app]
  exact (invariantChainsFunctorReindexIso ρ k B n _).hom.naturality _

/-! ### The map of partial virtual diagrams -/

variable {B : Finset A}
  (f : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B),
    C(𝒜₁.deformationSpace I hJB, 𝒜₂.deformationSpace I hJB))
  (hf : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α) p,
    f I hJB (g • p) = g • f I hJB p)
  (hfZ : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) K,
    Set.MapsTo (f I hJB) (𝒜₁.deformationSupportHom I hJB (φ₁ K))ᶜ
      (𝒜₂.deformationSupportHom I hJB (φ₂ K))ᶜ)
  (hff : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) p,
    f I' (hJ'J.trans hJB) (𝒜₁.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      𝒜₂.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl (f I hJB p) 0)

/-- **The map of interval diagrams of partial virtual complexes along supports.** For a family of
`Γ_B`-equivariant continuous maps `f_(I,J) : D^{𝒜₁}_(I,J,B) → D^{𝒜₂}_(I,J,B)`, one for each
interval `I ⊆ J ⊆ B`, which map the complements of the supports `Z_(φ₁ K)` into those of
`Z_(φ₂ K)` and commute with the comparison maps of deformation spaces
(`TauCeti.ImplicitAtlas.Core.deformationMap`, with no new obstruction coordinates), the map from
the interval diagram of partial virtual complexes of `𝒜₁`, read along `φ₁`, to that of `𝒜₂`, read
along `φ₂`: on the interval `I ⊆ J` it is the map of invariant relative chains induced by
`f_(I,J)`, which commutes with the weighted interval arrows
(`whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexArrow_app`). -/
def partialVirtualDiagramSupportHom (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) :
    𝒜₁.partialVirtualDiagram k hΓ d B ⋙
        (Functor.whiskeringLeft _ _ _).obj φ₁.monotone.functor.op ⟶
      𝒜₂.partialVirtualDiagram k hΓ d B ⋙
        (Functor.whiskeringLeft _ _ _).obj φ₂.monotone.functor.op where
  app x := Functor.whiskerRight
    (supportPairPresheafHom
      (Z := (𝒜₁.deformationSupportHom x.unop.fst.val x.unop.snd.property).comp φ₁)
      (hZ := fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom _ _ g (φ₁ K))
      (Z' := (𝒜₂.deformationSupportHom x.unop.fst.val x.unop.snd.property).comp φ₂)
      (hZ' := fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom _ _ g (φ₂ K))
      (f _ _) (hf _ _) (hfZ _ _))
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  naturality x y g := NatTrans.ext (funext fun K ↦
    (whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexArrow_app k d hΓ
      (NonemptyInterval.le_def.1 (leOfHom g.unop)).1 y.unop.fst_le_snd
      (NonemptyInterval.le_def.1 (leOfHom g.unop)).2 x.unop.snd.property
      _ _ _ _ _ _ (hff _ y.unop.fst_le_snd _ _) K).symm)

variable {k}

-- Not `@[simp]`, for the reason given at
-- `TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom_app`.
/-- The component of the map of partial virtual diagrams along supports at an interval `I ⊆ J`
and a compact set `K` is the map of invariant relative chains induced by `f_(I,J)`, from
`R^{𝒜₁}_IJ(φ₁ K)` to `R^{𝒜₂}_IJ(φ₂ K)`. -/
theorem partialVirtualDiagramSupportHom_app_app (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((partialVirtualDiagramSupportHom k f hf hfZ hff hΓ d).app x).app K =
      (Functor.whiskerRight
        (supportPairPresheafHom
          (Z := (𝒜₁.deformationSupportHom x.unop.fst.val x.unop.snd.property).comp φ₁)
          (hZ := fun g K ↦ 𝒜₁.mapsTo_smul_compl_deformationSupportHom _ _ g (φ₁ K))
          (Z' := (𝒜₂.deformationSupportHom x.unop.fst.val x.unop.snd.property).comp φ₂)
          (hZ' := fun g K ↦ 𝒜₂.mapsTo_smul_compl_deformationSupportHom _ _ g (φ₂ K))
          (f _ _) (hf _ _) (hfZ _ _))
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).app K :=
  (rfl)

/-- **The map of partial virtual diagrams along supports commutes with the reindexing along the
virtual dimension**, for `d + n = d'`: at an interval `I ⊆ J` and a compact set `K`, the map
formed in dimension `d'` followed by the reindexing of the diagram of `𝒜₂` at `φ₂ K`
(`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`) is the reindexing of the diagram of
`𝒜₁` at `φ₁ K` followed by the shift by `-n` of the map formed in dimension `d`. -/
@[reassoc]
theorem partialVirtualDiagramSupportHom_comp_partialVirtualDiagramReindexIso_hom_app_app
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((partialVirtualDiagramSupportHom k f hf hfZ hff hΓ d').app x).app K ≫
        ((𝒜₂.partialVirtualDiagramReindexIso k hΓ B n h).hom.app x).app (op (φ₂ K.unop)) =
      ((𝒜₁.partialVirtualDiagramReindexIso k hΓ B n h).hom.app x).app (op (φ₁ K.unop)) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          (((partialVirtualDiagramSupportHom k f hf hfZ hff hΓ d).app x).app K) := by
  rw [partialVirtualDiagramSupportHom_app_app, partialVirtualDiagramSupportHom_app_app,
    partialVirtualDiagramReindexIso_hom_app, partialVirtualDiagramReindexIso_hom_app]
  exact whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexReindexIso_hom_app k _ _
    _ _ _ n h K

end TauCeti.ImplicitAtlas.Core

end
