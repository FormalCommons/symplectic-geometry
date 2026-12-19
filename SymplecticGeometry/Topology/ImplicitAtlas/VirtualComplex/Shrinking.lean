/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Shrinking
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic

/-!
# The virtual cochain complexes of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`). Its maps of partial virtual complexes
`R^{𝒜'}_IJ ⟶ R^𝒜_IJ` (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`) commute
with the weighted interval arrows. This file assembles them into a map of the virtual cochain
complexes, the flag totals of the partial complexes (`TauCeti.ImplicitAtlas.Core.virtualComplex`).

* **The diagrams.** For each compact `K ⊆ X`, the maps of partial complexes form a map of interval
  diagrams in chain degrees from the partial virtual complexes of `K` for `𝒜'` to those of `K` for
  `𝒜`, naturally in `K`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualChainDiagramHom`).
* **The virtual complexes.** Taking flag totals gives a map of K-presheaves on `X`
  `C_vir^{𝒜'}(−; B) ⟶ C_vir^𝒜(−; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`). It
  restricts on the top partial complexes `R_BB` to their map
  (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexShrinking`). Its commutation
  with the global traces is in `SymplecticGeometry.Topology.ImplicitAtlas.Trace.Shrinking`.

Both virtual complexes are formed with the same virtual dimension `d`. Since both atlases live on
the same space, no pullback of K-presheaves enters, and the component at `⊤` of the map of
K-presheaves is the map of the virtual complexes of the whole space.

The definitions and proofs adapt those of Tau Ceti's inclusion of the virtual complexes of a
restricted atlas, in the namespace `TauCeti.ImplicitAtlas.Core` of
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict`: `partialVirtualChainDiagramInclusion`,
`virtualComplexInclusion` and `virtualComplexTopι_comp_virtualComplexInclusion`. It is
`virtualComplexInclusion` that is adapted, not `virtualComplexInclusionTop`: with a common base,
the component at `⊤` of the map of K-presheaves plays the role of the latter.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complex) and Section 5.2 [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜) (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

namespace Shrinking

/-- **The map of diagrams of partial virtual complexes** of a shrinking, for a finite set `B` of
indices: for each compact `K ⊆ X`, the map of interval diagrams in chain degrees from the partial
virtual complexes `R^{𝒜'}_IJ(K)` to the `R^𝒜_IJ(K)`, given on each interval `I ⊆ J ⊆ B` by the
map of partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`). It commutes with the interval
arrows because that map does, with the same weights. -/
def partialVirtualChainDiagramHom (B : Finset A) :
    𝒜'.partialVirtualChainDiagram k hΓ d B ⟶ 𝒜.partialVirtualChainDiagram k hΓ d B where
  app K :=
    { app x := HomologicalComplex.restrictionMap
        ((S.partialVirtualComplexHom k d x.unop.fst.val x.unop.snd.property).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
      -- The arrows of both diagrams are the restricted weighted interval arrows
      -- (`partialVirtualChainDiagram_obj_map`), with which the map of partial complexes commutes.
      naturality _ _ _ := (HomologicalComplex.restrictionMap_comp ..).symm.trans <|
        (congrArg (HomologicalComplex.restrictionMap · _) (congrArg (NatTrans.app · K)
          (S.partialVirtualComplexHom_comp_partialVirtualComplexArrow hΓ _ _ _ _)).symm).trans
          (HomologicalComplex.restrictionMap_comp ..) }
  -- On every interval both composites are restrictions to chain degrees, of the two sides of the
  -- naturality square of the map of partial virtual complexes.
  naturality _ _ h := NatTrans.ext (funext fun x ↦
    (HomologicalComplex.restrictionMap_comp ..).symm.trans <|
      (congrArg (HomologicalComplex.restrictionMap · _)
        ((S.partialVirtualComplexHom k d x.unop.fst.val x.unop.snd.property).naturality h)).trans
        (HomologicalComplex.restrictionMap_comp ..))

variable {k hΓ d}

/-- The component of the map of diagrams at a compact `K ⊆ X` and an interval `I ⊆ J` is the map
of partial virtual complexes `R^{𝒜'}_IJ(K) ⟶ R^𝒜_IJ(K)` in chain degrees. -/
@[simp]
theorem partialVirtualChainDiagramHom_app_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((S.partialVirtualChainDiagramHom k hΓ d B).app K).app x =
      HomologicalComplex.restrictionMap
        ((S.partialVirtualComplexHom k d x.unop.fst.val x.unop.snd.property).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

end Shrinking

/-! ### The virtual cochain complexes -/

/-- **The map of virtual cochain complexes** `C_vir^{𝒜'}(K; B) ⟶ C_vir^𝒜(K; B)` of a shrinking
`S : 𝒜'.Shrinking 𝒜`, for a finite set `B` of indices, as a map of K-presheaves on `X`: the map of
flag totals induced by the maps of the partial virtual complexes `R^{𝒜'}_IJ(K) ⟶ R^𝒜_IJ(K)`,
extended to cochain degrees. Both complexes are formed with the same virtual dimension `d`. -/
def virtualComplexShrinking (B : Finset A) :
    𝒜'.virtualComplex k hΓ d B ⟶ 𝒜.virtualComplex k hΓ d B :=
  -- `C_vir(−; B)` is, by its exposed definition, the diagram of partial complexes followed by the
  -- total and the extension to cochain degrees.
  Functor.whiskerRight (S.partialVirtualChainDiagramHom k hΓ d B)
    (IntervalDiagram.totalFunctor _ _ ⋙
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _)

variable {k hΓ d}

/-- The component at `K` of the map of virtual cochain complexes of a shrinking is the extension to
cochain degrees of the map of flag totals induced by the map of the diagrams of partial virtual
complexes of `K`. -/
theorem virtualComplexShrinking_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (virtualComplexShrinking S k hΓ d B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((S.partialVirtualChainDiagramHom k hΓ d B).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- **The map of virtual cochain complexes of a shrinking restricts to the map of the top partial
complexes**: on the summand `R^{𝒜'}_BB` of the one-vertex flag `(B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the map of partial virtual complexes
`R^{𝒜'}_BB ⟶ R^𝒜_BB` followed by the summand `R^𝒜_BB` of `C_vir^𝒜(−; B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexShrinking (B : Finset A) :
    𝒜'.virtualComplexTopι k hΓ d B ≫ virtualComplexShrinking S k hΓ d B =
      S.partialVirtualComplexHom k d B (subset_refl B) ≫ 𝒜.virtualComplexTopι k hΓ d B := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, virtualComplexTopι_app, virtualComplexTopι_app,
    virtualComplexShrinking_app]
  -- On the summand of the one-vertex flag `(B)`, the map of totals is the component of the map
  -- of diagrams at the top interval `(B, B)`.
  have hTop := congrArg (HomologicalComplex.extendMap · (ComplexShape.embeddingUpIntLE
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))
    (IntervalDiagram.vertexι_totalMap ((S.partialVirtualChainDiagramHom k hΓ d B).app K) ⊤)
  simp only [HomologicalComplex.extendMap_comp] at hTop
  -- `πStupidTrunc` is natural, so the extended restricted map is the map of partial complexes.
  have hN := HomologicalComplex.πStupidTrunc_naturality
    ((S.partialVirtualComplexHom k d B (subset_refl B)).app K)
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  -- The intermediate complexes agree only up to unfolding the truncations and the diagrams, so
  -- `rw` cannot reassociate; the two squares are pasted by unification instead.
  exact (Category.assoc _ _ _).trans ((_ ≫= hTop).trans
    ((Category.assoc _ _ _).symm.trans ((hN =≫ _).trans (Category.assoc _ _ _))))

end TauCeti.ImplicitAtlas.Core

end
