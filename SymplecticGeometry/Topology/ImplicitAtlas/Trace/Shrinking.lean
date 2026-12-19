/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Shrinking
public import TauCeti.Topology.ImplicitAtlas.Trace.Basic

/-!
# The traces of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same compact space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`). Its embedding of deformation spaces
`(e, t, x) ↦ (e, t, ι_J x)` (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding`) keeps
the obstruction coordinate `e`. So on the deformation pairs of the whole space it commutes with the
projections `(e, t, x) ↦ e` to the obstruction pair `(E_B, E_B ∖ 0)`
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairHom_comp_deformationPairToObstructionPair`),
and the map of the partial virtual complexes of the whole space commutes with the partial traces
`|Γ_J|⁻¹ · pr_e*`
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_app_comp_partialVirtualTrace`),
which have the same weights and the same target for `𝒜'` and for `𝒜`.

Assembled over the flags, the component at `⊤` of the map of virtual cochain complexes
`C_vir^{𝒜'}(X; B) ⟶ C_vir^𝒜(X; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`) commutes
with the global traces `C_vir(X; B) ⟶ T_B`
(`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking_comp_globalTrace`): the cocone of traces of
`𝒜`, precomposed with the map of the diagrams of partial complexes, is the cocone of traces of
`𝒜'`. In cohomology in degree `d`, the map induced by it followed by the trace
`τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` of `𝒜` is the trace of `𝒜'`
(`TauCeti.ImplicitAtlas.Core.homologyMap_virtualComplexShrinking_comp_globalTraceHomology`).

The proofs adapt those of Tau Ceti's traces of a restricted atlas, in the namespace
`TauCeti.ImplicitAtlas.Core` of `TauCeti.Topology.ImplicitAtlas.Trace.Restrict`:
`deformationPairInclusion_comp_deformationPairToObstructionPair`,
`partialVirtualComplexInclusionTop_comp_partialVirtualTrace`,
`precompose_obj_partialVirtualTraceCocone`, `virtualComplexInclusionTop_comp_globalTrace` and
`homologyMap_virtualComplexInclusionTop_comp_globalTraceHomology`. Where Tau Ceti uses the map
`virtualComplexInclusionTop` of the whole spaces, the common base `X` lets this file use the
component at `⊤` of the map of K-presheaves.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, equation (4.2.12) (the global
  trace) and Section 5.2 [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Module Opposite

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X] [CompactSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

namespace Shrinking

/-- **The map of deformation pairs of a shrinking commutes with the projections to the obstruction
pair** `(e, t, x) ↦ e` (`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`), on the
deformation pairs of the whole space: the embedding of deformation spaces does not change the
obstruction coordinate. -/
@[reassoc]
theorem deformationPairHom_comp_deformationPairToObstructionPair (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    S.deformationPairHom I hJB _ ≫ 𝒜.deformationPairToObstructionPair I hJB =
      𝒜'.deformationPairToObstructionPair I hJB := by
  refine NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  -- The point `p` is typed as a point of the deformation pair, so the value lemmas are stated
  -- first at the deformation space and then substituted.
  have h₁ := S.deformationPairHom_app_fst_apply I hJB ((⊤ : Compacts (TopCat.of X)) : Set X) y p
  have h₂ := deformationPairToObstructionPair_app_fst_apply I hJB y
    (S.deformationEmbedding I hJB p)
  have h₃ := deformationPairToObstructionPair_app_fst_apply (𝒜 := 𝒜') I hJB y p
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h₁, h₂, h₃]
  exact congrArg Prod.fst (S.val_deformationEmbedding_apply p)

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The map of partial virtual complexes of a shrinking commutes with the traces**
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`): on the partial virtual complexes of the whole
space, the trace `|Γ_J|⁻¹ · pr_e*` of `𝒜` after the map is the trace of `𝒜'`. Both land in the
invariant chains of the same obstruction pair `(E_B, E_B ∖ 0)`, with the same weight, since the
groups and obstruction spaces of `𝒜'` are those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexHom_app_comp_partialVirtualTrace (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (S.partialVirtualComplexHom k d I hJB).app (op ⊤) ≫ 𝒜.partialVirtualTrace k hΓ d I hJB =
      𝒜'.partialVirtualTrace k hΓ d I hJB := by
  have h := congrArg (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
    (S.deformationPairHom_comp_deformationPairToObstructionPair I hJB)
  rw [Functor.map_comp] at h
  rw [partialVirtualComplexHom_app, partialVirtualTrace_def, partialVirtualTrace_def, ← h]
  exact Linear.comp_smul _ _ _ _ _ _

/-- **The cocone of traces of `𝒜`, precomposed with the map of the diagrams of partial virtual
complexes of the whole space, is the cocone of traces of `𝒜'`**: both have the point `T_B` in chain
degrees, and their legs agree by
`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_app_comp_partialVirtualTrace`. -/
theorem precompose_obj_partialVirtualTraceCocone (B : Finset A) :
    (Cocone.precompose ((TopCat.KPresheaf.intervalDiagramRestrictionMap _
        (S.partialVirtualDiagramHom k hΓ d B)).app (op ⊤))).obj
        (𝒜.partialVirtualTraceCocone k hΓ d B) =
      𝒜'.partialVirtualTraceCocone k hΓ d B :=
  -- Both cocones are, by definition, built on the same point, so it suffices to compare legs.
  congrArg (Cocone.mk _) (NatTrans.ext (funext fun x ↦ by
    rw [NatTrans.comp_app, TopCat.KPresheaf.intervalDiagramRestrictionMap_app_app,
      partialVirtualDiagramHom_app, partialVirtualTraceCocone_ι_app]
    -- `restrictionMap` is functorial by definition (`HomologicalComplex.restrictionMap_comp`).
    exact congrArg (HomologicalComplex.restrictionMap · _)
      (S.partialVirtualComplexHom_app_comp_partialVirtualTrace k hΓ d _ _)))

end Shrinking

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The map of virtual cochain complexes of a shrinking commutes with the global traces**: the
component `C_vir^{𝒜'}(X; B) ⟶ C_vir^𝒜(X; B)` at the whole space `X` of the map of virtual
complexes, followed by the global trace `C_vir^𝒜(X; B) ⟶ T_B` of `𝒜`, is the global trace of
`𝒜'`. Both traces land in the invariant chains `T_B` of the same obstruction pair
`(E_B, E_B ∖ 0)`. -/
@[reassoc]
theorem virtualComplexShrinking_comp_globalTrace (B : Finset A) :
    (virtualComplexShrinking S k hΓ d B).app (op ⊤) ≫ 𝒜.globalTrace k hΓ d B =
      𝒜'.globalTrace k hΓ d B := by
  rw [virtualComplexShrinking_app, globalTrace_def, globalTrace_def]
  -- The map of totals followed by the map induced by the cocone of traces of `𝒜` is the map
  -- induced by the precomposed cocone (`IntervalDiagram.totalMap_totalDesc`).
  exact (HomologicalComplex.extendMap_comp_assoc ..).symm.trans
    (congrArg (HomologicalComplex.extendMap · _ ≫ _)
      ((IntervalDiagram.totalMap_totalDesc _ _).trans
        (by congr 1; exact S.precompose_obj_partialVirtualTraceCocone k hΓ d B)))

/-- **The map of virtual cochain complexes of a shrinking commutes with the traces in the virtual
dimension**: the map `H^d(C_vir^{𝒜'}(X; B)) ⟶ H^d(C_vir^𝒜(X; B))` that it induces, followed by the
trace `τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` of `𝒜`, is the trace of `𝒜'`. -/
@[reassoc]
theorem homologyMap_virtualComplexShrinking_comp_globalTraceHomology (B : Finset A) :
    HomologicalComplex.homologyMap ((virtualComplexShrinking S k hΓ d B).app (op ⊤)) d ≫
        𝒜.globalTraceHomology k hΓ d B =
      𝒜'.globalTraceHomology k hΓ d B := by
  rw [globalTraceHomology_def, globalTraceHomology_def, ← HomologicalComplex.homologyMap_comp_assoc,
    virtualComplexShrinking_comp_globalTrace]

end TauCeti.ImplicitAtlas.Core

end
