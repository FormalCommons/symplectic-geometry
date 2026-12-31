/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Shrinking
public import TauCeti.Topology.ImplicitAtlas.Trace.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic

/-!
# The traces of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same compact space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`). Its embedding of deformation spaces
`(e, t, x) ↦ (e, t, ι_J x)` (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding`) keeps
the obstruction coordinate `e`. So on the deformation pairs of the whole space it commutes with the
projections `(e, t, x) ↦ e` to the obstruction pair `(E_B, E_B ∖ 0)`
(`Shrinking.deformationPairHom_app_comp_deformationPairToObstructionPair`),
and the map of the partial virtual complexes of the whole space commutes with the partial traces
`|Γ_J|⁻¹ · pr_e*`
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_app_comp_partialVirtualTrace`),
which have the same weights and the same target for `𝒜'` and for `𝒜`.

Assembled over the flags, the component at `⊤` of the map of virtual cochain complexes
`C_vir^{𝒜'}(X; B) ⟶ C_vir^𝒜(X; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`) commutes
with the global traces `C_vir(X; B) ⟶ T_B`
(`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking_comp_globalTrace`): both global traces are
maps out of flag totals induced by the families of partial traces
(`TauCeti.ImplicitAtlas.Core.globalTrace_eq_intervalDiagramTotalDesc`), and such a map is natural
in the diagram (`TopCat.KPresheaf.intervalDiagramTotalMap_app_intervalDiagramTotalDesc`), so it
suffices that the traces of `𝒜`, precomposed with the map of partial complexes, are those of `𝒜'`.
In cohomology in degree `d`, the map induced by it followed by the trace
`τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` of `𝒜` is the trace of `𝒜'`
(`TauCeti.ImplicitAtlas.Core.homologyMap_virtualComplexShrinking_comp_globalTraceHomology`).

The proofs adapt those of Tau Ceti's traces of a restricted atlas, in the namespace
`TauCeti.ImplicitAtlas.Core` of `TauCeti.Topology.ImplicitAtlas.Trace.Restrict`:
`deformationPairInclusion_comp_deformationPairToObstructionPair`,
`partialVirtualComplexInclusionTop_comp_partialVirtualTrace` and
`homologyMap_virtualComplexInclusionTop_comp_globalTraceHomology`; the steps of Tau Ceti's
`precompose_obj_partialVirtualTraceCocone` and `virtualComplexInclusionTop_comp_globalTrace` that
do not depend on implicit atlases are those of the naturality lemma above. Where Tau Ceti uses
the map `virtualComplexInclusionTop` of the whole spaces, the common base `X` lets this file use
the component at `⊤` of the map of K-presheaves.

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
theorem deformationPairHom_app_comp_deformationPairToObstructionPair (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    (S.deformationPairHom I hJB).app (@op (Compacts (TopCat.of X)) ⊤) ≫
        𝒜.deformationPairToObstructionPair I hJB =
      𝒜'.deformationPairToObstructionPair I hJB := by
  -- The values of the K-presheaf of deformation pairs are the deformation pairs only by
  -- definition, so the goal is well typed only up to unfolding, `rw` cannot apply
  -- `NatTrans.comp_app` to it, and it is applied as a term.
  refine NatTrans.ext (funext fun y ↦ (NatTrans.comp_app _ _ y).trans (TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_)))
  -- The point `p` is typed as a point of the deformation pair, so the value lemmas are stated
  -- first at the deformation space and then substituted.
  have h₁ := S.deformationPairHom_app_app_fst_apply I hJB (@op (Compacts (TopCat.of X)) ⊤) y p
  have h₂ := deformationPairToObstructionPair_app_fst_apply I hJB y
    (S.deformationEmbedding I hJB p)
  have h₃ := deformationPairToObstructionPair_app_fst_apply (𝒜 := 𝒜') I hJB y p
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h₁]
  exact h₂.trans ((congrArg Prod.fst (S.val_deformationEmbedding_apply p)).trans h₃.symm)

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

-- So that simp can use it, the point `⊤` is stated in `Compacts X` rather than in a type with
-- `(TopCat.of X).carrier`, which simp reduces in the goal but not when it indexes a lemma.
/-- **The map of partial virtual complexes of a shrinking commutes with the traces**
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`): on the partial virtual complexes of the whole
space, the trace `|Γ_J|⁻¹ · pr_e*` of `𝒜` after the map is the trace of `𝒜'`. Both land in the
invariant chains of the same obstruction pair `(E_B, E_B ∖ 0)`, with the same weight, since the
groups and obstruction spaces of `𝒜'` are those of `𝒜`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexHom_app_comp_partialVirtualTrace (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (S.partialVirtualComplexHom k d I hJB).app (@op (Compacts X) ⊤) ≫
        𝒜.partialVirtualTrace k hΓ d I hJB =
      𝒜'.partialVirtualTrace k hΓ d I hJB := by
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  -- As in `deformationPairHom_app_comp_deformationPairToObstructionPair`, the composite is well
  -- typed only up to unfolding, so `rw` cannot act on it and the steps are chained as terms.
  have h := (F.map_comp _ _).symm.trans
    (congrArg F.map (S.deformationPairHom_app_comp_deformationPairToObstructionPair I hJB))
  rw [partialVirtualComplexHom_app, partialVirtualTrace_def, partialVirtualTrace_def]
  exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ h)

end Shrinking

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

-- So that simp can use it, the point `⊤` is stated in `Compacts X` rather than in a type with
-- `(TopCat.of X).carrier`, which simp reduces in the goal but not when it indexes a lemma.
/-- **The map of virtual cochain complexes of a shrinking commutes with the global traces**: the
component `C_vir^{𝒜'}(X; B) ⟶ C_vir^𝒜(X; B)` at the whole space `X` of the map of virtual
complexes, followed by the global trace `C_vir^𝒜(X; B) ⟶ T_B` of `𝒜`, is the global trace of
`𝒜'`. Both traces land in the invariant chains `T_B` of the same obstruction pair
`(E_B, E_B ∖ 0)`. -/
@[reassoc (attr := simp)]
theorem virtualComplexShrinking_comp_globalTrace (B : Finset A) :
    (virtualComplexShrinking S k hΓ d B).app (@op (Compacts X) ⊤) ≫ 𝒜.globalTrace k hΓ d B =
      𝒜'.globalTrace k hΓ d B := by
  rw [virtualComplexShrinking_def, globalTrace_eq_intervalDiagramTotalDesc,
    globalTrace_eq_intervalDiagramTotalDesc]
  -- `rw` does not find the pattern of the naturality lemma, so it is applied by `refine`.
  refine (TopCat.KPresheaf.intervalDiagramTotalMap_app_intervalDiagramTotalDesc
    _ _ _ _ _ _).trans ?_
  -- The family of traces of `𝒜` precomposed with the map of diagrams is that of `𝒜'`.
  congr 1
  funext x
  rw [Shrinking.partialVirtualDiagramHom_app]
  exact S.partialVirtualComplexHom_app_comp_partialVirtualTrace k hΓ d _ _

-- As above, the point `⊤` is stated in `Compacts X` so that simp can use the lemma.
/-- **The map of virtual cochain complexes of a shrinking commutes with the traces in the virtual
dimension**: the map `H^d(C_vir^{𝒜'}(X; B)) ⟶ H^d(C_vir^𝒜(X; B))` that it induces, followed by the
trace `τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` of `𝒜`, is the trace of `𝒜'`. -/
@[reassoc (attr := simp)]
theorem homologyMap_virtualComplexShrinking_comp_globalTraceHomology (B : Finset A) :
    HomologicalComplex.homologyMap
        ((virtualComplexShrinking S k hΓ d B).app (@op (Compacts X) ⊤)) d ≫
        𝒜.globalTraceHomology k hΓ d B =
      𝒜'.globalTraceHomology k hΓ d B := by
  rw [globalTraceHomology_def, globalTraceHomology_def, ← HomologicalComplex.homologyMap_comp_assoc,
    virtualComplexShrinking_comp_globalTrace]

end TauCeti.ImplicitAtlas.Core

end
