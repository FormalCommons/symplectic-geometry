/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex
public import TauCeti.Topology.ImplicitAtlas.Trace.Basic

/-!
# The virtual cochain complex as a flag total

Tau Ceti defines the virtual cochain complex `C_vir(−; B)` of an implicit atlas
(`TauCeti.ImplicitAtlas.Core.virtualComplex`) as the flag total of the interval diagram of the
partial virtual complexes `R_IJ`, for `I ⊆ J ⊆ B`, and the inclusion of the top partial complex
`R_BB` into it (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`). This file identifies that
inclusion with the library's inclusion of a vertex into the flag total of an interval diagram of
K-presheaves (`TopCat.KPresheaf.intervalDiagramTotalVertexι`), at the vertex `⊤ = B`, so that
the general facts about the latter apply to it. Likewise, on a compact space, Tau Ceti's global
trace (`TauCeti.ImplicitAtlas.Core.globalTrace`) is the library's map out of the flag total
induced by the family of partial traces (`TopCat.KPresheaf.intervalDiagramTotalDesc`), so that
the naturality and vanishing lemmas of the latter apply to it.

The file also gives an instance saying that the values of the interval diagram of partial
virtual complexes are still concentrated in the cochain degrees `≤ d + m_B` once they are pushed
forward along a proper map. The flag totals of pushed-forward diagrams need this bound.

## Main statements

* `TauCeti.ImplicitAtlas.Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι`: the inclusion
  of `R_BB` is the inclusion of the vertex `⊤`.
* `TauCeti.ImplicitAtlas.Core.globalTrace_eq_intervalDiagramTotalDesc`: the global trace is the
  map out of the flag total induced by the partial traces.
* `TauCeti.ImplicitAtlas.Core.isStrictlyLE_partialVirtualDiagram_pushforward_obj_obj`: the
  degree bound of the pushed-forward partial virtual complexes.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complexes) and equation (4.2.12) (the global trace) [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module Opposite

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {k : Type u} [CommRing k]
  {hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)} {d : ℤ}

/-- Tau Ceti's inclusion of the top partial complex `R_BB` into the virtual cochain complex
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`) is the inclusion of the vertex `⊤ = B` into the
flag total of the interval diagram of partial virtual complexes. -/
theorem virtualComplexTopι_eq_intervalDiagramTotalVertexι (B : Finset A) :
    𝒜.virtualComplexTopι k hΓ d B =
      TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒜.partialVirtualDiagram k hΓ d B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⊤ := by
  ext K : 2
  rw [virtualComplexTopι_app, TopCat.KPresheaf.intervalDiagramTotalVertexι_app]
  -- Tau Ceti exposes `partialVirtualChainDiagram` as this restriction, and the value of the
  -- diagram at `[⊤, ⊤]` is `R_BB` by `partialVirtualDiagram_obj`, a `rfl` lemma. Both occur in
  -- the types of the two composites, so `rw` cannot change them.
  rfl

/-- Tau Ceti's global trace `C_vir(X; B) ⟶ T_B` (`TauCeti.ImplicitAtlas.Core.globalTrace`) is the
map out of the flag total of the interval diagram of partial virtual complexes induced, on the
whole space `⊤`, by the family of traces `|Γ_J|⁻¹ · pr_e*` of the partial complexes `R_IJ(X)`
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`). -/
theorem globalTrace_eq_intervalDiagramTotalDesc [CompactSpace X] (B : Finset A) :
    𝒜.globalTrace k hΓ d B =
      TopCat.KPresheaf.intervalDiagramTotalDesc (𝒜.partialVirtualDiagram k hΓ d B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (op ⊤)
        (fun x ↦ 𝒜.partialVirtualTrace k hΓ d x.unop.fst.val x.unop.snd.property)
        fun _ _ _ ↦ partialVirtualComplexArrow_app_comp_partialVirtualTrace hΓ _ _ _ _ := by
  -- Tau Ceti's cocone of traces and the library's cocone of the family of traces have the same
  -- point, the target in chain degrees, and the same legs, the traces in chain degrees.
  have hc : 𝒜.partialVirtualTraceCocone k hΓ d B =
      ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).restrictionFunctor
        (ModuleCat k)).mapCocone
        (TopCat.KPresheaf.intervalDiagramCocone (D := 𝒜.partialVirtualDiagram k hΓ d B) (op ⊤)
          (fun x ↦ 𝒜.partialVirtualTrace k hΓ d x.unop.fst.val x.unop.snd.property)
          fun _ _ _ ↦ partialVirtualComplexArrow_app_comp_partialVirtualTrace hΓ _ _ _ _) :=
    congrArg (Limits.Cocone.mk _) (NatTrans.ext (funext fun _ ↦
      (ComplexShape.Embedding.restrictionFunctor_map ..).symm))
  -- The cocones occur in the types of the two maps out of the total, so `rw` cannot replace one by
  -- the other; `(asIso f).inv` and `inv f` are matched by unification.
  refine (globalTrace_def hΓ B).trans (Eq.trans ?_ (TopCat.KPresheaf.intervalDiagramTotalDesc_def
    (𝒜.partialVirtualDiagram k hΓ d B) (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (op ⊤) _ _).symm)
  exact congrArg (· ≫ _) (congrArg (fun g ↦ HomologicalComplex.extendMap g
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))
    (eq_of_heq (congr_arg_heq IntervalDiagram.totalDesc hc)))

/-- The values of the pushforward along a proper map `f : X ⟶ Z` of the interval diagram of
partial virtual complexes of an implicit atlas are concentrated in the cochain degrees
`≤ d + m_B`, `m_B = dim E_B`. The pushforward evaluates the diagram on preimages of compact
sets, and its values there are complexes of invariant chains, which Tau Ceti's
`isStrictlySupported_invariantChainsFunctor_obj` bounds. -/
-- The target is `TopCat.of Z` for a type `Z`, not a variable of `TopCat`: instance search indexes
-- `Compacts Z` with `Z` a wildcard, which matches a concrete target such as `X/S¹`, whereas the
-- carrier of a variable of `TopCat` is not matched by the unfolded carrier of `TopCat.of _`.
instance isStrictlyLE_partialVirtualDiagram_pushforward_obj_obj (B : Finset A) {Z : Type u}
    [TopologicalSpace Z] (f : TopCat.of X ⟶ TopCat.of Z) (pf : IsProperMap f)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (Compacts (TopCat.of Z))ᵒᵖ) :
    (((𝒜.partialVirtualDiagram k hΓ d B ⋙ TopCat.KPresheaf.pushforward f pf).obj x).obj
        K).IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  inferInstanceAs (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
    _).IsStrictlySupported (ComplexShape.embeddingUpIntLE _))

end TauCeti.ImplicitAtlas.Core
