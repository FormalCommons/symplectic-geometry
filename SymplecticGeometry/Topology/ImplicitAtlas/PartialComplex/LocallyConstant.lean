/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.EquivariantChains.LocallyConstant
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# Multiplying the invariant chains of a pair by an invariant locally constant function

Tau Ceti's `TauCeti.ImplicitAtlas.invariantChainsFunctor ρ k B n` sends a pair `P` with an action
of `Γ_B` to its invariant relative chains with coefficients in the dual orientation line of `E_B`,
in the cochain degrees `n - •`; the partial virtual complexes are built from it. For a locally
constant `d : X → k` on the ambient space of `P`, invariant under `Γ_B`,
`TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul` is the endomorphism of these invariant
chains given by multiplication by `d`: the extension to `ℤ` of the map of invariant chains induced
by `TopPair.diagonalChainActionLocallyConstantSmul`.

Main results:

* `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul_def`: the definition;
* `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul_one` and
  `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul_mul`: the function `1` gives the
  identity, and a product gives the composite;
* `TauCeti.ImplicitAtlas.invariantChainsFunctor_map_comp_invariantChainsLocallyConstantSmul`:
  naturality in equivariant maps of pairs `τ : P ⟶ P'`, for functions `d` on `P` and `d'` on `P'`
  with `d` the pullback of `d'` along `τ`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α))
  (k : Type u) [CommRing k] (B : Finset A) (n : ℤ)

/-- **Multiplication of the invariant chains by an invariant locally constant function.** For a
pair `P` with an action of `Γ_B` and a locally constant `d : X → k` on its ambient space,
invariant under `Γ_B`, the endomorphism of the invariant chains of `P` in the cochain degrees
`n - •` given by multiplication by `d`. -/
def invariantChainsLocallyConstantSmul (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u})
    (d : LocallyConstant (P.obj (SingleObj.star _)).fst k)
    (hd : ∀ g : (α : B) → Γ α,
      d.comap (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        d) :
    (invariantChainsFunctor ρ k B n).obj P ⟶ (invariantChainsFunctor ρ k B n).obj P :=
  HomologicalComplex.extendMap
    (limMap (TopPair.diagonalChainActionLocallyConstantSmul (partialVirtualCoefficients ρ k B) P
      d hd)) (ComplexShape.embeddingUpIntLE n)

lemma invariantChainsLocallyConstantSmul_def (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u})
    (d : LocallyConstant (P.obj (SingleObj.star _)).fst k)
    (hd : ∀ g : (α : B) → Γ α,
      d.comap (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        d) :
    invariantChainsLocallyConstantSmul ρ k B n P d hd =
      HomologicalComplex.extendMap
        (limMap (TopPair.diagonalChainActionLocallyConstantSmul
          (partialVirtualCoefficients ρ k B) P d hd)) (ComplexShape.embeddingUpIntLE n) :=
  (rfl)

/-- The constant function `1` gives the identity of the invariant chains. -/
@[simp]
lemma invariantChainsLocallyConstantSmul_one (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u})
    (hd : ∀ g : (α : B) → Γ α,
      (1 : LocallyConstant (P.obj (SingleObj.star _)).fst k).comap
        (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom = 1) :
    invariantChainsLocallyConstantSmul ρ k B n P 1 hd = 𝟙 _ := by
  rw [invariantChainsLocallyConstantSmul_def, TopPair.diagonalChainActionLocallyConstantSmul_one]
  have h : limMap (𝟙 (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)) = 𝟙 _ :=
    limit.hom_ext fun j ↦ by simp
  rw [h]
  exact HomologicalComplex.extendMap_id ..

/-- The product `d * e` of invariant functions gives the endomorphism of the invariant chains for
`d` followed by that for `e`. -/
lemma invariantChainsLocallyConstantSmul_mul (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u})
    (d e : LocallyConstant (P.obj (SingleObj.star _)).fst k)
    (hd : ∀ g : (α : B) → Γ α,
      d.comap (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        d)
    (he : ∀ g : (α : B) → Γ α,
      e.comap (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        e)
    (hde : ∀ g : (α : B) → Γ α,
      (d * e).comap
        (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom = d * e) :
    invariantChainsLocallyConstantSmul ρ k B n P (d * e) hde =
      invariantChainsLocallyConstantSmul ρ k B n P d hd ≫
        invariantChainsLocallyConstantSmul ρ k B n P e he := by
  rw [invariantChainsLocallyConstantSmul_def, invariantChainsLocallyConstantSmul_def,
    invariantChainsLocallyConstantSmul_def,
    TopPair.diagonalChainActionLocallyConstantSmul_mul _ _ d e hd he hde]
  have h : limMap (TopPair.diagonalChainActionLocallyConstantSmul
      (partialVirtualCoefficients ρ k B) P d hd ≫ TopPair.diagonalChainActionLocallyConstantSmul
        (partialVirtualCoefficients ρ k B) P e he) =
      limMap (TopPair.diagonalChainActionLocallyConstantSmul
        (partialVirtualCoefficients ρ k B) P d hd) ≫
        limMap (TopPair.diagonalChainActionLocallyConstantSmul
          (partialVirtualCoefficients ρ k B) P e he) :=
    limit.hom_ext fun j ↦ by simp
  rw [h]
  exact HomologicalComplex.extendMap_comp ..

/-- **Naturality of the multiplication of invariant chains.** For an equivariant map of pairs
`τ : P ⟶ P'` and invariant locally constant functions `d` on the ambient space of `P` and `d'` on
that of `P'`, with `d` the pullback of `d'` along `τ`, the map of invariant chains induced by `τ`
intertwines the multiplications by `d` and by `d'`. When `τ` is the identity on the ambient
spaces, as for the restrictions of the deformation pairs, the hypothesis `hτ` says that `d` and
`d'` are the same function. -/
@[reassoc]
lemma invariantChainsFunctor_map_comp_invariantChainsLocallyConstantSmul
    {P P' : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ P')
    (d : LocallyConstant (P.obj (SingleObj.star _)).fst k)
    (hd : ∀ g : (α : B) → Γ α,
      d.comap (TopPair.Hom.fst (P.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        d)
    (d' : LocallyConstant (P'.obj (SingleObj.star _)).fst k)
    (hd' : ∀ g : (α : B) → Γ α,
      d'.comap (TopPair.Hom.fst (P'.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
        d')
    (hτ : d'.comap (TopPair.Hom.fst (τ.app (SingleObj.star _))).hom = d) :
    (invariantChainsFunctor ρ k B n).map τ ≫
        invariantChainsLocallyConstantSmul ρ k B n P' d' hd' =
      invariantChainsLocallyConstantSmul ρ k B n P d hd ≫
        (invariantChainsFunctor ρ k B n).map τ := by
  rw [invariantChainsFunctor_map, invariantChainsLocallyConstantSmul_def,
    invariantChainsLocallyConstantSmul_def]
  -- A term rather than `rw`: the objects of the composites are written as values of
  -- `invariantChainsFunctor` and as extensions of limits, which blocks rewriting.
  exact (HomologicalComplex.extendMap_comp ..).symm.trans <|
    (congrArg (HomologicalComplex.extendMap · (ComplexShape.embeddingUpIntLE n))
      (TopPair.limMap_diagonalChainActionMap_comp_limMap_diagonalChainActionLocallyConstantSmul _ τ
        d hd d' hd' hτ)).trans (HomologicalComplex.extendMap_comp ..)

end TauCeti.ImplicitAtlas
