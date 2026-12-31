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

For the partial virtual complexes `R_IJ` of an implicit atlas, built from the deformation pairs
`(D_(I,J,B), D_(I,J,B) ∖ Z_K)`:

* `TauCeti.ImplicitAtlas.Core.comap_deformationPairFunctor_map_fst`: on a deformation pair, the
  invariance asked by `invariantChainsLocallyConstantSmul` is invariance under `deformationAction`;
* `TauCeti.ImplicitAtlas.Core.partialVirtualComplex_map_comp_invariantChainsLocallyConstantSmul`:
  the restrictions of `R_IJ` commute with the multiplication by any invariant locally constant
  function on `D_(I,J,B)`, as they are induced by the identity of `D_(I,J,B)`;
* `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap_app_comp_invariantChainsLocallyConstantSmul`:
  the comparisons `R_IJ ⟶ R_I'J'` intertwine the multiplications by `f` on `D_(I,J,B)` and `f'`
  on `D_(I',J',B)` when `f'` composed with the comparison map `deformationMap` is `f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5
  (the partial complexes) and §6.2 (the multiplication by the signs of the top strata).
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
  rw [invariantChainsLocallyConstantSmul_def, TopPair.diagonalChainActionLocallyConstantSmul_one,
    limMap_eq, lim.map_id]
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
    TopPair.diagonalChainActionLocallyConstantSmul_mul _ _ d e hd he hde, limMap_eq, lim.map_comp]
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

namespace Core

variable [DecidableEq A] [∀ α, Finite (Γ α)]
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) {ρ k} (d : ℤ)

omit [CommRing k] in
/-- The pullback of a locally constant function on `D_(I,J,B)` along the action of `g ∈ Γ_B` on a
deformation pair is its pullback along `deformationAction g`. So a function invariant under
`deformationAction` satisfies the invariance that `invariantChainsLocallyConstantSmul` asks of
it, for the deformation pair of every `K`. -/
lemma comap_deformationPairFunctor_map_fst (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X) {Z : Type*} (f : LocallyConstant (𝒜.deformationSpace I hJB) Z)
    (g : (α : B) → Γ α) :
    f.comap (TopPair.Hom.fst ((𝒜.deformationPairFunctor I hJB K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom =
      f.comap (𝒜.deformationAction I hJB g).toContinuousMap := by
  ext p
  -- `exact`: the ambient space of a deformation pair is `D_(I,J,B)` only by definition
  -- (`deformationPairFunctor_obj`), so the value lemma is applied to `f` through `congrArg`.
  exact congrArg f (deformationPairFunctor_map_fst_apply 𝒜 I hJB K g p)

/-- **Multiplication by an invariant locally constant function commutes with the restrictions of
the partial virtual complex.** For a locally constant `f : D_(I,J,B) → k` invariant under `Γ_B`
and compact sets `L ⊆ K`, the restriction `R_IJ(K) ⟶ R_IJ(L)` intertwines the multiplications by
`f` on the invariant chains of the two deformation pairs, as it is induced by the identity of
`D_(I,J,B)`. -/
@[reassoc]
lemma partialVirtualComplex_map_comp_invariantChainsLocallyConstantSmul (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (f : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ (K : Set X) (g : (α : B) → Γ α),
      f.comap (TopPair.Hom.fst ((𝒜.deformationPairFunctor I hJB K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom = f)
    {K L : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.partialVirtualComplex k d I hJB).map h ≫
        invariantChainsLocallyConstantSmul ρ k B _ (𝒜.deformationPairFunctor I hJB L.unop) f
          (hf _) =
      invariantChainsLocallyConstantSmul ρ k B _ (𝒜.deformationPairFunctor I hJB K.unop) f
          (hf _) ≫
        (𝒜.partialVirtualComplex k d I hJB).map h := by
  rw [partialVirtualComplex_map]
  refine invariantChainsFunctor_map_comp_invariantChainsLocallyConstantSmul ρ k B _ _ _ _ _ _ ?_
  ext p
  -- `exact`: as in `comap_deformationPairFunctor_map_fst`.
  exact congrArg f (deformationPairRestriction_app_fst_apply 𝒜 I hJB _ _ p)

/-- **Multiplication by locally constant functions commutes with the comparisons of partial
virtual complexes.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, invariant locally constant functions
`f : D_(I,J,B) → k` and `f' : D_(I',J',B) → k` with `f' ∘ deformationMap = f`, and a compact set
`K`, the comparison `R_IJ(K) ⟶ R_I'J'(K)` intertwines the multiplications by `f` and by `f'`. -/
@[reassoc]
lemma partialVirtualComplexMap_app_comp_invariantChainsLocallyConstantSmul {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (f : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α,
      f.comap (TopPair.Hom.fst ((𝒜.deformationPairFunctor I hJB K.unop).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom = f)
    (f' : LocallyConstant (𝒜.deformationSpace I' (hJ'J.trans hJB)) k)
    (hf' : ∀ g : (α : B) → Γ α,
      f'.comap (TopPair.Hom.fst ((𝒜.deformationPairFunctor I' (hJ'J.trans hJB) K.unop).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom = f')
    (hff' : ∀ p, f' (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) = f p) :
    (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app K ≫
        invariantChainsLocallyConstantSmul ρ k B _
          (𝒜.deformationPairFunctor I' (hJ'J.trans hJB) K.unop) f' hf' =
      invariantChainsLocallyConstantSmul ρ k B _ (𝒜.deformationPairFunctor I hJB K.unop) f hf ≫
        (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app K := by
  rw [partialVirtualComplexMap_app]
  refine invariantChainsFunctor_map_comp_invariantChainsLocallyConstantSmul ρ k B _ _ _ _ _ _ ?_
  ext p
  -- `exact`: as in `comap_deformationPairFunctor_map_fst`.
  exact (congrArg f' (deformationPairArrow_app_fst_apply 𝒜 hII' hI'J' hJ'J hJB _ _ p)).trans
    (hff' p)

end Core

end TauCeti.ImplicitAtlas
