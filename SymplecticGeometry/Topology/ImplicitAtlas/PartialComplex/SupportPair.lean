/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
import TauCeti.CategoryTheory.Limits.Shapes.SingleObj
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Maps of the pairs along equivariant families of supports

Tau Ceti's `TauCeti.ImplicitAtlas.supportPairPresheaf Y Z hZ` is the K-presheaf of pairs
`(Y, Y ∖ Z_K)` with an action of `Γ_B`, for a space `Y` with a continuous action of `Γ_B` and a
monotone family of supports `K ↦ Z_K ⊆ Y` with invariant complements. This file builds the map of
such K-presheaves induced by an equivariant continuous map `f : Y → Y'` that maps each
`Y ∖ Z_K` into `Y' ∖ Z'_K` (`TauCeti.ImplicitAtlas.supportPairPresheafHom`): on the pair of `K`,
it is the map of pairs induced by `f`.

It then passes quasi-isomorphisms from all chains to invariant chains. When the orders of the
isotropy groups are units of `k`, the map of invariant chains induced by an equivariant map of
pairs is a retract, in the category of arrows, of the map of all chains
(`TauCeti.ImplicitAtlas.invariantChainsFunctorMapRetractArrow`), so it is a quasi-isomorphism as
soon as the map of all chains is one (`TauCeti.ImplicitAtlas.quasiIso_invariantChainsFunctor_map`).
For the maps of pairs along supports, the hypothesis is read on the map of relative singular chains
induced by `f`
(`TauCeti.ImplicitAtlas.quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app`).

The construction and its proof of naturality follow those of Tau Ceti's maps of pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`), for any equivariant map in place of
the inclusion of the physical boundary and of the comparison map of physical boundary pieces.
The retract `invariantChainsFunctorMapRetractArrow` follows Tau Ceti's
`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf`), which makes the invariant chains
a retract of all chains by `CategoryTheory.Limits.SingleObj.limRetract`, for the arrow of an
equivariant map in place of the K-presheaf of pairs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5
  (the deformation pairs behind the partial virtual complexes), and Section 4.3 (invariant
  chains, obtained by averaging over the finite isotropy groups).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  Proposition 3G.1 (the averaging retract onto invariant chains).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Set

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)] {X : Type u} [TopologicalSpace X]
  {B : Finset A} {Y Y' : Type u} [TopologicalSpace Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] [TopologicalSpace Y'] [MulAction ((α : B) → Γ α) Y']
  [ContinuousConstSMul ((α : B) → Γ α) Y'] {Z : Compacts (TopCat.of X) →o Set Y}
  {hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ}
  {Z' : Compacts (TopCat.of X) →o Set Y'}
  {hZ' : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z' K)ᶜ (Z' K)ᶜ}

/-- **The map of pairs along supports induced by an equivariant map.** A `Γ_B`-equivariant
continuous map `f : Y → Y'` that maps `Y ∖ Z_K` into `Y' ∖ Z'_K` for every compact set `K ⊆ X`
induces a map of K-presheaves of pairs with actions of `Γ_B`,
`(Y, Y ∖ Z_K) ⟶ (Y', Y' ∖ Z'_K)`, natural in `K`. -/
def supportPairPresheafHom (f : C(Y, Y')) (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) :
    supportPairPresheaf Y Z hZ ⟶ supportPairPresheaf Y' Z' hZ' where
  app K := SingleObj.natTrans (TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop)) fun g ↦
    -- Both composites send `y` to `g • f y = f (g • y)`.
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq
      (h := ConcreteCategory.hom_ext _ _ fun y ↦ hf g y) ..
  naturality K L h := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    -- Both composites are the map of pairs induced by `f`, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The components of the map of pairs along supports induced by `f` are the maps of pairs
induced by `f`. -/
theorem supportPairPresheafHom_app_app (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (W : SingleObj ((α : B) → Γ α)) :
    ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K).app W =
      TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop) :=
  (rfl)

/-- The map of pairs along supports induced by `f` is `f`. -/
@[simp]
theorem supportPairPresheafHom_app_app_fst_apply (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (W : SingleObj ((α : B) → Γ α)) (y : Y) :
    TopPair.Hom.fst (((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K).app W) y =
      f y := by
  rw [supportPairPresheafHom_app_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of Y) _ _ y

/-! ### Invariant chains of equivariant maps -/

section InvariantChains

variable [∀ α, Finite (Γ α)] {E : A → Type u} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] [∀ α, FiniteDimensional ℝ (E α)]
  {ρ : ∀ α, Representation ℝ (Γ α) (E α)} {k : Type u} [CommRing k]

variable (ρ) in
/-- **The map of invariant chains is a retract of the map of chains.** When the orders of the
isotropy groups are units of `k`, the map of invariant relative chains
`C(P; o_(E_B)^∨)^(Γ_B) ⟶ C(P'; o_(E_B)^∨)^(Γ_B)` induced by an equivariant map of pairs
`τ : P ⟶ P'`, in the cochain degrees `n - •`, is a retract, in the category of arrows, of the map
of all relative chains `C(P; o_(E_B)^∨) ⟶ C(P'; o_(E_B)^∨)` induced by `τ`, in the same degrees:
the inclusions of the invariant chains and the averages over `Γ_B` commute with `τ`. -/
def invariantChainsFunctorMapRetractArrow (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)
    {P P' : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ P') :
    RetractArrow ((invariantChainsFunctor ρ k B n).map τ)
      (HomologicalComplex.extendMap ((TopPair.diagonalChainActionMap
        (partialVirtualCoefficients ρ k B) τ).app (SingleObj.star _))
          (ComplexShape.embeddingUpIntLE n)) :=
  letI := Fintype.ofFinite ((α : B) → Γ α)
  -- the order of `Γ_B = ∏_(α ∈ B) Γ_α` is a unit, as the orders of the `Γ_α` are
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) := by
    rw [← Nat.card_eq_fintype_card]
    exact isUnit_natCard_pi_iff.2 fun α ↦ hΓ α
  -- Averaging retracts `lim` onto the evaluation at the point, naturally in the action, so on the
  -- arrow of `τ` it retracts the map of limits onto the map of the underlying complexes. The
  -- invariant chains functor is `lim` followed by `extendFunctor`, whose maps are `extendMap`.
  let τ' := TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ
  RetractArrow.map (f := lim.map τ') (g := τ'.app (SingleObj.star _))
    ((SingleObj.limRetract (C := ChainComplex (ModuleCat.{u} k) ℕ) hB).map
      (Functor.mapArrowFunctor _ _ ⋙ (evaluation _ _).obj (Arrow.mk τ')))
    ((ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k))

variable (ρ) in
/-- **Invariant chains of a quasi-isomorphism.** When the orders of the isotropy groups are units
of `k`, an equivariant map of pairs `τ : P ⟶ P'` that induces a quasi-isomorphism of relative
chains with coefficients in `o_(E_B)^∨` induces a quasi-isomorphism of invariant relative chains
`C(P; o_(E_B)^∨)^(Γ_B) ⟶ C(P'; o_(E_B)^∨)^(Γ_B)`, in the cochain degrees `n - •` for every
integer `n`. -/
theorem quasiIso_invariantChainsFunctor_map (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)
    {P P' : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ P')
    [hτ : QuasiIso ((TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ).app
      (SingleObj.star _))] :
    QuasiIso ((invariantChainsFunctor ρ k B n).map τ) :=
  have := (HomologicalComplex.quasiIso_extendMap_iff ((TopPair.diagonalChainActionMap
    (partialVirtualCoefficients ρ k B) τ).app (SingleObj.star _))
      (ComplexShape.embeddingUpIntLE n)).2 hτ
  quasiIso_of_retractArrow (invariantChainsFunctorMapRetractArrow ρ hΓ n τ)

variable (ρ) in
/-- **Invariant chains along supports of a quasi-isomorphism.** Let `f : Y → Y'` be a
`Γ_B`-equivariant continuous map that maps `Y ∖ Z_L` into `Y' ∖ Z'_L` for every compact set `L`,
and let the orders of the isotropy groups be units of `k`. If, at a compact set `K`, the map of
relative chains `C(Y, Y ∖ Z_K; o_(E_B)^∨) ⟶ C(Y', Y' ∖ Z'_K; o_(E_B)^∨)` induced by `f` is a
quasi-isomorphism, then so is the map of invariant relative chains
`C(Y, Y ∖ Z_K; o_(E_B)^∨)^(Γ_B) ⟶ C(Y', Y' ∖ Z'_K; o_(E_B)^∨)^(Γ_B)` induced by the component at
`K` of `supportPairPresheafHom f hf hfZ`, in the cochain degrees `n - •` for every integer `n`. -/
theorem quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ) (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) (K : (Compacts (TopCat.of X))ᵒᵖ)
    [hfK : QuasiIso (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop))
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)))] :
    QuasiIso ((invariantChainsFunctor ρ k B n).map
      ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K)) := by
  set τ := (supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K
  -- Read in the relative singular chain complexes, the chain map of `τ` is the one of `f`.
  have h := TopPair.diagonalChainActionMap_app_comp_eqToHom
    (partialVirtualCoefficients ρ k B) τ (SingleObj.star _)
  rw [supportPairPresheafHom_app_app] at h
  have := (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _))
      (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)) h.symm :
      Arrow.mk ((TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ).app
        (SingleObj.star _)) ≅ Arrow.mk (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop))
            ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))))).2 hfK
  exact quasiIso_invariantChainsFunctor_map ρ hΓ n τ

end InvariantChains

end TauCeti.ImplicitAtlas

end
