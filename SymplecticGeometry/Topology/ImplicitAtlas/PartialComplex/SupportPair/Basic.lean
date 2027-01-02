/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.SingleObj
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
import all TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
import SymplecticGeometry.SetTheory.Cardinal.Finite

/-!
# Maps of the pairs along equivariant families of supports

Tau Ceti's `TauCeti.ImplicitAtlas.supportPairPresheaf Y Z hZ` is the K-presheaf of pairs
`(Y, Y ∖ Z_K)` with an action of `Γ_B`, for a space `Y` with a continuous action of `Γ_B` and a
monotone family of supports `K ↦ Z_K ⊆ Y` with invariant complements. This file builds the map of
such K-presheaves induced by an equivariant continuous map `f : Y → Y'` that maps each
`Y ∖ Z_K` into `Y' ∖ Z'_K` (`TauCeti.ImplicitAtlas.supportPairPresheafHom`): on the pair of `K`,
it is the map of pairs induced by `f`. These maps compose as the maps `f` do
(`TauCeti.ImplicitAtlas.supportPairPresheafHom_comp_supportPairPresheafHom`, and
`TauCeti.ImplicitAtlas.supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq` for a map
equal to the composite), and the identity of `Y` induces the identity
(`TauCeti.ImplicitAtlas.supportPairPresheafHom_eq_id`). So an equivariant homeomorphism that
matches the complements of the supports induces an isomorphism of these K-presheaves
(`TauCeti.ImplicitAtlas.supportPairPresheafIso`).

It then passes quasi-isomorphisms from all chains to invariant chains. When the orders of the
isotropy groups are units of `k`, the map of invariant chains induced by an equivariant map of
pairs is a retract, in the category of arrows, of the map of all chains
(`TauCeti.ImplicitAtlas.invariantChainsFunctorMapRetractArrow`), so it is a quasi-isomorphism as
soon as the map of all chains is one (`TauCeti.ImplicitAtlas.quasiIso_invariantChainsFunctor_map`).
For the maps of pairs along supports, the hypothesis is read on the map of relative singular chains
induced by `f`
(`TauCeti.ImplicitAtlas.quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app`).

Finally, it shows that Tau Ceti's retracts of the invariant chains of the pairs onto the relative
chains along the supports are natural in such maps. Tau Ceti identifies the chains of the pairs
`(Y, Y ∖ Z_K)` with the relative chains along `Z_K`
(`TauCeti.ImplicitAtlas.supportPairChainsIso`); this identification carries the map of chains
induced by `f` to Tau Ceti's map of relative chains `TauCeti.localChainKPresheafMap`
(`TauCeti.ImplicitAtlas.whiskerRight_supportPairPresheafHom_comp_supportPairChainsIso_hom`). So
the sections and the retractions of Tau Ceti's
`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`, whose components the file states
(`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract_i_app`,
`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract_r_app`), commute with the maps induced by
`f` (`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract_i_comp_localChainKPresheafMap`,
`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract_r_comp_whiskerRight`). Tau Ceti does
not expose the bodies of `supportPairChainsIso` and `supportPairInvariantChainsRetract`, so the
file imports their module with `import all` to state their components.

The construction and its proof of naturality follow those of Tau Ceti's maps of pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`), for any equivariant map in place of
the inclusion of the physical boundary and of the comparison map of physical boundary pieces.
The retract `invariantChainsFunctorMapRetractArrow` follows Tau Ceti's
`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf`), which makes the invariant chains
a retract of all chains by `CategoryTheory.Limits.SingleObj.limRetract`, for the arrow of an
equivariant map in place of the K-presheaf of pairs. The proof of
`whiskerRight_supportPairPresheafHom_comp_supportPairChainsIso_hom` follows the proof of
naturality inside Tau Ceti's `TauCeti.ImplicitAtlas.supportPairChainsIso`, with the map of pairs
induced by an equivariant map in place of the restriction maps along `K ≤ L`.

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
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition, so `simp` could not close the `a = a` left after the rewrite.
    Eq (α := Y')
      (TopPair.Hom.fst (((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K).app W) y)
      (f y) := by
  rw [supportPairPresheafHom_app_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of Y) _ _ y

/-- **The identity map of pairs along supports.** The map of pairs along supports induced by an
equivariant continuous map `f : Y → Y` equal to the identity is the identity. -/
theorem supportPairPresheafHom_eq_id {f : C(Y, Y)}
    {hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y}
    {hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z K)ᶜ} (h : f = ContinuousMap.id Y) :
    supportPairPresheafHom (hZ := hZ) (hZ' := hZ) f hf hfZ = 𝟙 _ := by
  subst h
  ext K : 2
  refine NatTrans.ext (funext fun _ ↦ ?_)
  -- each component is the map of pairs induced by the identity of `Y`
  exact TopPair.ofSubsetMap_id _

/-- **Maps of pairs along supports compose.** For equivariant continuous maps `f : Y → Y'` and
`f' : Y' → Y''` that map the complements of the supports into each other, the map of pairs along
supports induced by `f` followed by the one induced by `f'` is the map induced by `f''`, for any
equivariant continuous map `f'' = f' ∘ f`. -/
@[reassoc]
theorem supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq {Y'' : Type u}
    [TopologicalSpace Y''] [MulAction ((α : B) → Γ α) Y''] [ContinuousConstSMul ((α : B) → Γ α) Y'']
    {Z'' : Compacts (TopCat.of X) →o Set Y''}
    {hZ'' : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z'' K)ᶜ (Z'' K)ᶜ}
    {f : C(Y, Y')} {hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y}
    {hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ} {f' : C(Y', Y'')}
    {hf' : ∀ (g : (α : B) → Γ α) (y : Y'), f' (g • y) = g • f' y}
    {hfZ' : ∀ K, MapsTo f' (Z' K)ᶜ (Z'' K)ᶜ} {f'' : C(Y, Y'')}
    {hf'' : ∀ (g : (α : B) → Γ α) (y : Y), f'' (g • y) = g • f'' y}
    {hfZ'' : ∀ K, MapsTo f'' (Z K)ᶜ (Z'' K)ᶜ} (h : f'.comp f = f'') :
    supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ ≫
        supportPairPresheafHom (hZ' := hZ'') f' hf' hfZ' =
      supportPairPresheafHom f'' hf'' hfZ'' := by
  ext K : 2
  refine NatTrans.ext (funext fun _ ↦ ?_)
  -- each component is the map of pairs induced by the underlying continuous map
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _
    ((TopCat.ofHom_comp f f').symm.trans (congrArg TopCat.ofHom h))

/-- **Maps of pairs along supports compose**, with the composite map `f' ∘ f` on the right side:
the map of pairs along supports induced by `f` followed by the one induced by `f'` is the map
induced by `f' ∘ f`. -/
@[reassoc]
theorem supportPairPresheafHom_comp_supportPairPresheafHom {Y'' : Type u}
    [TopologicalSpace Y''] [MulAction ((α : B) → Γ α) Y''] [ContinuousConstSMul ((α : B) → Γ α) Y'']
    {Z'' : Compacts (TopCat.of X) →o Set Y''}
    {hZ'' : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z'' K)ᶜ (Z'' K)ᶜ}
    {f : C(Y, Y')} {hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y}
    {hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ} {f' : C(Y', Y'')}
    {hf' : ∀ (g : (α : B) → Γ α) (y : Y'), f' (g • y) = g • f' y}
    {hfZ' : ∀ K, MapsTo f' (Z' K)ᶜ (Z'' K)ᶜ} :
    supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ ≫
        supportPairPresheafHom (hZ' := hZ'') f' hf' hfZ' =
      supportPairPresheafHom (f'.comp f) (fun g y ↦ (congrArg f' (hf g y)).trans (hf' g (f y)))
        fun K ↦ (hfZ' K).comp (hfZ K) :=
  supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq rfl

/-- **The isomorphism of pairs along supports induced by an equivariant homeomorphism.** A
`Γ_B`-equivariant homeomorphism `h : Y ≃ₜ Y'` that carries `Y ∖ Z_K` onto `Y' ∖ Z'_K` for every
compact set `K ⊆ X` induces an isomorphism of K-presheaves of pairs with actions of `Γ_B`,
`(Y, Y ∖ Z_K) ≅ (Y', Y' ∖ Z'_K)`, whose two directions are the maps of pairs along supports
induced by `h` and by `h.symm`. -/
def supportPairPresheafIso (h : Y ≃ₜ Y')
    (hh : ∀ (g : (α : B) → Γ α) (y : Y), h (g • y) = g • h y)
    (hhZ : ∀ K y, y ∈ (Z K)ᶜ ↔ h y ∈ (Z' K)ᶜ) :
    supportPairPresheaf Y Z hZ ≅ supportPairPresheaf Y' Z' hZ' where
  hom := supportPairPresheafHom h.toContinuousMap hh fun K y ↦ (hhZ K y).1
  inv := supportPairPresheafHom h.symm.toContinuousMap
    (fun g y ↦ by rw [Homeomorph.coe_toContinuousMap, h.symm_apply_eq, hh, h.apply_symm_apply])
    fun K y hy ↦ (hhZ K _).2 <| by rwa [Homeomorph.coe_toContinuousMap, h.apply_symm_apply]
  hom_inv_id := (supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq
    (f'' := ContinuousMap.id Y) (hf'' := fun _ _ ↦ rfl) (hfZ'' := fun _ ↦ mapsTo_id _)
    h.symm_comp_toContinuousMap).trans (supportPairPresheafHom_eq_id rfl)
  inv_hom_id := (supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq
    (f'' := ContinuousMap.id Y') (hf'' := fun _ _ ↦ rfl) (hfZ'' := fun _ ↦ mapsTo_id _)
    h.toContinuousMap_comp_symm).trans (supportPairPresheafHom_eq_id rfl)

/-- The isomorphism of pairs along supports induced by `h` is the map induced by `h`. -/
theorem supportPairPresheafIso_hom (h : Y ≃ₜ Y')
    (hh : ∀ (g : (α : B) → Γ α) (y : Y), h (g • y) = g • h y)
    (hhZ : ∀ K y, y ∈ (Z K)ᶜ ↔ h y ∈ (Z' K)ᶜ) :
    (supportPairPresheafIso (hZ := hZ) (hZ' := hZ') h hh hhZ).hom =
      supportPairPresheafHom h.toContinuousMap hh fun K y ↦ (hhZ K y).1 :=
  (rfl)

/-- The inverse of the isomorphism of pairs along supports induced by `h` is the map induced by
`h.symm`. -/
theorem supportPairPresheafIso_inv (h : Y ≃ₜ Y')
    (hh : ∀ (g : (α : B) → Γ α) (y : Y), h (g • y) = g • h y)
    (hhZ : ∀ K y, y ∈ (Z K)ᶜ ↔ h y ∈ (Z' K)ᶜ) :
    (supportPairPresheafIso (hZ := hZ) (hZ' := hZ') h hh hhZ).inv =
      supportPairPresheafHom h.symm.toContinuousMap
        (fun g y ↦ by rw [Homeomorph.coe_toContinuousMap, h.symm_apply_eq, hh, h.apply_symm_apply])
        fun K y hy ↦ (hhZ K _).2 <| by rwa [Homeomorph.coe_toContinuousMap, h.apply_symm_apply] :=
  (rfl)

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
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) :=
    Fintype.isUnit_card_pi_iff.2 fun α ↦ hΓ α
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

/-! ### Relative chains along the supports and their invariant chains, along an equivariant map -/

section ChainsAlongSupports

variable [∀ α, Finite (Γ α)] {E : A → Type u} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] [∀ α, FiniteDimensional ℝ (E α)]
  {ρ : ∀ α, Representation ℝ (Γ α) (E α)} (k : Type u) [CommRing k]

omit [∀ α, Finite (Γ α)] in
variable (ρ Y Z hZ) in
/-- The component at `K` of Tau Ceti's `supportPairChainsIso` is the extension to `ℤ` of the
identification of the chains of the pair `(Y, Y ∖ Z_K)` with the relative chains along `Z_K`. -/
theorem supportPairChainsIso_hom_app (n : ℤ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (supportPairChainsIso ρ Y Z hZ k n).hom.app K =
      ((ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)).map
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) :=
  (rfl)

omit [∀ α, Finite (Γ α)] in
variable (ρ Y Z hZ) in
/-- The inverse of the component at `K` of Tau Ceti's `supportPairChainsIso`. -/
theorem supportPairChainsIso_inv_app (n : ℤ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (supportPairChainsIso ρ Y Z hZ k n).inv.app K =
      ((ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)).map
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) :=
  (rfl)

omit [∀ α, Finite (Γ α)] in
variable (ρ) in
/-- **The identification of the chains with the relative chains is natural in equivariant
maps.** For a `Γ_B`-equivariant continuous map `f : Y → Y'` that maps `Y ∖ Z_K` into
`Y' ∖ Z'_K`, Tau Ceti's `supportPairChainsIso` carries the map of the chains of the pairs induced
by `supportPairPresheafHom f hf hfZ` to the map `localChainKPresheafMap` of relative chains
along the supports induced by `f`. -/
@[reassoc]
theorem whiskerRight_supportPairPresheafHom_comp_supportPairChainsIso_hom (n : ℤ) (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) :
    Functor.whiskerRight (supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ)
        (TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
          (evaluation _ _).obj (SingleObj.star _) ⋙
            (ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)) ≫
        (supportPairChainsIso ρ Y' Z' hZ' k n).hom =
      (supportPairChainsIso ρ Y Z hZ k n).hom ≫
        localChainKPresheafMap _ f (fun K ↦ compl_subset_compl.1 (hfZ K).subset_preimage) n := by
  ext K : 2
  -- Read in the relative singular chain complexes, the chain map of the pairs is that of `f`.
  have key : (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
      ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K)).app (SingleObj.star _) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        localChainMap _ f (compl_subset_compl.1 (hfZ K.unop).subset_preimage) := by
    rw [TopPair.diagonalChainActionMap_app_comp_eqToHom, supportPairPresheafHom_app_app,
      localChainMap_def]
    -- the coefficients `((L.prod' P).obj _).1` of the diagonal action are `L.obj _`
    rfl
  let ext := (ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)
  rw [NatTrans.comp_app, NatTrans.comp_app, localChainKPresheafMap_app, Functor.whiskerRight_app,
    supportPairChainsIso_hom_app, supportPairChainsIso_hom_app]
  exact (ext.map_comp _ _).symm.trans ((ext.congr_map key).trans (ext.map_comp _ _))

variable {k} (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

variable (ρ Y Z hZ) in
/-- The section of Tau Ceti's `supportPairInvariantChainsRetract` at `K` is the inclusion of the
invariant chains, followed by the identification of the chains with the relative chains along
`Z_K` (`supportPairChainsIso`). -/
-- Stated in the type of the left side: the right side starts from the extended limit, which is
-- the value of the invariant chains only after unfolding `invariantChainsFunctor`.
theorem supportPairInvariantChainsRetract_i_app (n : ℤ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    Eq (α := (supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n).obj K ⟶
        (localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) Z n).obj K)
      ((supportPairInvariantChainsRetract ρ Y Z hZ hΓ n).i.app K)
      (HomologicalComplex.extendMap (limit.π _ (SingleObj.star _))
          (ComplexShape.embeddingUpIntLE n) ≫
        (supportPairChainsIso ρ Y Z hZ k n).hom.app K) :=
  letI := Fintype.ofFinite ((α : B) → Γ α)
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) :=
    Fintype.isUnit_card_pi_iff.2 fun α ↦ hΓ α
  -- the section of Tau Ceti's retract is that of `SingleObj.limRetract`, extended to `ℤ`
  congrArg (fun x ↦ HomologicalComplex.extendMap x (ComplexShape.embeddingUpIntLE n) ≫
      (supportPairChainsIso ρ Y Z hZ k n).hom.app K)
    (SingleObj.limRetract_i_app (C := ChainComplex (ModuleCat.{u} k) ℕ) hB _)

variable (ρ Y Z hZ) in
/-- The retraction of Tau Ceti's `supportPairInvariantChainsRetract` at `K` is the
identification of the relative chains along `Z_K` with the chains (`supportPairChainsIso`),
followed by the average over `Γ_B` (`CategoryTheory.Limits.SingleObj.limRetract`). -/
-- Stated in the type of the left side, as `supportPairInvariantChainsRetract_i_app`.
theorem supportPairInvariantChainsRetract_r_app [Fintype ((α : B) → Γ α)]
    (hB : IsUnit (Fintype.card ((α : B) → Γ α) : k)) (n : ℤ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    Eq (α := (localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          Z n).obj K ⟶ (supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n).obj K)
      ((supportPairInvariantChainsRetract ρ Y Z hZ hΓ n).r.app K)
      ((supportPairChainsIso ρ Y Z hZ k n).inv.app K ≫
        HomologicalComplex.extendMap ((SingleObj.limRetract
          (C := ChainComplex (ModuleCat.{u} k) ℕ) hB).r.app _)
          (ComplexShape.embeddingUpIntLE n)) := by
  -- Tau Ceti builds the retract with the instance `Fintype.ofFinite`.
  obtain rfl : ‹Fintype ((α : B) → Γ α)› = Fintype.ofFinite _ := Subsingleton.elim _ _
  rfl

variable (ρ) in
/-- The inclusions of the invariant chains into the relative chains along the supports
(`supportPairInvariantChainsRetract`) commute with the maps induced by an equivariant map
`f : Y → Y'` that maps `Y ∖ Z_K` into `Y' ∖ Z'_K`. -/
@[reassoc]
theorem supportPairInvariantChainsRetract_i_comp_localChainKPresheafMap (n : ℤ) (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) :
    (supportPairInvariantChainsRetract ρ Y Z hZ hΓ n).i ≫
        localChainKPresheafMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) f
          (fun K ↦ compl_subset_compl.1 (hfZ K).subset_preimage) n =
      Functor.whiskerRight (supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ)
          (invariantChainsFunctor ρ k B n) ≫
        (supportPairInvariantChainsRetract ρ Y' Z' hZ' hΓ n).i := by
  ext K : 2
  let e := ComplexShape.embeddingUpIntLE n
  let τ := TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
    ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K)
  have h : HomologicalComplex.extendMap (τ.app (SingleObj.star _)) e ≫
      (supportPairChainsIso ρ Y' Z' hZ' k n).hom.app K =
      (supportPairChainsIso ρ Y Z hZ k n).hom.app K ≫
        (localChainKPresheafMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) f
          (fun K ↦ compl_subset_compl.1 (hfZ K).subset_preimage) n).app K :=
    NatTrans.congr_app (whiskerRight_supportPairPresheafHom_comp_supportPairChainsIso_hom
      ρ k n f hf hfZ) K
  -- the inclusions of the invariant chains commute with the maps of limits
  have hl : HomologicalComplex.extendMap (limit.π _ (SingleObj.star _)) e ≫
      HomologicalComplex.extendMap (τ.app (SingleObj.star _)) e =
      HomologicalComplex.extendMap (lim.map τ) e ≫
        HomologicalComplex.extendMap (limit.π _ (SingleObj.star _)) e := by
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp, lim_map,
      limMap_π]
  rw [NatTrans.comp_app, NatTrans.comp_app, supportPairInvariantChainsRetract_i_app,
    supportPairInvariantChainsRetract_i_app]
  exact (Category.assoc _ _ _).trans ((whisker_eq _ h.symm).trans
    ((Category.assoc _ _ _).symm.trans ((eq_whisker hl _).trans (Category.assoc _ _ _))))

variable (ρ) in
/-- The averages of the relative chains along the supports over `Γ_B`
(`supportPairInvariantChainsRetract`) commute with the maps induced by an equivariant map
`f : Y → Y'` that maps `Y ∖ Z_K` into `Y' ∖ Z'_K`. -/
@[reassoc]
theorem supportPairInvariantChainsRetract_r_comp_whiskerRight (n : ℤ) (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) :
    (supportPairInvariantChainsRetract ρ Y Z hZ hΓ n).r ≫
        Functor.whiskerRight (supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ)
          (invariantChainsFunctor ρ k B n) =
      localChainKPresheafMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) f
          (fun K ↦ compl_subset_compl.1 (hfZ K).subset_preimage) n ≫
        (supportPairInvariantChainsRetract ρ Y' Z' hZ' hΓ n).r := by
  let := Fintype.ofFinite ((α : B) → Γ α)
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) :=
    Fintype.isUnit_card_pi_iff.2 fun α ↦ hΓ α
  ext K : 2
  let e := ComplexShape.embeddingUpIntLE n
  let τ := TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
    ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K)
  have h : (supportPairChainsIso ρ Y Z hZ k n).inv.app K ≫
      HomologicalComplex.extendMap (τ.app (SingleObj.star _)) e =
      (localChainKPresheafMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) f
          (fun K ↦ compl_subset_compl.1 (hfZ K).subset_preimage) n).app K ≫
        (supportPairChainsIso ρ Y' Z' hZ' k n).inv.app K :=
    ((supportPairChainsIso ρ Y Z hZ k n).app K).inv_comp_eq.2
      ((((supportPairChainsIso ρ Y' Z' hZ' k n).app K).eq_comp_inv.2
        (NatTrans.congr_app (whiskerRight_supportPairPresheafHom_comp_supportPairChainsIso_hom
          ρ k n f hf hfZ) K)).trans (Category.assoc _ _ _))
  -- the averages over `Γ_B` commute with the maps of limits
  have hr : HomologicalComplex.extendMap ((SingleObj.limRetract hB).r.app
      (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
        ((supportPairPresheaf Y Z hZ).obj K))) e ≫ HomologicalComplex.extendMap (lim.map τ) e =
      HomologicalComplex.extendMap (τ.app (SingleObj.star _)) e ≫
        HomologicalComplex.extendMap ((SingleObj.limRetract hB).r.app
          (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((supportPairPresheaf Y' Z' hZ').obj K))) e := by
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    exact congrArg (HomologicalComplex.extendMap · e)
      ((SingleObj.limRetract hB).r.naturality τ).symm
  rw [NatTrans.comp_app, NatTrans.comp_app, supportPairInvariantChainsRetract_r_app _ _ _ _ _ hB,
    supportPairInvariantChainsRetract_r_app _ _ _ _ _ hB]
  exact (Category.assoc _ _ _).trans ((whisker_eq _ hr).trans
    ((Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans (Category.assoc _ _ _))))

end ChainsAlongSupports

end TauCeti.ImplicitAtlas

end
