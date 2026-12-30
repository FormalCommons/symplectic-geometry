/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.SingleObj
import SymplecticGeometry.SetTheory.Cardinal.Finite

/-!
# Cohomology of invariant chains as invariants of homology

Tau Ceti's `TauCeti.ImplicitAtlas.invariantChainsFunctor ρ k B n` sends a pair `P` with an action
of `Γ_B` to the complex `C(P; o_(E_B)^∨)^(Γ_B)` of invariant relative chains, the limit of the
diagonal action on the relative chains, placed in the cochain degrees `n - •`. This file reads its
cohomology: when the orders of the isotropy groups are units of `k`, the cohomology in degree
`q = n - i` is the module of invariants of the diagonal action of `Γ_B` on the homology
`H_i(P; o_(E_B)^∨)`, naturally in `P`
(`TauCeti.ImplicitAtlas.invariantChainsFunctorHomologyIso`). Through this isomorphism the class of
an invariant cycle goes to its class in the homology of `P`
(`TauCeti.ImplicitAtlas.homologyπ_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π`).

The isomorphism is a composite of what Mathlib and Tau Ceti have: the cohomology of the extension
to `ℤ` is the homology in the degree `i`, naturally (Tau Ceti's
`ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso`, whose components are Mathlib's
`HomologicalComplex.extendHomologyIso`), and the homology functor, which is `k`-linear, commutes
with invariants of a finite group whose order is a unit of `k`
(`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit`), so that
Mathlib's comparison map `CategoryTheory.Limits.limit.post` from the homology of the invariants to
the invariants of the homology is a natural isomorphism
(`CategoryTheory.Limits.preservesLimitNatIso`;
`TauCeti.ImplicitAtlas.invariantChainsFunctorHomologyIso_hom_app`). The invariants of the
homology are the limit of the action on it; Tau Ceti's `ModuleCat.range_π_app_star_of_isLimit`
identifies such a limit with the submodule `ModuleCat.invariants` of the fixed classes.

For the pairs `(Y, Y ∖ Z_K)` along an equivariant family of supports
(`TauCeti.ImplicitAtlas.supportPairPresheaf`), this gives the cohomology of the K-presheaf of
invariant chains as the K-presheaf `K ↦ H_i(Y, Y ∖ Z_K; o_(E_B)^∨)^(Γ_B)` of invariant local
homology along the supports (`TauCeti.ImplicitAtlas.supportPairInvariantHomology`,
`TauCeti.ImplicitAtlas.supportPairInvariantChainsHomologyIso`). On a compact set `K`, the value is
the limit of the action on that homology (`TauCeti.ImplicitAtlas.supportPairInvariantHomology_obj`),
and the restrictions are induced on homology by the identity of `Y`
(`TauCeti.ImplicitAtlas.supportPairInvariantHomology_map_π`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (invariant chains, obtained by averaging over the finite isotropy groups).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  Proposition 3G.1 (the averaging argument).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α))
  {k : Type u} [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The cohomology of invariant chains is the invariants of homology.** When the orders of the
isotropy groups are units of `k`, the cohomology in degree `q` of the invariant relative chains
`C(P; o_(E_B)^∨)^(Γ_B)` in the cochain degrees `n - •`, for `n - i = q`, is the limit of the
diagonal action of `Γ_B` on the homology `H_i(P; o_(E_B)^∨)`, that is, its invariants, naturally in
the pair `P` with an action of `Γ_B`. -/
def invariantChainsFunctorHomologyIso (n : ℤ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n).f i = q) :
    invariantChainsFunctor ρ k B n ⋙ HomologicalComplex.homologyFunctor _ _ q ≅
      TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i) ⋙
        lim :=
  letI := Fintype.ofFinite ((α : B) → Γ α)
  -- the order of `Γ_B = ∏_(α ∈ B) Γ_α` is a unit, as the orders of the `Γ_α` are
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) :=
    Fintype.isUnit_card_pi_iff.2 fun α ↦ hΓ α
  -- the homology functor is `k`-linear, so it commutes with the invariants
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hB
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i)
  Functor.isoWhiskerLeft (TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B))
    -- the cohomology of the extension to `ℤ` is the homology in degree `i`, naturally, and the
    -- homology of the invariants is the invariants of the homology, naturally
    (Functor.isoWhiskerLeft lim
        ((ComplexShape.embeddingUpIntLE n).extendFunctorCompHomologyFunctorIso
          (ModuleCat.{u} k) hq) ≪≫
      preservesLimitNatIso
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i))

/-- The component of `invariantChainsFunctorHomologyIso` at a pair `P` is the identification of
the cohomology of the extension to `ℤ` with the homology of the invariant chains
(`HomologicalComplex.extendHomologyIso`), followed by the comparison map `limit.post` from the
homology of the invariant chains to the invariants of the homology. -/
-- Stated in the types of the right side: the source and the target of the left side are its
-- source and target only after unfolding `invariantChainsFunctor` and `lim`.
theorem invariantChainsFunctorHomologyIso_hom_app (n : ℤ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    Eq (α := ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extend
          (ComplexShape.embeddingUpIntLE n)).homology q ⟶
        limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
          HomologicalComplex.homologyFunctor _ _ i))
      ((invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app P)
      (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE n) hq).hom ≫
        limit.post (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)
          (HomologicalComplex.homologyFunctor _ _ i)) :=
  congrArg (· ≫ _) (ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso_hom_app _ _ hq _)

/-- Through `invariantChainsFunctorHomologyIso`, the projection of the invariants of the homology
to the homology of the pair is the map induced on homology by the inclusion of the invariant
chains, once the cohomology of the extension to `ℤ` is identified with the homology of the
invariant chains (`HomologicalComplex.extendHomologyIso`). -/
theorem extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π (n : ℤ)
    {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app P ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
            HomologicalComplex.homologyFunctor _ _ i) (SingleObj.star _) =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) i := by
  -- rewrite with the component, read in the types of `invariantChainsFunctorHomologyIso_hom_app`
  refine (congrArg (fun f ↦ ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
    P)).extendHomologyIso (ComplexShape.embeddingUpIntLE n) hq).inv ≫ f ≫
      limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
        HomologicalComplex.homologyFunctor _ _ i) (SingleObj.star _))
    (invariantChainsFunctorHomologyIso_hom_app ρ hΓ B n hq P)).trans ?_
  rw [Category.assoc, Iso.inv_hom_id_assoc, limit.post_π, HomologicalComplex.homologyFunctor_map]

/-- `extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composite are spelled
-- differently as targets and as sources, so the generated form keeps a nested composite.
theorem extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π_assoc
    (n : ℤ) {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) {M : ModuleCat.{u} k}
    (h : ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).obj
      (SingleObj.star _)).homology i ⟶ M) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app P ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
            HomologicalComplex.homologyFunctor _ _ i) (SingleObj.star _) ≫ h =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) i ≫ h := by
  refine (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact eq_whisker
    (extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π ρ hΓ B n hq P) h

/-- **An invariant cycle goes to its class.** Through `invariantChainsFunctorHomologyIso`, the
cohomology class of an invariant cycle of `C(P; o_(E_B)^∨)^(Γ_B)` of dimension `i` goes to the
class of the same cycle in the homology `H_i(P; o_(E_B)^∨)`. -/
theorem homologyπ_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π (n : ℤ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).homologyπ i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app P ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
            HomologicalComplex.homologyFunctor _ _ i) (SingleObj.star _) =
      HomologicalComplex.cyclesMap (limit.π _ (SingleObj.star _)) i ≫
        ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).obj
          (SingleObj.star _)).homologyπ i := by
  rw [extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π]
  -- the two sides use different proofs that the complex has homology
  exact HomologicalComplex.homologyπ_naturality (limit.π _ (SingleObj.star _)) _

/-- `TauCeti.ImplicitAtlas.homologyπ_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composite are spelled
-- differently as targets and as sources, so the generated form keeps a nested composite.
theorem homologyπ_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π_assoc (n : ℤ) {i : ℕ}
    {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) {M : ModuleCat.{u} k}
    (h : ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).obj
      (SingleObj.star _)).homology i ⟶ M) :
    (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).homologyπ i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app P ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P ⋙
            HomologicalComplex.homologyFunctor _ _ i) (SingleObj.star _) ≫ h =
      HomologicalComplex.cyclesMap (limit.π _ (SingleObj.star _)) i ≫
        ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).obj
          (SingleObj.star _)).homologyπ i ≫ h := by
  refine (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
    (Category.assoc _ _ _).symm)).trans ?_
  refine (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (eq_whisker
    (homologyπ_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π ρ hΓ B n hq P) h).trans
      (Category.assoc _ _ _)

/-! ### Along an equivariant family of supports -/

section SupportPairs

variable {X : Type u} [TopologicalSpace X] (Y : Type u) [TopologicalSpace Y]
  [MulAction ((α : B) → Γ α) Y] [ContinuousConstSMul ((α : B) → Γ α) Y]
  (Z : Compacts (TopCat.of X) →o Set Y)
  (hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)

variable (k) in
/-- **The invariant local homology along an equivariant family of supports**, a K-presheaf on
`X`: its value on a compact set `K` is the limit of the diagonal action of `Γ_B` on the homology
`H_i(Y, Y ∖ Z_K; o_(E_B)^∨)`, that is, its invariants, and its restrictions are induced by the
identity of `Y`. -/
-- The body is exposed so that the values are definitionally the limits of the actions on homology:
-- the statements of the lemmas on sections below, which project from them, typecheck only then.
@[expose]
def supportPairInvariantHomology (i : ℕ) : TopCat.KPresheaf (ModuleCat.{u} k) (TopCat.of X) :=
  supportPairPresheaf Y Z hZ ⋙
    TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i) ⋙ lim

omit [∀ α, Finite (Γ α)] in
variable (k) in
/-- The invariant local homology along the supports is the limit of the diagonal action on the
homology of the pairs `(Y, Y ∖ Z_K)`. -/
theorem supportPairInvariantHomology_def (i : ℕ) :
    supportPairInvariantHomology ρ k B Y Z hZ i =
      supportPairPresheaf Y Z hZ ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
          (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i) ⋙ lim :=
  (rfl)

omit [∀ α, Finite (Γ α)] in
variable (k) in
/-- The value of the invariant local homology along the supports on a compact set `K` is the limit
of the diagonal action of `Γ_B` on the homology `H_i(Y, Y ∖ Z_K; o_(E_B)^∨)`. -/
@[simp]
theorem supportPairInvariantHomology_obj (i : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (supportPairInvariantHomology ρ k B Y Z hZ i).obj K =
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
        ((supportPairPresheaf Y Z hZ).obj K) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) i) :=
  (rfl)

omit [∀ α, Finite (Γ α)] in
variable (k) in
/-- The restrictions of the invariant local homology along the supports are induced by the
identity of `Y`: followed by the projection to the homology of `(Y, Y ∖ Z_K')`, the restriction
along `K' ⊆ K` is the projection to the homology of `(Y, Y ∖ Z_K)` followed by the map that the
map of pairs `(Y, Y ∖ Z_K) → (Y, Y ∖ Z_K')` induces on homology. -/
theorem supportPairInvariantHomology_map_π (i : ℕ) {K K' : (Compacts (TopCat.of X))ᵒᵖ}
    (h : K ⟶ K') :
    (supportPairInvariantHomology ρ k B Y Z hZ i).map h ≫ limit.π _ (SingleObj.star _) =
      limit.π _ (SingleObj.star _) ≫ HomologicalComplex.homologyMap
        ((TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).map h)).app (SingleObj.star _)) i :=
  limMap_π _ _

omit [∀ α, Finite (Γ α)] in
variable (k) in
/-- `TauCeti.ImplicitAtlas.supportPairInvariantHomology_map_π` followed by a further morphism
`h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composite are spelled
-- differently as targets and as sources, so the generated form keeps a nested composite.
theorem supportPairInvariantHomology_map_π_assoc (i : ℕ) {K K' : (Compacts (TopCat.of X))ᵒᵖ}
    (h : K ⟶ K') {M : ModuleCat.{u} k}
    (h' : ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
      ((supportPairPresheaf Y Z hZ).obj K')).obj (SingleObj.star _)).homology i ⟶ M) :
    (supportPairInvariantHomology ρ k B Y Z hZ i).map h ≫ limit.π _ (SingleObj.star _) ≫ h' =
      limit.π _ (SingleObj.star _) ≫ HomologicalComplex.homologyMap
        ((TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).map h)).app (SingleObj.star _)) i ≫ h' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (supportPairInvariantHomology_map_π ρ k B Y Z hZ i h) h').trans
      (Category.assoc _ _ _)

/-- **The cohomology of the invariant chains along the supports is the invariant local
homology.** When the orders of the isotropy groups are units of `k`, the cohomology in degree `q`
of the K-presheaf of invariant relative chains of the pairs `(Y, Y ∖ Z_K)` in the cochain degrees
`n - •`, for `n - i = q`, is the K-presheaf `K ↦ H_i(Y, Y ∖ Z_K; o_(E_B)^∨)^(Γ_B)`. -/
def supportPairInvariantChainsHomologyIso (n : ℤ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n).f i = q) :
    (supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n) ⋙
        HomologicalComplex.homologyFunctor _ _ q ≅
      supportPairInvariantHomology ρ k B Y Z hZ i :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (supportPairPresheaf Y Z hZ)
    (invariantChainsFunctorHomologyIso ρ hΓ B n hq)

/-- The component of `supportPairInvariantChainsHomologyIso` at a compact set `K` is that of
`invariantChainsFunctorHomologyIso` at the pair `(Y, Y ∖ Z_K)`. -/
theorem supportPairInvariantChainsHomologyIso_hom_app (n : ℤ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n).f i = q) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (supportPairInvariantChainsHomologyIso ρ hΓ B Y Z hZ n hq).hom.app K =
      (invariantChainsFunctorHomologyIso ρ hΓ B n hq).hom.app
        ((supportPairPresheaf Y Z hZ).obj K) :=
  -- the component of `Functor.associator` is the identity (`Functor.associator_hom_app`); the
  -- rewriting lemmas of `Iso.trans` do not apply, as the target is only definitionally the
  -- composite `Functor.isoWhiskerLeft` lands in
  Category.id_comp _

/-- Through `supportPairInvariantChainsHomologyIso`, at a compact set `K`, the projection of the
invariants of `H_i(Y, Y ∖ Z_K; o_(E_B)^∨)` to that homology is the map induced on homology by the
inclusion of the invariant chains, once the cohomology of the extension to `ℤ` is identified with
the homology of the invariant chains (`HomologicalComplex.extendHomologyIso`). -/
theorem extendHomologyIso_inv_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π (n : ℤ)
    {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (supportPairInvariantChainsHomologyIso ρ hΓ B Y Z hZ n hq).hom.app K ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((supportPairPresheaf Y Z hZ).obj K) ⋙ HomologicalComplex.homologyFunctor _ _ i)
              (SingleObj.star _) =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) i := by
  rw [supportPairInvariantChainsHomologyIso_hom_app]
  exact extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π ρ hΓ B n hq _

/-- `extendHomologyIso_inv_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composite are spelled
-- differently as targets and as sources, so the generated form keeps a nested composite.
theorem extendHomologyIso_inv_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π_assoc
    (n : ℤ) {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (K : (Compacts (TopCat.of X))ᵒᵖ) {M : ModuleCat.{u} k}
    (h : ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
      ((supportPairPresheaf Y Z hZ).obj K)).obj (SingleObj.star _)).homology i ⟶ M) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (supportPairInvariantChainsHomologyIso ρ hΓ B Y Z hZ n hq).hom.app K ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((supportPairPresheaf Y Z hZ).obj K) ⋙ HomologicalComplex.homologyFunctor _ _ i)
              (SingleObj.star _) ≫ h =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) i ≫ h := by
  refine (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact eq_whisker
    (extendHomologyIso_inv_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π ρ hΓ B Y Z hZ
      n hq K) h

/-- **An invariant cycle goes to its class.** Through `supportPairInvariantChainsHomologyIso`, at a
compact set `K`, the cohomology class of an invariant relative cycle of `(Y, Y ∖ Z_K)` of dimension
`i` goes to the class of the same cycle in `H_i(Y, Y ∖ Z_K; o_(E_B)^∨)`. -/
theorem homologyπ_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π (n : ℤ) {i : ℕ}
    {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).homologyπ i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (supportPairInvariantChainsHomologyIso ρ hΓ B Y Z hZ n hq).hom.app K ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((supportPairPresheaf Y Z hZ).obj K) ⋙ HomologicalComplex.homologyFunctor _ _ i)
              (SingleObj.star _) =
      HomologicalComplex.cyclesMap (limit.π _ (SingleObj.star _)) i ≫
        ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K)).obj (SingleObj.star _)).homologyπ i := by
  rw [extendHomologyIso_inv_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π]
  -- the two sides use different proofs that the complex has homology
  exact HomologicalComplex.homologyπ_naturality (limit.π _ (SingleObj.star _)) _

/-- `TauCeti.ImplicitAtlas.homologyπ_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composite are spelled
-- differently as targets and as sources, so the generated form keeps a nested composite.
theorem homologyπ_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π_assoc (n : ℤ)
    {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n).f i = q)
    (K : (Compacts (TopCat.of X))ᵒᵖ) {M : ModuleCat.{u} k}
    (h : ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
      ((supportPairPresheaf Y Z hZ).obj K)).obj (SingleObj.star _)).homology i ⟶ M) :
    (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).homologyπ i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE n) hq).inv ≫
        (supportPairInvariantChainsHomologyIso ρ hΓ B Y Z hZ n hq).hom.app K ≫
          limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((supportPairPresheaf Y Z hZ).obj K) ⋙ HomologicalComplex.homologyFunctor _ _ i)
              (SingleObj.star _) ≫ h =
      HomologicalComplex.cyclesMap (limit.π _ (SingleObj.star _)) i ≫
        ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).obj K)).obj (SingleObj.star _)).homologyπ i ≫ h := by
  refine (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
    (Category.assoc _ _ _).symm)).trans ?_
  refine (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (eq_whisker
    (homologyπ_comp_supportPairInvariantChainsHomologyIso_hom_app_comp_π ρ hΓ B Y Z hZ n hq K)
      h).trans (Category.assoc _ _ _)

end SupportPairs

end TauCeti.ImplicitAtlas

end
