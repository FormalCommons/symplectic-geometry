/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Category.ModuleCat.Flat.Homology
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Category.TopPair.Action
public import SymplecticGeometry.AlgebraicTopology.Singular.EquivariantChains
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# Relative singular homology with coefficients in a flat module

Let `k` be a commutative ring and `M` a flat `k`-module. For a topological pair `P`, this file
identifies `Hₙ(P; k) ⊗ M` with `Hₙ(P; M)` (`TopPair.singularHomologyTensorIso`). Tensoring on the
right with `M` is exact (Tau Ceti's `TauCeti.ModuleCat.preservesHomology_tensorRight`) and
preserves coproducts, so `TopPair.singularHomologyMapCoefficientsIso` identifies
`Hₙ(P; k) ⊗ M` with `Hₙ(P; k ⊗ M)`; the left unitor `k ⊗ M ≅ M` on coefficients then gives
`Hₙ(P; M)`, through the change-of-coefficients isomorphism `Hₙ(P; R) ≅ Hₙ(P; R')` that an
isomorphism `R ≅ R'` of coefficients induces (`TopPair.singularHomologyCoefficientIso`). The
identification is natural

* in the pair (`TopPair.singularHomologyTensorIso_hom_naturality`), and
* in the flat module: a linear map `f : M ⟶ M'` acts on `Hₙ(P; k) ⊗ M` by `Hₙ(P; k) ◁ f` and on
  `Hₙ(P; M)` by the change of coefficients `TopPair.singularHomologyCoefficientMap f`
  (`TopPair.singularHomologyTensorIso_hom_naturality_right`). This follows from the naturality of
  `TopPair.singularHomologyMapCoefficientsIso` in the functor
  (`TopPair.app_singularHomology_comp_singularHomologyMapCoefficientsIso_hom`).

For `M = k` the identification is the right unitor (`TopPair.singularHomologyTensorIso_unit_hom`,
`TopPair.singularHomologyTensorIso_unit_inv`);
with the naturality in the module, this gives it on elements: it sends `x ⊗ m` to the image of `x`
under the change of coefficients along `k → M`, `1 ↦ m`
(`TopPair.singularHomologyTensorIso_hom_tmul`).

The same holds for the local homology `TauCeti.localHomology` along a set `S`, the homology of the
pair `(X, X ∖ S)` (`TauCeti.localHomologyTensorIso`), compatibly with the maps
`TauCeti.localHomologyMap` induced by continuous maps, with the restrictions
`TauCeti.localHomologyRestriction`, and with linear maps of the flat module. With the
restrictions, these identifications form a natural isomorphism of presheaves on the subsets of
`X`, from Tau Ceti's `TauCeti.localHomologyFunctor` with coefficients `k` followed by `- ⊗ M` to
the same presheaf with coefficients `M` (`TauCeti.localHomologyTensorNatIso`).

For an action `P` of a monoid `G` on a pair and an action `L` of `G` on a flat `k`-module, an
element `g` acts on `Hₙ(P; L)` through Tau Ceti's diagonal action `TopPair.diagonalChainAction L P`
on relative chains. Under the identification, this action is the tensor product of the map that
`g` induces on `Hₙ(P; k)` with the action of `g` on `L`
(`TopPair.singularHomologyTensorIso_hom_comp_homologyMap_diagonalChainAction_map`); this combines
the description of the action on homology (`TopPair.homologyMap_diagonalChainAction_map_eq`) with
the two naturalities above. For an action on a space carrying the complement of `S` into itself,
the same holds for local homology, with the maps `TauCeti.localHomologyMap` induced by `g • ·`
(`TauCeti.localHomologyTensorIso_hom_comp_homologyMap_diagonalChainAction_map`).

An invertible `k`-module is projective, hence flat, by Mathlib's instances. The dual orientation
line `Representation.dualOrientationLine` of a finite-dimensional real representation is
invertible (`Representation.instInvertibleObjDualOrientationLine`), so the coefficients
`TauCeti.ImplicitAtlas.partialVirtualCoefficients` of the partial virtual complexes are a valid
`M`, as the example at the end of the file checks.

For a space and a flat algebra, Tau Ceti has the analogous `TauCeti.singularHomologyTensorIso`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TopPair

variable {k : Type u} [CommRing k] (P : TopPair.{u}) (M : ModuleCat.{u} k) [Module.Flat k M]

/-- **Relative singular homology with flat coefficients**: for a flat `k`-module `M` and a
topological pair `P`, `Hₙ(P; k) ⊗ M ≅ Hₙ(P; M)`. It is
`TopPair.singularHomologyMapCoefficientsIso` for the exact functor `- ⊗ M`, followed by the change
of coefficients along the left unitor `k ⊗ M ≅ M`. -/
def singularHomologyTensorIso (n : ℕ) :
    P.singularHomology (𝟙_ (ModuleCat.{u} k)) n ⊗ M ≅ P.singularHomology M n :=
  P.singularHomologyMapCoefficientsIso (tensorRight M) (𝟙_ _) n ≪≫
    singularHomologyCoefficientIso (λ_ M) P n

lemma singularHomologyTensorIso_hom (n : ℕ) :
    (P.singularHomologyTensorIso M n).hom =
      (P.singularHomologyMapCoefficientsIso (tensorRight M) (𝟙_ _) n).hom ≫
        P.singularHomologyCoefficientMap (λ_ M).hom n := by
  rw [singularHomologyTensorIso, Iso.trans_hom, singularHomologyCoefficientIso_hom]

lemma singularHomologyTensorIso_inv (n : ℕ) :
    (P.singularHomologyTensorIso M n).inv =
      P.singularHomologyCoefficientMap (λ_ M).inv n ≫
        (P.singularHomologyMapCoefficientsIso (tensorRight M) (𝟙_ _) n).inv := by
  rw [singularHomologyTensorIso, Iso.trans_inv, singularHomologyCoefficientIso_inv]

variable {P} in
/-- The identification `Hₙ(P; k) ⊗ M ≅ Hₙ(P; M)` is natural in the topological pair `P`. -/
@[reassoc]
lemma singularHomologyTensorIso_hom_naturality {Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    (TopPair.singularHomologyMap f (𝟙_ (ModuleCat.{u} k)) n ▷ M) ≫
        (Q.singularHomologyTensorIso M n).hom =
      (P.singularHomologyTensorIso M n).hom ≫ TopPair.singularHomologyMap f M n := by
  rw [singularHomologyTensorIso_hom, singularHomologyTensorIso_hom, Category.assoc,
    ← singularHomologyMap_singularHomologyCoefficientMap]
  exact singularHomologyMapCoefficientsIso_hom_naturality_assoc (tensorRight M) _ f n _

variable {M} in
/-- The identification `Hₙ(P; k) ⊗ M ≅ Hₙ(P; M)` is natural in the flat module `M`: a linear map
`f : M ⟶ M'` of flat modules acts on the left by `Hₙ(P; k) ◁ f` and on the right by the change of
coefficients along `f`. -/
@[reassoc]
lemma singularHomologyTensorIso_hom_naturality_right {M' : ModuleCat.{u} k} [Module.Flat k M']
    (f : M ⟶ M') (n : ℕ) :
    (P.singularHomology (𝟙_ (ModuleCat.{u} k)) n ◁ f) ≫ (P.singularHomologyTensorIso M' n).hom =
      (P.singularHomologyTensorIso M n).hom ≫ P.singularHomologyCoefficientMap f n := by
  have := app_singularHomology_comp_singularHomologyMapCoefficientsIso_hom_assoc
    (𝟙_ (ModuleCat.{u} k)) P ((tensoringRight _).map f) n
    (P.singularHomologyCoefficientMap (λ_ M').hom n)
  -- the component of `(tensoringRight _).map f` at an object `Y` is `Y ◁ f`
  dsimp at this
  rw [singularHomologyTensorIso_hom, singularHomologyTensorIso_hom, this, Category.assoc,
    ← singularHomologyCoefficientMap_comp, ← singularHomologyCoefficientMap_comp,
    leftUnitor_naturality]

/-- For the coefficients `k` themselves, the identification `Hₙ(P; k) ⊗ k ≅ Hₙ(P; k)` is the right
unitor. -/
lemma singularHomologyTensorIso_unit_hom (n : ℕ) :
    (P.singularHomologyTensorIso (𝟙_ (ModuleCat.{u} k)) n).hom = (ρ_ _).hom := by
  have := app_singularHomology_comp_singularHomologyMapCoefficientsIso_hom (𝟙_ (ModuleCat.{u} k))
    P (F := tensorRight (𝟙_ _)) (G := 𝟭 _) (rightUnitorNatIso _).hom n
  rw [singularHomologyMapCoefficientsIso_id_hom, Category.comp_id, rightUnitorNatIso_hom_app,
    rightUnitorNatIso_hom_app] at this
  rw [singularHomologyTensorIso_hom, unitors_equal, this]

/-- For the coefficients `k` themselves, the inverse identification `Hₙ(P; k) ≅ Hₙ(P; k) ⊗ k` is
the inverse of the right unitor. -/
lemma singularHomologyTensorIso_unit_inv (n : ℕ) :
    (P.singularHomologyTensorIso (𝟙_ (ModuleCat.{u} k)) n).inv = (ρ_ _).inv :=
  Iso.inv_ext (by rw [singularHomologyTensorIso_unit_hom, Iso.hom_inv_id])

/-- The identification `Hₙ(P; k) ⊗ M ≅ Hₙ(P; M)` on elements: it sends `x ⊗ m` to the image of
`x` under the change of coefficients along the linear map `k → M`, `1 ↦ m`. -/
@[simp]
lemma singularHomologyTensorIso_hom_tmul (n : ℕ)
    (x : ↑(P.singularHomology (𝟙_ (ModuleCat.{u} k)) n)) (m : M) :
    (P.singularHomologyTensorIso M n).hom (x ⊗ₜ m) =
      (P.singularHomologyCoefficientMap (ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)) n).hom
        x := by
  have := congr($(singularHomologyTensorIso_hom_naturality_right P (M := 𝟙_ (ModuleCat.{u} k))
    (M' := M) (ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)) n).hom (x ⊗ₜ (1 : k)))
  rw [singularHomologyTensorIso_unit_hom] at this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul, ModuleCat.hom_ofHom] at this
  convert this using 3
  -- the element `1` of `𝟙_ (ModuleCat k)` is that of `k`
  exact (LinearMap.toSpanSingleton_apply_one k M m).symm

section DiagonalAction

variable {G : Type*} [Monoid G] (L : SingleObj G ⥤ ModuleCat.{u} k) (P : SingleObj G ⥤ TopPair.{u})
  [Module.Flat k (L.obj (SingleObj.star G))]

/-- **The diagonal action on homology with flat coefficients**: for an action `P` of `G` on a pair
and an action `L` of `G` on a flat `k`-module, the action of `g` on `Hₙ(P; L)` induced by the
diagonal action `TopPair.diagonalChainAction L P` on relative chains, read through
`TopPair.diagonalChainAction_obj_eq`, corresponds under `Hₙ(P; k) ⊗ L ≅ Hₙ(P; L)` to the tensor
product of the map induced by `g` on `Hₙ(P; k)` with the action of `g` on `L`. -/
@[reassoc]
lemma singularHomologyTensorIso_hom_comp_homologyMap_diagonalChainAction_map (g : G) (n : ℕ) :
    ((P.obj (SingleObj.star G)).singularHomologyTensorIso (L.obj (SingleObj.star G)) n).hom ≫
        HomologicalComplex.homologyMap
          (eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)).symm ≫
            (diagonalChainAction L P).map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫
            eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G))) n =
      (TopPair.singularHomologyMap (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
          (𝟙_ (ModuleCat.{u} k)) n ⊗ₘ L.map (X := SingleObj.star G) (Y := SingleObj.star G) g) ≫
        ((P.obj (SingleObj.star G)).singularHomologyTensorIso (L.obj (SingleObj.star G))
          n).hom := by
  rw [homologyMap_diagonalChainAction_map_eq, tensorHom_def', Category.assoc,
    singularHomologyTensorIso_hom_naturality, singularHomologyTensorIso_hom_naturality_right_assoc]

end DiagonalAction

end TopPair

namespace TauCeti

variable {k : Type u} [CommRing k] (M : ModuleCat.{u} k) [Module.Flat k M]
  {X : Type u} [TopologicalSpace X]

/-- **Local homology with flat coefficients**: for a flat `k`-module `M` and a set `S` of a space
`X`, `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)`, the identification
`TopPair.singularHomologyTensorIso` for the pair `(X, X ∖ S)`. -/
def localHomologyTensorIso (S : Set X) (n : ℕ) :
    localHomology (𝟙_ (ModuleCat.{u} k)) S n ⊗ M ≅ localHomology M S n :=
  (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularHomologyTensorIso M n

lemma localHomologyTensorIso_def (S : Set X) (n : ℕ) :
    localHomologyTensorIso M S n =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularHomologyTensorIso M n :=
  (rfl)

/-- For the coefficients `k` themselves, the identification `Hₙ(X, X ∖ S; k) ⊗ k ≅ Hₙ(X, X ∖ S; k)`
is the right unitor. -/
lemma localHomologyTensorIso_unit_hom (S : Set X) (n : ℕ) :
    (localHomologyTensorIso (𝟙_ (ModuleCat.{u} k)) S n).hom = (ρ_ _).hom := by
  rw [localHomologyTensorIso_def]
  exact TopPair.singularHomologyTensorIso_unit_hom _ n

/-- For the coefficients `k` themselves, the inverse identification
`Hₙ(X, X ∖ S; k) ≅ Hₙ(X, X ∖ S; k) ⊗ k` is the inverse of the right unitor. -/
lemma localHomologyTensorIso_unit_inv (S : Set X) (n : ℕ) :
    (localHomologyTensorIso (𝟙_ (ModuleCat.{u} k)) S n).inv = (ρ_ _).inv := by
  rw [localHomologyTensorIso_def]
  exact TopPair.singularHomologyTensorIso_unit_inv _ n

/-- The identification `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)` on elements: it sends `x ⊗ m` to
the image of `x` under the change of coefficients along the linear map `k → M`, `1 ↦ m`. -/
@[simp]
lemma localHomologyTensorIso_hom_tmul (S : Set X) (n : ℕ)
    (x : ↑(localHomology (𝟙_ (ModuleCat.{u} k)) S n)) (m : M) :
    (localHomologyTensorIso M S n).hom (x ⊗ₜ m) =
      ((TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularHomologyCoefficientMap
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)) n).hom x := by
  rw [localHomologyTensorIso_def]
  exact TopPair.singularHomologyTensorIso_hom_tmul _ M n x m

/-- The identification `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)` commutes with the maps of local
homology induced by a continuous map `j : X → Y` with `j ⁻¹' T ⊆ S`. -/
@[reassoc]
lemma localHomologyTensorIso_hom_naturality {Y : Type u} [TopologicalSpace Y] (j : C(X, Y))
    {S : Set X} {T : Set Y} (h : j ⁻¹' T ⊆ S) (n : ℕ) :
    (localHomologyMap (𝟙_ (ModuleCat.{u} k)) j h n ▷ M) ≫ (localHomologyTensorIso M T n).hom =
      (localHomologyTensorIso M S n).hom ≫ localHomologyMap M j h n := by
  rw [localHomologyMap_def, localHomologyMap_def, localHomologyTensorIso_def,
    localHomologyTensorIso_def]
  exact TopPair.singularHomologyTensorIso_hom_naturality M _ n

/-- The identification `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)` commutes with the restriction
`Hₙ(X, X ∖ T) ⟶ Hₙ(X, X ∖ S)` for `S ⊆ T`. -/
@[reassoc]
lemma localHomologyTensorIso_hom_naturality_restriction {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    (localHomologyRestriction (𝟙_ (ModuleCat.{u} k)) h n ▷ M) ≫
        (localHomologyTensorIso M S n).hom =
      (localHomologyTensorIso M T n).hom ≫ localHomologyRestriction M h n := by
  have := localHomologyTensorIso_hom_naturality M (ContinuousMap.id X) (S := T) (T := S) h n
  -- the restriction is the map induced by the identity; the sets must be named since `h` alone
  -- does not fix them
  rwa [localHomologyMap_id (𝟙_ (ModuleCat.{u} k)) (S := T) (T := S) h,
    localHomologyMap_id M (S := T) (T := S) h] at this

variable (X) in
/-- **Local homology with flat coefficients, as presheaves on the subsets**: for a flat `k`-module
`M`, the identifications `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)` (`localHomologyTensorIso`) form
a natural isomorphism from the presheaf `S ↦ Hₙ(X, X ∖ S; k)` of local homology, tensored on the
right with `M`, to the presheaf `S ↦ Hₙ(X, X ∖ S; M)`, both with the restrictions
`localHomologyRestriction` as maps. -/
def localHomologyTensorNatIso (n : ℕ) :
    localHomologyFunctor (𝟙_ (ModuleCat.{u} k)) X n ⋙ tensorRight M ≅
      localHomologyFunctor M X n :=
  NatIso.ofComponents (fun S ↦ localHomologyTensorIso M S.unop n)
    fun f ↦ localHomologyTensorIso_hom_naturality_restriction M (leOfHom f.unop) n

-- Stated at the type of the right side: the left side is a morphism between the values of the two
-- functors at `S`, which are the local homology modules only up to unfolding
-- `localHomologyFunctor`, and `simp` needs the two types to agree reducibly to close the goal.
@[simp]
lemma localHomologyTensorNatIso_hom_app (n : ℕ) (S : (Set X)ᵒᵖ) :
    Eq (α := localHomology (𝟙_ (ModuleCat.{u} k)) S.unop n ⊗ M ⟶ localHomology M S.unop n)
      ((localHomologyTensorNatIso M X n).hom.app S) (localHomologyTensorIso M S.unop n).hom :=
  (rfl)

-- Stated at the type of the right side, for the reason given for the lemma above.
@[simp]
lemma localHomologyTensorNatIso_inv_app (n : ℕ) (S : (Set X)ᵒᵖ) :
    Eq (α := localHomology M S.unop n ⟶ localHomology (𝟙_ (ModuleCat.{u} k)) S.unop n ⊗ M)
      ((localHomologyTensorNatIso M X n).inv.app S) (localHomologyTensorIso M S.unop n).inv :=
  (rfl)

variable {M} in
/-- The identification `Hₙ(X, X ∖ S; k) ⊗ M ≅ Hₙ(X, X ∖ S; M)` is natural in the flat module `M`:
a linear map `f : M ⟶ M'` of flat modules acts on the left by `Hₙ(X, X ∖ S; k) ◁ f` and on the
right by the change of coefficients along `f`. -/
@[reassoc]
lemma localHomologyTensorIso_hom_naturality_right {M' : ModuleCat.{u} k} [Module.Flat k M']
    (f : M ⟶ M') (S : Set X) (n : ℕ) :
    (localHomology (𝟙_ (ModuleCat.{u} k)) S n ◁ f) ≫ (localHomologyTensorIso M' S n).hom =
      (localHomologyTensorIso M S n).hom ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularHomologyCoefficientMap f n :=
  TopPair.singularHomologyTensorIso_hom_naturality_right _ f n

section DiagonalAction

variable {G : Type*} [Monoid G] (L : SingleObj G ⥤ ModuleCat.{u} k)
  [Module.Flat k (L.obj (SingleObj.star G))] [MulAction G X] [ContinuousConstSMul G X] (S : Set X)
  (hS : ∀ g : G, Set.MapsTo (g • ·) Sᶜ Sᶜ)

/-- **The diagonal action on local homology with flat coefficients**: for an action of `G` on `X`
by continuous maps `g • ·` that carry `X ∖ S` into itself, and an action `L` of `G` on a flat
`k`-module, the action of `g` on `Hₙ(X, X ∖ S; L)` induced by the diagonal action on relative
chains corresponds under `Hₙ(X, X ∖ S; k) ⊗ L ≅ Hₙ(X, X ∖ S; L)` to the tensor product of the map
`localHomologyMap` induced by `g • ·` with the action of `g` on `L`. -/
@[reassoc]
lemma localHomologyTensorIso_hom_comp_homologyMap_diagonalChainAction_map (g : G) (n : ℕ) :
    (localHomologyTensorIso (L.obj (SingleObj.star G)) S n).hom ≫
        HomologicalComplex.homologyMap
          (eqToHom (TopPair.diagonalChainAction_ofSubsetActionFunctor_obj hS L
              (SingleObj.star G)).symm ≫
            (TopPair.diagonalChainAction L
              (TopPair.ofSubsetActionFunctor (TopCat.of X) G Sᶜ hS)).map
                (X := SingleObj.star G) (Y := SingleObj.star G) g ≫
            eqToHom (TopPair.diagonalChainAction_ofSubsetActionFunctor_obj hS L
              (SingleObj.star G))) n =
      (localHomologyMap (𝟙_ (ModuleCat.{u} k)) ⟨(g • · : X → X), continuous_const_smul g⟩
          (Set.compl_subset_compl.1 (hS g).subset_preimage) n ⊗ₘ
          L.map (X := SingleObj.star G) (Y := SingleObj.star G) g) ≫
        (localHomologyTensorIso (L.obj (SingleObj.star G)) S n).hom := by
  rw [localHomologyMap_def, localHomologyTensorIso_def]
  exact TopPair.singularHomologyTensorIso_hom_comp_homologyMap_diagonalChainAction_map L
    (TopPair.ofSubsetActionFunctor (TopCat.of X) G Sᶜ hS) g n

end DiagonalAction

/-- The coefficients of the partial virtual complexes, the dual orientation line of `E_B`, are a
flat `k`-module. -/
example {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)]
    {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
    [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (B : Finset A) :
    Module.Flat k ((ImplicitAtlas.partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) :=
  inferInstance

end TauCeti

end
