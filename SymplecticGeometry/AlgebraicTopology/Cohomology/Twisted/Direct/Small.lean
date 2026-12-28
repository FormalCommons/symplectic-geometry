/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
public import SymplecticGeometry.AlgebraicTopology.Singular.Subdivision.Small
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.MayerVietoris
import TauCeti.AlgebraicTopology.Singular.Twisted.Small.QuasiIso

/-!
# Small cochains with values in a local system

Let `L` be a local coefficient system on a space `X` and `U` a family of subsets of `X`. A singular
simplex is `U`-small when its image lies in some `U i`; these simplices form Tau Ceti's
subcomplex `TopCat.smallSingularSubcomplex`. This file defines the cochains on the `U`-small
simplices with values in `L` (an element of the fibre of `L` over the initial vertex of each small
simplex), with the alternating coface differential, and the restriction of all cochains of `X` to
them. The main result is the small-cochain theorem for an arbitrary family: when the `U i` are open
and cover `X`, the restriction is a quasi-isomorphism.

Tau Ceti proves this for two sets (`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`),
with the small cochains described as pairs of cochains on `U` and `V` agreeing on `U ∩ V`. Here
they are described directly as functions on small simplices, which makes sense for any family.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.smallCochains`: the cosimplicial module of cochains on the
  `U`-small simplices.
* `TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamily`: its alternating coface complex,
  whose degree `n` is identified with the families of values on the small `n`-simplices by
  `TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamilyXIso`.
* `TauCeti.LocalCoefficientSystem.cochainComplexToSmallOfFamily`: restriction of the cochains of
  `X`, surjective in every degree
  (`TauCeti.LocalCoefficientSystem.cochainComplexToSmallOfFamily_f_surjective`).
* `TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamilyToSubset`: restriction of the small
  cochains to the cochains of a subset of some `U i`, whose composite with the restriction of all
  cochains is pullback along the inclusion
  (`cochainComplexToSmallOfFamily_comp_smallCochainComplexOfFamilyToSubset`).
* `TauCeti.LocalCoefficientSystem.exists_smallCochainComplexOfFamilyEval_eq`: cochains on the
  members of `U` that agree on their pairwise intersections glue to a small cochain.
* `TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmallOfFamily`: **the small-cochain
  theorem** for an open cover.

## Implementation notes

The structure maps of the small cochains are those of Tau Ceti's
`TauCeti.LocalCoefficientSystem.cochainsMap`, restricted to small simplices; their functoriality
follows from that of `cochainsMap` because restriction is surjective.

The proof of the small-cochain theorem adapts that of Tau Ceti's
`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall` to a family. By Tau Ceti's
`TauCeti.LocalCoefficientSystem.quasiIso_smallPathChainι` and the projectivity of the path-class
chains, `Hom(-, L)` takes the inclusion of the small path-class chains to a quasi-isomorphism `q`
out of `Hom(pathChainComplex, L) ≅ C*(X; L)`. Both `q` and the restriction to small cochains are
surjective in every degree, and they have the same kernel. For `q`, a map out of the small
path-class chains gives cochains on the members of `U` that agree on intersections (Tau Ceti's
`TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback_pathChainHomCochain_eq`); these glue
to a small cochain, which extends to all simplices. The gluing adapts Tau Ceti's two-set
`TauCeti.LocalCoefficientSystem.exists_cochainComplexPullback_eq_and_eq` to a family. Tau Ceti's
retraction `TauCeti.LocalCoefficientSystem.smallPathChainRetract` would give the surjectivity of
`q` at once, but its body is not exposed, so a module cannot identify its inclusion with
`smallPathChainι`. For the kernels: a map out of the path-class chains vanishes on the small
ones exactly when its cochain vanishes on the small simplices, by Tau Ceti's
`TauCeti.LocalCoefficientSystem.smallPathChainComplex_X_hom_eq_zero_of_subspace`. So their targets
are isomorphic, compatibly with the two maps, and the restriction is a quasi-isomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Proposition 2.21 (small chains) and
  Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

section Definitions

variable (L : LocalCoefficientSystem.{u, v, w} R X) {ι : Type*} (U : ι → Set X)

/-- The cochains on the `U`-small `n`-simplices: an element of the fibre of `L` over the initial
vertex of each small simplex. -/
abbrev smallCochainsAt (n : SimplexCategory) : ModuleCat.{max v w} R :=
  ModuleCat.of R
    (∀ σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n),
      L.obj (initialVertex σ.val))

/-- Reindexing of small cochains along a map of simplices: evaluate on the face and transport back
to the initial vertex, as `TauCeti.LocalCoefficientSystem.cochainsMap` does for all simplices. -/
def smallCochainsMap {m n : SimplexCategory} (α : m ⟶ n) :
    smallCochainsAt L U m ⟶ smallCochainsAt L U n :=
  ModuleCat.ofHom (LinearMap.pi fun σ ↦
    (L.map (inv (vertexTransport α.op σ.val))).hom.comp
      (LinearMap.proj ((X.smallSingularSubcomplex U : SSet).map α.op σ)))

lemma smallCochainsMap_apply {m n : SimplexCategory} (α : m ⟶ n) (c : smallCochainsAt L U m)
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    smallCochainsMap L U α c σ =
      L.map (inv (vertexTransport α.op σ.val))
        (c ((X.smallSingularSubcomplex U : SSet).map α.op σ)) :=
  (rfl)

/-- Restriction of the cochains on all `n`-simplices to the `U`-small ones. -/
def cochainsToSmallApp (n : SimplexCategory) : (cochains L).obj n ⟶ smallCochainsAt L U n :=
  ModuleCat.ofHom (LinearMap.pi
    fun σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n) ↦ cochainsEval L σ.val)

lemma cochainsToSmallApp_apply (n : SimplexCategory) (c : (cochains L).obj n)
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    cochainsToSmallApp L U n c σ = cochainsEval L σ.val c := (rfl)

/-- Every cochain on the small simplices extends, by zero, to all simplices. -/
lemma cochainsToSmallApp_surjective (n : SimplexCategory) :
    Function.Surjective (cochainsToSmallApp L U n) := by
  classical
  refine fun c ↦ ⟨eqToHom (cochains_obj L n).symm
    fun σ ↦ if h : σ ∈ (X.smallSingularSubcomplex U).obj _ then c ⟨σ, h⟩ else 0, ?_⟩
  funext σ
  rw [cochainsToSmallApp_apply, cochainsEval_eqToHom_cochains_obj_symm]
  exact dite_eq_left_of_eq_true (eq_true σ.property)

instance epi_cochainsToSmallApp (n : SimplexCategory) : Epi (cochainsToSmallApp L U n) :=
  (ModuleCat.epi_iff_surjective _).2 (cochainsToSmallApp_surjective L U n)

@[reassoc]
lemma cochains_map_cochainsToSmallApp {m n : SimplexCategory} (α : m ⟶ n) :
    (cochains L).map α ≫ cochainsToSmallApp L U n =
      cochainsToSmallApp L U m ≫ smallCochainsMap L U α := by
  ext c σ
  exact cochains_map_eval L α c σ.val

/-- **The cochains on `U`-small simplices** with values in `L`, as a cosimplicial module. -/
def smallCochains : CosimplicialObject (ModuleCat.{max v w} R) where
  obj := smallCochainsAt L U
  map := smallCochainsMap L U
  map_id n := by
    rw [← cancel_epi (cochainsToSmallApp L U n), ← cochains_map_cochainsToSmallApp,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp α β := by
    rw [← cancel_epi (cochainsToSmallApp L U _), ← cochains_map_cochainsToSmallApp,
      CategoryTheory.Functor.map_comp, Category.assoc, cochains_map_cochainsToSmallApp,
      cochains_map_cochainsToSmallApp_assoc]

/-- The degree objects of the small cochains are the products of the fibres over the initial
vertices of the small simplices. -/
lemma smallCochains_obj (n : SimplexCategory) : (smallCochains L U).obj n = smallCochainsAt L U n :=
  (rfl)

/-- The structure maps of the small cochains are the reindexing maps `smallCochainsMap`. -/
lemma smallCochains_map {m n : SimplexCategory} (α : m ⟶ n) :
    (smallCochains L U).map α =
      eqToHom (smallCochains_obj L U m) ≫ smallCochainsMap L U α ≫
        eqToHom (smallCochains_obj L U n).symm :=
  (rfl)

/-- Evaluation of a small cochain on a `U`-small simplex. -/
def smallCochainsEval {n : SimplexCategory}
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    (smallCochains L U).obj n →ₗ[R] L.obj (initialVertex σ.val) :=
  LinearMap.proj σ

/-- Small cochains are determined by their values on the `U`-small simplices. -/
@[ext]
lemma smallCochains_ext {n : SimplexCategory} {c d : (smallCochains L U).obj n}
    (h : ∀ σ, smallCochainsEval L U σ c = smallCochainsEval L U σ d) : c = d :=
  funext h

/-- Reindexing a small cochain evaluates it on the face and transports back to the initial
vertex. -/
lemma smallCochains_map_eval {m n : SimplexCategory} (α : m ⟶ n) (c : (smallCochains L U).obj m)
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    smallCochainsEval L U σ ((smallCochains L U).map α c) =
      L.map (inv (vertexTransport α.op σ.val))
        (smallCochainsEval L U ((X.smallSingularSubcomplex U : SSet).map α.op σ) c) := (rfl)

/-- A family of values on the small simplices, read as a small cochain, takes those values. -/
@[simp↓]
lemma smallCochainsEval_eqToHom_smallCochains_obj_symm {n : SimplexCategory}
    (c : smallCochainsAt L U n) (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    smallCochainsEval L U σ (eqToHom (smallCochains_obj L U n).symm c) = c σ := (rfl)

/-- Restriction of all cochains to the cochains on `U`-small simplices, as a map of cosimplicial
modules. -/
def cochainsToSmall : cochains L ⟶ smallCochains L U where
  app := cochainsToSmallApp L U
  naturality _ _ α := cochains_map_cochainsToSmallApp L U α

/-- The components of the restriction to small cochains are the maps `cochainsToSmallApp`. -/
lemma cochainsToSmall_app (n : SimplexCategory) :
    (cochainsToSmall L U).app n =
      cochainsToSmallApp L U n ≫ eqToHom (smallCochains_obj L U n).symm :=
  (rfl)

instance epi_cochainsToSmall_app (n : SimplexCategory) : Epi ((cochainsToSmall L U).app n) := by
  rw [cochainsToSmall_app]
  infer_instance

/-- The restriction of a cochain to the small simplices keeps its values there. -/
@[simp]
lemma smallCochainsEval_cochainsToSmall_app {n : SimplexCategory} (c : (cochains L).obj n)
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    smallCochainsEval L U σ ((cochainsToSmall L U).app n c) = cochainsEval L σ.val c := (rfl)

/-- **The complex of cochains on `U`-small simplices** with values in `L`, with the alternating
coface differential. -/
def smallCochainComplexOfFamily : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (smallCochains L U)

/-- The complex of small cochains is the alternating coface complex of the small cochains. -/
lemma smallCochainComplexOfFamily_eq : smallCochainComplexOfFamily L U =
    (AlgebraicTopology.alternatingCofaceMapComplex _).obj (smallCochains L U) := (rfl)

/-- The restriction of the cochains of `X` with values in `L` to the cochains on `U`-small
simplices. -/
def cochainComplexToSmallOfFamily : L.cochainComplex ⟶ smallCochainComplexOfFamily L U :=
  eqToHom (cochainComplex_eq L) ≫
    (AlgebraicTopology.alternatingCofaceMapComplex _).map (cochainsToSmall L U)

/-- The restriction to small cochains is the alternating coface complex of the restriction
`cochainsToSmall` of the cosimplicial cochains. -/
lemma cochainComplexToSmallOfFamily_def : cochainComplexToSmallOfFamily L U =
    eqToHom (cochainComplex_eq L) ≫
      (AlgebraicTopology.alternatingCofaceMapComplex _).map (cochainsToSmall L U) ≫
        eqToHom (smallCochainComplexOfFamily_eq L U).symm :=
  (rfl)

/-- Evaluation of a small cochain on a `U`-small simplex. -/
def smallCochainComplexOfFamilyEval (n : ℕ) (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
    (smallCochainComplexOfFamily L U).X n →ₗ[R] L.obj (initialVertex σ.val) :=
  LinearMap.proj σ

/-- Small cochains are determined by their values on the `U`-small simplices. -/
@[ext]
lemma smallCochainComplexOfFamily_ext {n : ℕ} {c d : (smallCochainComplexOfFamily L U).X n}
    (h : ∀ σ, smallCochainComplexOfFamilyEval L U n σ c =
      smallCochainComplexOfFamilyEval L U n σ d) :
    c = d :=
  funext h

/-- A degree of the complex of small cochains is the module of families of values on the
`U`-small simplices. -/
def smallCochainComplexOfFamilyXIso (n : ℕ) :
    (smallCochainComplexOfFamily L U).X n ≅ smallCochainsAt L U ⦋n⦌ :=
  Iso.refl _

/-- A family of values on the small simplices, read as a small cochain, takes those values. -/
@[simp↓]
lemma smallCochainComplexOfFamilyXIso_inv_eval (n : ℕ) (c : smallCochainsAt L U ⦋n⦌)
    (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
    smallCochainComplexOfFamilyEval L U n σ ((smallCochainComplexOfFamilyXIso L U n).inv c) =
      c σ :=
  (rfl)

/-- The family of values of a small cochain consists of its evaluations on the small
simplices. -/
@[simp↓]
lemma smallCochainComplexOfFamilyXIso_hom_apply (n : ℕ)
    (c : (smallCochainComplexOfFamily L U).X n) (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
    (smallCochainComplexOfFamilyXIso L U n).hom c σ = smallCochainComplexOfFamilyEval L U n σ c :=
  (rfl)

/-- The identification `smallCochainComplexOfFamily_eq` of the complex of small cochains with the
alternating coface complex of the small cochains keeps the value of a small cochain on each
`U`-small simplex. -/
-- Not `@[simp]`: simp first rewrites the left-hand side by `HomologicalComplex.eqToHom_f`.
lemma smallCochainsEval_eqToHom_f (n : ℕ) (c : (smallCochainComplexOfFamily L U).X n)
    (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
    smallCochainsEval L U σ ((eqToHom (smallCochainComplexOfFamily_eq L U)).f n c) =
      smallCochainComplexOfFamilyEval L U n σ c :=
  (rfl)

/-- The restriction of a cochain takes its values on the small simplices. -/
@[simp]
lemma smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily (n : ℕ)
    (c : L.cochainComplex.X n) (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
    smallCochainComplexOfFamilyEval L U n σ ((cochainComplexToSmallOfFamily L U).f n c) =
      cochainComplexEval L n σ.val c :=
  cochainsEval_eqToHom_f L n c σ.val

/-- Restriction to the small cochains is surjective in every degree. -/
theorem cochainComplexToSmallOfFamily_f_surjective (n : ℕ) :
    Function.Surjective ((cochainComplexToSmallOfFamily L U).f n) := by
  have : Epi
      (((AlgebraicTopology.alternatingCofaceMapComplex _).map (cochainsToSmall L U)).f n) := by
    simp only [AlgebraicTopology.alternatingCofaceMapComplex_map,
      AlgebraicTopology.AlternatingCofaceMapComplex.map, CochainComplex.ofHom]
    have : Epi (cochainsToSmallApp L U ⦋n⦌ ≫ eqToHom (smallCochains_obj L U ⦋n⦌).symm) :=
      inferInstance
    rwa [← cochainsToSmall_app] at this
  rw [← ModuleCat.epi_iff_surjective, cochainComplexToSmallOfFamily_def, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]
  infer_instance

/-- Restriction to the small cochains is an epimorphism of complexes. -/
instance epi_cochainComplexToSmallOfFamily : Epi (cochainComplexToSmallOfFamily L U) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (cochainComplexToSmallOfFamily_f_surjective L U n)

/-- The differential of the small cochains is the alternating sum of the values on the faces,
transported back to the initial vertex, as for all cochains
(`TauCeti.LocalCoefficientSystem.cochainComplex_d_eval`). -/
lemma smallCochainComplexOfFamily_d_eval (n : ℕ) (c : (smallCochainComplexOfFamily L U).X n)
    (σ : (X.smallSingularSubcomplex U : SSet) _⦋n + 1⦌) :
    smallCochainComplexOfFamilyEval L U (n + 1) σ
        ((smallCochainComplexOfFamily L U).d n (n + 1) c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        L.map (inv (vertexTransport (SimplexCategory.δ i).op σ.val))
          (smallCochainComplexOfFamilyEval L U n
            ((X.smallSingularSubcomplex U : SSet).map (SimplexCategory.δ i).op σ) c) := by
  obtain ⟨c, rfl⟩ := cochainComplexToSmallOfFamily_f_surjective L U n c
  rw [← ModuleCat.comp_apply, (cochainComplexToSmallOfFamily L U).comm, ModuleCat.comp_apply,
    smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, cochainComplex_d_eval]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _
    (smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily L U n c
      ((X.smallSingularSubcomplex U : SSet).map (SimplexCategory.δ i).op σ)).symm)

section Subset

variable {S : Set X} {i : ι}

/-- Restriction of the cochains on `U`-small `n`-simplices to the `n`-simplices of a subset `S`
of a member `U i`: every singular simplex of `S` is `U`-small once pushed into `X`
(`TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex`). -/
def smallCochainsToSubsetApp (h : S ⊆ U i) (n : SimplexCategory) :
    (smallCochains L U).obj n ⟶
      (cochains ((pullback (X := TopCat.of S) (ContinuousMap.subtypeVal S)).obj L)).obj n :=
  (ModuleCat.ofHom (LinearMap.pi fun τ ↦ smallCochainsEval L U
      ⟨(TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app _ τ,
        TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex X U h τ⟩) :
      _ ⟶ cochainsAt ((pullback (X := TopCat.of S) (ContinuousMap.subtypeVal S)).obj L) n) ≫
    eqToHom (cochains_obj ((pullback (X := TopCat.of S) (ContinuousMap.subtypeVal S)).obj L) n).symm

/-- The restriction of a small cochain to `S` takes, on a simplex of `S`, the value of the small
cochain on that simplex pushed into `X`. -/
lemma smallCochainsToSubsetApp_eval (h : S ⊆ U i) {n : SimplexCategory}
    (c : (smallCochains L U).obj n) (τ : (TopCat.toSSet.obj (TopCat.of S)).obj (Opposite.op n)) :
    cochainsEval _ τ (smallCochainsToSubsetApp L U h n c) =
      smallCochainsEval L U
        ⟨(TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app _ τ,
          TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex X U h τ⟩ c :=
  cochainsEval_eqToHom_cochains_obj_symm _ _ τ

/-- Restricting all cochains to the small simplices and then to `S` is pulling them back to `S`. -/
@[reassoc]
lemma cochainsToSmall_app_comp_smallCochainsToSubsetApp (h : S ⊆ U i)
    (n : SimplexCategory) :
    (cochainsToSmall L U).app n ≫ smallCochainsToSubsetApp L U h n =
      (cochainsPullback (TopCat.ofHom (ContinuousMap.subtypeVal S)) L).app n := by
  ext c τ
  exact (smallCochainsToSubsetApp_eval L U h _ τ).trans
    ((smallCochainsEval_cochainsToSmall_app L U c _).trans
      (cochainsPullback_eval _ L n c τ).symm)

/-- Restriction of the cochains on `U`-small simplices to the cochains of a subset `S` lying in a
member `U i`, as a map of cosimplicial modules. -/
def smallCochainsToSubset (h : S ⊆ U i) :
    smallCochains L U ⟶
      cochains ((pullback (X := TopCat.of S) (ContinuousMap.subtypeVal S)).obj L) where
  app := smallCochainsToSubsetApp L U h
  naturality m n α := by
    rw [← cancel_epi ((cochainsToSmall L U).app m), ← NatTrans.naturality_assoc,
      cochainsToSmall_app_comp_smallCochainsToSubsetApp,
      cochainsToSmall_app_comp_smallCochainsToSubsetApp_assoc]
    -- The two pullbacks of `L` differ only by `TopCat.Hom.hom (TopCat.ofHom _)`, which unfolds.
    exact (cochainsPullback _ L).naturality α

/-- The components of the restriction of small cochains to `S` are the maps
`smallCochainsToSubsetApp`. -/
lemma smallCochainsToSubset_app (h : S ⊆ U i) (n : SimplexCategory) :
    (smallCochainsToSubset L U h).app n = smallCochainsToSubsetApp L U h n :=
  (rfl)

/-- Restriction of the cochains on `U`-small simplices with values in `L` to the cochains of a
subset `S` lying in a member `U i`, with values in the restriction of `L`. -/
def smallCochainComplexOfFamilyToSubset (h : S ⊆ U i) :
    smallCochainComplexOfFamily L U ⟶
      ((pullback (X := TopCat.of S) (ContinuousMap.subtypeVal S)).obj L).cochainComplex :=
  eqToHom (smallCochainComplexOfFamily_eq L U) ≫
    (AlgebraicTopology.alternatingCofaceMapComplex _).map (smallCochainsToSubset L U h) ≫
      eqToHom (cochainComplex_eq _).symm

/-- The restriction of small cochains to `S` is the alternating coface complex of the restriction
`smallCochainsToSubset` of the cosimplicial small cochains. -/
lemma smallCochainComplexOfFamilyToSubset_def (h : S ⊆ U i) :
    smallCochainComplexOfFamilyToSubset L U h =
      eqToHom (smallCochainComplexOfFamily_eq L U) ≫
        (AlgebraicTopology.alternatingCofaceMapComplex _).map (smallCochainsToSubset L U h) ≫
          eqToHom (cochainComplex_eq _).symm :=
  (rfl)

/-- The restriction of a small cochain to `S` takes, on a simplex of `S`, the value of the small
cochain on that simplex pushed into `X`. -/
-- Not `@[simp]`: simp first rewrites the type of the left-hand side by
-- `TauCeti.LocalCoefficientSystem.pullback_obj_obj`.
lemma cochainComplexEval_smallCochainComplexOfFamilyToSubset (h : S ⊆ U i) (n : ℕ)
    (c : (smallCochainComplexOfFamily L U).X n) (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌) :
    cochainComplexEval _ n τ ((smallCochainComplexOfFamilyToSubset L U h).f n c) =
      smallCochainComplexOfFamilyEval L U n
        ⟨(TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app _ τ,
          TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex X U h τ⟩ c := by
  rw [← cochainsEval_eqToHom_f, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    smallCochainComplexOfFamilyToSubset, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  exact smallCochainsToSubsetApp_eval L U h _ τ

/-- Restricting the cochains of `X` to the small simplices and then to `S` is pulling them back
along the inclusion of `S`. -/
@[reassoc (attr := simp)]
lemma cochainComplexToSmallOfFamily_comp_smallCochainComplexOfFamilyToSubset (h : S ⊆ U i) :
    cochainComplexToSmallOfFamily L U ≫ smallCochainComplexOfFamilyToSubset L U h =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal S)) L := by
  ext n c : 3
  refine cochainComplex_ext _ fun τ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  exact (cochainComplexEval_smallCochainComplexOfFamilyToSubset L U h n _ τ).trans
    ((smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily L U n c _).trans
      (cochainComplexPullback_eval _ L n c τ).symm)

/-- The restriction of small cochains to `S` does not depend on the member `U i` that contains
`S`. -/
lemma smallCochainComplexOfFamilyToSubset_congr {j : ι} (h : S ⊆ U i) (h' : S ⊆ U j) :
    smallCochainComplexOfFamilyToSubset L U h = smallCochainComplexOfFamilyToSubset L U h' := by
  rw [← cancel_epi (cochainComplexToSmallOfFamily L U)]
  simp

/-- Restricting small cochains to `S` and then to a subset `T ⊆ S` is restricting them to `T`. -/
@[reassoc (attr := simp)]
lemma smallCochainComplexOfFamilyToSubset_comp_subsetCochainComplexPullback {T : Set X}
    (h : S ⊆ U i) (hTS : T ⊆ S) :
    smallCochainComplexOfFamilyToSubset L U h ≫ subsetCochainComplexPullback L hTS =
      smallCochainComplexOfFamilyToSubset L U (hTS.trans h) := by
  rw [← cancel_epi (cochainComplexToSmallOfFamily L U)]
  simp [cochainComplexPullback_comp_subsetCochainComplexPullback]

end Subset

/-- **Gluing cochains**: cochains on the members `U i` of a family with values in `L` that agree on
every intersection `U i ∩ U j` are the restrictions of a single cochain on the `U`-small
simplices. -/
theorem exists_smallCochainComplexOfFamilyEval_eq {n : ℕ}
    (c : ∀ i, ((pullback (X := TopCat.of ↥(U i)) (ContinuousMap.subtypeVal (U i))).obj
      L).cochainComplex.X n)
    (hc : ∀ i j,
      (subsetCochainComplexPullback L (Set.inter_subset_left (s := U i) (t := U j))).f n (c i) =
        (subsetCochainComplexPullback L Set.inter_subset_right).f n (c j)) :
    ∃ s : (smallCochainComplexOfFamily L U).X n, ∀ i τ hτ,
      smallCochainComplexOfFamilyEval L U n
          ⟨(TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))).app _ τ, hτ⟩
          s =
        cochainComplexEval _ n τ (c i) := by
  have hinj (S : Set X) : Function.Injective
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app
        (Opposite.op ⦋n⦌)) := by
    have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) :=
      Functor.map_mono _ _
    exact (mono_iff_injective _).1 inferInstance
  -- Every small simplex comes from a simplex of some member of the family.
  have hex (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
      ∃ i, ∃ τ : (TopCat.toSSet.obj (TopCat.of ↥(U i))) _⦋n⦌,
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))).app _ τ = σ.val :=
    (TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range X U σ.val).1 σ.property
  have hmem (k : ι) (x : (TopCat.toSSet.obj (TopCat.of ↥(U k))) _⦋n⦌) : Set.range
      (X.toSSetObjEquiv _ ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k)))).app
        _ x)) ⊆ U k :=
    (TopCat.mem_range_toSSet_subtypeVal_iff (U k) _ _).1 (by
      rw [Subfunctor.range_obj]
      exact ⟨x, rfl⟩)
  -- The values of the family on two simplices with the same image in `X` agree.
  have key (k k' : ι) (x : (TopCat.toSSet.obj (TopCat.of ↥(U k))) _⦋n⦌)
      (y : (TopCat.toSSet.obj (TopCat.of ↥(U k'))) _⦋n⦌)
      (hxy : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k)))).app _ x =
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k')))).app _ y) :
      eqToHom (congrArg (fun ρ ↦ L.obj (initialVertex ρ)) hxy)
          (cochainComplexEval _ n x (c k)) =
        cochainComplexEval _ n y (c k') := by
    have hρ := (TopCat.mem_range_toSSet_subtypeVal_iff (U k ∩ U k') _ _).2
      (Set.subset_inter (hmem k x) (hxy ▸ hmem k' y))
    rw [Subfunctor.range_obj] at hρ
    obtain ⟨ρ, hρ⟩ := hρ
    obtain rfl : (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion Set.inter_subset_left))).app _ ρ = x := hinj _ hρ
    obtain rfl : (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion Set.inter_subset_right))).app _ ρ = y := hinj _ (hρ.trans hxy)
    -- Both images of `ρ` in `X` are its image through the inclusion of `U k ∩ U k'`, by
    -- definition, so the transport is the identity.
    rw [show eqToHom (congrArg (fun ρ ↦ L.obj (initialVertex ρ)) hxy) = 𝟙 _ from
      eqToHom_refl _ _]
    exact (subsetCochainComplexPullback_eval L _ n (c k) ρ).symm.trans
      ((congrArg _ (hc k k')).trans (subsetCochainComplexPullback_eval L _ n (c k') ρ))
  choose i τ hτ using hex
  refine ⟨(smallCochainComplexOfFamilyXIso L U n).inv fun σ ↦
    eqToHom (congrArg (fun ρ ↦ L.obj (initialVertex ρ)) (hτ σ))
      (cochainComplexEval _ n (τ σ) (c (i σ))), fun j τ' hτ' ↦ ?_⟩
  rw [smallCochainComplexOfFamilyXIso_inv_eval]
  exact key _ j _ τ' (hτ ⟨_, hτ'⟩)

end Definitions

section QuasiIso

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X) {ι : Type*} (U : ι → Set X)

/-- A map out of the path-class chains of `X` vanishes on the small path-class chains exactly when
its cochain vanishes on the `U`-small simplices. -/
private lemma smallPathChainι_f_comp_eq_zero_iff {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L) :
    (smallPathChainι.{u, v, w} (R := R) U).f n ≫ φ = 0 ↔
      (cochainComplexToSmallOfFamily L U).f n (pathChainHomCochain (𝟭 _) L φ) = 0 := by
  constructor
  · intro h
    refine smallCochainComplexOfFamily_ext L U fun ⟨σ, hσ⟩ ↦ ?_
    obtain ⟨i, τ, rfl⟩ := (TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range X U σ).1 hσ
    rw [smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, map_zero]
    refine (cochainComplexEval_pathChainHomCochain (𝟭 _) L φ _).trans ?_
    rw [← smallPathChainι_f_app_subspaceSmallPathChainMap_f_app_pathChainGen i τ]
    exact congrArg
      (fun f ↦ f.app _ (((subspaceSmallPathChainMap U i).f n).app _ (pathChainGen _ τ))) h
  · intro h
    refine smallPathChainComplex_X_hom_eq_zero_of_subspace fun i ↦ ?_
    refine (ConcreteCategory.bijective_of_isIso
      ((pathChainLinearYonedaObjIso.{u, v, w} (R := R) _ L).hom.f n)).1 ?_
    rw [map_zero]
    refine (pathChainLinearYonedaObjIso_hom_f_apply _ L n _).trans ?_
    refine (pathChainHomCochain_smallPathChainι_subspaceSmallPathChainMap L i φ).trans ?_
    refine cochainComplex_ext _ fun τ ↦ ?_
    have hτ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))).app _ τ ∈
        (X.smallSingularSubcomplex U).obj _ :=
      (TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range X U _).2 ⟨i, τ, rfl⟩
    have := congrArg (smallCochainComplexOfFamilyEval L U n ⟨_, hτ⟩) h
    rw [smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, map_zero] at this
    exact (cochainComplexPullback_eval _ L n _ τ).trans (this.trans (map_zero _).symm)

/-- Every map out of the small path-class chains of `X` extends to all path-class chains. -/
private lemma exists_smallPathChainι_f_comp_eq {n : ℕ}
    (ψ : (smallPathChainComplex.{u, v, w} (R := R) U).X n ⟶ L) :
    ∃ φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L,
      (smallPathChainι.{u, v, w} (R := R) U).f n ≫ φ = ψ := by
  obtain ⟨s, hs⟩ := exists_smallCochainComplexOfFamilyEval_eq L U
    (fun i ↦ subspacePathChainHomCochain (U i) L ((subspaceSmallPathChainMap U i).f n ≫ ψ))
    fun i j ↦ subsetCochainComplexPullback_pathChainHomCochain_eq L ψ
  obtain ⟨c, rfl⟩ := cochainComplexToSmallOfFamily_f_surjective L U n s
  let e := pathChainLinearYonedaObjIso.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X)) L
  refine ⟨e.inv.f n c, sub_eq_zero.1 (smallPathChainComplex_X_hom_eq_zero_of_subspace fun i ↦ ?_)⟩
  rw [Preadditive.comp_sub, sub_eq_zero]
  refine (ConcreteCategory.bijective_of_isIso
    ((pathChainLinearYonedaObjIso.{u, v, w} (R := R) _ L).hom.f n)).1 ?_
  refine (pathChainLinearYonedaObjIso_hom_f_apply _ L n _).trans ?_
  refine (pathChainHomCochain_smallPathChainι_subspaceSmallPathChainMap L i _).trans ?_
  refine Eq.trans ?_ (pathChainLinearYonedaObjIso_hom_f_apply _ L n _).symm
  refine cochainComplex_ext _ fun τ ↦ ?_
  refine (cochainComplexPullback_eval _ L n _ τ).trans ?_
  refine (congrArg (cochainComplexEval L n _)
    (pathChainHomCochain_pathChainLinearYonedaObjIso_inv_f_apply (𝟭 _) L n c)).trans ?_
  have hτ := (TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range X U _).2 ⟨i, τ, rfl⟩
  exact (smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily L U n c
    ⟨_, hτ⟩).symm.trans (hs i τ hτ)

/-- **The small-cochain theorem with local coefficients**, for a family of open sets covering `X`:
restricting the cochains of `X` with values in `L` to the cochains on `U`-small simplices is a
quasi-isomorphism. -/
theorem quasiIso_cochainComplexToSmallOfFamily (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) : QuasiIso (cochainComplexToSmallOfFamily L U) := by
  let F := forgetCochains.{u, max u v w} R
  let e := pathChainLinearYonedaObjIso.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X)) L
  -- `p` is the restriction to small cochains, read on maps out of the path-class chains, and `q`
  -- is the restriction of those maps to the small path-class chains.
  let p := e.hom ≫ F.map (cochainComplexToSmallOfFamily L U)
  let q := (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
    (smallPathChainι.{u, v, w} (R := R) U).op
  have hp (n : ℕ) (φ) : p.f n φ =
      (cochainComplexToSmallOfFamily L U).f n (pathChainHomCochain (𝟭 _) L φ) :=
    congrArg ((cochainComplexToSmallOfFamily L U).f n)
      (pathChainLinearYonedaObjIso_hom_f_apply _ L n φ)
  have hq (n : ℕ) (φ) : q.f n φ = (smallPathChainι.{u, v, w} (R := R) U).f n ≫ φ :=
    ChainComplex.linearYonedaFunctor_map_f_hom_apply ℤ L _ n φ
  have hker (n : ℕ) (φ) : p.f n φ = 0 ↔ q.f n φ = 0 :=
    (Eq.congr_left (hp n φ)).trans ((smallPathChainι_f_comp_eq_zero_iff L U φ).symm.trans
      (Eq.congr_left (hq n φ)).symm)
  have hpsurj (n : ℕ) : Function.Surjective (p.f n) := by
    intro c
    obtain ⟨c, rfl⟩ := cochainComplexToSmallOfFamily_f_surjective L U n c
    refine ⟨e.inv.f n c, ?_⟩
    rw [hp, pathChainHomCochain_pathChainLinearYonedaObjIso_inv_f_apply]
  -- Maps out of the small path-class chains extend to all of them, so `q` is surjective.
  have hqsurj (n : ℕ) : Function.Surjective (q.f n) := fun ψ ↦
    (exists_smallPathChainι_f_comp_eq L U ψ).imp fun φ hφ ↦ (hq n φ).trans hφ
  have : Epi p := HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (hpsurj n)
  let g := Abelian.epiDesc p q (by
    ext n φ : 3
    exact (hker n _).1 (congrArg (fun f ↦ f.f n φ) (kernel.condition p)))
  have hg (n : ℕ) (φ) : g.f n (p.f n φ) = q.f n φ :=
    congrArg (fun f ↦ f.f n φ) (Abelian.comp_epiDesc p q _)
  have (n : ℕ) : IsIso (g.f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun ψ ↦ ?_⟩
    · refine (injective_iff_map_eq_zero (g.f n).hom).2 fun c hc ↦ ?_
      obtain ⟨φ, rfl⟩ := hpsurj n c
      exact (hker n φ).2 ((hg n φ).symm.trans hc)
    · obtain ⟨φ, rfl⟩ := hqsurj n ψ
      exact ⟨p.f n φ, hg n φ⟩
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  have hq' : QuasiIso q := by
    have := (quasiIso_smallPathChainι_iff.{u, v, w} (R := R) U).2 fun x ↦
      LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι _ U hU hcov
    exact ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ ℤ L
  have : QuasiIso p := (quasiIso_iff_comp_right p g).1
    ((show p ≫ g = q from Abelian.comp_epiDesc p q _) ▸ hq')
  have : QuasiIso (F.map (cochainComplexToSmallOfFamily L U)) := by
    rw [show F.map (cochainComplexToSmallOfFamily L U) = e.inv ≫ p by simp [p]]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap ℤ R))).1 this

end QuasiIso

end TauCeti.LocalCoefficientSystem
