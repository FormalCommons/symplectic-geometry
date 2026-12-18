/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.MayerVietoris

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
* `TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamily`: its alternating coface complex.
* `TauCeti.LocalCoefficientSystem.cochainComplexToSmallOfFamily`: restriction of the cochains of
  `X`, surjective in every degree
  (`TauCeti.LocalCoefficientSystem.cochainComplexToSmallOfFamily_f_surjective`).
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
`TauCeti.LocalCoefficientSystem.exists_cochainComplexPullback_eq_and_eq` to a family. For the
kernels: a map out of the path-class chains
vanishes on the small ones exactly when its cochain vanishes on the small simplices, by Tau Ceti's
`TauCeti.LocalCoefficientSystem.smallPathChainComplex_X_hom_eq_zero_of_subspace`. So their targets
are isomorphic, compatibly with the two maps, and the restriction is a quasi-isomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Proposition 2.21 (small chains) and
  Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TopCat

variable (X : TopCat.{v}) {ι : Type*}

/-- A singular simplex is small for a family `U` exactly when it is the image of a singular simplex
of some member `U i`. -/
lemma mem_smallSingularSubcomplex_iff_exists_mem_range (U : ι → Set X)
    {n : SimplexCategoryᵒᵖ} (σ : (toSSet.obj X).obj n) :
    σ ∈ (X.smallSingularSubcomplex U).obj n ↔
      ∃ i, σ ∈ Set.range ((toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))).app n) := by
  rw [mem_smallSingularSubcomplex_iff]
  refine exists_congr fun i ↦ ?_
  have hind : Topology.IsInducing (ofHom (ContinuousMap.subtypeVal (U i))) :=
    Topology.IsInducing.subtypeVal
  have hr : Set.range (ofHom (ContinuousMap.subtypeVal (U i))) = U i := Subtype.range_coe
  rw [hind.mem_range_toSSet_map_app_iff, hr]

end TopCat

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

/-- Restriction of all cochains to the cochains on `U`-small simplices, as a map of cosimplicial
modules. -/
def cochainsToSmall : cochains L ⟶ smallCochains L U where
  app := cochainsToSmallApp L U
  naturality _ _ α := cochains_map_cochainsToSmallApp L U α

/-- The restriction of a cochain to the small simplices keeps its values there. -/
@[simp]
lemma smallCochainsEval_cochainsToSmall_app {n : SimplexCategory} (c : (cochains L).obj n)
    (σ : (X.smallSingularSubcomplex U : SSet).obj (Opposite.op n)) :
    smallCochainsEval L U σ ((cochainsToSmall L U).app n c) = cochainsEval L σ.val c := (rfl)

/-- **The complex of cochains on `U`-small simplices** with values in `L`, with the alternating
coface differential. -/
def smallCochainComplexOfFamily : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (smallCochains L U)

/-- The restriction of the cochains of `X` with values in `L` to the cochains on `U`-small
simplices. -/
def cochainComplexToSmallOfFamily : L.cochainComplex ⟶ smallCochainComplexOfFamily L U :=
  eqToHom (cochainComplex_eq L) ≫
    (AlgebraicTopology.alternatingCofaceMapComplex _).map (cochainsToSmall L U)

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
  classical
  refine fun c ↦ ⟨(cochainComplexXIso L n).inv fun σ ↦
    if h : σ ∈ (X.smallSingularSubcomplex U).obj _ then
      smallCochainComplexOfFamilyEval L U n ⟨σ, h⟩ c
    else 0, smallCochainComplexOfFamily_ext L U fun σ ↦ ?_⟩
  rw [smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, cochainComplexXIso_inv_eval]
  exact dite_eq_left_of_eq_true (eq_true σ.property)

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
  have hind (S : Set X) : Topology.IsInducing (TopCat.ofHom (ContinuousMap.subtypeVal S)) :=
    Topology.IsInducing.subtypeVal
  have hinj (S : Set X) : Function.Injective
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app
        (Opposite.op ⦋n⦌)) := by
    have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) :=
      Functor.map_mono _ _
    exact (mono_iff_injective _).1 inferInstance
  -- Every small simplex comes from a simplex of some member of the family.
  have hex (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
      ∃ i, ∃ τ : (TopCat.toSSet.obj (TopCat.of ↥(U i))) _⦋n⦌,
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))).app _ τ = σ.val := by
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U σ.val).1 σ.property
    exact ⟨i, ((hind (U i)).mem_range_toSSet_map_app_iff _ _).2
      (hi.trans Subtype.range_coe.symm.le)⟩
  have hr (S : Set X) : Set.range (TopCat.ofHom (ContinuousMap.subtypeVal S)) = S :=
    Subtype.range_coe
  have hmem (k : ι) (x : (TopCat.toSSet.obj (TopCat.of ↥(U k))) _⦋n⦌) : Set.range
      (X.toSSetObjEquiv _ ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k)))).app
        _ x)) ⊆ U k := by
    have := ((hind (U k)).mem_range_toSSet_map_app_iff _ _).1 ⟨x, rfl⟩
    rwa [hr] at this
  -- The values of the family on two simplices with the same image in `X` agree.
  have key (k k' : ι) (x : (TopCat.toSSet.obj (TopCat.of ↥(U k))) _⦋n⦌)
      (y : (TopCat.toSSet.obj (TopCat.of ↥(U k'))) _⦋n⦌)
      (hxy : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k)))).app _ x =
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U k')))).app _ y) :
      eqToHom (congrArg (fun ρ ↦ L.obj (initialVertex ρ)) hxy)
          (cochainComplexEval _ n x (c k)) =
        cochainComplexEval _ n y (c k') := by
    obtain ⟨ρ, hρ⟩ := ((hind (U k ∩ U k')).mem_range_toSSet_map_app_iff _ _).2 (by
      rw [hr]
      exact Set.subset_inter (hmem k x) (hxy ▸ hmem k' y))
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
  exact ⟨fun σ ↦ eqToHom (congrArg (fun ρ ↦ L.obj (initialVertex ρ)) (hτ σ))
    (cochainComplexEval _ n (τ σ) (c (i σ))),
    fun j τ' hτ' ↦ key _ j _ τ' (hτ ⟨_, hτ'⟩)⟩
end Definitions
section QuasiIso

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X) {ι : Type*} (U : ι → Set X)

/-- A map out of the path-class chains of `X` vanishes on the small path-class chains exactly when
its cochain vanishes on the `U`-small simplices. -/
private lemma smallPathChainι_f_comp_eq_zero_iff {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L) :
    (smallPathChainι.{u, v, w} (R := R) U).f n ≫ φ = 0 ↔
      (cochainComplexToSmallOfFamily L U).f n (pathChainHomCochain (𝟭 _) L φ) = 0 := by
  have hind (i : ι) : Topology.IsInducing (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) :=
    Topology.IsInducing.subtypeVal
  constructor
  · intro h
    refine smallCochainComplexOfFamily_ext L U fun ⟨σ, hσ⟩ ↦ ?_
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U σ).1 hσ
    rw [smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, map_zero]
    obtain ⟨τ, rfl⟩ := ((hind i).mem_range_toSSet_map_app_iff _ σ).2
      (hi.trans Subtype.range_coe.symm.le)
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
      (TopCat.mem_smallSingularSubcomplex_iff X U _).2 ⟨i,
        (((hind i).mem_range_toSSet_map_app_iff _ _).1 ⟨τ, rfl⟩).trans Subtype.range_coe.le⟩
    have := congrArg (smallCochainComplexOfFamilyEval L U n ⟨_, hτ⟩) h
    rw [smallCochainComplexOfFamilyEval_cochainComplexToSmallOfFamily, map_zero] at this
    exact (cochainComplexPullback_eval _ L n _ τ).trans (this.trans (map_zero _).symm)

/-- **The small-cochain theorem with local coefficients**, for a family of open sets covering `X`:
restricting the cochains of `X` with values in `L` to the cochains on `U`-small simplices is a
quasi-isomorphism. -/
theorem quasiIso_cochainComplexToSmallOfFamily (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) : QuasiIso (cochainComplexToSmallOfFamily L U) := by
  let F :=
    (ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex (ComplexShape.up ℕ)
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
  have hker (n : ℕ) (φ) : p.f n φ = 0 ↔ q.f n φ = 0 := by
    constructor
    · intro h
      exact (hq n φ).trans
        ((smallPathChainι_f_comp_eq_zero_iff L U φ).2 ((hp n φ).symm.trans h))
    · intro h
      exact (hp n φ).trans
        ((smallPathChainι_f_comp_eq_zero_iff L U φ).1 ((hq n φ).symm.trans h))
  have hpsurj (n : ℕ) : Function.Surjective (p.f n) := by
    intro c
    obtain ⟨c, rfl⟩ := cochainComplexToSmallOfFamily_f_surjective L U n c
    refine ⟨e.inv.f n c, ?_⟩
    rw [hp, pathChainHomCochain_pathChainLinearYonedaObjIso_inv_f_apply]
  have hext (n : ℕ) (f f' : (smallPathChainComplex.{u, v, w} (R := R) U).X n ⟶ L)
      (h : ∀ i,
        (subspaceSmallPathChainMap U i).f n ≫ f = (subspaceSmallPathChainMap U i).f n ≫ f') :
      f = f' :=
    sub_eq_zero.1 (smallPathChainComplex_X_hom_eq_zero_of_subspace fun i ↦ by
      rw [Preadditive.comp_sub, h, sub_self])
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
    · obtain ⟨s, hs⟩ := exists_smallCochainComplexOfFamilyEval_eq L U
        (fun i ↦ subspacePathChainHomCochain (U i) L ((subspaceSmallPathChainMap U i).f n ≫ ψ))
        fun i j ↦ subsetCochainComplexPullback_pathChainHomCochain_eq L ψ
      obtain ⟨c, rfl⟩ := cochainComplexToSmallOfFamily_f_surjective L U n s
      refine ⟨p.f n (e.inv.f n c), (hg n _).trans ((hq n _).trans ?_)⟩
      refine hext n _ _ fun i ↦ ?_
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
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  have hq' : QuasiIso q := by
    have := quasiIso_smallPathChainι.{u, v, w} (R := R) U hU hcov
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
