/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import TauCeti.Algebra.Homology.AcyclicModels
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible

/-!
# The chain map of a family of chains on the standard simplices over a base

The file also gives the homotopy from this chain map to the identity.

Let `B` be a topological space and let `c` assign to every map `f : C(PLCell.simplex n, B)` from
the standard `n`-simplex a singular `n`-chain `c f` of the standard simplex, compatible with the
faces as the singular simplices are:
`d (c f) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ)`, where `dⁱ = PLCell.simplexFacetIncl i` is the
inclusion of the face opposite to the vertex `i`. For a space `Z` over `B`, with structure map
`p : C(Z, B)`, this file builds the chain map `SymplecticGeometry.MFSet.simplexFamilyChainMap` of
the singular chains of `Z` that sends a singular `n`-simplex `φ` to `φ_* c (p ∘ φ)`, the simplex
`φ` being read on `PLCell.simplex n` as `SymplecticGeometry.MFSet.simplicialGenerator` does. It
is natural in the space over `B`. Its components are the maps
`TauCeti.AcyclicModels.MultiModelPresentation.extend` of the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation` described below, determined by the chains
`c f` on its models, so that Tau Ceti's `TauCeti.AcyclicModels.MultiModelPresentation.d_extend`
and `TauCeti.AcyclicModels.MultiModelPresentation.extend_map` give its compatibility with the
differentials and its naturality.

If moreover `c f` is the singular `0`-simplex of the point with coefficient `1` in dimension `0`,
the chain map is homotopic to the identity (`SymplecticGeometry.MFSet.simplexFamilyHomotopy`),
naturally in the space over `B`. This is the method of acyclic models
[EilenbergMacLane1953Acyclic], in the form of Tau Ceti's
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy`
(`TauCeti/Algebra/Homology/AcyclicModels.lean`), applied on the category of spaces over `B`.
There the singular chains are free on the standard simplices `PLCell.simplex n` over `B`
through each map `f : C(PLCell.simplex n, B)`, with the identity singular simplex
(`SymplecticGeometry.MFSet.identitySimplex`) as generator
(`SymplecticGeometry.MFSet.simplexOverModelPresentation`), and they are acyclic on these models,
since the standard simplices are contractible
(`SymplecticGeometry.MFSet.isAcyclicOnMulti_simplexOverModelPresentation`). The presentation is
modelled on Tau Ceti's `TauCeti.singularModelPresentation`, whose proofs of `coord_map` and
`sum_coord` it adapts. The chains `h f` of the standard simplices in one degree higher
(`SymplecticGeometry.MFSet.simplexHomotopyGen`) are the values of the homotopy on the identity
simplices of the models, and by naturality the homotopy sends a singular simplex `φ` of `Z` to
`φ_* h (p ∘ φ)`, as Tau Ceti's
`TauCeti.LocalCoefficientSystem.twistedSingularHomotopySummand` reads the homotopy of
another presentation. Their boundaries are `d (h f) = c f - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ)`
in positive dimension, where `ι` is the identity simplex, and `d (h f) = 0` in dimension `0`.

Such chain maps appear in the comparison of the equivariant chains of a circle MF-set with the
singular chains of its orbit space [Pardon2016, §8.7, proof of Lemma 8.7.10], where `c f` is the
fundamental chain of a triangulated cell (`SymplecticGeometry.CircleMFSet.simplexFundamentalChain`,
whose boundary relation is
`SymplecticGeometry.CircleMFSet.singularChains_d_simplexFundamentalChain`); nothing here depends
on circle MF-sets.

## Main definitions

* `SymplecticGeometry.MFSet.simplexFamilyChain`: the chain `φ_* c (p ∘ φ)` of a map `φ` from the
  standard simplex to `Z`.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap`: the chain map `φ ↦ φ_* c (p ∘ φ)`, with the
  components `SymplecticGeometry.MFSet.simplexFamilyChainsDesc`.
* `SymplecticGeometry.MFSet.simplexOverModelPresentation`: the singular chains of the spaces over
  `B` are free on the standard simplices over `B`.
* `SymplecticGeometry.MFSet.simplexFamilyModelChain`: the chains `c f`, as chains of the models of
  the presentation.
* `SymplecticGeometry.MFSet.simplexFamilyNatTrans`: the chain maps of `c`, as a natural
  transformation of the singular chains of the spaces over `B`.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy`: the homotopy from the chain map to the
  identity.
* `SymplecticGeometry.MFSet.simplexHomotopyGen`: the chains `h f` of the standard simplices.

## Main results

* `SymplecticGeometry.MFSet.d_simplexFamilyChain`: the boundary of `φ_* c (p ∘ φ)` is the
  alternating sum of the chains of the faces `φ ∘ dⁱ`.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_f_simplexChain`: the value of the chain map on
  the chain of a singular simplex.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_naturality`: the chain map commutes with the
  chain maps of the maps of spaces over `B`.
* `SymplecticGeometry.MFSet.isAcyclicOnMulti_simplexOverModelPresentation`: the singular chains
  are acyclic on the standard simplices over `B`.
* `SymplecticGeometry.MFSet.d_simplexHomotopyGen_zero`,
  `SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`: the boundaries of the chains `h f`.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_simplexChain`: the value of the homotopy
  on the chain of a singular simplex.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_naturality`: the homotopy commutes with
  the chain maps of the maps of spaces over `B`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
-/

public section

noncomputable section

open CategoryTheory TauCeti AcyclicModels
open scoped Simplicial

namespace SymplecticGeometry.MFSet

universe u

variable {R : Type u} [Ring R] {B : Type u} [TopologicalSpace B]
  (c : ∀ {n : ℕ}, C(PLCell.simplex.{u} n, B) →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
  {Z : TopCat.{u}} (p : C(Z, B))
  (hc : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)),
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n (c f) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f n
            (c (f.comp (PLCell.simplexFacetIncl i))))

/-- The pushforward along a map `φ` from the standard `n`-simplex to `Z` of the chain `c (p ∘ φ)`
of the standard simplex: the value of `SymplecticGeometry.MFSet.simplexFamilyChainMap` on the
singular simplex `φ`. -/
def simplexFamilyChain {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) : ((singularChains R).obj Z).X n :=
  ((singularChains R).map (TopCat.ofHom φ)).f n (c (p.comp φ))

/-- `SymplecticGeometry.MFSet.simplexFamilyChain` unfolded. -/
theorem simplexFamilyChain_def {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) :
    simplexFamilyChain c p φ = ((singularChains R).map (TopCat.ofHom φ)).f n (c (p.comp φ)) :=
  (rfl)

/-- **The chain of `φ ∘ g` is the pushforward along `g` of the chain of `φ`**, for a map
`g : Z ⟶ Z'` and a map `p' : C(Z', B)` with `p' ∘ g = p`. -/
theorem simplexFamilyChain_comp {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) :
    simplexFamilyChain c p' (g.hom.comp φ) =
      ((singularChains R).map g).f n (simplexFamilyChain c p φ) := by
  rw [simplexFamilyChain_def, simplexFamilyChain_def, ← ContinuousMap.comp_assoc, h,
    TopCat.ofHom_comp, TopCat.ofHom_hom, Functor.map_comp, HomologicalComplex.comp_f,
    ModuleCat.comp_apply]

include hc in
/-- **The boundary of the chain of a simplex.** If `c` satisfies the boundary relation of singular
simplices, the singular boundary of the chain of a map `φ` from the standard `(n + 1)`-simplex is
the alternating sum of the chains of its faces `φ ∘ dⁱ`, with `dⁱ = PLCell.simplexFacetIncl i`. -/
theorem d_simplexFamilyChain {n : ℕ} (φ : C(PLCell.simplex.{u} (n + 1), Z)) :
    ((singularChains R).obj Z).d (n + 1) n (simplexFamilyChain c p φ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        simplexFamilyChain c p (φ.comp (PLCell.simplexFacetIncl i)) := by
  rw [simplexFamilyChain_def, HomologicalComplex.Hom.comm_apply, hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    ← TopCat.ofHom_comp, ContinuousMap.comp_assoc, simplexFamilyChain_def]

/-! ### The standard simplices over `B` as models -/

/-- A map `φ` from the standard simplex to a space `X` over `B`, as a map over `B` from the
standard simplex over `B` through `X.hom ∘ φ`. -/
def simplexOverHom (X : Over (TopCat.of B)) {n : ℕ} (φ : C(PLCell.simplex.{u} n, X.left)) :
    Over.mk (TopCat.ofHom (X.hom.hom.comp φ)) ⟶ X :=
  Over.homMk (TopCat.ofHom φ)
    (by simp only [Over.mk_hom, TopCat.ofHom_comp, TopCat.ofHom_hom])

/-- The underlying map of `SymplecticGeometry.MFSet.simplexOverHom X φ` is `φ`. -/
@[simp]
theorem simplexOverHom_left (X : Over (TopCat.of B)) {n : ℕ}
    (φ : C(PLCell.simplex.{u} n, X.left)) : (simplexOverHom X φ).left = TopCat.ofHom φ :=
  Over.homMk_left _ _

/-- `SymplecticGeometry.MFSet.simplexOverHom X φ` followed by a map `f : X ⟶ Y` over `B` is
`SymplecticGeometry.MFSet.simplexOverHom Y (f ∘ φ)`, as maps from standard simplices over `B`. -/
theorem simplexOverHom_comp {X Y : Over (TopCat.of B)} (f : X ⟶ Y) {n : ℕ}
    (φ : C(PLCell.simplex.{u} n, X.left)) :
    (⟨_, simplexOverHom X φ ≫ f⟩ : Σ g : C(PLCell.simplex.{u} n, B),
        (Over.mk (TopCat.ofHom g) ⟶ Y)) = ⟨_, simplexOverHom Y (f.left.hom.comp φ)⟩ := by
  have h : X.hom.hom.comp φ = Y.hom.hom.comp (f.left.hom.comp φ) := by
    rw [← Over.w f, TopCat.hom_comp, ContinuousMap.comp_assoc]
  -- two maps over `B` with the same underlying map, from standard simplices over `B` through
  -- equal maps to `B`
  have key : ∀ {a b : C(PLCell.simplex.{u} n, B)} (_ : a = b)
      (g₁ : Over.mk (TopCat.ofHom a) ⟶ Y) (g₂ : Over.mk (TopCat.ofHom b) ⟶ Y),
      g₁.left = g₂.left → g₁ ≍ g₂ := by
    rintro a _ rfl g₁ g₂ hl
    exact heq_of_eq (Over.OverMorphism.ext hl)
  refine Sigma.ext h (key h _ _ ?_)
  rw [Over.comp_left, simplexOverHom_left, simplexOverHom_left]
  exact (TopCat.ofHom_comp φ f.left.hom).symm

variable (R) in
/-- The coefficients of a singular chain of a space `X` over `B` in the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation`: a singular simplex `σ` has the
coefficient `1` at the map `SymplecticGeometry.MFSet.simplexOverHom X φ`, where `φ` is `σ` read on
the standard simplex through `SymplecticGeometry.MFSet.simplicialGenerator`. -/
def simplexOverCoord (X : Over (TopCat.of B)) (n : ℕ) :
    ((singularChains R).obj X.left).X n →ₗ[R]
      ((Σ f : C(PLCell.simplex.{u} n, B), (Over.mk (TopCat.ofHom f) ⟶ X)) →₀ R) :=
  chainsDesc fun σ => Finsupp.single ⟨_, simplexOverHom X (n := n) (simplicialGenerator σ).val⟩ 1

/-- `SymplecticGeometry.MFSet.simplexOverCoord` on the chain of a singular simplex `σ` with
coefficient `a`. -/
@[simp]
theorem simplexOverCoord_simplexChain (X : Over (TopCat.of B)) {n : ℕ}
    (σ : (TopCat.toSSet.obj X.left) _⦋n⦌) (a : R) :
    simplexOverCoord R X n (simplexChain σ a) =
      Finsupp.single ⟨_, simplexOverHom X (n := n) (simplicialGenerator σ).val⟩ a := by
  rw [simplexOverCoord, chainsDesc_simplexChain, Finsupp.smul_single, smul_eq_mul, mul_one]

-- Exposed, as Tau Ceti's `TauCeti.singularModelPresentation` is, so that its models reduce to
-- the standard simplices in the statement of `simplexOverModelPresentation_gen`.
variable (R B) in
/-- **The singular chains of the spaces over `B` are free on the standard simplices over `B`.**
In degree `n`, the models are the standard simplex `PLCell.simplex n` over `B` through each map
`f : C(PLCell.simplex n, B)`, each with the generator
`SymplecticGeometry.MFSet.identitySimplex`, and the coefficients are
`SymplecticGeometry.MFSet.simplexOverCoord`. -/
@[expose] def simplexOverModelPresentation :
    MultiModelPresentation (Over.forget (TopCat.of B) ⋙ singularChains R)
      (fun n => C(PLCell.simplex.{u} n, B)) where
  model n f := Over.mk (TopCat.ofHom f)
  gen n _ := simplexChain (identitySimplex n) 1
  coord := simplexOverCoord R
  coord_map {X Y} f n x := by
    have := singularChains_linearMap_ext
      (L := simplexOverCoord R Y n ∘ₗ (((singularChains R).map f.left).f n).hom)
      (L' := Finsupp.lmapDomain R R (fun p : Σ g : C(PLCell.simplex.{u} n, B),
        (Over.mk (TopCat.ofHom g) ⟶ X) => (⟨p.1, p.2 ≫ f⟩ : Σ g : C(PLCell.simplex.{u} n, B),
          (Over.mk (TopCat.ofHom g) ⟶ Y))) ∘ₗ simplexOverCoord R X n) fun σ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, singularChains_map_f_simplexChain,
          simplexOverCoord_simplexChain, simplexOverCoord_simplexChain, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, simplexOverHom_comp, simplicialGenerator_val_toSSet_map]
    exact LinearMap.congr_fun this x
  sum_coord X n x := by
    have := singularChains_linearMap_ext
      (L := Finsupp.linearCombination R (fun p : Σ g : C(PLCell.simplex.{u} n, B),
        (Over.mk (TopCat.ofHom g) ⟶ X) =>
          ((singularChains R).map p.2.left).f n (simplexChain (identitySimplex n) 1)) ∘ₗ
        simplexOverCoord R X n) (L' := LinearMap.id) fun σ => by
      rw [LinearMap.comp_apply, simplexOverCoord_simplexChain, Finsupp.linearCombination_single,
        one_smul, simplexOverHom_left, singularChains_map_f_simplexChain,
        toSSet_map_simplicialGenerator_identitySimplex, LinearMap.id_apply]
    simpa [Finsupp.linearCombination_apply] using LinearMap.congr_fun this x

/-- The model of degree `n` of `SymplecticGeometry.MFSet.simplexOverModelPresentation` at `f` is
the standard simplex over `B` through `f`. -/
@[simp]
theorem simplexOverModelPresentation_model (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    (simplexOverModelPresentation R B).model n f = Over.mk (TopCat.ofHom f) :=
  (rfl)

/-- The generators of `SymplecticGeometry.MFSet.simplexOverModelPresentation` are the identity
singular simplices. -/
theorem simplexOverModelPresentation_gen (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    (simplexOverModelPresentation R B).gen n f = simplexChain (identitySimplex n) 1 :=
  (rfl)

/-- The coefficients of `SymplecticGeometry.MFSet.simplexOverModelPresentation` are given by
`SymplecticGeometry.MFSet.simplexOverCoord`. -/
theorem simplexOverModelPresentation_coord (X : Over (TopCat.of B)) (n : ℕ) :
    (simplexOverModelPresentation R B).coord X n = simplexOverCoord R X n :=
  (rfl)

/-- The coefficients of the chain of a singular simplex `σ` with coefficient `a` in the
presentation `SymplecticGeometry.MFSet.simplexOverModelPresentation`: `a` at the map
`SymplecticGeometry.MFSet.simplexOverHom X φ`, where `φ` is `σ` read on the standard simplex
through `SymplecticGeometry.MFSet.simplicialGenerator`. -/
theorem simplexOverModelPresentation_coord_simplexChain (X : Over (TopCat.of B)) {n : ℕ}
    (σ : (TopCat.toSSet.obj X.left) _⦋n⦌) (a : R) :
    (simplexOverModelPresentation R B).coord X n
        (simplexChain σ a : ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).X n) =
      Finsupp.single (⟨_, simplexOverHom X (n := n) (simplicialGenerator σ).val⟩ :
        Σ f, (simplexOverModelPresentation R B).model n f ⟶ X) a :=
  simplexOverCoord_simplexChain X σ a

/-- The map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation` determined by chains `t f` of the models
sends the chain of a singular simplex `σ` of a space `X` over `B` with coefficient `a` to `a`
times the pushforward along `φ` of `t (X.hom ∘ φ)`, where `φ` is `σ` read on the standard simplex
through `SymplecticGeometry.MFSet.simplicialGenerator`. -/
theorem simplexOverModelPresentation_extend_simplexChain
    {G : Over (TopCat.of B) ⥤ ChainComplex (ModuleCat.{u} R) ℕ} {m n : ℕ}
    (t : ∀ f, (G.obj ((simplexOverModelPresentation R B).model n f)).X m)
    (X : Over (TopCat.of B)) (σ : (TopCat.toSSet.obj X.left) _⦋n⦌) (a : R) :
    (simplexOverModelPresentation R B).extend t X (simplexChain σ a) =
      a • (G.map (simplexOverHom X (simplicialGenerator σ).val)).f m
        (t (X.hom.hom.comp (simplicialGenerator σ).val)) := by
  rw [MultiModelPresentation.extend_apply, simplexOverModelPresentation_coord_simplexChain]
  -- `Finsupp.sum_single_index`, up to the definition of the models of the presentation
  exact Finsupp.sum_single_index (zero_smul R _)

/-- The map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation` determined by chains `t f` of the models
sends the generator of the model of degree `n` at `f` to `t f`. -/
theorem simplexOverModelPresentation_extend_gen
    {G : Over (TopCat.of B) ⥤ ChainComplex (ModuleCat.{u} R) ℕ} {m n : ℕ}
    (t : ∀ f, (G.obj ((simplexOverModelPresentation R B).model n f)).X m)
    (f : C(PLCell.simplex.{u} n, B)) :
    (simplexOverModelPresentation R B).extend t ((simplexOverModelPresentation R B).model n f)
      ((simplexOverModelPresentation R B).gen n f) = t f := by
  refine (simplexOverModelPresentation_extend_simplexChain
    (X := (simplexOverModelPresentation R B).model n f)
    t (identitySimplex n) 1).trans ?_
  rw [one_smul]
  have key : ∀ (φ : C(PLCell.simplex.{u} n, PLCell.simplex.{u} n)) (_ : φ = ContinuousMap.id _),
      (G.map (simplexOverHom ((simplexOverModelPresentation R B).model n f) φ)).f m
        (t (((simplexOverModelPresentation R B).model n f).hom.hom.comp φ)) = t f := by
    rintro _ rfl
    have h : simplexOverHom ((simplexOverModelPresentation R B).model n f)
        (ContinuousMap.id (PLCell.simplex.{u} n)) = 𝟙 _ :=
      -- the underlying map is `TopCat.ofHom (ContinuousMap.id _)`, which is the identity
      Over.OverMorphism.ext (simplexOverHom_left _ _)
    -- the model at `f` is the standard simplex, so `rw` does not see the identity map of `G` here
    rw [h]
    erw [CategoryTheory.Functor.map_id]
    rfl
  exact key _ simplicialGenerator_val_identitySimplex

/-- The map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation` determined by singular chains `t f` of
the models sends the boundary of the generator of the model of degree `n + 1` at `f` to
`∑ i, (-1) ^ i • (dⁱ)_* t (f ∘ dⁱ)`, where `dⁱ = PLCell.simplexFacetIncl i`. -/
theorem simplexOverModelPresentation_extend_d_gen {m n : ℕ}
    (t : ∀ f, ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
      ((simplexOverModelPresentation R B).model n f)).X m)
    (f : C(PLCell.simplex.{u} (n + 1), B)) :
    (simplexOverModelPresentation R B).extend t ((simplexOverModelPresentation R B).model (n + 1) f)
        (((Over.forget (TopCat.of B) ⋙ singularChains R).obj
          ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 1) n
          ((simplexOverModelPresentation R B).gen (n + 1) f)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f m
          (t (f.comp (PLCell.simplexFacetIncl i))) := by
  rw [simplexOverModelPresentation_gen]
  erw [singularChains_d_simplexChain]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplexOverModelPresentation_extend_simplexChain, one_smul]
  simp only [Functor.comp_map, Over.forget_map, simplexOverHom_left]
  -- the model at `f` is the standard simplex over `B` through `f`, read through `Over.forget`
  erw [simplicialGenerator_val_δ, simplicialGenerator_val_identitySimplex]
  exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
    (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f m (t (f.comp g)))
    (ContinuousMap.id_comp _)

variable (R B) in
/-- **The singular chains are acyclic on the standard simplices over `B`**, for the augmentation
`TauCeti.singularAugment`, since the standard simplices are contractible. -/
theorem isAcyclicOnMulti_simplexOverModelPresentation :
    IsAcyclicOnMulti (Over.forget (TopCat.of B) ⋙ singularChains R)
      (simplexOverModelPresentation R B).model (fun X => singularAugment R X.left) where
  exists_d_eq_of_d_eq_zero n _ q z hz :=
    singularChains_exists_d_eq_of_d_eq_zero (TopCat.of (PLCell.simplex.{u} n)) q z hz
  exists_d_eq_of_augment_eq_zero n _ z hz :=
    singularChains_exists_d_eq_of_augment_eq_zero (TopCat.of (PLCell.simplex.{u} n)) z hz

/-! ### The chain map -/

/-- The chains `c f` of the standard simplices, as chains of the models of degree `n` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation`. -/
def simplexFamilyModelChain (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
      ((simplexOverModelPresentation R B).model n f)).X n :=
  c f

/-- `SymplecticGeometry.MFSet.simplexFamilyModelChain` unfolded. -/
theorem simplexFamilyModelChain_def (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    simplexFamilyModelChain c n f = c f :=
  (rfl)

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyChainMap`: the linear map of the
singular `n`-chains of `Z` that sends a singular simplex `σ` to
`SymplecticGeometry.MFSet.simplexFamilyChain` of `σ`, read on the standard simplex through
`SymplecticGeometry.MFSet.simplicialGenerator`
(`SymplecticGeometry.MFSet.simplexFamilyChainsDesc_simplexChain`). It is the map
`TauCeti.AcyclicModels.MultiModelPresentation.extend` of the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation` determined by the chains `c f` on the
models, at `Z` over `B` through `p`. -/
def simplexFamilyChainsDesc (n : ℕ) :
    ((singularChains R).obj Z).X n →ₗ[R] ((singularChains R).obj Z).X n :=
  (simplexOverModelPresentation R B).extend (simplexFamilyModelChain c n)
        (Over.mk (TopCat.ofHom p))

/-- `SymplecticGeometry.MFSet.simplexFamilyChainsDesc` unfolded. -/
theorem simplexFamilyChainsDesc_def (n : ℕ) :
    simplexFamilyChainsDesc c p n =
      (simplexOverModelPresentation R B).extend (simplexFamilyModelChain c n)
        (Over.mk (TopCat.ofHom p)) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.simplexFamilyChainsDesc` on the chain of a singular simplex `σ`
with coefficient `a`. -/
@[simp]
theorem simplexFamilyChainsDesc_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    simplexFamilyChainsDesc c p n (simplexChain σ a) =
      a • simplexFamilyChain c p (n := n) (simplicialGenerator σ).val := by
  rw [simplexFamilyChainsDesc_def, simplexOverModelPresentation_extend_simplexChain,
    Functor.comp_map, Over.forget_map, simplexOverHom_left, simplexFamilyModelChain_def,
    simplexFamilyChain_def]
  simp only [Over.mk_hom, TopCat.hom_ofHom]

include hc in
/-- **`SymplecticGeometry.MFSet.simplexFamilyChainsDesc` commutes with the differentials**, when
`c` satisfies the boundary relation `hc` of singular simplices: by
`TauCeti.AcyclicModels.MultiModelPresentation.d_extend`, it suffices to check this on the
identity simplices of the models, where it is `hc`. -/
theorem d_simplexFamilyChainsDesc {n : ℕ} (x : ((singularChains R).obj Z).X (n + 1)) :
    ((singularChains R).obj Z).d (n + 1) n (simplexFamilyChainsDesc c p (n + 1) x) =
      simplexFamilyChainsDesc c p n (((singularChains R).obj Z).d (n + 1) n x) := by
  -- the boundary relation on the identity simplex of the standard simplex over `B` through `f`
  have key (f : C(PLCell.simplex.{u} (n + 1), B)) :
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n (c f) =
        simplexFamilyChainsDesc c f n
          (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n
            (simplexChain (identitySimplex (n + 1)) 1)) := by
    rw [hc, singularChains_d_simplexChain, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, simplexFamilyChainsDesc_simplexChain, one_smul, simplexFamilyChain_def,
      simplicialGenerator_val_δ, simplicialGenerator_val_identitySimplex]
    exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
      (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f n (c (f.comp g)))
      (ContinuousMap.id_comp _).symm
  rw [simplexFamilyChainsDesc_def, simplexFamilyChainsDesc_def]
  refine ((simplexOverModelPresentation R B).d_extend (simplexFamilyModelChain c (n + 1))
    (Functor.whiskerLeft _ (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫
      (simplexOverModelPresentation R B).extendNatTrans (simplexFamilyModelChain c n))
    (fun f => ?_) (Over.mk (TopCat.ofHom p)) x).trans ?_
  · rw [NatTrans.comp_app, Functor.whiskerLeft_app, HomologicalComplex.dNatTrans_app,
      MultiModelPresentation.extendNatTrans_app, ModuleCat.comp_apply, ModuleCat.ofHom_apply,
      simplexFamilyModelChain_def]
    -- the model of degree `n + 1` at `f` is the standard simplex over `B` through `f`, and its
    -- generator is the identity simplex, by the definition of the presentation
    exact key f
  · rw [NatTrans.comp_app, Functor.whiskerLeft_app, HomologicalComplex.dNatTrans_app,
      MultiModelPresentation.extendNatTrans_app, ModuleCat.comp_apply, ModuleCat.ofHom_apply]
    -- the singular chains of `Z`, read through `Over.forget` at `Z` over `B`
    rfl

/-- **The chain map of a family of chains on the standard simplices over `B`.** For a family `c`
satisfying the boundary relation `hc` of singular simplices and a space `Z` with a map
`p : C(Z, B)`, the chain map of the singular chains of `Z` that sends a singular `n`-simplex `φ`
to the pushforward along `φ` of `c (p ∘ φ)`, where `φ` is read on the standard simplex
`PLCell.simplex n` through `SymplecticGeometry.MFSet.simplicialGenerator`
(`SymplecticGeometry.MFSet.simplexFamilyChainMap_f_simplexChain`). -/
def simplexFamilyChainMap : (singularChains R).obj Z ⟶ (singularChains R).obj Z where
  f n := ModuleCat.ofHom (simplexFamilyChainsDesc c p n)
  comm' := by
    rintro _ n rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun x => d_simplexFamilyChainsDesc c p hc x)

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyChainMap` are
`SymplecticGeometry.MFSet.simplexFamilyChainsDesc`. -/
theorem simplexFamilyChainMap_f (n : ℕ) :
    (simplexFamilyChainMap c p hc).f n = ModuleCat.ofHom (simplexFamilyChainsDesc c p n) :=
  (rfl)

/-- **The chain map of a family of chains on a singular simplex**: it sends the chain of a
singular `n`-simplex `σ` with coefficient `a` to `a` times
`SymplecticGeometry.MFSet.simplexFamilyChain c p φ`, the pushforward along `φ` of `c (p ∘ φ)`,
where `φ` is `σ` read on the standard simplex `PLCell.simplex n` through
`SymplecticGeometry.MFSet.simplicialGenerator`. -/
@[simp]
theorem simplexFamilyChainMap_f_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    (simplexFamilyChainMap c p hc).f n (simplexChain σ a) =
      a • simplexFamilyChain c p (n := n) (simplicialGenerator σ).val := by
  rw [simplexFamilyChainMap_f, ModuleCat.ofHom_apply, simplexFamilyChainsDesc_simplexChain]

/-- **Naturality of the chain map of a family of chains** in the space over `B`: for a map
`g : Z ⟶ Z'` and a map `p' : C(Z', B)` with `p' ∘ g = p`, the chain maps of `p` and of `p'`
commute with the map of singular chains of `g`. -/
@[reassoc]
theorem simplexFamilyChainMap_naturality {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) :
    simplexFamilyChainMap c p hc ≫ (singularChains R).map g =
      (singularChains R).map g ≫ simplexFamilyChainMap c p' hc := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have := (simplexOverModelPresentation R B).extend_map (simplexFamilyModelChain c n)
    (Over.homMk (U := Over.mk (TopCat.ofHom p)) (V := Over.mk (TopCat.ofHom p')) g
      (by simp only [Over.mk_hom, ← h, TopCat.ofHom_comp, TopCat.ofHom_hom])) x
  rw [Functor.comp_map, Over.forget_map] at this
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, simplexFamilyChainMap_f, simplexFamilyChainMap_f, ModuleCat.ofHom_apply,
    ModuleCat.ofHom_apply, simplexFamilyChainsDesc_def, simplexFamilyChainsDesc_def]
  -- the underlying map of `Over.homMk g` is `g`, and `Z` is the source of `TopCat.ofHom p`
  exact this.symm

/-! ### The homotopy to the identity -/

section Homotopy

/-- The chain maps `SymplecticGeometry.MFSet.simplexFamilyChainMap` of the spaces over `B`, as a
natural transformation of the singular chains of the spaces over `B`
(`SymplecticGeometry.MFSet.simplexFamilyChainMap_naturality`). -/
def simplexFamilyNatTrans :
    Over.forget (TopCat.of B) ⋙ singularChains R ⟶
      Over.forget (TopCat.of B) ⋙ singularChains R where
  app X := simplexFamilyChainMap c X.hom.hom hc
  naturality X Y f := (simplexFamilyChainMap_naturality c X.hom.hom hc f.left
    (by rw [← TopCat.hom_comp, Over.w f])).symm

/-- The component of `SymplecticGeometry.MFSet.simplexFamilyNatTrans` at a space `X` over `B` is
the chain map of its structure map. -/
@[simp]
theorem simplexFamilyNatTrans_app (X : Over (TopCat.of B)) :
    (simplexFamilyNatTrans c hc).app X = simplexFamilyChainMap c X.hom.hom hc :=
  (rfl)

/-- The value of the chain map of `c` on the identity singular simplex of the standard simplex,
over `B` through `f`, is `c f`. -/
theorem simplexFamilyChainMap_f_identitySimplex {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    (simplexFamilyChainMap c f hc).f n (simplexChain (identitySimplex n) 1) = c f := by
  rw [simplexFamilyChainMap_f_simplexChain, one_smul, simplexFamilyChain_def,
    simplicialGenerator_val_identitySimplex]
  simp only [TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]
  exact congrArg c (ContinuousMap.comp_id f)

section

variable (hc₀ : ∀ (f : C(PLCell.simplex.{u} 0, B))
  (σ : (TopCat.toSSet.obj (TopCat.of (PLCell.simplex.{u} 0))) _⦋0⦌), c f = simplexChain σ 1)

include hc₀ in
/-- In dimension `0`, the chain map of `c` is the identity, when each `c f` is the singular
`0`-simplex of the point with coefficient `1`. -/
theorem simplexFamilyChainMap_f_zero : (simplexFamilyChainMap c p hc).f 0 = 𝟙 _ := by
  refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
  rw [simplexFamilyChainMap_f, ModuleCat.hom_ofHom, simplexFamilyChainsDesc_simplexChain,
    ModuleCat.hom_id, LinearMap.id_apply, one_smul, simplexFamilyChain_def,
    hc₀ _ (identitySimplex 0), singularChains_map_f_simplexChain,
    toSSet_map_simplicialGenerator_identitySimplex]

include hc₀ in
/-- The chain maps of `c` and the identity have the same augmentation in degree `0`, as the
chain maps of `c` are the identity in degree `0`. -/
private theorem singularAugment_simplexFamilyNatTrans_app_f_zero (X : Over (TopCat.of B))
    (x : ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).X 0) :
    singularAugment R X.left (((simplexFamilyNatTrans c hc).app X).f 0 x) =
      singularAugment R X.left
        ((NatTrans.app (𝟙 (Over.forget (TopCat.of B) ⋙ singularChains R)) X).f 0 x) := by
  rw [simplexFamilyNatTrans_app, simplexFamilyChainMap_f_zero c _ hc hc₀, NatTrans.id_app,
    HomologicalComplex.id_f]
  -- `x` is a chain of `X.left`, written through `Over.forget`
  exact congrArg (singularAugment R X.left) (ModuleCat.id_apply _ x)

include hc₀ in
/-- **The homotopy from the chain map of a family of chains to the identity.** For a family `c`
satisfying the boundary relation `hc` of singular simplices, with `c f` the singular `0`-simplex
of the point with coefficient `1` in dimension `0` (`hc₀`), and a space `Z` with a map
`p : C(Z, B)`, a homotopy from `SymplecticGeometry.MFSet.simplexFamilyChainMap` to the identity of
the singular chains of `Z`: the homotopy of acyclic models
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy` of the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation`, at `Z` over `B`. It sends a singular
simplex `φ` to the pushforward along `φ` of the chain `h (p ∘ φ)` of
`SymplecticGeometry.MFSet.simplexHomotopyGen`
(`SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_simplexChain`), and it is natural in the space
over `B` (`SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_naturality`). -/
def simplexFamilyHomotopy :
    Homotopy (simplexFamilyChainMap c p hc) (𝟙 ((singularChains R).obj Z)) :=
  (simplexOverModelPresentation R B).homotopy (isAcyclicOnMulti_simplexOverModelPresentation R B)
    (simplexFamilyNatTrans c hc) (𝟙 _) (singularAugment_simplexFamilyNatTrans_app_f_zero c hc hc₀)
    (Over.mk (TopCat.ofHom p))

/-- **Naturality of the homotopy** in the space over `B`: for a map `g : Z ⟶ Z'` and a map
`p' : C(Z', B)` with `p' ∘ g = p`, the homotopies of `p` and of `p'` commute with the map of
singular chains of `g`. -/
@[reassoc]
theorem simplexFamilyHomotopy_hom_naturality {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) (i j : ℕ) :
    ((singularChains R).map g).f i ≫ (simplexFamilyHomotopy c p' hc hc₀).hom i j =
      (simplexFamilyHomotopy c p hc hc₀).hom i j ≫ ((singularChains R).map g).f j :=
  (simplexOverModelPresentation R B).homotopy_hom_naturality
    (isAcyclicOnMulti_simplexOverModelPresentation R B) (simplexFamilyNatTrans c hc) (𝟙 _)
    (singularAugment_simplexFamilyNatTrans_app_f_zero c hc hc₀)
    (Over.homMk (U := Over.mk (TopCat.ofHom p)) (V := Over.mk (TopCat.ofHom p')) g
      (by simp only [Over.mk_hom, ← h, TopCat.ofHom_comp, TopCat.ofHom_hom]))
    i j

/-- The chains `h f` of the standard simplices, for a family `c` of chains on the standard
simplices: the value of the homotopy `SymplecticGeometry.MFSet.simplexFamilyHomotopy` of the
standard simplex over `B` through `f` on its identity singular simplex
`SymplecticGeometry.MFSet.identitySimplex`. Their boundaries are given by
`SymplecticGeometry.MFSet.d_simplexHomotopyGen_zero` and
`SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`. -/
def simplexHomotopyGen {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1) :=
  (simplexFamilyHomotopy c f hc hc₀).hom n (n + 1) (simplexChain (identitySimplex n) 1)

/-- `SymplecticGeometry.MFSet.simplexHomotopyGen` unfolded. -/
theorem simplexHomotopyGen_def {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    simplexHomotopyGen c hc hc₀ f =
      (simplexFamilyHomotopy c f hc hc₀).hom n (n + 1) (simplexChain (identitySimplex n) 1) :=
  (rfl)

/-- **The homotopy on a singular simplex**: it sends the chain of a singular `n`-simplex `σ` with
coefficient `a` to `a` times the pushforward along `φ` of the chain `h (p ∘ φ)` of
`SymplecticGeometry.MFSet.simplexHomotopyGen`, where `φ` is `σ` read on the standard simplex
`PLCell.simplex n` through `SymplecticGeometry.MFSet.simplicialGenerator`. -/
@[simp]
theorem simplexFamilyHomotopy_hom_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    (simplexFamilyHomotopy c p hc hc₀).hom n (n + 1) (simplexChain σ a) =
      a • ((singularChains R).map
        (TopCat.ofHom ((simplicialGenerator σ).val : C(PLCell.simplex.{u} n, Z)))).f (n + 1)
          (simplexHomotopyGen c hc hc₀ (n := n) (p.comp (simplicialGenerator σ).val)) := by
  -- the homotopy on the pushforward of the identity simplex along a map `φ`, by naturality
  have key (φ : C(PLCell.simplex.{u} n, Z)) :
      (simplexFamilyHomotopy c p hc hc₀).hom n (n + 1)
        (((singularChains R).map (TopCat.ofHom φ)).f n (simplexChain (identitySimplex n) 1)) =
      ((singularChains R).map (TopCat.ofHom φ)).f (n + 1)
        (simplexHomotopyGen c hc hc₀ (p.comp φ)) := by
    rw [← ModuleCat.comp_apply, simplexFamilyHomotopy_hom_naturality c (p.comp φ) hc hc₀ _
      (by rw [TopCat.hom_ofHom]), ModuleCat.comp_apply, simplexHomotopyGen_def]
  have e : simplexChain σ (1 : R) = ((singularChains R).map
      (TopCat.ofHom ((simplicialGenerator σ).val : C(PLCell.simplex.{u} n, Z)))).f n
        (simplexChain (identitySimplex n) 1) := by
    rw [singularChains_map_f_simplexChain, toSSet_map_simplicialGenerator_identitySimplex]
  rw [simplexChain_eq_smul, map_smul, e]
  exact congrArg (a • ·) (key _)

/-- **The boundary of the chains `h f` in dimension `0`** vanishes. -/
theorem d_simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 0))).d 1 0
        (simplexHomotopyGen c hc hc₀ f) = 0 := by
  have h := (simplexFamilyHomotopy c f hc hc₀).comm_zero_apply (simplexChain (identitySimplex 0) 1)
  rw [simplexFamilyChainMap_f_zero (Z := TopCat.of (PLCell.simplex.{u} 0)) c f hc hc₀,
    HomologicalComplex.id_f, right_eq_add] at h
  rw [simplexHomotopyGen_def]
  exact h

/-- **The boundary of the chains `h f`** in dimension `n + 1`: it is
`c f - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ)`, where `ι` is
`SymplecticGeometry.MFSet.identitySimplex` and `dⁱ = PLCell.simplexFacetIncl i`. -/
theorem d_simplexHomotopyGen_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1)
        (simplexHomotopyGen c hc hc₀ f) =
      c f - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c hc hc₀ (f.comp (PLCell.simplexFacetIncl i))) := by
  have h := (simplexFamilyHomotopy c f hc hc₀).comm_succ_apply n
    (simplexChain (identitySimplex (n + 1)) 1)
  rw [HomologicalComplex.id_f, ModuleCat.id_apply, simplexFamilyChainMap_f_identitySimplex,
    singularChains_d_simplexChain, map_sum, ← simplexHomotopyGen_def] at h
  have hS : ∑ i : Fin (n + 2), (simplexFamilyHomotopy c f hc hc₀).hom n (n + 1)
      ((-1 : ℤ) ^ (i : ℕ) • simplexChain ((TopCat.toSSet.obj (TopCat.of
        (PLCell.simplex.{u} (n + 1)))).δ i (identitySimplex (n + 1))) 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c hc hc₀ (f.comp (PLCell.simplexFacetIncl i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, simplexFamilyHomotopy_hom_simplexChain, one_smul, simplicialGenerator_val_δ,
      simplicialGenerator_val_identitySimplex]
    exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
      (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f (n + 1)
        (simplexHomotopyGen c hc hc₀ (f.comp g))) (ContinuousMap.id_comp _)
  rw [hS] at h
  rw [h, add_sub_cancel_right, add_sub_cancel_left]

end

end Homotopy

end SymplecticGeometry.MFSet
