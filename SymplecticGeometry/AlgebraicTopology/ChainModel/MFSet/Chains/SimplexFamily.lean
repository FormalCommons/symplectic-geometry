/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial

/-!
# The chain map of a family of chains on the standard simplices over a base

Let `B` be a topological space and let `c` assign to every map `f : C(PLCell.simplex n, B)` from
the standard `n`-simplex a singular `n`-chain `c f` of the standard simplex, compatible with the
faces as the singular simplices are:
`d (c f) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ)`, where `dⁱ = PLCell.simplexFacetIncl i` is the
inclusion of the face opposite to the vertex `i`. For a space `Z` over `B`, with structure map
`p : C(Z, B)`, this file builds the chain map `SymplecticGeometry.MFSet.simplexFamilyChainMap` of
the singular chains of `Z` that sends a singular `n`-simplex `φ` to `φ_* c (p ∘ φ)`, the simplex
`φ` being read on `PLCell.simplex n` as `SymplecticGeometry.MFSet.simplicialGenerator` does. It
is natural in the space over `B`.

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

## Main results

* `SymplecticGeometry.MFSet.d_simplexFamilyChain`: the boundary of `φ_* c (p ∘ φ)` is the
  alternating sum of the chains of the faces `φ ∘ dⁱ`.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_f_simplexChain`: the value of the chain map on
  the chain of a singular simplex.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_naturality`: the chain map commutes with the
  chain maps of the maps of spaces over `B`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Simplicial

namespace SymplecticGeometry.MFSet

universe u

variable {R : Type u} [Ring R] {B : Type*} [TopologicalSpace B]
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

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyChainMap`: the linear map of the
singular `n`-chains of `Z` that sends a singular simplex `σ` to
`SymplecticGeometry.MFSet.simplexFamilyChain` of `σ`, read on the standard simplex through
`SymplecticGeometry.MFSet.simplicialGenerator`. -/
def simplexFamilyChainsDesc (n : ℕ) :
    ((singularChains R).obj Z).X n →ₗ[R] ((singularChains R).obj Z).X n :=
  chainsDesc fun σ => simplexFamilyChain c p (n := n) (simplicialGenerator σ).val

/-- `SymplecticGeometry.MFSet.simplexFamilyChainsDesc` on the chain of a singular simplex `σ`
with coefficient `a`. -/
@[simp]
theorem simplexFamilyChainsDesc_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    simplexFamilyChainsDesc c p n (simplexChain σ a) =
      a • simplexFamilyChain c p (n := n) (simplicialGenerator σ).val :=
  chainsDesc_simplexChain _ σ a

include hc in
/-- **`SymplecticGeometry.MFSet.simplexFamilyChainsDesc` commutes with the differentials**, when
`c` satisfies the boundary relation `hc` of singular simplices: the faces of the generator of a
singular simplex `σ` are the generators of the faces `δ i σ` after the face inclusions
(`SymplecticGeometry.MFSet.simplicialGenerator_val_δ`). -/
theorem d_simplexFamilyChainsDesc {n : ℕ} (x : ((singularChains R).obj Z).X (n + 1)) :
    ((singularChains R).obj Z).d (n + 1) n (simplexFamilyChainsDesc c p (n + 1) x) =
      simplexFamilyChainsDesc c p n (((singularChains R).obj Z).d (n + 1) n x) := by
  refine LinearMap.congr_fun (f := (((singularChains R).obj Z).d (n + 1) n).hom ∘ₗ
    simplexFamilyChainsDesc c p (n + 1)) (g := simplexFamilyChainsDesc c p n ∘ₗ
      (((singularChains R).obj Z).d (n + 1) n).hom) (singularChains_linearMap_ext fun σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, simplexFamilyChainsDesc_simplexChain, one_smul,
    d_simplexFamilyChain c p hc, singularChains_d_simplexChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplexFamilyChainsDesc_simplexChain, one_smul, simplicialGenerator_val_δ]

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
singular `n`-simplex `σ` with coefficient `a` to `a` times the pushforward along `φ` of
`c (p ∘ φ)`, where `φ` is `σ` read on the standard simplex `PLCell.simplex n` through
`SymplecticGeometry.MFSet.simplicialGenerator`. -/
@[simp]
theorem simplexFamilyChainMap_f_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    (simplexFamilyChainMap c p hc).f n (simplexChain σ a) =
      a • ((singularChains R).map (TopCat.ofHom (simplicialGenerator σ).val)).f n
        (c (p.comp (simplicialGenerator σ).val)) := by
  rw [simplexFamilyChainMap_f, ModuleCat.ofHom_apply, simplexFamilyChainsDesc_simplexChain,
    simplexFamilyChain_def]

/-- **Naturality of the chain map of a family of chains** in the space over `B`: for a map
`g : Z ⟶ Z'` and a map `p' : C(Z', B)` with `p' ∘ g = p`, the chain maps of `p` and of `p'`
commute with the map of singular chains of `g`. -/
@[reassoc]
theorem simplexFamilyChainMap_naturality {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) :
    simplexFamilyChainMap c p hc ≫ (singularChains R).map g =
      (singularChains R).map g ≫ simplexFamilyChainMap c p' hc := by
  refine HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, simplexFamilyChainMap_f, simplexFamilyChainMap_f,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, simplexFamilyChainsDesc_simplexChain,
    singularChains_map_f_simplexChain, simplexFamilyChainsDesc_simplexChain, one_smul, one_smul,
    simplicialGenerator_val_toSSet_map, simplexFamilyChain_comp c p g h]

end SymplecticGeometry.MFSet
