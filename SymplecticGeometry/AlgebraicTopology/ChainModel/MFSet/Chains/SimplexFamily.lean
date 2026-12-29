/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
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
is natural in the space over `B`.

If moreover `c f` is the singular `0`-simplex of the point with coefficient `1` in dimension `0`,
the chain map is homotopic to the identity (`SymplecticGeometry.MFSet.simplexFamilyHomotopy`),
naturally in the space over `B`. The homotopy sends `φ` to `φ_* h (p ∘ φ)`, for chains `h f` of
the standard simplices in one degree higher (`SymplecticGeometry.MFSet.simplexHomotopyGen`),
chosen by induction on the dimension with
`d (h f) = c f - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ)`, where `ι` is the identity simplex
(`SymplecticGeometry.MFSet.identitySimplex`), and `h f = 0` in dimension `0`. The right side is
a cycle by the relations of `c`, and so a boundary, since the standard simplex is contractible
(Tau Ceti's `singularChains_exists_d_eq_of_d_eq_zero`). This is the method of acyclic models
[EilenbergMacLane1953]: the induction follows the proof of Tau Ceti's
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy`, in
`TauCeti/Algebra/Homology/AcyclicModels.lean`, with the models `PLCell.simplex n` over `B`
through each `f`, and the identity as the second chain map. That theorem itself does not apply as
it stands, since the chain map is natural only in the spaces over `B`, and since its chosen
chains are internal to its proof, while the components on singular simplices are wanted here.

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
* `SymplecticGeometry.MFSet.simplexHomotopyGen`: the chains `h f` of the standard simplices.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy`: the homotopy from the chain map to the
  identity, with the components `SymplecticGeometry.MFSet.simplexFamilyHomotopyDesc`.

## Main results

* `SymplecticGeometry.MFSet.d_simplexFamilyChain`: the boundary of `φ_* c (p ∘ φ)` is the
  alternating sum of the chains of the faces `φ ∘ dⁱ`.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_f_simplexChain`: the value of the chain map on
  the chain of a singular simplex.
* `SymplecticGeometry.MFSet.simplexFamilyChainMap_naturality`: the chain map commutes with the
  chain maps of the maps of spaces over `B`.
* `SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`: the boundary of the chains `h f`.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_simplexChain`: the value of the homotopy
  on the chain of a singular simplex.
* `SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_naturality`: the homotopy commutes with
  the chain maps of the maps of spaces over `B`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953]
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
  refine HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, simplexFamilyChainMap_f, simplexFamilyChainMap_f,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, simplexFamilyChainsDesc_simplexChain,
    singularChains_map_f_simplexChain, simplexFamilyChainsDesc_simplexChain, one_smul, one_smul,
    simplicialGenerator_val_toSSet_map, simplexFamilyChain_comp c p g h]

/-! ### The homotopy to the identity -/

section Homotopy

variable (n : ℕ) in
/-- The **identity singular simplex** of the standard `n`-simplex: the singular `n`-simplex of
`PLCell.simplex n` whose generator `SymplecticGeometry.MFSet.simplicialGenerator` is the identity
map (`SymplecticGeometry.MFSet.simplicialGenerator_val_identitySimplex`). -/
def identitySimplex : (TopCat.toSSet.obj (TopCat.of (PLCell.simplex.{u} n))) _⦋n⦌ :=
  ((TopCat.of (PLCell.simplex.{u} n)).toSSetObjEquiv _).symm
    (PLCell.simplexHomeomorphStdSimplex n).symm.toContinuousMap

/-- The generator of the identity singular simplex of the standard simplex is the identity. -/
theorem simplicialGenerator_val_identitySimplex {n : ℕ} :
    ((simplicialGenerator (identitySimplex n)).val : C(PLCell.simplex.{u} n, _)) =
      ContinuousMap.id (PLCell.simplex.{u} n) := by
  refine ContinuousMap.ext fun x => ?_
  simp only [simplicialGenerator, identitySimplex, ContinuousMap.comp_apply,
    Equiv.apply_symm_apply]
  exact ((PLCell.simplexHomeomorphStdSimplex n).symm_apply_apply x).trans
    (ContinuousMap.id_apply x).symm

/-- The image of the identity singular simplex of the standard simplex under the generator of a
singular simplex `σ` is `σ`. -/
theorem toSSet_map_simplicialGenerator_identitySimplex {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (simplicialGenerator σ).val)).app _ (identitySimplex n) =
      σ := by
  refine (simplicialGeneratorEquiv Z n).symm.injective ?_
  rw [simplicialGeneratorEquiv_symm_apply, simplicialGeneratorEquiv_symm_apply]
  have h := simplicialGenerator_val_toSSet_map (TopCat.ofHom (simplicialGenerator σ).val)
    (identitySimplex n)
  rw [simplicialGenerator_val_identitySimplex] at h
  refine CellMapFamily.generator_ext rfl fun x => ?_
  exact (DFunLike.congr_fun (h.trans (ContinuousMap.comp_id _)) x).trans (by simp)

/-- The chains `h f` of the standard simplices, for a family `c` of chains on the standard
simplices: `h f = 0` in dimension `0`, and in dimension `n + 1` a chain whose boundary is
`c f - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ)`, where `ι` is
`SymplecticGeometry.MFSet.identitySimplex` and `dⁱ = PLCell.simplexFacetIncl i`, chosen when it
exists (`SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`). -/
def simplexHomotopyGen (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1) :=
  -- `Nat.rec` rather than pattern matching: the notation of `open scoped Simplicial` takes over
  -- the alternatives of a match.
  Nat.rec (motive := fun n => C(PLCell.simplex.{u} n, B) →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
    (fun _ => 0)
    (fun n h f => Function.invFun
      (fun b => ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2)
        (n + 1) b)
      (c f - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (h (f.comp (PLCell.simplexFacetIncl i)))))
    n f

/-- `SymplecticGeometry.MFSet.simplexHomotopyGen` vanishes in dimension `0`. -/
@[simp]
theorem simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) :
    simplexHomotopyGen (R := R) c 0 f = 0 :=
  (rfl)

/-- `SymplecticGeometry.MFSet.simplexHomotopyGen` in dimension `n + 1`: a chain whose boundary
is the given chain when there is one. -/
theorem simplexHomotopyGen_succ (n : ℕ) (f : C(PLCell.simplex.{u} (n + 1), B)) :
    simplexHomotopyGen (R := R) c (n + 1) f = Function.invFun
      (fun b => ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2)
        (n + 1) b)
      (c f - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c n (f.comp (PLCell.simplexFacetIncl i)))) :=
  (rfl)

/-- The pushforward along a map `φ` from the standard `n`-simplex to `Z` of the chain
`h (p ∘ φ)` of `SymplecticGeometry.MFSet.simplexHomotopyGen`: the value of the homotopy
`SymplecticGeometry.MFSet.simplexFamilyHomotopy` on the singular simplex `φ`. -/
def simplexFamilyHomotopyChain {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) :
    ((singularChains R).obj Z).X (n + 1) :=
  ((singularChains R).map (TopCat.ofHom φ)).f (n + 1) (simplexHomotopyGen c n (p.comp φ))

/-- `SymplecticGeometry.MFSet.simplexFamilyHomotopyChain` unfolded. -/
theorem simplexFamilyHomotopyChain_def {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) :
    simplexFamilyHomotopyChain (R := R) c p φ =
      ((singularChains R).map (TopCat.ofHom φ)).f (n + 1) (simplexHomotopyGen c n (p.comp φ)) :=
  (rfl)

/-- The components of the homotopy `SymplecticGeometry.MFSet.simplexFamilyHomotopy`: the linear
map from the singular `n`-chains of `Z` to the singular `(n + 1)`-chains that sends a singular
simplex `σ` to `SymplecticGeometry.MFSet.simplexFamilyHomotopyChain` of `σ`, read on the standard
simplex through `SymplecticGeometry.MFSet.simplicialGenerator`. -/
def simplexFamilyHomotopyDesc (n : ℕ) :
    ((singularChains R).obj Z).X n →ₗ[R] ((singularChains R).obj Z).X (n + 1) :=
  chainsDesc fun σ => simplexFamilyHomotopyChain c p (n := n) (simplicialGenerator σ).val

/-- `SymplecticGeometry.MFSet.simplexFamilyHomotopyDesc` on the chain of a singular simplex `σ`
with coefficient `a`. -/
@[simp]
theorem simplexFamilyHomotopyDesc_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    simplexFamilyHomotopyDesc c p n (simplexChain σ a) =
      a • simplexFamilyHomotopyChain c p (n := n) (simplicialGenerator σ).val :=
  chainsDesc_simplexChain _ σ a

/-- `SymplecticGeometry.MFSet.simplexFamilyHomotopyDesc` on the boundary of a singular simplex
`σ`: the alternating sum of the chains of the faces `φ ∘ dⁱ` of its generator `φ`. -/
theorem simplexFamilyHomotopyDesc_d_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n + 1⦌) :
    simplexFamilyHomotopyDesc c p n (((singularChains R).obj Z).d (n + 1) n (simplexChain σ 1)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexFamilyHomotopyChain c p
        (((simplicialGenerator σ).val : C(PLCell.simplex.{u} (n + 1), Z)).comp
          (PLCell.simplexFacetIncl i)) := by
  rw [singularChains_d_simplexChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplexFamilyHomotopyDesc_simplexChain, one_smul, simplicialGenerator_val_δ]

/-- The value of the chain map of `c` on the identity singular simplex of the standard simplex,
over `B` through `f`, is `c f`. -/
theorem simplexFamilyChainMap_f_identitySimplex {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    (simplexFamilyChainMap c f hc).f n (simplexChain (identitySimplex n) 1) = c f := by
  rw [simplexFamilyChainMap_f_simplexChain, one_smul, simplexFamilyChain_def,
    simplicialGenerator_val_identitySimplex]
  simp only [TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]
  exact congrArg c (ContinuousMap.comp_id f)

/-- The homotopy components on the boundary of the identity singular simplex of the standard
simplex, over `B` through `f`: the alternating sum of the pushforwards along the face inclusions
`dⁱ = PLCell.simplexFacetIncl i` of the chains `h (f ∘ dⁱ)`. -/
theorem simplexFamilyHomotopyDesc_d_identitySimplex {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) :
    simplexFamilyHomotopyDesc c f n
        (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n
          (simplexChain (identitySimplex (n + 1)) 1)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c n (f.comp (PLCell.simplexFacetIncl i))) := by
  rw [simplexFamilyHomotopyDesc_d_simplexChain]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexFamilyHomotopyChain_def, simplicialGenerator_val_identitySimplex]
  exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
    (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f (n + 1)
      (simplexHomotopyGen c n (f.comp g))) (ContinuousMap.id_comp _)

/-- The homotopy components vanish in degree `0`. -/
theorem simplexFamilyHomotopyDesc_zero : simplexFamilyHomotopyDesc (R := R) c p 0 = 0 :=
  singularChains_linearMap_ext fun σ => by
    rw [simplexFamilyHomotopyDesc_simplexChain, simplexFamilyHomotopyChain_def,
      simplexHomotopyGen_zero, map_zero, smul_zero, LinearMap.zero_apply]

/-- **The chain `h` of `φ ∘ g` is the pushforward along `g` of the chain `h` of `φ`**, for a map
`g : Z ⟶ Z'` and a map `p' : C(Z', B)` with `p' ∘ g = p`. -/
theorem simplexFamilyHomotopyChain_comp {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) {n : ℕ} (φ : C(PLCell.simplex.{u} n, Z)) :
    simplexFamilyHomotopyChain (R := R) c p' (g.hom.comp φ) =
      ((singularChains R).map g).f (n + 1) (simplexFamilyHomotopyChain c p φ) := by
  rw [simplexFamilyHomotopyChain_def, simplexFamilyHomotopyChain_def, ← ContinuousMap.comp_assoc,
    h, TopCat.ofHom_comp, TopCat.ofHom_hom, Functor.map_comp, HomologicalComplex.comp_f,
    ModuleCat.comp_apply]

/-- The homotopy relation in degree `n + 1`, given the boundaries of the chains
`SymplecticGeometry.MFSet.simplexHomotopyGen` in dimension `n + 1`. -/
private theorem d_simplexFamilyHomotopyDesc_succ_of {n : ℕ}
    (hgen : ∀ g : C(PLCell.simplex.{u} (n + 1), B),
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1)
        (simplexHomotopyGen c (n + 1) g) =
      c g - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c n (g.comp (PLCell.simplexFacetIncl i))))
    (x : ((singularChains R).obj Z).X (n + 1)) :
    ((singularChains R).obj Z).d (n + 2) (n + 1) (simplexFamilyHomotopyDesc c p (n + 1) x) =
      (simplexFamilyChainMap c p hc).f (n + 1) x - x -
        simplexFamilyHomotopyDesc c p n (((singularChains R).obj Z).d (n + 1) n x) := by
  refine LinearMap.congr_fun (f := (((singularChains R).obj Z).d (n + 2) (n + 1)).hom ∘ₗ
    simplexFamilyHomotopyDesc c p (n + 1))
    (g := ((simplexFamilyChainMap c p hc).f (n + 1)).hom - LinearMap.id -
      simplexFamilyHomotopyDesc c p n ∘ₗ (((singularChains R).obj Z).d (n + 1) n).hom)
    (singularChains_linearMap_ext fun σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, simplexFamilyHomotopyDesc_simplexChain, one_smul,
    simplexFamilyHomotopyChain_def, HomologicalComplex.Hom.comm_apply, hgen, map_sub, map_sub,
    map_sum, simplexFamilyHomotopyDesc_d_simplexChain, simplexFamilyChainMap_f,
    ModuleCat.hom_ofHom, simplexFamilyChainsDesc_simplexChain, one_smul, simplexFamilyChain_def,
    singularChains_map_f_simplexChain, toSSet_map_simplicialGenerator_identitySimplex]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    ← TopCat.ofHom_comp, simplexFamilyHomotopyChain_def, ContinuousMap.comp_assoc]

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

include hc hc₀ in
/-- **The boundary of the chains `h f`**: in dimension `n + 1`, the boundary of
`SymplecticGeometry.MFSet.simplexHomotopyGen` is `c f - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ)`,
where `ι` is `SymplecticGeometry.MFSet.identitySimplex` and `dⁱ = PLCell.simplexFacetIncl i`.
The right side is a cycle, by the relations `hc` and `hc₀` of `c`, hence a boundary, since the
standard simplex is contractible. -/
theorem d_simplexHomotopyGen_succ (n : ℕ) (f : C(PLCell.simplex.{u} (n + 1), B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1)
        (simplexHomotopyGen c (n + 1) f) =
      c f - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
          (simplexHomotopyGen c n (f.comp (PLCell.simplexFacetIncl i))) := by
  induction n with
  | zero =>
    rw [simplexHomotopyGen_succ]
    refine Function.invFun_eq (singularChains_exists_d_eq_of_d_eq_zero _ 0 _ ?_)
    simp only [simplexHomotopyGen_zero, map_zero, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [map_sub, ← simplexFamilyChainMap_f_identitySimplex c hc f,
      HomologicalComplex.Hom.comm_apply,
      simplexFamilyChainMap_f_zero (Z := TopCat.of (PLCell.simplex.{u} 1)) c f hc hc₀,
      ModuleCat.id_apply, sub_self]
  | succ n ih =>
    rw [simplexHomotopyGen_succ]
    refine Function.invFun_eq (singularChains_exists_d_eq_of_d_eq_zero _ (n + 1) _ ?_)
    rw [← simplexFamilyHomotopyDesc_d_identitySimplex, map_sub, map_sub,
      d_simplexFamilyHomotopyDesc_succ_of (Z := TopCat.of (PLCell.simplex.{u} (n + 2))) c f hc ih,
      ← simplexFamilyChainMap_f_identitySimplex c hc f, HomologicalComplex.Hom.comm_apply,
      HomologicalComplex.d_comp_d_apply, map_zero, sub_zero, sub_self]

include hc₀ in
/-- **The homotopy relation in positive degrees**: the boundary of the homotopy component of a
singular `(n + 1)`-chain `x` is `F x - x - H (∂ x)`, where `F` is the chain map of `c` and `H`
the homotopy component in degree `n`. -/
theorem d_simplexFamilyHomotopyDesc_succ {n : ℕ} (x : ((singularChains R).obj Z).X (n + 1)) :
    ((singularChains R).obj Z).d (n + 2) (n + 1) (simplexFamilyHomotopyDesc c p (n + 1) x) =
      (simplexFamilyChainMap c p hc).f (n + 1) x - x -
        simplexFamilyHomotopyDesc c p n (((singularChains R).obj Z).d (n + 1) n x) :=
  d_simplexFamilyHomotopyDesc_succ_of c p hc (d_simplexHomotopyGen_succ c hc hc₀ n) x

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyHomotopy`: from degree `i` to degree
`j`, `SymplecticGeometry.MFSet.simplexFamilyHomotopyDesc` when `j = i + 1`, and zero otherwise. -/
private def simplexFamilyHomotopyHom (i j : ℕ) :
    ((singularChains R).obj Z).X i ⟶ ((singularChains R).obj Z).X j :=
  if h : i + 1 = j then
    ModuleCat.ofHom (simplexFamilyHomotopyDesc c p i) ≫ eqToHom (by rw [h])
  else 0

private theorem simplexFamilyHomotopyHom_succ (i : ℕ) :
    simplexFamilyHomotopyHom (R := R) c p i (i + 1) =
      ModuleCat.ofHom (simplexFamilyHomotopyDesc c p i) := by
  simp only [simplexFamilyHomotopyHom, ↓reduceDIte, eqToHom_refl]
  exact Category.comp_id _

/-- **The homotopy from the chain map of a family of chains to the identity.** For a family `c`
satisfying the boundary relation `hc` of singular simplices, with `c f` the singular `0`-simplex
of the point with coefficient `1` in dimension `0` (`hc₀`), and a space `Z` with a map
`p : C(Z, B)`, a homotopy from `SymplecticGeometry.MFSet.simplexFamilyChainMap` to the identity of
the singular chains of `Z`. It sends a singular simplex `φ` to the pushforward along `φ` of the
chain `h (p ∘ φ)` of `SymplecticGeometry.MFSet.simplexHomotopyGen`
(`SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_simplexChain`), and it is natural in the space
over `B` (`SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_naturality`). -/
def simplexFamilyHomotopy :
    Homotopy (simplexFamilyChainMap c p hc) (𝟙 ((singularChains R).obj Z)) where
  hom := simplexFamilyHomotopyHom c p
  zero i j hij := dite_eq_right (by simpa [ComplexShape.down_Rel] using hij)
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
        simplexFamilyHomotopyHom_succ, zero_add, simplexFamilyHomotopyDesc_zero,
        simplexFamilyChainMap_f_zero c p hc hc₀, HomologicalComplex.id_f, ModuleCat.ofHom_zero,
        Limits.zero_comp, zero_add]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        simplexFamilyHomotopyHom_succ, simplexFamilyHomotopyHom_succ]
      ext x
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
        HomologicalComplex.id_f, ModuleCat.id_apply]
      rw [d_simplexFamilyHomotopyDesc_succ c p hc hc₀]
      abel

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyHomotopy` from degree `n` to degree
`n + 1` are `SymplecticGeometry.MFSet.simplexFamilyHomotopyDesc`. -/
theorem simplexFamilyHomotopy_hom_succ (n : ℕ) :
    (simplexFamilyHomotopy c p hc hc₀).hom n (n + 1) =
      ModuleCat.ofHom (simplexFamilyHomotopyDesc c p n) :=
  simplexFamilyHomotopyHom_succ c p n

/-- The components of `SymplecticGeometry.MFSet.simplexFamilyHomotopy` vanish off the shape of
the complexes. -/
theorem simplexFamilyHomotopy_hom_eq_zero {i j : ℕ} (h : i + 1 ≠ j) :
    (simplexFamilyHomotopy c p hc hc₀).hom i j = 0 :=
  dite_eq_right h

/-- **The homotopy on a singular simplex**: it sends the chain of a singular `n`-simplex `σ` with
coefficient `a` to `a` times `SymplecticGeometry.MFSet.simplexFamilyHomotopyChain c p φ`, the
pushforward along `φ` of the chain `h (p ∘ φ)` of `SymplecticGeometry.MFSet.simplexHomotopyGen`,
where `φ` is `σ` read on the standard simplex `PLCell.simplex n` through
`SymplecticGeometry.MFSet.simplicialGenerator`. -/
theorem simplexFamilyHomotopy_hom_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj Z) _⦋n⦌) (a : R) :
    (simplexFamilyHomotopy c p hc hc₀).hom n (n + 1) (simplexChain σ a) =
      a • simplexFamilyHomotopyChain c p (n := n) (simplicialGenerator σ).val := by
  rw [simplexFamilyHomotopy_hom_succ, ModuleCat.ofHom_apply,
    simplexFamilyHomotopyDesc_simplexChain]

/-- **Naturality of the homotopy** in the space over `B`: for a map `g : Z ⟶ Z'` and a map
`p' : C(Z', B)` with `p' ∘ g = p`, the homotopies of `p` and of `p'` commute with the map of
singular chains of `g`. -/
theorem simplexFamilyHomotopy_hom_naturality {Z' : TopCat.{u}} (g : Z ⟶ Z') {p' : C(Z', B)}
    (h : p'.comp g.hom = p) (i j : ℕ) :
    ((singularChains R).map g).f i ≫ (simplexFamilyHomotopy c p' hc hc₀).hom i j =
      (simplexFamilyHomotopy c p hc hc₀).hom i j ≫ ((singularChains R).map g).f j := by
  by_cases hij : i + 1 = j
  · subst hij
    refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      simplexFamilyHomotopy_hom_succ, simplexFamilyHomotopy_hom_succ, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, singularChains_map_f_simplexChain,
      simplexFamilyHomotopyDesc_simplexChain, simplexFamilyHomotopyDesc_simplexChain, one_smul,
      one_smul, simplicialGenerator_val_toSSet_map, simplexFamilyHomotopyChain_comp c p g h]
  · rw [simplexFamilyHomotopy_hom_eq_zero c p' hc hc₀ hij,
      simplexFamilyHomotopy_hom_eq_zero c p hc hc₀ hij, Limits.comp_zero, Limits.zero_comp]

end

end Homotopy

end SymplecticGeometry.MFSet
