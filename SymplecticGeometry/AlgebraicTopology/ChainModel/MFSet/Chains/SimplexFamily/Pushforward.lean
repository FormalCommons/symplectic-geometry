/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplexFamily.Generator
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Desc
public import TauCeti.Algebra.Homology.Homotopy

/-!
# Pushforwards of chains on the generators of a family over the singular MF-set

Let `F` be a family over the MF-set `SymplecticGeometry.MFSet.singular B` of singular simplices
of a space `B`, `Y` a space and `k : F ⟶ (singular B).cellMapFamily Y` a morphism of families: it
assigns to every generator `g = (f, x)` of degree `n` of the chains of `F` a map
`k_g = k.app _ x` from the standard simplex `PLCell.simplex n` to `Y`. Given singular chains
`c f x` of `PLCell.simplex n` on these generators, this file builds the map of chains of `F` to
the singular chains of `Y` that sends `r` times a generator, with the standard orientation, to
`r • (k_g)_* c f x` (`SymplecticGeometry.MFSet.Family.singularPushforwardDesc`).

When the chains `c f x` are of degree `n` and satisfy the face relation of the generators
`d (c f x) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ) x|ᵢ`, as in
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen`, these maps form a chain map
(`SymplecticGeometry.MFSet.Family.singularPushforwardChainMap`): the differential of a generator
is the alternating sum of the generators of its faces
(`SymplecticGeometry.MFSet.chains_d_chainsLof_singular`), and the map of a face is `k_g ∘ dⁱ`
(`SymplecticGeometry.MFSet.Family.Hom.app_singularFacet` and
`SymplecticGeometry.MFSet.Family.singularFacet_cellMapFamily`). The identity simplices satisfy
the face relation (`SymplecticGeometry.MFSet.singularChains_d_identitySimplex`) and give the chain
map `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap`, which sends a generator
to the pushforward along `k_g` of the identity simplex.

When moreover `c f x` is the identity simplex in degree `0`, the pushforwards of the chains
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen c f x` along the maps `k_g` form a homotopy
from the first chain map to the second
(`SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy`). In degree `0` the homotopy
condition holds because `c f x` is the identity simplex there and
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen_zero` makes the chain `0`; in higher degrees
it is the boundary formula `SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_succ`. This is
the homotopy of the method of acyclic models [EilenbergMacLane1953Acyclic], read on the
generators of `F`, as in the proof of Lemma 8.7.10 of [Pardon2016]. The map in each degree follows
`SymplecticGeometry.CircleMFSet.fibreFillingPushforward`, and the homotopy is built by Tau Ceti's
`Homotopy.mkChainComplex`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.singularPushforwardDesc`: the map of chains
  `g ↦ (k_g)_* c g` in one degree.
* `SymplecticGeometry.MFSet.Family.singularPushforwardChainMap`: the chain map of chains `c`
  that satisfy the face relation.
* `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap`: the chain map of the
  identity simplices.
* `SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy`: the homotopy from the first to
  the second.

## Main results

* `SymplecticGeometry.MFSet.Family.singularPushforwardChainMap_f_chainsLof`,
  `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap_f_chainsLof`: the values of
  the chain maps on a generator.
* `SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy_hom_chainsLof`: the value of the
  homotopy on a generator.

## References

* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace SymplecticGeometry.MFSet.Family

universe u

variable {R : Type u} [CommRing R] {B : Type u} [TopologicalSpace B]
  {F : Family.{u, u} (singular B)} {Y : Type u} [TopologicalSpace Y]
  (k : F ⟶ (singular B).cellMapFamily Y)

/-- **The pushforwards of chains on the generators.** For a morphism of families
`k : F ⟶ (singular B).cellMapFamily Y`, a map of degrees `e` and singular `e n`-chains `c f x`
of the standard simplex on the generators `(f, x)` of degree `n` of `F`: the map from the chains
of degree `n` of `F` to the singular `e n`-chains of `Y` that sends `r ⊗ z` in the summand of a
generator `g = (f, x)` to `z` read against the standard orientation, times `r` times the
pushforward of `c f x` along `k_g = k.app _ x`, transported from the degree of the index of `g`
to `e n` (`SymplecticGeometry.MFSet.Family.singularPushforwardDesc_chainsLof_tmul`). -/
def singularPushforwardDesc (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) (n : ℕ) :
    (F.chains R).X n ⟶ ((singularChains R).obj (TopCat.of Y)).X (e n) :=
  chainsDesc R
    (fun g => ((PLCell.stdSimplexOrientationEquiv
      (⊤ : (PLCell.simplex.{u} g.idx.1.down).Idx)).symm.toLinearMap :
      ((singular B).cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ))
    fun g => (((singularChains R).obj (TopCat.of Y)).XIsoOfEq
          (congrArg e (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
      ((((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} g.idx.1.down))
        (TopCat.ofHom (k.app _ g.val))).f (e g.idx.1.down)).hom (c g.idx.2 g.val))

/-- `SymplecticGeometry.MFSet.Family.singularPushforwardDesc` unfolded. -/
theorem singularPushforwardDesc_def (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) (n : ℕ) :
    singularPushforwardDesc k e c n =
      chainsDesc R
        (fun g => ((PLCell.stdSimplexOrientationEquiv
          (⊤ : (PLCell.simplex.{u} g.idx.1.down).Idx)).symm.toLinearMap :
          ((singular B).cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ))
        fun g => (((singularChains R).obj (TopCat.of Y)).XIsoOfEq
              (congrArg e (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
          ((((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} g.idx.1.down))
            (TopCat.ofHom (k.app _ g.val))).f (e g.idx.1.down)).hom (c g.idx.2 g.val)) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.singularPushforwardDesc` sends `r ⊗ z` in the summand of a
generator `g = (f, x)` to `z` read against the standard orientation, times `r` times the
pushforward of `c f x` along `k.app _ x`, transported from the degree of the index of `g`. -/
theorem singularPushforwardDesc_chainsLof_tmul (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) {n : ℕ}
    (g : F.Generator n) (r : R) (z : ((singular B).cell g.idx).orientation ⊤) :
    (singularPushforwardDesc k e c n).hom (chainsLof R g (r ⊗ₜ z)) =
      ((PLCell.stdSimplexOrientationEquiv
          (⊤ : (PLCell.simplex.{u} g.idx.1.down).Idx)).symm z : ℤ) • r •
        (((singularChains R).obj (TopCat.of Y)).XIsoOfEq
            (congrArg e (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
          ((((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} g.idx.1.down))
            (TopCat.ofHom (k.app _ g.val))).f (e g.idx.1.down)).hom (c g.idx.2 g.val)) := by
  rw [singularPushforwardDesc_def, chainsDesc_chainsLof_tmul, LinearEquiv.coe_toLinearMap]

/-- **The value of `SymplecticGeometry.MFSet.Family.singularPushforwardDesc` on a generator.** It
sends `r` times the generator `(f, x)` of degree `n`, with the standard orientation, to
`r • (k_g)_* c f x`, where `k_g = k.app _ x`. -/
@[simp]
theorem singularPushforwardDesc_chainsLof (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) {n : ℕ}
    (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    (dsimp% (singularPushforwardDesc k e c n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f (e n)).hom (c f x) := by
  rw [singularPushforwardDesc_chainsLof_tmul,
    PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply]

-- `simp` uses the lemma above. Its left side is stated with `dsimp%`: `simp` reduces the domain
-- `(F.chains R).X n` of the morphism before it looks for lemmas. The lemmas below are stated the
-- same way.
example (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) {n : ℕ}
    (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    (singularPushforwardDesc k e c n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f (e n)).hom (c f x) := by
  simp only [singularPushforwardDesc_chainsLof]

/-- **`SymplecticGeometry.MFSet.Family.singularPushforwardDesc` on the differential of a
generator.** It sends the differential of `r` times the generator `(f, x)` of degree `n + 1`, with
the standard orientation, to `r` times the pushforward along `k_g = k.app _ x` of the alternating
sum `∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ) x|ᵢ`, where `dⁱ = PLCell.simplexFacetIncl i` and
`x|ᵢ = F.singularFacet f x i`. -/
theorem singularPushforwardDesc_chains_d_chainsLof (e : ℕ → ℕ)
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (e n)) {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (r : R) :
    (singularPushforwardDesc k e c n).hom (((F.chains R).d (n + 1) n).hom
        (chainsLof R (⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1))
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} (n + 1)))
        (TopCat.ofHom (k.app _ x))).f (e n)).hom
          (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f
              (e n)).hom (c (f.comp (PLCell.simplexFacetIncl i)) (F.singularFacet f x i))) := by
  rw [chains_d_chainsLof_singular, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, singularPushforwardDesc_chainsLof, smul_comm r, Hom.app_singularFacet,
    singularFacet_cellMapFamily, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, ← TopCat.ofHom_comp]


variable (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
  (hc : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (c f x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f n).hom
          (c (f.comp (PLCell.simplexFacetIncl i))
            (F.singularFacet f x i)))
  (hc₀ : ∀ (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩),
    c f x = simplexChain (identitySimplex 0) 1)

/-- **The chain map of pushforwards on the generators.** For a morphism of families
`k : F ⟶ (singular B).cellMapFamily Y` and singular `n`-chains `c f x` of the standard simplex on
the generators `(f, x)` of degree `n` of `F` that satisfy the face relation
`d (c f x) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ) x|ᵢ`: the chain map from the chains of `F` to the
singular chains of `Y` that sends `r` times a generator `g = (f, x)`, with the standard
orientation, to `r • (k_g)_* c f x`, where `k_g = k.app _ x`
(`SymplecticGeometry.MFSet.Family.singularPushforwardChainMap_f_chainsLof`). -/
def singularPushforwardChainMap : F.chains R ⟶ (singularChains R).obj (TopCat.of Y) where
  f n := singularPushforwardDesc k (fun n => n) c n
  comm' := by
    rintro _ n rfl
    refine chains_hom_ext_of_span_eq_top (fun _ => PLCell.stdSimplexOrientation ⊤)
      (fun _ => PLCell.span_stdSimplexOrientation ⊤) fun g r => ?_
    obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
    obtain rfl : n + 1 = m := (PLCell.simplex_dim_top.symm.trans hd).symm
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      singularPushforwardDesc_chains_d_chainsLof, singularPushforwardDesc_chainsLof, map_smul,
      HomologicalComplex.Hom.comm_apply, hc]

/-- The component of `SymplecticGeometry.MFSet.Family.singularPushforwardChainMap` in degree `n`
is `SymplecticGeometry.MFSet.Family.singularPushforwardDesc`. -/
theorem singularPushforwardChainMap_f (n : ℕ) :
    (singularPushforwardChainMap k c hc).f n = singularPushforwardDesc k (fun n => n) c n :=
  (rfl)

/-- **The value of `SymplecticGeometry.MFSet.Family.singularPushforwardChainMap` on a
generator.** It sends `r` times the generator `(f, x)` of degree `n`, with the standard
orientation, to `r • (k_g)_* c f x`, where `k_g = k.app _ x`. -/
@[simp]
theorem singularPushforwardChainMap_f_chainsLof {n : ℕ} (f : C(PLCell.simplex.{u} n, B))
    (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    (dsimp% ((singularPushforwardChainMap k c hc).f n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f n).hom (c f x) := by
  rw [singularPushforwardChainMap_f, singularPushforwardDesc_chainsLof]

-- `simp` uses the lemma above.
example {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    ((singularPushforwardChainMap k c hc).f n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f n).hom (c f x) := by
  simp only [singularPushforwardChainMap_f_chainsLof]

/-- **The chain map of the identity simplices** `Ψ_k`: the chain map
`SymplecticGeometry.MFSet.Family.singularPushforwardChainMap` of the identity simplices
`SymplecticGeometry.MFSet.identitySimplex n`, with coefficient `1`, which satisfy the face
relation by `SymplecticGeometry.MFSet.singularChains_d_identitySimplex`. It sends `r` times a
generator `g = (f, x)`, with the standard orientation, to `r` times the pushforward of the
identity simplex along `k_g = k.app _ x`
(`SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap_f_chainsLof`). -/
def identitySimplexPushforwardChainMap : F.chains R ⟶ (singularChains R).obj (TopCat.of Y) :=
  singularPushforwardChainMap k (fun {n} _ _ => simplexChain (identitySimplex n) 1)
    fun _ _ => singularChains_d_identitySimplex (n := _) R

/-- `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap` unfolded. -/
theorem identitySimplexPushforwardChainMap_def :
    identitySimplexPushforwardChainMap (R := R) k =
      singularPushforwardChainMap k (fun {n} _ _ => simplexChain (identitySimplex n) 1)
        fun _ _ => singularChains_d_identitySimplex (n := _) R :=
  (rfl)

/-- **The value of `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap` on a
generator.** It sends `r` times the generator `(f, x)` of degree `n`, with the standard
orientation, to `r` times the pushforward of the identity simplex along `k_g = k.app _ x`. -/
@[simp]
theorem identitySimplexPushforwardChainMap_f_chainsLof {n : ℕ} (f : C(PLCell.simplex.{u} n, B))
    (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    (dsimp% ((identitySimplexPushforwardChainMap k).f n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f n).hom (simplexChain (identitySimplex n) 1) := by
  rw [identitySimplexPushforwardChainMap_def, singularPushforwardChainMap_f_chainsLof]

-- `simp` uses the lemma above.
example {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    ((identitySimplexPushforwardChainMap k).f n).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f n).hom (simplexChain (identitySimplex n) 1) := by
  simp only [identitySimplexPushforwardChainMap_f_chainsLof]

/-- **The homotopy to the chain map of the identity simplices.** For chains `c` that satisfy the
face relation and are the identity simplex in degree `0`, the chain map
`SymplecticGeometry.MFSet.Family.singularPushforwardChainMap` of `c` is homotopic to the chain
map `SymplecticGeometry.MFSet.Family.identitySimplexPushforwardChainMap` of the identity
simplices. The component of the homotopy out of degree `n` sends `r` times a generator
`g = (f, x)`, with the standard orientation, to `r` times the pushforward along `k_g = k.app _ x`
of `SymplecticGeometry.MFSet.Family.simplexHomotopyGen c f x`
(`SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy_hom_chainsLof`). -/
def singularPushforwardHomotopy :
    Homotopy (singularPushforwardChainMap k c hc) (identitySimplexPushforwardChainMap k) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (singularPushforwardDesc k (· + 1) fun f x => simplexHomotopyGen c f x)
    (chains_hom_ext_of_span_eq_top (fun _ => PLCell.stdSimplexOrientation ⊤)
      (fun _ => PLCell.span_stdSimplexOrientation ⊤) fun g r => by
        obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
        obtain rfl : 0 = m := (PLCell.simplex_dim_top.symm.trans hd).symm
        rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
          singularPushforwardChainMap_f_chainsLof, identitySimplexPushforwardChainMap_f_chainsLof,
          hc₀, sub_self, ModuleCat.hom_comp, LinearMap.comp_apply,
          singularPushforwardDesc_chainsLof, simplexHomotopyGen_zero, map_zero, smul_zero,
          map_zero])
    fun n => chains_hom_ext_of_span_eq_top (fun _ => PLCell.stdSimplexOrientation ⊤)
      (fun _ => PLCell.span_stdSimplexOrientation ⊤) fun g r => by
        obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
        obtain rfl : n + 1 = m := (PLCell.simplex_dim_top.symm.trans hd).symm
        rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
          singularPushforwardChainMap_f_chainsLof, identitySimplexPushforwardChainMap_f_chainsLof,
          ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_comp, LinearMap.comp_apply, singularPushforwardDesc_chains_d_chainsLof,
          singularPushforwardDesc_chainsLof, map_smul, HomologicalComplex.Hom.comm_apply,
          d_simplexHomotopyGen_succ c hc hc₀, map_sub, map_sub, smul_sub, smul_sub]
        abel

/-- The component of `SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy` from degree `n`
to degree `n + 1` is `SymplecticGeometry.MFSet.Family.singularPushforwardDesc` of the chains
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen c`. -/
theorem singularPushforwardHomotopy_hom (n : ℕ) :
    (singularPushforwardHomotopy k c hc hc₀).hom n (n + 1) =
      singularPushforwardDesc k (· + 1) (fun f x => simplexHomotopyGen c f x) n := by
  simp only [singularPushforwardHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.mkChainComplex_hom_succ]

/-- **The value of `SymplecticGeometry.MFSet.Family.singularPushforwardHomotopy` on a
generator.** Its component from degree `n` to degree `n + 1` sends `r` times the generator
`(f, x)` of degree `n`, with the standard orientation, to `r` times the pushforward along
`k_g = k.app _ x` of `SymplecticGeometry.MFSet.Family.simplexHomotopyGen c f x`. -/
@[simp]
theorem singularPushforwardHomotopy_hom_chainsLof {n : ℕ} (f : C(PLCell.simplex.{u} n, B))
    (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    (dsimp% ((singularPushforwardHomotopy k c hc hc₀).hom n (n + 1)).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f (n + 1)).hom (simplexHomotopyGen c f x) := by
  rw [singularPushforwardHomotopy_hom, singularPushforwardDesc_chainsLof]

-- `simp` uses the lemma above.
example {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) (r : R) :
    ((singularPushforwardHomotopy k c hc hc₀).hom n (n + 1)).hom
        (chainsLof R (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{u} n))
        (TopCat.ofHom (k.app _ x))).f (n + 1)).hom (simplexHomotopyGen c f x) := by
  simp

end SymplecticGeometry.MFSet.Family

end
