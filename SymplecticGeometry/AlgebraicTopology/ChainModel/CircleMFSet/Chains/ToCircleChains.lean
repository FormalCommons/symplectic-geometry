/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.TruncateCocycle
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.FibreFillingChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TriangulatedTransfer
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Desc
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular

/-!
# The chain map into the cone of the Borel projection

Let `E` be a space with a jointly continuous action of the circle whose orbit projection is a
principal bundle, `S = simplicial hE` the standard simplicial circle MF-set of `E`, `e` a section
of the family of equivariant maps of `S` to $F = ES^1$, `τ` an ordered triangulation of
`S.toMFSet` and `w` an orientation of the model circle. For a circle pair `P` with ambient space
`X`, the proof of [Pardon2016, Lemma 8.7.10] compares the equivariant chains of `S` on `X` with
the cone `SymplecticGeometry.circleChains R` of the Borel projection $\pi : E(X) \to B(X)$ by a
chain map into that cone. Mathlib's `CochainComplex.mappingCone.lift` builds such a map from a
cocycle `α` of degree `1` into the chains of the total space, which is
`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle`, and a cochain `β` of degree `0`
into the chains of the base, subject to the equation `δ β + α ≫ π = 0`.

This file defines the cochain `β` (`SymplecticGeometry.CircleMFSet.fibreFillingCochain`) and
the chain map (`SymplecticGeometry.CircleMFSet.toCircleChains`). A generator `g = (f, σ)` of
degree `n` of the equivariant chains, with the standard orientation, consists of a singular
`n`-simplex `f` of `E/S¹` and an equivariant map `σ` over it. Let $k_g : \Delta^n \to B(X)$ be
the map $p \mapsto [\sigma(p, 0), e_f(p, 0)]$, the image of `σ` under the pairing with `e`,
the orbit maps and the map of orbit spaces induced by the first projection, as in
`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_borelChainMap_v_chainsLof`.
Then `β` sends `g`, read in cochain degree $-(n+1)$, to the relative chain of the pushforward
$(k_g)_* D_f$ of the filling chain $D_f$ = `SymplecticGeometry.CircleMFSet.fibreFillingChain`,
a singular chain of degree `n + 2` of $B(X)$, which sits in cochain degree $1 - (n + 2)$ of the
chains of the base pair. Since the dimension of the index of a generator of degree `n` is `n` only
up to an equality, the value on a generator is transported to degree `n + 2`; on a generator
written with the index `(n, f)` the transport is the identity
(`SymplecticGeometry.CircleMFSet.fibreFillingCochain_v_chainsLof`).

Followed by the transfer `SymplecticGeometry.circleChains.transfer`, the third map of the cone
triangle, which carries `-fst`, followed by the map of chains of the projection $E(X) \to X$,
the chain map depends only on `α`; and `α` followed by that projection is, by
`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_proj`, the transfer for `X`
followed by the triangulation map of `τ`. So the composite is $(-1)^n$ times the latter in
degree `n`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.fibreFillingPushforward`: in each degree `n`, the map from the
  equivariant chains of degree `n` to the singular chains of degree `n + 2` of $B(X)$ that sends
  a generator to $(k_g)_* D_f$.
* `SymplecticGeometry.CircleMFSet.fibreFillingCochain`: the cochain `β` of degree `0` into the
  relative chains of the Borel base pair, the cochain `ChainComplex.extendCochain` of the maps
  `fibreFillingPushforward` followed by the quotient map to the relative chains.
* `SymplecticGeometry.CircleMFSet.toCircleChains`: the chain map into the cone
  `circleChains R`, `CochainComplex.mappingCone.lift` of `α` and `β`.

## Main results

* `SymplecticGeometry.CircleMFSet.fibreFillingPushforward_chainsLof_tmul`: the value of
  `fibreFillingPushforward` on a generator with any orientation.
* `SymplecticGeometry.CircleMFSet.fibreFillingPushforward_chainsLof`,
  `SymplecticGeometry.CircleMFSet.fibreFillingCochain_v_chainsLof`: their values on a generator
  with the standard orientation.
* `SymplecticGeometry.CircleMFSet.singularChains_d_map_fibreFillingChain`,
  `SymplecticGeometry.CircleMFSet.singularChains_d_map_fibreFillingChain_zero`: the boundary of
  $(k_g)_* D_f$. For a generator `g` of degree `n + 1` it is the image under
  `fibreFillingPushforward` of the differential of `g`, plus $(-1)^{n+1} (k_g)_* P_f$ with $P_f$ =
  `SymplecticGeometry.CircleMFSet.projectedFundamentalChain`; for a generator of degree `0` it is
  $(k_g)_* P_f$. This pushes `SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingChain`
  forward along $k_g$: the face of `g` opposite to the vertex `i` has the map $k_g \circ d^i$
  (`SymplecticGeometry.MFSet.app_cast_face_val_simplexFacet_singular`).
* `SymplecticGeometry.CircleMFSet.δ_fibreFillingCochain_add_comp_borelChainMap`: the equation
  `δ β + α ≫ π = 0`, checked on generators. The sign `(-1) ^ (n + 1)` of `α` on a generator of
  degree `n` is the opposite of that of $(k_g)_* P_f$ in the boundary of $(k_g)_* D_f$.
* `SymplecticGeometry.CircleMFSet.toCircleChains_f_fst_v`,
  `SymplecticGeometry.CircleMFSet.toCircleChains_f_snd_v`: the two components of
  `toCircleChains` are `α` and `β`.
* `SymplecticGeometry.CircleMFSet.toCircleChains_comp_transfer`,
  `SymplecticGeometry.CircleMFSet.toCircleChains_comp_transfer_f`: followed by the transfer,
  `toCircleChains` is $(-1)^n$ times the transfer for `X` followed by the triangulation map of
  `τ` for `X`, in degree `n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory CochainComplex.HomComplex ComplexShape MulAction TauCeti

namespace SymplecticGeometry

open circleBorel

namespace CircleMFSet

attribute [local instance] CirclePair.mulAction

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- **The filling chains pushed forward to the Borel base**, in degree `n`. For a circle pair `P`
with ambient space `X`: the map from the equivariant chains of degree `n` of `simplicial hE` on
`X` to the singular chains of degree `n + 2` of $B(X) = (X \times F)/S^1$ that sends the standard
generator of the summand of a generator `g = (f, σ)` to the pushforward of
`fibreFillingChain τ hτ R w f` along the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ (the
image of `σ` under `pairSectionOrbitFamilyHom`), transported from the degree of the index of
`g` to `n + 2` (`fibreFillingPushforward_chainsLof_tmul`). -/
def fibreFillingPushforward (n : ℕ) :
    ((simplicial hE).chains (CirclePair.forget.obj P).fst R).X n ⟶
      ((singularChains R).obj (circleBorel.base.obj P).fst).X (n + 2) :=
  MFSet.Family.chainsDesc R
    (fun g => ((PLCell.stdSimplexOrientationEquiv
      (⊤ : (PLCell.simplex.{0} g.idx.1.down).Idx)).symm.toLinearMap :
      ((simplicial hE).base.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ))
    fun g => (((singularChains R).obj (circleBorel.base.obj P).fst).XIsoOfEq
          (congrArg (· + 2) (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
      ((((singularChains R).map (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
        ((pairSectionOrbitFamilyHom _ e).app _ g.val))).f (g.idx.1.down + 2)).hom
        (fibreFillingChain τ hτ R w g.idx.2))

/-- `fibreFillingPushforward` is the map out of the equivariant chains given on the summand of
each generator `g` by the coordinate of the orientation of the standard simplex and by the
pushforward of the filling chain of the singular simplex of `g` along $k_g$, transported to
degree `n + 2`. -/
theorem fibreFillingPushforward_def (n : ℕ) :
    fibreFillingPushforward P R e τ hτ w n =
      MFSet.Family.chainsDesc R
        (fun g => ((PLCell.stdSimplexOrientationEquiv
          (⊤ : (PLCell.simplex.{0} g.idx.1.down).Idx)).symm.toLinearMap :
          ((simplicial hE).base.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ))
        fun g => (((singularChains R).obj (circleBorel.base.obj P).fst).XIsoOfEq
              (congrArg (· + 2) (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
          ((((singularChains R).map (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
            ((pairSectionOrbitFamilyHom _ e).app _ g.val))).f (g.idx.1.down + 2)).hom
            (fibreFillingChain τ hτ R w g.idx.2)) :=
  (rfl)

/-- **The value of `fibreFillingPushforward` on a generator.** For a generator `g = (f, σ)` of
degree `n` of the equivariant chains, `r : R` and an orientation `z` of the simplex of `g`,
`fibreFillingPushforward` sends `r ⊗ z` in the summand of `g` to the coordinate of `z` against
the standard orientation, times `r` times the pushforward of `fibreFillingChain τ hτ R w f` along
the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$, transported from the degree of the index of
`g` to `n + 2`. -/
theorem fibreFillingPushforward_chainsLof_tmul {n : ℕ}
    (g : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n) (r : R)
    (z : ((simplicial hE).base.cell g.idx).orientation ⊤) :
    (fibreFillingPushforward P R e τ hτ w n).hom (MFSet.Family.chainsLof R g (r ⊗ₜ z)) =
      ((PLCell.stdSimplexOrientationEquiv
          (⊤ : (PLCell.simplex.{0} g.idx.1.down).Idx)).symm z : ℤ) • r •
        (((singularChains R).obj (circleBorel.base.obj P).fst).XIsoOfEq
            (congrArg (· + 2) (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
          ((((singularChains R).map (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
            ((pairSectionOrbitFamilyHom _ e).app _ g.val))).f (g.idx.1.down + 2)).hom
            (fibreFillingChain τ hτ R w g.idx.2)) := by
  rw [fibreFillingPushforward_def, MFSet.Family.chainsDesc_chainsLof_tmul,
    LinearEquiv.coe_toLinearMap]

/-- **The value of `fibreFillingPushforward` on a standard generator.** For a singular
`n`-simplex `f` of `E/S¹` and an equivariant map `σ` over it, `fibreFillingPushforward` sends `r`
times the generator `(f, σ)`, with the standard orientation, to `r` times the pushforward of
`fibreFillingChain τ hτ R w f` along the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from
$\Delta^n$ to $B(X)$. -/
theorem fibreFillingPushforward_chainsLof {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    (fibreFillingPushforward P R e τ hτ w n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
          ((pairSectionOrbitFamilyHom _ e).app _ σ))).f (n + 2)).hom
        (fibreFillingChain τ hτ R w f) := by
  rw [fibreFillingPushforward_chainsLof_tmul,
    PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply]

/-- **The pushforward along $k_g$ after a map of simplices.** For a singular `n`-simplex `f` of
`E/S¹`, an equivariant map `σ` over it and a continuous map `h : Δᵐ → Δⁿ`, the pushforward of
singular chains along `h` followed by the pushforward along
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^n$ to $B(X)$ is the pushforward along
$k_g \circ h$. This is `Functor.map_comp` for `singularChains R`, stated with the codomain of
$k_g$ written as the ambient space of the Borel base pair, as in `fibreFillingPushforward`,
which the codomain of `pairSectionOrbitFamilyHom` is only after unfolding. -/
theorem singularChains_map_comp_map_pairSectionOrbitFamilyHom_app {m n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (h : C(PLCell.simplex.{0} m, PLCell.simplex.{0} n)) :
    (singularChains R).map (TopCat.ofHom h) ≫
        (singularChains R).map (X := TopCat.of (PLCell.simplex.{0} n))
          (Y := (circleBorel.base.obj P).fst)
          (TopCat.ofHom ((pairSectionOrbitFamilyHom _ e).app _ σ)) =
      (singularChains R).map (X := TopCat.of (PLCell.simplex.{0} m))
          (Y := (circleBorel.base.obj P).fst)
        (TopCat.ofHom (((pairSectionOrbitFamilyHom _ e).app _ σ).comp h)) :=
  ((singularChains R).map_comp _ _).symm

/-- **The boundary of a pushed-forward filling chain in degree `0`** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a singular `0`-simplex `f` of `E/S¹`, an equivariant map `σ` over it and
`r : R`, the singular boundary of `r` times the pushforward of `fibreFillingChain τ hτ R w f`
along the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^0$ to $B(X)$ is `r` times
the pushforward along $k_g$ of `projectedFundamentalChain τ hτ R w f`. -/
theorem singularChains_d_map_fibreFillingChain_zero
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩)
    (r : R) :
    (((singularChains R).obj (circleBorel.base.obj P).fst).d 2 1).hom
        (r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} 0))
          (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
          ((pairSectionOrbitFamilyHom _ e).app _ σ))).f 2).hom
          (fibreFillingChain τ hτ R w f)) =
      r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} 0))
          (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
          ((pairSectionOrbitFamilyHom _ e).app _ σ))).f 1).hom
          (projectedFundamentalChain τ hτ R w f) := by
  rw [map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.Hom.comm,
    ModuleCat.hom_comp, LinearMap.comp_apply, singularChains_d_fibreFillingChain_zero]

/-- **The boundary of a pushed-forward filling chain** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g` be the generator of degree `n + 1` of the equivariant chains of
`simplicial hE` on the ambient space `X` of `P` with index a singular `(n + 1)`-simplex `f` of
`E/S¹` and an equivariant map `σ` over it, and `r : R`. The singular boundary of `r` times the
pushforward of `fibreFillingChain τ hτ R w f` along the map
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^{n+1}$ to $B(X)$ is the image under
`fibreFillingPushforward P R e τ hτ w n` of the differential of `r` times `g`, with the standard
orientation, plus `(-1) ^ (n + 1)` times `r` times the pushforward along $k_g$ of
`projectedFundamentalChain τ hτ R w f`. -/
theorem singularChains_d_map_fibreFillingChain {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n + 1⟩, f⟩)
    (r : R) :
    (((singularChains R).obj (circleBorel.base.obj P).fst).d (n + 1 + 2) (n + 2)).hom
        (r • (((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} (n + 1)))
          (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
          ((pairSectionOrbitFamilyHom _ e).app _ σ))).f (n + 1 + 2)).hom
          (fibreFillingChain τ hτ R w f)) =
      (fibreFillingPushforward P R e τ hτ w n).hom
          ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).d (n + 1) n).hom
            (MFSet.Family.chainsLof R
              (⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator
                  (n + 1))
              (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) +
        (-1 : ℤ) ^ (n + 1) • r • (((singularChains R).map (Y := (circleBorel.base.obj P).fst)
          (TopCat.ofHom
            ((pairSectionOrbitFamilyHom _ e).app _ σ))).f (n + 2)).hom
          (projectedFundamentalChain τ hτ R w f) := by
  -- The differential of `g` is the alternating sum of the generators of its faces, and that of
  -- the filling chain is `singularChains_d_fibreFillingChain`, pushed forward along `k_g`.
  rw [MFSet.chains_d_chainsLof_singular_cast
      (F := (simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst) R f σ r,
    map_sum, map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.Hom.comm, ModuleCat.hom_comp, LinearMap.comp_apply,
    singularChains_d_fibreFillingChain, map_add, map_sum, smul_add, Finset.smul_sum, map_zsmul,
    smul_comm r ((-1 : ℤ) ^ (n + 1))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  -- The image of the face of `g` opposite to `i` is `k_g ∘ dⁱ`.
  rw [map_zsmul, map_zsmul, fibreFillingPushforward_chainsLof,
    MFSet.app_cast_face_val_simplexFacet_singular, smul_comm r]
  congr 2
  -- The pushforward along `dⁱ` followed by that along `k_g` is the pushforward along the
  -- composite.
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    singularChains_map_comp_map_pairSectionOrbitFamilyHom_app]

/-- **The cochain of the filling chains into the chains of the Borel base.** For a circle pair `P`
with ambient space `X`: the cochain of degree `0` from the equivariant chains of `simplicial hE`
on `X`, with degree `n` in cochain degree $-(n+1)$, to the relative chains of the Borel base pair
$B(P)$, placed as `circleChains.chainsFunctor … 1` places them, degree `m` in cochain degree
$1 - m$, the second summand of the cone `circleChains R` at `P`. It is the cochain
`ChainComplex.extendCochain` of the maps `fibreFillingPushforward`, followed by the quotient map
`circleChains.chainsFunctorπ` to the relative chains: from cochain degree $-(n+1)$ it is
`fibreFillingPushforward` in degree `n`, read through the identifications of the terms of the
extensions, followed by the quotient map (`fibreFillingCochain_v`), and it vanishes from the
cochain degrees $p \ge 0$, where the equivariant chains read this way are zero. So it sends a
generator `g = (f, σ)` of degree `n` to the relative chain of $(k_g)_* D_f$
(`fibreFillingCochain_v_chainsLof`). -/
def fibreFillingCochain :
    Cochain (((simplicial hE).chains (CirclePair.forget.obj P).fst R).extend
        (embeddingUpIntLE (-1)))
      ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R, circleBorel.base.obj P)) 0 :=
  (ChainComplex.extendCochain 2 (fibreFillingPushforward P R e τ hτ w) (by norm_num)).comp
    (Cochain.ofHom (circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P))) (add_zero 0)

/-- **The components of `fibreFillingCochain`**: from the cochain degree $-(n+1)$ of the
equivariant chains of degree `n` to the same cochain degree of the relative chains of degree
`n + 2` of the Borel base pair, it is `fibreFillingPushforward` in degree `n`, read through the
identifications of the terms of the extensions, followed by the quotient map to the relative
chains. -/
theorem fibreFillingCochain_v (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 2) = q) (hpq : p + 0 = q) :
    (fibreFillingCochain P R e τ hτ w).v p q hpq =
      (((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).hom ≫
        fibreFillingPushforward P R e τ hτ w n ≫
          (((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso _ hq).inv ≫
            (circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f q := by
  rw [fibreFillingCochain, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ChainComplex.extendCochain_v _ _ _ n hp hq hpq, Category.assoc, Category.assoc]

/-- The components of `fibreFillingCochain` from the cochain degrees $p \ge 0$ vanish. -/
theorem fibreFillingCochain_v_of_nonneg {p q : ℤ} (hpq : p + 0 = q) (hp : 0 ≤ p) :
    (fibreFillingCochain P R e τ hτ w).v p q hpq = 0 := by
  rw [fibreFillingCochain, Cochain.comp_zero_cochain_v,
    ChainComplex.extendCochain_v_of_nonneg _ _ _ hpq hp, Limits.zero_comp]

/-- **The value of `fibreFillingCochain` on a generator** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g` be the generator of degree `n` of the equivariant chains of
`simplicial hE` on the ambient space `X` of `P`, with index a singular simplex `f` of `E/S¹` and
an equivariant map `σ` over it. The cochain `fibreFillingCochain P R e τ hτ w` sends `r` times
`g`, with the standard orientation, in cochain degree $-(n+1)$, to `r` times the relative chain,
in the same cochain degree, of the pushforward of `fibreFillingChain τ hτ R w f` along the map
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^n$ to $B(X)$. -/
theorem fibreFillingCochain_v_chainsLof (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 2) = q) (hpq : p + 0 = q)
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    ((fibreFillingCochain P R e τ hτ w).v p q hpq).hom
      ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv.hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • ((circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f q).hom
        ((((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso _ hq).inv.hom
          ((((singularChains R).map (Y := (circleBorel.base.obj P).fst) (TopCat.ofHom
            ((pairSectionOrbitFamilyHom _ e).app _ σ))).f (n + 2)).hom
            (fibreFillingChain τ hτ R w f))) := by
  rw [fibreFillingCochain_v P R e τ hτ w n hp hq hpq, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  -- The rest of the composite is applied by `ConcreteCategory.hom`, and the value lemma by
  -- `ModuleCat.Hom.hom`.
  exact (congrArg (fun y => ((circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f q).hom
    ((((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso _ hq).inv.hom y))
    (fibreFillingPushforward_chainsLof P R e τ hτ w f σ r)).trans
    ((congrArg _ (LinearMap.map_smul _ r _)).trans (LinearMap.map_smul _ r _))

open scoped CategoryTheory.Prod in
/-- **The cone equation for the cochain of the filling chains** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. The cochain `fibreFillingCochain P R e τ hτ w` of degree `0` into the chains of
the Borel base and the cocycle `transferTriangulationCocycle P R e τ hτ w` of degree `1` into the
chains of the Borel total space satisfy the equation `δ β + α ≫ π = 0` that
`CochainComplex.mappingCone.lift` asks of them for the Borel projection `π`, the map
`(circleChains.borelChainMap _).app (ModuleCat.of R R, P)` as `circleChains.borelChainMap_app`
writes it. On a generator `g` of degree `n`, the boundary of $(k_g)_* D_f$ is the image of the
differential of `g` plus $(-1)^n (k_g)_* P_f$ (`singularChains_d_map_fibreFillingChain`,
`singularChains_d_map_fibreFillingChain_zero`), and `α ≫ π` sends `g` to $(-1)^{n+1} (k_g)_* P_f$
(`transferTriangulationCocycle_comp_borelChainMap_v_chainsLof`). -/
theorem δ_fibreFillingCochain_add_comp_borelChainMap :
    δ 0 1 (fibreFillingCochain P R e τ hτ w) +
      (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).comp
        (Cochain.ofHom ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).map
          (X := (ModuleCat.of R R, CirclePair.forget.obj (total.obj P)))
          (𝟙 (ModuleCat.of R R) ×ₘ circleBorel.app P))) (add_zero 1) = 0 := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  rw [Cochain.add_v, Cochain.zero_v]
  obtain ⟨n, hp⟩ | hp : (∃ n : ℕ, (embeddingUpIntLE (-1)).f n = p) ∨ 0 ≤ p := by
    rcases lt_or_ge p 0 with h | h
    · exact Or.inl ⟨(-1 - p).toNat, by rw [embeddingUpIntLE_f]; omega⟩
    · exact Or.inr h
  swap
  · -- In the cochain degrees `p ≥ 0` the extended equivariant chains are zero.
    exact (HomologicalComplex.isZero_extend_X _ _ p fun n hn => by
      rw [embeddingUpIntLE_f] at hn; omega).eq_of_src _ _
  rw [← cancel_epi (((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv,
    Limits.comp_zero]
  refine MFSet.Family.chains_hom_ext_of_span_eq_top (fun _ => PLCell.stdSimplexOrientation ⊤)
    (fun _ => PLCell.span_stdSimplexOrientation ⊤) fun g r => ?_
  obtain ⟨⟨⟨m⟩, f⟩, hd, σ⟩ := g
  obtain rfl : n = m := (PLCell.simplex_dim_top.symm.trans hd).symm
  have hq : (embeddingUpIntLE 1).f (n + 1) = q := by rw [embeddingUpIntLE_f] at hp ⊢; omega
  have hp' : (embeddingUpIntLE 1).f (n + 2) = p := by rw [embeddingUpIntLE_f] at hp ⊢; omega
  -- For a cochain of degree `0`, `δ` is the differential of the target after the cochain, minus
  -- the cochain after the differential of the source.
  rw [δ_v 0 1 (zero_add 1) _ p q hpq p (p + 1) (by omega) rfl, Int.negOnePow_one]
  simp only [Preadditive.comp_add, Units.neg_smul, one_smul,
    Preadditive.comp_neg, ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  rw [transferTriangulationCocycle_comp_borelChainMap_v_chainsLof P R e τ hτ w n hp hq hpq,
    fibreFillingCochain_v_chainsLof P R e τ hτ w n hp hp' (add_zero p), ← map_smul, ← map_smul,
    circleChains.d_chainsFunctorπ_f_extendXIso_inv 1 _ hp' hq]
  rcases n with _ | k
  · -- Generators of degree `0`: the extended equivariant chains vanish in cochain degree `0`.
    rw [(HomologicalComplex.isZero_extend_X _ _ (p + 1) fun k hk => by
        rw [embeddingUpIntLE_f] at hk hp; omega).eq_of_tgt
      ((HomologicalComplex.extend ((simplicial hE).chains (CirclePair.forget.obj P).fst R)
        (embeddingUpIntLE (-1))).d p (p + 1)) 0]
    rw [singularChains_d_map_fibreFillingChain_zero P R e τ hτ w f σ r]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, neg_zero, add_zero, map_smul,
      Nat.cast_zero, zero_add, Int.negOnePow_one, Units.neg_smul, one_smul]
    exact add_neg_cancel _
  · -- Generators of degree `k + 1`: the source term is the image of the differential of `g`,
    -- which cancels the same term of the boundary of `(k_g)_* D_f`.
    have hp₁ : (embeddingUpIntLE (-1)).f k = p + 1 := by rw [embeddingUpIntLE_f] at hp ⊢; omega
    rw [HomologicalComplex.extend_d_eq _ _ hp hp₁,
      fibreFillingCochain_v P R e τ hτ w k hp₁ hq (by omega)]
    rw [singularChains_d_map_fibreFillingChain P R e τ hτ w f σ r]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply, map_add]
    rw [add_right_comm _ _ (-_)]
    rw [add_neg_cancel, zero_add, map_zsmul, map_zsmul, map_smul, map_smul]
    -- The signs `(-1) ^ (k + 1)` and `(k + 2).negOnePow` are opposite.
    rw [Int.negOnePow_succ, Units.neg_smul, Units.smul_def, Int.coe_negOnePow_natCast]
    exact add_neg_cancel _

/-- The cone equation `δ_fibreFillingCochain_add_comp_borelChainMap` with the Borel projection
written as the component `(circleChains.borelChainMap _).app (ModuleCat.of R R, P)`: the
hypothesis that `CochainComplex.mappingCone.lift` asks of the cochain
`fibreFillingCochain P R e τ hτ w` and the cocycle `transferTriangulationCocycle P R e τ hτ w`
in `toCircleChains`. The type ascription names the target of the projection as the chains of
the Borel base, the target of `fibreFillingCochain`, so that the sum is well typed. -/
theorem δ_fibreFillingCochain_add_comp_borelChainMap_app :
    δ 0 1 (fibreFillingCochain P R e τ hτ w) +
      (transferTriangulationCocycle P R e τ hτ w).val.comp
        (Cochain.ofHom ((circleChains.borelChainMap (ModuleCat.{0} R)).app
          (ModuleCat.of R R, P)) : Cochain _ ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).obj
            (ModuleCat.of R R, circleBorel.base.obj P)) 0) (add_zero 1) = 0 := by
  rw [circleChains.borelChainMap_app]
  exact δ_fibreFillingCochain_add_comp_borelChainMap P R e τ hτ w

/-- **The chain map into the cone of the Borel projection** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a circle pair `P` with ambient space `X`: the chain map from the equivariant
chains of `simplicial hE` on `X`, with degree `n` in cochain degree $-(n+1)$ as
`circleChains.baseChains` places chains, to the cone `(circleChains R).obj P` of the Borel
projection, whose component in the chains of the total space is the cocycle
`transferTriangulationCocycle P R e τ hτ w` (`toCircleChains_f_fst_v`) and whose component in the
chains of the base is the cochain `fibreFillingCochain P R e τ hτ w` (`toCircleChains_f_snd_v`).
It is `CochainComplex.mappingCone.lift` of the two, by the cone equation
`δ_fibreFillingCochain_add_comp_borelChainMap`.

So a generator `g = (f, σ)` of degree `n`, with the standard orientation, goes to the pair of
$(-1)^{n+1}$ times the chain of the total cell of `f`, triangulated by `τ` and read in $E(X)$
through `σ` and `e`, and the relative chain of $(k_g)_* D_f$, where
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ and $D_f$ = `fibreFillingChain τ hτ R w f`. For a
generator of degree `0` this is $(-a_v', (k_g)_* D_f)$, where $a_v'$ is the fundamental chain of
the fibre circle for `w`, triangulated by `τ` and pushed forward to $E(X)$: a cycle of the cone
in cochain degree `-1`, which agrees with the cycle `circleChains.fibreCycle` of a point only up
to a boundary of the cone. -/
def toCircleChains :
    ((simplicial hE).chains (CirclePair.forget.obj P).fst R).extend (embeddingUpIntLE (-1)) ⟶
      (circleChains R).obj P :=
  CochainComplex.mappingCone.lift ((circleChains.borelChainMap (ModuleCat.{0} R)).app
    (ModuleCat.of R R, P)) (transferTriangulationCocycle P R e τ hτ w)
    (fibreFillingCochain P R e τ hτ w)
    (δ_fibreFillingCochain_add_comp_borelChainMap_app P R e τ hτ w)

/-- `toCircleChains` is `CochainComplex.mappingCone.lift` of the cocycle of the transfer through a
triangulation and the cochain of the filling chains. -/
lemma toCircleChains_def :
    toCircleChains P R e τ hτ w =
      CochainComplex.mappingCone.lift ((circleChains.borelChainMap (ModuleCat.{0} R)).app
        (ModuleCat.of R R, P)) (transferTriangulationCocycle P R e τ hτ w)
        (fibreFillingCochain P R e τ hτ w)
        (δ_fibreFillingCochain_add_comp_borelChainMap_app P R e τ hτ w) :=
  (rfl)

/-- **The component of `toCircleChains` in the chains of the total space**: followed by the
projection `circleChains.fst` of the cone to the relative chains of the Borel total pair,
`toCircleChains P R e τ hτ w` is the cocycle `transferTriangulationCocycle P R e τ hτ w`. -/
@[reassoc (attr := simp)]
theorem toCircleChains_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (toCircleChains P R e τ hτ w).f p ≫ (circleChains.fst R P).val.v p q hpq =
      (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).v p q hpq := by
  rw [toCircleChains_def, circleChains.fst_def]
  exact CochainComplex.mappingCone.lift_f_fst_v
    ((circleChains.borelChainMap (ModuleCat.{0} R)).app (ModuleCat.of R R, P)) _ _ _ p q hpq

/-- **The component of `toCircleChains` in the chains of the base**: followed by the projection
`circleChains.snd` of the cone to the relative chains of the Borel base pair,
`toCircleChains P R e τ hτ w` is the cochain `fibreFillingCochain P R e τ hτ w`. -/
@[reassoc (attr := simp)]
theorem toCircleChains_f_snd_v (p : ℤ) :
    (toCircleChains P R e τ hτ w).f p ≫ (circleChains.snd R P).v p p (add_zero p) =
      (fibreFillingCochain P R e τ hτ w).v p p (add_zero p) := by
  rw [toCircleChains_def, circleChains.snd_def]
  exact CochainComplex.mappingCone.lift_f_snd_v
    ((circleChains.borelChainMap (ModuleCat.{0} R)).app (ModuleCat.of R R, P)) _ _ _ p p
    (add_zero p)

/-- **`toCircleChains` followed by the third map of the cone triangle.** Followed by
`circleChains.triangleMor₃`, the map to the shifted chains of the Borel total pair induced by
`-circleChains.fst`, the chain map `toCircleChains P R e τ hτ w` is the chain map of the cocycle
`-transferTriangulationCocycle P R e τ hτ w` of degree `1`. -/
theorem toCircleChains_comp_triangleMor₃ :
    toCircleChains P R e τ hτ w ≫ circleChains.triangleMor₃ R P =
      Cocycle.equivHomShift.symm (-transferTriangulationCocycle P R e τ hτ w) := by
  rw [toCircleChains_def, circleChains.triangleMor₃_def]
  exact CochainComplex.mappingCone.lift_comp_triangle_mor₃ _ _ _ _

/-- **`toCircleChains` followed by the transfer** [Pardon2016, §8.7, proof of Lemma 8.7.10].
Followed by the transfer `(circleChains.transfer R).app P` of the cone to the shifted relative
chains of `P`, the chain map `toCircleChains P R e τ hτ w`, as a cochain of degree `0`, is minus
the shift by one of the cocycle `ChainComplex.extendTruncateCochain` of the transfer for `X`
followed by the triangulation map of `τ` and the isomorphism with singular chains, followed by
the quotient map to the relative chains of `P`. Since that cocycle carries the sign
$(-1)^{n+1}$ from the cochain degree of degree `n`, the composite is $(-1)^n$ times the transfer
followed by the triangulation map in degree `n` (`toCircleChains_comp_transfer_f`). -/
theorem toCircleChains_comp_transfer :
    Cochain.ofHom (toCircleChains P R e τ hτ w ≫ (circleChains.transfer R).app P) =
      -((ChainComplex.extendTruncateCochain (transfer (CirclePair.forget.obj P).fst R w ≫
          ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
            (MFSet.simplicialChainsIso (CirclePair.forget.obj P).fst R).hom))).comp
        (Cochain.ofHom (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj P)))
        (add_zero 1)).rightShift 1 0 (zero_add 1) := by
  rw [circleChains.transfer_app, ← Category.assoc, toCircleChains_comp_triangleMor₃,
    ← Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_apply,
    Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.rightShift_coe, Cocycle.postcomp_coe,
    Cocycle.coe_neg, Cochain.neg_comp, transferTriangulationCocycle_comp_proj,
    Cochain.rightShift_neg]

/-- **`toCircleChains` followed by the transfer, in each degree** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. From the cochain degree $-(n+1)$ of the equivariant chains of degree `n`, the
chain map `toCircleChains P R e τ hτ w` followed by the transfer `(circleChains.transfer R).app P`
is $(-1)^n$ times the transfer for `X` followed by the triangulation map of `τ` and the
isomorphism with singular chains in degree `n`, read through the identifications of the terms of
the extensions and of the shift, followed by the quotient map to the relative chains of `P`. -/
theorem toCircleChains_comp_transfer_f (n : ℕ) {p : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p) :
    (toCircleChains P R e τ hτ w ≫ (circleChains.transfer R).app P).f p =
      (n : ℤ).negOnePow •
        ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).hom ≫
          (transfer (CirclePair.forget.obj P).fst R w ≫
            ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
              (MFSet.simplicialChainsIso (CirclePair.forget.obj P).fst R).hom)).f n ≫
          (((singularChains R).obj (CirclePair.forget.obj P).fst).extendXIso _
            (by rw [embeddingUpIntLE_f] at hp ⊢; omega)).inv ≫
          (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj P)).f (p + 1) ≫
          (((circleChains.chainsFunctor (ModuleCat.{0} R) 1).obj
            (ModuleCat.of R R, CirclePair.forget.obj P)).shiftFunctorObjXIso 1 p (p + 1)
              rfl).inv) := by
  have hq : (embeddingUpIntLE 1).f (n + 1) = p + 1 := by rw [embeddingUpIntLE_f] at hp ⊢; omega
  have h := Cochain.congr_v (toCircleChains_comp_transfer P R e τ hτ w) p p (add_zero p)
  rw [Cochain.ofHom_v] at h
  rw [h, Cochain.neg_v, Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ChainComplex.extendTruncateCochain_v _ n hp hq rfl]
  simp only [Category.assoc, Units.smul_def, Preadditive.zsmul_comp, ← neg_zsmul,
    Int.negOnePow_succ, Units.val_neg, neg_neg]

end CircleMFSet

end SymplecticGeometry
