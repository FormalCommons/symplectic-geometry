/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitProd
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitComap
import TauCeti.Topology.Homotopy.Contractible

/-!
# The Borel construction through a contractible principal space

Let `Circle` act continuously on spaces `X` and `E`, with `E` contractible and its orbit
projection a principal `Circle`-bundle (`SymplecticGeometry.HasPrincipalOrbitBundle`). Then the
orbit space $(X \times E)/S^1$ of the diagonal action has the singular homology of the Borel
construction $B(X) = (X \times ES^1)/S^1$ of the circle pair $(X, \emptyset)$
(`circleBorel.baseSpace`), naturally in continuous equivariant maps of `X`.

The isomorphism `circleBorel.universalHomologyIso` comes from a zigzag of maps of orbit spaces out
of $W = (X \times E) \times ES^1$:

* `circleBorel.universalFst`: $W/S^1 \to (X \times E)/S^1$, induced by the first projection. The
  orbit projection of $X \times E$ is a principal bundle, pulled back from that of `E` along the
  second projection (`HasPrincipalOrbitBundle.comap`), and $ES^1$ is contractible.
* `circleBorel.universalSnd`: $W/S^1 \to B(X)$, induced by $((x, e), u) \mapsto (x, u)$. Up to the
  homeomorphism of orbit spaces `circleBorel.universalSwapIso` that reorders $W$ as
  $E(X) \times E$, it is the projection $(E(X) \times E)/S^1 \to E(X)/S^1$; the orbit projection
  of $E(X)$ is a principal bundle (`circleBorel.hasPrincipalOrbitBundle`), and `E` is
  contractible.

Both maps are thus projections of orbit spaces of products over a principal orbit bundle with
contractible fibre, which induce isomorphisms on singular homology
(`HasPrincipalOrbitBundle.isIso_singularHomologyMap_orbitProdFstHom`). The isomorphism is the
inverse of the first composed with the second. Both maps commute with the maps induced by a
continuous equivariant map `f : X → X'`, which gives the naturality
(`circleBorel.universalHomologyIso_hom_naturality`).

The same two maps, read on $((X \times ES^1) \times E)/S^1$ through the map
`circleBorel.prodSwap` that reorders the factors, are the projections that forget `E`
(`circleBorel.prodFstBase`) and $ES^1$. Hence, on the homology of singular chains, the first is
the second followed by `circleBorel.universalChainsHomologyIso`
(`circleBorel.homologyMap_prodFstBase`).

This is the comparison of the two Borel constructions behind Pardon's identification of the
homology of the chains of an $S^1$-MF-set with equivariant homology: there `E` is the space of a
circle MF-set.

## Main definitions

* `SymplecticGeometry.circleBorel.universalFst`, `SymplecticGeometry.circleBorel.universalSnd`:
  the two maps of the zigzag.
* `SymplecticGeometry.circleBorel.universalHomologyIso`: the isomorphism
  $H_n((X \times E)/S^1; M) \cong H_n(B(X); M)$.
* `SymplecticGeometry.circleBorel.universalChainsHomologyIso`: the same isomorphism for
  coefficients in a ring `k`, between the homologies of the singular chains `singularChains k`.
* `SymplecticGeometry.circleBorel.prodFstBase`: the map
  $((X \times ES^1) \times E)/S^1 \to B(X)$ of orbit spaces that forgets `E`.

## Main results

* `SymplecticGeometry.circleBorel.universalHomologyIso_hom_naturality`: its naturality in
  continuous equivariant maps of `X`, through the map `SymplecticGeometry.orbitProdMap` of
  orbit spaces of `f × id`.
* `SymplecticGeometry.circleBorel.universalChainsHomologyIso_hom_naturality`: the same for
  `universalChainsHomologyIso`, with the maps on the homology of singular chains.
* `SymplecticGeometry.circleBorel.homologyMap_prodFstBase`: on the homology of singular chains,
  the projection that forgets `E` is the projection that forgets $ES^1$ followed by
  `universalChainsHomologyIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

noncomputable section

open CategoryTheory MulAction

namespace SymplecticGeometry

open CirclePair

namespace circleBorel
universe u

variable (X E : Type u) [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace E]
  [MulAction Circle E]

/-- The homeomorphism $(X \times E) \times ES^1 \cong E(X) \times E$ that reorders the factors,
`((x, e), u) ↦ ((x, u), e)`, for the total space $E(X)$ of the circle pair $(X, \emptyset)$. -/
def universalSwapHomeomorph [ContinuousSMul Circle X] :
    (X × E) × ULift.{u} circleUniversalSpace ≃ₜ totalSpace (ofSpace (TopCat.of X)) × E :=
  (Homeomorph.prodAssoc X E _).trans ((Homeomorph.prodCongr
    (ofSpaceHomeomorph (TopCat.of X)).symm (Homeomorph.prodComm _ _)).trans
      (Homeomorph.prodAssoc _ _ _).symm)

/-- The equivariant map $(X \times E) \times ES^1 \to E(X) \times E$ that reorders the factors,
`((x, e), u) ↦ ((x, u), e)`: the homeomorphism `universalSwapHomeomorph` as an equivariant map. -/
def universalSwap [ContinuousSMul Circle X] :
    (X × E) × ULift.{u} circleUniversalSpace →[Circle]
      totalSpace (ofSpace (TopCat.of X)) × E where
  toFun := universalSwapHomeomorph X E
  map_smul' g p := by
    refine Prod.ext (totalSpace.ext ?_ rfl) rfl
    have h := smul_fst (ofSpace (TopCat.of X)) g ((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2)
    rw [ofSpace_act_fst_apply', Homeomorph.apply_symm_apply] at h
    exact h.symm

variable [ContinuousSMul Circle X]

/-- As a function, `universalSwap` is the homeomorphism `universalSwapHomeomorph`. -/
lemma coe_universalSwap : ⇑(universalSwap X E) = universalSwapHomeomorph X E :=
  (rfl)

-- Not `@[simp]`: its right side is a point of `totalSpace _` written as a pair; see the
-- implementation notes of `Circle/Chains/Borel/Basic.lean`.
lemma universalSwap_apply (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalSwap X E p = (((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2), p.1.2) :=
  (rfl)

/-- The homeomorphism of orbit spaces $W/S^1 \cong (E(X) \times E)/S^1$ induced by
`universalSwapHomeomorph`, for $W = (X \times E) \times ES^1$, as an isomorphism in `TopCat`. -/
def universalSwapIso :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ≅
      TopCat.of (orbitRel.Quotient Circle (totalSpace (ofSpace (TopCat.of X)) × E)) :=
  TopCat.isoOfHomeo <| Homeomorph.Quotient.congr (universalSwapHomeomorph X E) fun a b ↦ by
    rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
    refine exists_congr fun g ↦ ?_
    rw [← (universalSwapHomeomorph X E).injective.eq_iff, ← coe_universalSwap, map_smul]

/-- `universalSwapIso` sends the orbit of `p` to the orbit of `universalSwap X E p`. -/
-- The map is applied as a continuous map between the orbit spaces, not between the `TopCat.of`
-- objects: `simp` reduces those carriers in the goal before it tries post-lemmas, but not in the
-- index of a lemma, so at the unreduced types the lemma would never fire.
@[simp]
lemma universalSwapIso_hom_mk (p : (X × E) × ULift.{u} circleUniversalSpace) :
    DFunLike.coe (F := C(orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace),
        orbitRel.Quotient Circle (totalSpace (ofSpace (TopCat.of X)) × E)))
      (universalSwapIso X E).hom.hom (Quotient.mk _ p) = Quotient.mk _ (universalSwap X E p) :=
  (rfl)

/-- The equivariant map $(X \times E) \times ES^1 \to E(X)$, `((x, e), u) ↦ (x, u)`. -/
def universalProj :
    (X × E) × ULift.{u} circleUniversalSpace →[Circle] totalSpace (ofSpace (TopCat.of X)) :=
  (MulActionHom.fst Circle _ E).comp (universalSwap X E)

-- Not `@[simp]`, for the reason given at `universalSwap_apply`.
lemma universalProj_apply (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalProj X E p = ((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2) :=
  (rfl)

/-- The map of orbit spaces $W/S^1 \to B(X)$, for $W = (X \times E) \times ES^1$ and the Borel
construction $B(X)$ of the circle pair $(X, \emptyset)$, induced by `universalProj`,
`((x, e), u) ↦ (x, u)`. -/
def universalSnd :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ⟶
      baseSpace (ofSpace (TopCat.of X)) :=
  TopCat.ofHom ((universalProj X E).orbitRelQuotientContinuousMap
    (universalSwapHomeomorph X E).continuous.fst)

/-- `universalSnd` sends the orbit of `((x, e), u)` to the orbit of `(x, u)`. -/
-- The domain of the continuous map is the orbit space, as at `universalSwapIso_hom_mk`.
@[simp]
lemma universalSnd_mk (p : (X × E) × ULift.{u} circleUniversalSpace) :
    DFunLike.coe (F := C(orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace),
        baseSpace (ofSpace (TopCat.of X))))
      (universalSnd X E).hom (Quotient.mk _ p) = quotientMap _ (universalProj X E p) :=
  (MulActionHom.orbitRelQuotientContinuousMap_mk _ _ p).trans (quotientMap_apply _ _).symm

/-- `universalSnd` is the homeomorphism `universalSwapIso` followed by the projection
$(E(X) \times E)/S^1 \to E(X)/S^1$. -/
lemma universalSwapIso_hom_comp_orbitProdFstHom :
    (universalSwapIso X E).hom ≫ orbitProdFstHom Circle (totalSpace (ofSpace (TopCat.of X))) E =
      universalSnd X E := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, universalSwapIso_hom_mk]
    exact (MulActionHom.orbitRelQuotientContinuousMap_mk _ _ _).trans
      (MulActionHom.orbitRelQuotientContinuousMap_mk (universalProj X E) _ p).symm

/-! ### Reordering the factors, and the projection that forgets `E` -/

/-- The equivariant map $(X \times ES^1) \times E \to (X \times E) \times ES^1$ that reorders the
factors, `((x, u), e) ↦ ((x, e), u)`. -/
def prodSwapHom :
    (X × ULift.{u} circleUniversalSpace) × E →[Circle] (X × E) × ULift.{u} circleUniversalSpace
    where
  toFun p := ((p.1.1, p.2), p.1.2)
  map_smul' _ _ := rfl

/-- The map of orbit spaces
$((X \times ES^1) \times E)/S^1 \to ((X \times E) \times ES^1)/S^1$ induced by `prodSwapHom`,
`((x, u), e) ↦ ((x, e), u)`. -/
def prodSwap :
    TopCat.of (orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E)) ⟶
      TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) :=
  TopCat.ofHom ((prodSwapHom X E).orbitRelQuotientContinuousMap
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)))

omit [ContinuousSMul Circle X] in
/-- `prodSwap` sends the orbit of `((x, u), e)` to the orbit of `((x, e), u)`. -/
-- The domain of the continuous map is the orbit space, as at `universalSwapIso_hom_mk`.
@[simp]
lemma prodSwap_mk (p : (X × ULift.{u} circleUniversalSpace) × E) :
    DFunLike.coe (F := C(orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E),
        orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)))
      (prodSwap X E).hom (Quotient.mk _ p) = Quotient.mk _ ((p.1.1, p.2), p.1.2) :=
  MulActionHom.orbitRelQuotientContinuousMap_mk _ _ p

/-- The map of orbit spaces $((X \times ES^1) \times E)/S^1 \to B(X)$, to the Borel construction
of the circle pair $(X, \emptyset)$, that forgets `E`, `((x, u), e) ↦ (x, u)`: `prodSwap`
followed by `universalSnd`. -/
def prodFstBase :
    TopCat.of (orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E)) ⟶
      baseSpace (ofSpace (TopCat.of X)) :=
  prodSwap X E ≫ universalSnd X E

lemma prodFstBase_def : prodFstBase X E = prodSwap X E ≫ universalSnd X E :=
  (rfl)

/-- `prodFstBase` sends the orbit of `((x, u), e)` to the orbit of `(x, u)`. -/
-- The domain of the continuous map is the orbit space, as at `universalSnd_mk`.
@[simp]
lemma prodFstBase_mk (p : (X × ULift.{u} circleUniversalSpace) × E) :
    DFunLike.coe (F := C(orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E),
        baseSpace (ofSpace (TopCat.of X))))
      (prodFstBase X E).hom (Quotient.mk _ p) =
        quotientMap _ ((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.1.2) := by
  rw [prodFstBase_def, CategoryTheory.comp_apply, prodSwap_mk, universalSnd_mk,
    universalProj_apply]

/-- `prodFstBase` is the map of orbit spaces induced by the first projection
$(X \times ES^1) \times E \to X \times ES^1$, followed by the inverse of
`baseSpaceOfSpaceHomeomorph`. -/
-- The domain of the continuous map is the orbit space, as at `universalSnd_mk`.
lemma prodFstBase_apply
    (q : orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E)) :
    DFunLike.coe (F := C(orbitRel.Quotient Circle ((X × ULift.{u} circleUniversalSpace) × E),
        baseSpace (ofSpace (TopCat.of X))))
      (prodFstBase X E).hom q =
        (baseSpaceOfSpaceHomeomorph X).symm
          ((MulActionHom.fst Circle (X × ULift.{u} circleUniversalSpace)
            E).orbitRelQuotientContinuousMap continuous_fst q) := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
  refine (prodFstBase_mk X E p).trans ?_
  rw [← totalSpaceOfSpaceHomeomorph_symm_apply, ← baseSpaceOfSpaceHomeomorph_symm_mk]
  -- `orbitRelQuotientContinuousMap_mk` cannot be rewritten here, as `continuous_fst` is stated
  -- for `Prod.fst` and not for the coercion of `MulActionHom.fst`.
  exact congrArg _ ((MulActionHom.orbitRelQuotientContinuousMap_mk _ _ p).trans
    (congrArg (Quotient.mk _) (congrFun (MulActionHom.fst_apply _ _ _) p))).symm

variable [ContinuousSMul Circle E]

/-- The map of orbit spaces $W/S^1 \to (X \times E)/S^1$, for $W = (X \times E) \times ES^1$,
induced by the first projection. -/
abbrev universalFst :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ⟶
      TopCat.of (orbitRel.Quotient Circle (X × E)) :=
  orbitProdFstHom Circle (X × E) (ULift.{u} circleUniversalSpace)

omit [ContinuousSMul Circle X] [ContinuousSMul Circle E] in
/-- `prodSwap` followed by `universalFst` is the map of orbit spaces
$((X \times ES^1) \times E)/S^1 \to (X \times E)/S^1$ of the first projection
$X \times ES^1 \to X$ (`orbitProdMap`): both forget $ES^1$. -/
@[reassoc]
lemma prodSwap_comp_universalFst
    (hfst : ∀ (c : Circle) (x : X × ULift.{u} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    prodSwap X E ≫ universalFst X E = TopCat.ofHom (orbitProdMap E ContinuousMap.fst hfst) := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, prodSwap_mk]
    exact (MulActionHom.orbitRelQuotientContinuousMap_mk _ _ _).trans
      (orbitProdMap_mk _ hfst p).symm

variable {R : Type*} [Ring R] (M : ModuleCat.{u} R) (n : ℕ)

/-- If the orbit projection of `E` is a principal bundle, `universalFst` induces isomorphisms on
singular homology. -/
lemma isIso_singularHomologyMap_universalFst (hE : HasPrincipalOrbitBundle Circle E) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalFst X E)) :=
  (hE.comap (MulActionHom.snd Circle X E) continuous_snd).isIso_singularHomologyMap_orbitProdFstHom
    M n

/-- If `E` is contractible, `universalSnd` induces isomorphisms on singular homology. -/
instance isIso_singularHomologyMap_universalSnd [ContractibleSpace E] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalSnd X E)) := by
  have := (hasPrincipalOrbitBundle (ofSpace (TopCat.of X))
    ).isIso_singularHomologyMap_orbitProdFstHom (F := E) M n
  have h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalSnd X E) =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (universalSwapIso X E).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (orbitProdFstHom Circle (totalSpace (ofSpace (TopCat.of X))) E) := by
    rw [← Functor.map_comp, universalSwapIso_hom_comp_orbitProdFstHom]
    -- `rfl`: the two sides differ only in that one types the target of `universalSnd` as
    -- `baseSpace _` and the other as the orbit space, which agree after unfolding `baseSpace`.
    rfl
  rw [h]
  exact IsIso.comp_isIso' inferInstance this

variable [ContractibleSpace E] (hE : HasPrincipalOrbitBundle Circle E)

/-- **The Borel construction through a contractible principal space.** For spaces `X` and `E`
with continuous actions of `Circle`, with `E` contractible and its orbit projection a principal
bundle, the singular homology of the orbit space $(X \times E)/S^1$ of the diagonal action is that
of the Borel construction $B(X) = (X \times ES^1)/S^1$, with coefficients in any module `M`: the
inverse of the isomorphism induced by `universalFst`, followed by that induced by
`universalSnd`. -/
def universalHomologyIso :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj
        (TopCat.of (orbitRel.Quotient Circle (X × E))) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj
        (baseSpace (ofSpace (TopCat.of X))) :=
  haveI := isIso_singularHomologyMap_universalFst X E M n hE
  (asIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalFst X E))).symm ≪≫
    asIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalSnd X E))

/-- The map induced by `universalFst`, followed by `universalHomologyIso`, is the map induced by
`universalSnd`. -/
@[reassoc]
lemma singularHomologyMap_universalFst_comp_universalHomologyIso_hom :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (universalFst X E) ≫ (universalHomologyIso X E M n hE).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (universalSnd X E) := by
  simp [universalHomologyIso]

section Naturality

variable {X E} {X' : Type u} [TopologicalSpace X'] [MulAction Circle X']
  [ContinuousSMul Circle X']
  (f : C(X, X')) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)

omit [ContinuousSMul Circle X] [ContinuousSMul Circle E] [ContractibleSpace E]
  [ContinuousSMul Circle X'] in
/-- `universalFst` commutes with the maps of orbit spaces induced by a continuous equivariant map
`f : X → X'`: by `f × id` on $(X \times E)/S^1$, and by `(f × id) × id` on $W/S^1$. -/
@[reassoc]
lemma universalFst_naturality :
    universalFst X E ≫ TopCat.ofHom (orbitProdMap E f hf) =
      TopCat.ofHom (orbitProdMap (ULift.{u} circleUniversalSpace)
        (f.prodMap (ContinuousMap.id E)) fun g p ↦ Prod.ext (by simp [hf]) (by simp)) ≫
        universalFst X' E := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
    exact (congrArg (orbitProdMap E f hf)
      (MulActionHom.orbitRelQuotientContinuousMap_mk _ _ p)).trans
      ((orbitProdMap_mk f hf _).trans
        ((MulActionHom.orbitRelQuotientContinuousMap_mk
          (MulActionHom.fst Circle (X' × E) (ULift.{u} circleUniversalSpace)) continuous_fst
          ((f p.1.1, p.1.2), p.2)).symm.trans
          (congrArg (universalFst X' E) (orbitProdMap_mk (F := ULift.{u} circleUniversalSpace)
            (f.prodMap (ContinuousMap.id E)) _ p).symm)))

omit [ContinuousSMul Circle E] [ContractibleSpace E] in
/-- `universalSnd` commutes with the maps induced by a continuous equivariant map `f : X → X'`:
by `(f × id) × id` on $W/S^1$, and on the Borel constructions (`circleBorel.baseSpaceMap`). -/
@[reassoc]
lemma universalSnd_naturality :
    universalSnd X E ≫ baseSpaceMap (ofSpaceHom (TopCat.ofHom f) hf) =
      TopCat.ofHom (orbitProdMap (ULift.{u} circleUniversalSpace)
        (f.prodMap (ContinuousMap.id E)) fun g p ↦ Prod.ext (by simp [hf]) (by simp)) ≫
        universalSnd X' E := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, TopCat.ofHom_apply, orbitProdMap_mk,
      universalSnd_mk, universalSnd_mk, baseSpaceMap_quotientMap_apply]
    refine congrArg _ (totalSpace.ext ?_ (totalSpaceMap_snd _ _))
    exact (totalSpaceMap_fst _ _).trans
      ((forget_map_ofSpaceHom_fst_apply' (TopCat.ofHom f) hf _).trans
        (by simp [universalProj_apply]))

/-- **Naturality of `universalHomologyIso`.** For a continuous equivariant map `f : X → X'`, the
isomorphisms `universalHomologyIso` of `X` and `X'` commute with the maps induced on singular
homology by the map $(X \times E)/S^1 \to (X' \times E)/S^1$ of orbit spaces of `f × id`
(`SymplecticGeometry.orbitProdMap`) and by the map $B(X) \to B(X')$ of Borel constructions
(`circleBorel.baseSpaceMap`). -/
@[reassoc]
theorem universalHomologyIso_hom_naturality :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (TopCat.ofHom (orbitProdMap E f hf)) ≫ (universalHomologyIso X' E M n hE).hom =
      (universalHomologyIso X E M n hE).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (baseSpaceMap (ofSpaceHom (TopCat.ofHom f) hf)) := by
  have := isIso_singularHomologyMap_universalFst X E M n hE
  rw [← cancel_epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (universalFst X E)), singularHomologyMap_universalFst_comp_universalHomologyIso_hom_assoc,
    ← Functor.map_comp_assoc, universalFst_naturality, Functor.map_comp_assoc,
    singularHomologyMap_universalFst_comp_universalHomologyIso_hom, ← Functor.map_comp,
    ← Functor.map_comp, universalSnd_naturality]

end Naturality

/-! ### The form through the homology of singular chains -/

section Chains

variable (k : Type u) [Ring k]

/-- **`universalHomologyIso` on the homology of singular chains.** For coefficients in the ring
`k` itself, the isomorphism `circleBorel.universalHomologyIso`
$H_n((X \times E)/S^1; k) \cong H_n(B(X); k)$, with its source and target written as the
homology of the singular chains `TauCeti.singularChains k`, where chain maps to singular chains
land. The two forms of these modules agree only after unfolding
`AlgebraicTopology.singularHomologyFunctor` (`TauCeti.singularHomologyFunctor_obj_obj`), so
`rw` and `simp` can rewrite composites with such chain maps only in this form. -/
def universalChainsHomologyIso :
    ((TauCeti.singularChains k).obj (TopCat.of (orbitRel.Quotient Circle (X × E)))).homology n ≅
      ((TauCeti.singularChains k).obj (baseSpace (ofSpace (TopCat.of X)))).homology n :=
  universalHomologyIso X E (ModuleCat.of k k) n hE

/-- `universalChainsHomologyIso` is `universalHomologyIso` with coefficients `ModuleCat.of k k`,
read between the same modules written in another form. -/
lemma universalChainsHomologyIso_hom_eq :
    (universalChainsHomologyIso X E n hE k).hom =
      (universalHomologyIso X E (ModuleCat.of k k) n hE).hom :=
  (rfl)

/-- The inverse of `universalChainsHomologyIso` is that of `universalHomologyIso` with
coefficients `ModuleCat.of k k`. -/
lemma universalChainsHomologyIso_inv_eq :
    (universalChainsHomologyIso X E n hE k).inv =
      (universalHomologyIso X E (ModuleCat.of k k) n hE).inv :=
  (rfl)

/-- The map on the homology of singular chains induced by `universalFst`, followed by
`universalChainsHomologyIso`, is the map induced by `universalSnd`. -/
@[reassoc]
lemma homologyMap_universalFst_comp_universalChainsHomologyIso_hom :
    HomologicalComplex.homologyMap ((TauCeti.singularChains k).map (universalFst X E)) n ≫
        (universalChainsHomologyIso X E n hE k).hom =
      HomologicalComplex.homologyMap ((TauCeti.singularChains k).map (universalSnd X E)) n :=
  singularHomologyMap_universalFst_comp_universalHomologyIso_hom X E (ModuleCat.of k k) n hE

/-- **The projection that forgets `E`, on homology.** If `E` is contractible and its orbit
projection is a principal bundle, the map on the homology of singular chains of `prodFstBase`,
$((X \times ES^1) \times E)/S^1 \to B(X)$, is that of the map
$((X \times ES^1) \times E)/S^1 \to (X \times E)/S^1$ of the first projection
$X \times ES^1 \to X$, followed by `universalChainsHomologyIso`. -/
theorem homologyMap_prodFstBase
    (hfst : ∀ (c : Circle) (x : X × ULift.{u} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    HomologicalComplex.homologyMap ((TauCeti.singularChains k).map (prodFstBase X E)) n =
      HomologicalComplex.homologyMap
          ((TauCeti.singularChains k).map
            (TopCat.ofHom (orbitProdMap E ContinuousMap.fst hfst))) n ≫
        (universalChainsHomologyIso X E n hE k).hom := by
  rw [prodFstBase_def, ← prodSwap_comp_universalFst X E hfst, Functor.map_comp,
    Functor.map_comp, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc, homologyMap_universalFst_comp_universalChainsHomologyIso_hom]

variable {X E} {X' : Type u} [TopologicalSpace X'] [MulAction Circle X']
  [ContinuousSMul Circle X']
  (f : C(X, X')) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)

/-- **Naturality of `universalChainsHomologyIso`.** For a continuous equivariant map
`f : X → X'`, the isomorphisms `universalChainsHomologyIso` of `X` and `X'` commute with the maps
on the homology of singular chains of the map $(X \times E)/S^1 \to (X' \times E)/S^1$ of orbit
spaces of `f × id` (`SymplecticGeometry.orbitProdMap`) and of the map $B(X) \to B(X')$ of Borel
constructions (`circleBorel.baseSpaceMap`). -/
@[reassoc]
theorem universalChainsHomologyIso_hom_naturality :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (orbitProdMap E f hf))) n ≫
        (universalChainsHomologyIso X' E n hE k).hom =
      (universalChainsHomologyIso X E n hE k).hom ≫
        HomologicalComplex.homologyMap
          ((TauCeti.singularChains k).map (baseSpaceMap (ofSpaceHom (TopCat.ofHom f) hf))) n :=
  universalHomologyIso_hom_naturality (ModuleCat.of k k) n hE f hf

end Chains

end circleBorel

end SymplecticGeometry

end
