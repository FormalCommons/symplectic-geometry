/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitProd
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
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

This is the comparison of the two Borel constructions behind Pardon's identification of the
homology of the chains of an $S^1$-MF-set with equivariant homology: there `E` is the space of a
circle MF-set.

## Main definitions

* `SymplecticGeometry.circleBorel.universalFst`, `SymplecticGeometry.circleBorel.universalSnd`:
  the two maps of the zigzag.
* `SymplecticGeometry.circleBorel.universalHomologyIso`: the isomorphism
  $H_n((X \times E)/S^1; M) \cong H_n(B(X); M)$.

## Main results

* `SymplecticGeometry.circleBorel.universalHomologyIso_hom_naturality`: its naturality in
  continuous equivariant maps of `X`, through the map `circleBorel.prodOrbitMap` of
  orbit spaces of `f × id`.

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

/-- The equivariant map $(X \times E) \times ES^1 \to E(X) \times E$ that reorders the factors,
`((x, e), u) ↦ ((x, u), e)`, for the total space $E(X)$ of the circle pair $(X, \emptyset)$. -/
def universalSwap [ContinuousSMul Circle X] :
    (X × E) × ULift.{u} circleUniversalSpace →[Circle]
      totalSpace (ofSpace (TopCat.of X)) × E where
  toFun p := (((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2), p.1.2)
  map_smul' g p := by
    refine Prod.ext (totalSpace.ext ?_ rfl) rfl
    have h := smul_fst (ofSpace (TopCat.of X)) g ((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2)
    rw [ofSpace_act_fst_apply', Homeomorph.apply_symm_apply] at h
    exact h.symm

/-- The inverse of `universalSwap`, `((x, u), e) ↦ ((x, e), u)`. -/
def universalSwapInv [ContinuousSMul Circle X] :
    totalSpace (ofSpace (TopCat.of X)) × E →[Circle]
      (X × E) × ULift.{u} circleUniversalSpace where
  toFun p := ((ofSpaceHomeomorph (TopCat.of X) p.1.1, p.2), p.1.2)
  map_smul' g p := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    rw [Prod.smul_fst, smul_fst, ofSpace_act_fst_apply', Homeomorph.apply_symm_apply]
    rfl

variable [ContinuousSMul Circle X]

-- Not `@[simp]`: its right side is a point of `totalSpace _` written as a pair; see the
-- implementation notes of `Circle/Chains/Borel/Basic.lean`.
omit [TopologicalSpace E] in
lemma universalSwap_apply (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalSwap X E p = (((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2), p.1.2) :=
  (rfl)

omit [TopologicalSpace E] in
@[simp]
lemma universalSwapInv_apply (p : totalSpace (ofSpace (TopCat.of X)) × E) :
    universalSwapInv X E p = ((ofSpaceHomeomorph (TopCat.of X) p.1.1, p.2), p.1.2) :=
  (rfl)

/-- `universalSwap` is continuous. -/
lemma continuous_universalSwap : Continuous (universalSwap X E) :=
  (((ofSpaceHomeomorph (TopCat.of X)).symm.continuous.comp
    (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)

/-- `universalSwapInv` is continuous. -/
lemma continuous_universalSwapInv : Continuous (universalSwapInv X E) :=
  (((ofSpaceHomeomorph (TopCat.of X)).continuous.comp
    (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)

omit [TopologicalSpace E] in
/-- `universalSwapInv` is a left inverse of `universalSwap`. -/
lemma universalSwapInv_comp_universalSwap :
    (universalSwapInv X E).comp (universalSwap X E) = MulActionHom.id Circle := by
  refine MulActionHom.ext fun p ↦ ?_
  exact Prod.ext (Prod.ext (Homeomorph.apply_symm_apply _ _) rfl) rfl

omit [TopologicalSpace E] in
/-- `universalSwapInv` is a right inverse of `universalSwap`. -/
lemma universalSwap_comp_universalSwapInv :
    (universalSwap X E).comp (universalSwapInv X E) = MulActionHom.id Circle := by
  refine MulActionHom.ext fun p ↦ ?_
  exact Prod.ext (totalSpace.ext (Homeomorph.symm_apply_apply _ _) rfl) rfl

/-- The homeomorphism of orbit spaces $W/S^1 \cong (E(X) \times E)/S^1$ induced by
`universalSwap`, for $W = (X \times E) \times ES^1$, as an isomorphism in `TopCat`. -/
def universalSwapIso :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ≅
      TopCat.of (orbitRel.Quotient Circle (totalSpace (ofSpace (TopCat.of X)) × E)) where
  hom := TopCat.ofHom ⟨_, (universalSwap X E).continuous_orbitRelQuotientMap
    (continuous_universalSwap X E)⟩
  inv := TopCat.ofHom ⟨_, (universalSwapInv X E).continuous_orbitRelQuotientMap
    (continuous_universalSwapInv X E)⟩
  hom_inv_id := by
    ext q
    exact congrFun ((MulActionHom.orbitRelQuotientMap_comp _ _).symm.trans <| by
      rw [universalSwapInv_comp_universalSwap, MulActionHom.orbitRelQuotientMap_id]; simp) q
  inv_hom_id := by
    ext q
    exact congrFun ((MulActionHom.orbitRelQuotientMap_comp _ _).symm.trans <| by
      rw [universalSwap_comp_universalSwapInv, MulActionHom.orbitRelQuotientMap_id]; simp) q

/-- The equivariant map $(X \times E) \times ES^1 \to E(X)$, `((x, e), u) ↦ (x, u)`. -/
def universalProj :
    (X × E) × ULift.{u} circleUniversalSpace →[Circle] totalSpace (ofSpace (TopCat.of X)) :=
  (MulActionHom.fst Circle _ E).comp (universalSwap X E)

-- Not `@[simp]`, for the reason given at `universalSwap_apply`.
omit [TopologicalSpace E] in
lemma universalProj_apply (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalProj X E p = ((ofSpaceHomeomorph (TopCat.of X)).symm p.1.1, p.2) :=
  (rfl)

/-- The map of orbit spaces $W/S^1 \to B(X)$, for $W = (X \times E) \times ES^1$ and the Borel
construction $B(X)$ of the circle pair $(X, \emptyset)$, induced by `universalProj`,
`((x, e), u) ↦ (x, u)`. -/
def universalSnd :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ⟶
      baseSpace (ofSpace (TopCat.of X)) :=
  TopCat.ofHom ⟨_, (universalProj X E).continuous_orbitRelQuotientMap
    ((continuous_universalSwap X E).fst)⟩

/-- `universalSnd` sends the orbit of `((x, e), u)` to the orbit of `(x, u)`. -/
@[simp]
lemma universalSnd_mk (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalSnd X E (Quotient.mk _ p) = quotientMap _ (universalProj X E p) :=
  (MulActionHom.orbitRelQuotientMap_mk _ p).trans (quotientMap_apply _ _).symm

/-- `universalSnd` is the homeomorphism `universalSwapIso` followed by the projection
$(E(X) \times E)/S^1 \to E(X)/S^1$. -/
lemma universalSwapIso_hom_comp_orbitProdFstHom :
    (universalSwapIso X E).hom ≫ orbitProdFstHom Circle (totalSpace (ofSpace (TopCat.of X))) E =
      universalSnd X E := by
  ext q
  exact congrFun (MulActionHom.orbitRelQuotientMap_comp _ _).symm q

variable [ContinuousSMul Circle E]

/-- The map of orbit spaces $W/S^1 \to (X \times E)/S^1$, for $W = (X \times E) \times ES^1$,
induced by the first projection. -/
abbrev universalFst :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ⟶
      TopCat.of (orbitRel.Quotient Circle (X × E)) :=
  orbitProdFstHom Circle (X × E) (ULift.{u} circleUniversalSpace)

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

/-- The map of orbit spaces $(X \times E)/S^1 \to (X' \times E)/S^1$ induced by a continuous
equivariant map `f : X → X'`, that is, by the equivariant map `f × id`. For `E` the space of a
circle MF-set `Y`, its underlying map is `CircleMFSet.orbitProdMap Y f hf`. -/
def prodOrbitMap :
    TopCat.of (orbitRel.Quotient Circle (X × E)) ⟶ TopCat.of (orbitRel.Quotient Circle (X' × E)) :=
  TopCat.ofHom ⟨_, (MulActionHom.prodMap ⟨f, hf⟩
    (MulActionHom.id Circle (X := E))).continuous_orbitRelQuotientMap
      (f.continuous.prodMap continuous_id)⟩

omit [ContinuousSMul Circle X] [ContinuousSMul Circle E] [ContractibleSpace E]
  [ContinuousSMul Circle X'] in
/-- `prodOrbitMap f hf` sends the orbit of `(x, e)` to the orbit of `(f x, e)`. -/
@[simp]
lemma prodOrbitMap_mk (p : X × E) :
    prodOrbitMap (E := E) f hf (Quotient.mk _ p) = Quotient.mk _ (f p.1, p.2) :=
  MulActionHom.orbitRelQuotientMap_mk _ p

/-- The map of orbit spaces $W/S^1 \to W'/S^1$, for $W = (X \times E) \times ES^1$ and
$W' = (X' \times E) \times ES^1$, induced by a continuous equivariant map `f : X → X'`, that is,
by the equivariant map `(f × id) × id`. -/
def universalOrbitMap :
    TopCat.of (orbitRel.Quotient Circle ((X × E) × ULift.{u} circleUniversalSpace)) ⟶
      TopCat.of (orbitRel.Quotient Circle ((X' × E) × ULift.{u} circleUniversalSpace)) :=
  TopCat.ofHom ⟨_, (MulActionHom.prodMap (MulActionHom.prodMap ⟨f, hf⟩
    (MulActionHom.id Circle (X := E))) (MulActionHom.id Circle)).continuous_orbitRelQuotientMap
      ((f.continuous.prodMap continuous_id).prodMap continuous_id)⟩

omit [ContinuousSMul Circle X] [ContinuousSMul Circle E] [ContractibleSpace E]
  [ContinuousSMul Circle X'] in
/-- `universalOrbitMap f hf` sends the orbit of `((x, e), u)` to the orbit of `((f x, e), u)`. -/
@[simp]
lemma universalOrbitMap_mk (p : (X × E) × ULift.{u} circleUniversalSpace) :
    universalOrbitMap (E := E) f hf (Quotient.mk _ p) = Quotient.mk _ ((f p.1.1, p.1.2), p.2) :=
  MulActionHom.orbitRelQuotientMap_mk _ p

omit [ContinuousSMul Circle X] [ContinuousSMul Circle E] [ContractibleSpace E]
  [ContinuousSMul Circle X'] in
/-- `universalFst` commutes with the maps of orbit spaces induced by a continuous equivariant map
`f : X → X'`. -/
@[reassoc]
lemma universalFst_naturality :
    universalFst X E ≫ prodOrbitMap f hf = universalOrbitMap f hf ≫ universalFst X' E := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, universalOrbitMap_mk]
    simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, MulActionHom.orbitRelQuotientMap_mk]
    exact prodOrbitMap_mk f hf p.1

omit [ContinuousSMul Circle E] [ContractibleSpace E] in
/-- `universalSnd` commutes with the maps induced by a continuous equivariant map `f : X → X'`:
on $W$, and on the Borel constructions (`circleBorel.baseSpaceMap`). -/
@[reassoc]
lemma universalSnd_naturality :
    universalSnd X E ≫ baseSpaceMap (ofSpaceHom (TopCat.ofHom f) hf) =
      universalOrbitMap f hf ≫ universalSnd X' E := by
  ext q
  induction q using Quotient.inductionOn with
  | h p =>
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, universalOrbitMap_mk,
      universalSnd_mk, universalSnd_mk, baseSpaceMap_quotientMap_apply]
    refine congrArg _ (totalSpace.ext ?_ (totalSpaceMap_snd _ _))
    exact (totalSpaceMap_fst _ _).trans
      ((forget_map_ofSpaceHom_fst_apply' (TopCat.ofHom f) hf _).trans
        (by simp [universalProj_apply]))

/-- **Naturality of `universalHomologyIso`.** For a continuous equivariant map `f : X → X'`, the
isomorphisms `universalHomologyIso` of `X` and `X'` commute with the maps induced on singular
homology by the map $(X \times E)/S^1 \to (X' \times E)/S^1$ of orbit spaces of `f × id`
(`circleBorel.prodOrbitMap`) and by the map $B(X) \to B(X')$ of Borel constructions
(`circleBorel.baseSpaceMap`). -/
@[reassoc]
theorem universalHomologyIso_hom_naturality :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (prodOrbitMap f hf) ≫ (universalHomologyIso X' E M n hE).hom =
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

end circleBorel

end SymplecticGeometry

end
