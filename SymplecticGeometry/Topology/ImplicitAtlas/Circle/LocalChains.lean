/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.GroupTheory.GroupAction.Blocks
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# Equivariant local chains form a homotopy K-sheaf

Let `M` be a space with a jointly continuous action of `Circle`, `X` a Hausdorff space, and `Z` a
monotone assignment of an invariant subset `Z K` of `M` to each compact subset `K` of `X`. The
circle pairs $(M, M \setminus Z(K))$ form a functor `SymplecticGeometry.circleLocalPair` on the
opposite of the compact subsets of `X`, with the maps induced by the identity of `M`, and their
equivariant chains `circleChains R` form the K-presheaf of cochain complexes
`SymplecticGeometry.circleLocalChainKPresheaf`.

The main result, `SymplecticGeometry.isHomotopyKSheaf_circleLocalChainKPresheaf`, says that it is a
homotopy K-sheaf (`TopCat.KPresheaf.IsHomotopyKSheaf`) under the hypotheses of Tau Ceti's
`TauCeti.isHomotopyKSheaf_localChainKPresheaf`: `Z ⊥ = ∅`, `Z (K ⊔ L) ⊆ Z K ∪ Z L` and
`Z K ∩ Z L ⊆ Z (K ⊓ L)`, the values of `Z` are closed, and a compact subset of `M` disjoint from
`Z K` is disjoint from `Z L` for some compact neighbourhood `L` of `K`. As for Tau Ceti's mapping
cones of homotopy K-sheaves, `X` is moreover weakly locally compact.

The proof follows the construction of `circleChains R` as a mapping cone: the K-presheaf is the
mapping cone of the map $\pi_*$ from the relative chains of the pairs
$(E(M), E(M) \setminus E(Z(K)))$ to those of $(B(M), B(M) \setminus B(Z(K)))$, and Tau Ceti's
`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor` (Pardon, Lemma A.2.11) reduces the claim to
these two K-presheaves of relative chains. Both are instances of Tau Ceti's
`TauCeti.localChainKPresheaf`, along the preimage $E(Z(K)) = Z(K) \times ES^1$ of `Z K` in
$E(M) = M \times ES^1$ and along its image in the orbit space $B(M) = E(M)/S^1$. The hypotheses
pass to the preimage along the continuous projection
(`TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_preimage`), and to the image along the orbit
map (`TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_image`): it is proper, as `Circle` is
compact (`MulAction.isProperMap_quotientMk_of_compactSpace`), and $E(Z(K))$ is the full preimage
of its image, as `Z K` is invariant. The two families of pairs are identified with Tau Ceti's
`TauCeti.complPairDiagram` by `TauCeti.isoComplPairDiagramOfHomeomorph`, and their chains with
`TauCeti.localChainKPresheaf` by `TauCeti.complPairDiagramChainsIso`.

## Main definitions

* `SymplecticGeometry.circleLocalPair Z hZ`: the circle pairs $(M, M \setminus Z(K))$, as a functor
  on `(Compacts X)ᵒᵖ`.
* `SymplecticGeometry.circleLocalChainKPresheaf Z hZ R`: the K-presheaf
  $K \mapsto$ `circleChains R` of $(M, M \setminus Z(K))$.

## Main results

* `SymplecticGeometry.isHomotopyKSheaf_circleLocalChainKPresheaf`: it is a homotopy K-sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Lemma A.2.11, Lemma A.6.3, §8.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace

universe u

namespace SymplecticGeometry

variable {X : TopCat.{u}} {M : Type u} [TopologicalSpace M] [MulAction Circle M]
  [ContinuousSMul Circle M]

variable (Z : Compacts X →o Set M) (hZ : ∀ K, MulAction.IsInvariantBlock Circle (Z K))

omit [MulAction Circle M] [ContinuousSMul Circle M] in
/-- For a morphism `K ⟶ L` of `(Compacts X)ᵒᵖ`, that is `L ⊆ K`, the identity of `M` maps
`M ∖ Z K` into `M ∖ Z L`. -/
lemma circleLocalPair.mapsTo_compl {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L) :
    MapsTo (𝟙 (TopCat.of M)) (Z K.unop)ᶜ (Z L.unop)ᶜ :=
  fun _ hx hx' ↦ hx (Z.monotone (leOfHom h.unop) hx')

/-- The circle pairs $(M, M \setminus Z(K))$ for the compact subsets `K` of `X`, with the maps
induced by the identity of `M`. -/
-- Exposed so that the statements of `circleLocalPair_obj` and `circleLocalPair_map` typecheck,
-- and so that other files can type the values as `CirclePair.of`, as `CirclePair.of` is exposed.
@[expose]
def circleLocalPair : (Compacts X)ᵒᵖ ⥤ CirclePair.{u} where
  obj K := CirclePair.of (TopCat.of M) (Z K.unop)ᶜ (hZ K.unop).compl.mapsTo_smul
  map h := CirclePair.ofHom (𝟙 (TopCat.of M)) (fun _ _ ↦ by simp) (circleLocalPair.mapsTo_compl Z h)
  map_id _ := CirclePair.ofHom_id _ _
  map_comp _ _ := (CirclePair.ofHom_comp (𝟙 _) _ _ (𝟙 _) _ _).symm

lemma circleLocalPair_obj (K : (Compacts X)ᵒᵖ) :
    (circleLocalPair Z hZ).obj K =
      CirclePair.of (TopCat.of M) (Z K.unop)ᶜ (hZ K.unop).compl.mapsTo_smul :=
  (rfl)

lemma circleLocalPair_map {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L) :
    (circleLocalPair Z hZ).map h = CirclePair.ofHom (𝟙 (TopCat.of M)) (fun _ _ ↦ by simp)
      (circleLocalPair.mapsTo_compl Z h) :=
  (rfl)

/-- **Equivariant local chains.** The K-presheaf of cochain complexes $K \mapsto$
`circleChains R` of the circle pair $(M, M \setminus Z(K))$, restricting along the maps induced
by the identity of `M`. -/
def circleLocalChainKPresheaf (R : Type u) [Ring R] :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X :=
  circleLocalPair Z hZ ⋙ circleChains R

lemma circleLocalChainKPresheaf_def (R : Type u) [Ring R] :
    circleLocalChainKPresheaf Z hZ R = circleLocalPair Z hZ ⋙ circleChains R :=
  (rfl)

lemma circleLocalChainKPresheaf_obj (R : Type u) [Ring R] (K : (Compacts X)ᵒᵖ) :
    (circleLocalChainKPresheaf Z hZ R).obj K =
      (circleChains R).obj ((circleLocalPair Z hZ).obj K) :=
  (rfl)

/-! ### The proof -/

section Proof

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

omit [ContinuousSMul Circle M] in
/-- A step of `isHomotopyKSheaf_circleLocalChainKPresheaf`: the preimages $Z(K) \times ES^1$ of
the sets `Z K` in $M \times ES^1$. -/
private def borelPreimage : Compacts X →o Set (M × ULift.{u} circleUniversalSpace) :=
  ⟨fun K ↦ Prod.fst ⁻¹' Z K, fun _ _ h ↦ preimage_mono (Z.monotone h)⟩

omit [TopologicalSpace M] [MulAction Circle M] [ContinuousSMul Circle M] in
private lemma borelPreimage_apply (K : Compacts X) : borelPreimage Z K = Prod.fst ⁻¹' Z K :=
  rfl

/-- A step of `isHomotopyKSheaf_circleLocalChainKPresheaf`: the images of the sets
`borelPreimage Z K` in the orbit space of $M \times ES^1$. -/
private def borelImage :
    Compacts X →o Set (MulAction.orbitRel.Quotient Circle (M × ULift.{u} circleUniversalSpace)) :=
  ⟨fun K ↦ Quotient.mk _ '' borelPreimage Z K, fun _ _ h ↦ image_mono ((borelPreimage Z).mono h)⟩

omit [TopologicalSpace M] [ContinuousSMul Circle M] in
private lemma borelImage_apply (K : Compacts X) :
    borelImage Z K = Quotient.mk _ '' borelPreimage Z K :=
  rfl

/-- A step of `isHomotopyKSheaf_circleLocalChainKPresheaf`: the space $E(M)$ of the circle pair
$(M, M \setminus Z(K))$ is $M \times ES^1$. -/
private def totalSpaceHomeomorph (K : (Compacts X)ᵒᵖ) :
    circleBorel.totalSpace ((circleLocalPair Z hZ).obj K) ≃ₜ
      TopCat.of (M × ULift.{u} circleUniversalSpace) :=
  Homeomorph.refl _

private lemma totalSpaceHomeomorph_apply_fst (K : (Compacts X)ᵒᵖ)
    (x : circleBorel.totalSpace ((circleLocalPair Z hZ).obj K)) :
    (totalSpaceHomeomorph Z hZ K x).1 = x.1 :=
  rfl

private lemma totalSpaceHomeomorph_smul (K : (Compacts X)ᵒᵖ) (g : Circle)
    (x : circleBorel.totalSpace ((circleLocalPair Z hZ).obj K)) :
    totalSpaceHomeomorph Z hZ K (g • x) = g • totalSpaceHomeomorph Z hZ K x :=
  Prod.ext ((circleBorel.smul_fst _ g x).trans
    (CirclePair.of_act_fst_apply (TopCat.of M) _ (hZ K.unop).compl.mapsTo_smul g x.1)) rfl

/-- A step of `isHomotopyKSheaf_circleLocalChainKPresheaf`: the space $B(M)$ of the circle pair
$(M, M \setminus Z(K))$ is the orbit space of $M \times ES^1$. -/
private def baseSpaceHomeomorph (K : (Compacts X)ᵒᵖ) :
    circleBorel.baseSpace ((circleLocalPair Z hZ).obj K) ≃ₜ
      TopCat.of (MulAction.orbitRel.Quotient Circle (M × ULift.{u} circleUniversalSpace)) :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph
    (q := Quotient.mk _ ∘ totalSpaceHomeomorph Z hZ K)
    (isQuotientMap_quotient_mk'.comp (totalSpaceHomeomorph Z hZ K).isQuotientMap)
    fun x y ↦ by
      rw [Function.comp_apply, Function.comp_apply, eq_comm,
        TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq, MulAction.mem_orbit_iff]
      exact exists_congr fun g ↦ by
        rw [← totalSpaceHomeomorph_smul, (totalSpaceHomeomorph Z hZ K).injective.eq_iff]

private lemma baseSpaceHomeomorph_quotientMap (K : (Compacts X)ᵒᵖ)
    (x : circleBorel.totalSpace ((circleLocalPair Z hZ).obj K)) :
    baseSpaceHomeomorph Z hZ K (circleBorel.quotientMap _ x) =
      Quotient.mk _ (totalSpaceHomeomorph Z hZ K x) := by
  rw [circleBorel.quotientMap_apply]
  exact Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ x

private lemma mem_totalSubset_iff (K : (Compacts X)ᵒᵖ)
    (x : circleBorel.totalSpace ((circleLocalPair Z hZ).obj K)) :
    x ∈ circleBorel.totalSubset ((circleLocalPair Z hZ).obj K) ↔
      totalSpaceHomeomorph Z hZ K x ∈ (borelPreimage Z K.unop)ᶜ :=
  (circleBorel.mem_totalSubset_iff x).trans (Set.ext_iff.1 TopPair.range_ofSubset_map x.1)

include hZ in
omit [TopologicalSpace M] [ContinuousSMul Circle M] in
private lemma isInvariantBlock_borelPreimage (K : Compacts X) :
    MulAction.IsInvariantBlock Circle (borelPreimage Z K) := by
  rintro g _ ⟨x, hx, rfl⟩
  exact hZ K g (smul_mem_smul_set hx)

include hZ in
omit [TopologicalSpace M] [ContinuousSMul Circle M] in
private lemma preimage_image_borelPreimage (K : Compacts X) :
    Quotient.mk (MulAction.orbitRel Circle _) ⁻¹' (Quotient.mk _ '' borelPreimage Z K) =
      borelPreimage Z K :=
  TauCeti.isInvariantBlock_iff_preimage_image_quotientMk.1 (isInvariantBlock_borelPreimage Z hZ K)

private lemma mem_baseSubset_iff (K : (Compacts X)ᵒᵖ)
    (y : circleBorel.baseSpace ((circleLocalPair Z hZ).obj K)) :
    y ∈ circleBorel.baseSubset ((circleLocalPair Z hZ).obj K) ↔
      baseSpaceHomeomorph Z hZ K y ∈ (borelImage Z K.unop)ᶜ := by
  obtain ⟨x, rfl⟩ := circleBorel.quotientMap_surjective _ y
  rw [circleBorel.quotientMap_mem_baseSubset_iff, mem_totalSubset_iff,
    baseSpaceHomeomorph_quotientMap, mem_compl_iff, mem_compl_iff]
  rw [borelImage_apply]
  exact not_congr (Set.ext_iff.1 (preimage_image_borelPreimage Z hZ K.unop) _).symm

private lemma totalSpaceHomeomorph_totalSpaceMap {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L)
    (x : circleBorel.totalSpace ((circleLocalPair Z hZ).obj K)) :
    totalSpaceHomeomorph Z hZ L (circleBorel.totalSpaceMap ((circleLocalPair Z hZ).map h) x) =
      totalSpaceHomeomorph Z hZ K x :=
  (congrArg (totalSpaceHomeomorph Z hZ L) (circleBorel.totalSpaceMap_apply _ x)).trans
    (Prod.ext (CirclePair.forget_map_ofHom_fst_apply (𝟙 (TopCat.of M)) (fun _ _ ↦ by simp)
      (circleLocalPair.mapsTo_compl Z h) x.1) rfl)

variable [T2Space X] (R : Type u) [Ring R]

omit [MulAction Circle M] [ContinuousSMul Circle M] in
/-- A step of `isHomotopyKSheaf_circleLocalChainKPresheaf`: the relative chains, as in
`circleChains`, of pairs `G ⋙ Φ` isomorphic to the pairs `(N, N ∖ W K)` form a homotopy
K-sheaf when the K-presheaf of local chains along `W` is one. -/
private lemma isHomotopyKSheaf_of_iso_complPairDiagram {N : Type u} [TopologicalSpace N]
    (W : Compacts X →o Set N)
    (hW : (TauCeti.localChainKPresheaf (ModuleCat.of R R) W 1).IsHomotopyKSheaf)
    (G : (Compacts X)ᵒᵖ ⥤ CirclePair.{u}) (Φ : CirclePair.{u} ⥤ TopPair.{u})
    (e : G ⋙ Φ ≅ TauCeti.complPairDiagram (K := fun K : (Compacts X)ᵒᵖ ↦ W K.unop)
      (fun _ _ h ↦ W.monotone (leOfHom h.unop))) :
    TopCat.KPresheaf.IsHomotopyKSheaf ((G ⋙ Prod.sectR (ModuleCat.of R R) _) ⋙ (𝟭 _).prod Φ ⋙
      circleChains.chainsFunctor (ModuleCat.{u} R) 1) := by
  refine ((hW.of_iso (TauCeti.complPairDiagramChainsIso _ W 1).symm).of_iso
    (Functor.isoWhiskerRight e.symm _)).of_iso
    (NatIso.ofComponents (F := (G ⋙ Φ) ⋙ (TopPair.singularChainComplexFunctor _).obj
      (ModuleCat.of R R) ⋙ (ComplexShape.embeddingUpIntLE 1).extendFunctor _)
      (fun _ ↦ Iso.refl _) fun h ↦ ?_)
  simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, Prod.sectR_map,
    circleChains.chainsFunctor_map_id_prod, Iso.refl_hom]
  -- The identities are typed by `chainsFunctor`'s values, which `simp` does not see as the
  -- extended singular chains of the other side, so `Category.comp_id` is applied by hand.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [WeaklyLocallyCompactSpace X]

/-- **Equivariant local chains form a homotopy K-sheaf.** Let `M` be a space with a jointly
continuous action of `Circle`, and let `Z` assign to each compact subset `K` of a weakly locally
compact Hausdorff space `X` a closed invariant subset `Z K` of `M`, monotonically, with `Z ⊥ = ∅`,
`Z (K ⊔ L) ⊆ Z K ∪ Z L` and `Z K ∩ Z L ⊆ Z (K ⊓ L)`, such that every compact subset of `M`
disjoint from `Z K` is disjoint from `Z L` for some compact neighbourhood `L` of `K`. Then the
equivariant chains `K ↦ circleChains R (M, M ∖ Z K)` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_circleLocalChainKPresheaf (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts X) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (circleLocalChainKPresheaf Z hZ R).IsHomotopyKSheaf := by
  -- the K-presheaf is the mapping cone of `π_*` along the circle pairs `(M, M ∖ Z K)`
  have e : circleLocalChainKPresheaf Z hZ R = NatTrans.mappingConeFunctor
      (Functor.whiskerLeft (circleLocalPair Z hZ ⋙ Prod.sectR (ModuleCat.of R R) _)
        (circleChains.borelChainMap (ModuleCat.{u} R))) :=
    rfl
  rw [e]
  refine TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _ ?_ ?_
  -- `E(M) = M × ES¹`, along the preimages `Z K × ES¹` of the sets `Z K`
  · exact isHomotopyKSheaf_of_iso_complPairDiagram R (borelPreimage Z)
      (TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_preimage _ 1 continuous_fst
        (borelPreimage_apply Z) hbot hsup hinf hclosed hnhds) _ _
      (TauCeti.isoComplPairDiagramOfHomeomorph _ _ (totalSpaceHomeomorph Z hZ)
        (fun K x ↦ (Set.ext_iff.1 TopPair.range_ofSubset_map x).trans
          (mem_totalSubset_iff Z hZ K x))
        fun _ _ h x ↦ (congrArg (totalSpaceHomeomorph Z hZ _)
          (ConcreteCategory.congr_hom (circleBorel.total_map_fst _) x)).trans
            (totalSpaceHomeomorph_totalSpaceMap Z hZ h x))
  -- `B(M)`, along the images of the sets `Z K × ES¹` under the orbit map of the compact group
  -- `Circle`, which is proper
  · refine isHomotopyKSheaf_of_iso_complPairDiagram R (borelImage Z)
      (TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_image _ 1
        MulAction.isProperMap_quotientMk_of_compactSpace (borelImage_apply Z)
        (fun K ↦ (preimage_image_borelPreimage Z hZ K).subset)
        (by rw [borelPreimage_apply, hbot, preimage_empty]) (fun K L _ hx ↦ hsup K L hx)
        (fun K L _ hx ↦ hinf K L hx) (fun K ↦ (hclosed K).preimage continuous_fst)
        (TauCeti.exists_mem_compactNhds_disjoint_of_preimage continuous_fst
          (borelPreimage_apply Z) hnhds)) _ _
      (TauCeti.isoComplPairDiagramOfHomeomorph _ _ (baseSpaceHomeomorph Z hZ)
        (fun K y ↦ (Set.ext_iff.1 TopPair.range_ofSubset_map y).trans
          (mem_baseSubset_iff Z hZ K y)) fun _ _ h y ↦ ?_)
    obtain ⟨x, rfl⟩ := circleBorel.quotientMap_surjective _ y
    exact (congrArg (baseSpaceHomeomorph Z hZ _) ((circleBorel.base_map_fst_apply _ _).trans
      (circleBorel.baseSpaceMap_quotientMap_apply _ x))).trans
        ((baseSpaceHomeomorph_quotientMap Z hZ _ _).trans
          ((congrArg (Quotient.mk _) (totalSpaceHomeomorph_totalSpaceMap Z hZ h x)).trans
            (baseSpaceHomeomorph_quotientMap Z hZ _ x).symm))

end Proof

end SymplecticGeometry
