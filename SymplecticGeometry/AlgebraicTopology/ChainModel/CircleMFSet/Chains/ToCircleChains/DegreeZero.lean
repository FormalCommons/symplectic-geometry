/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Chain
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycle.Degree
import SymplecticGeometry.AlgebraicTopology.Singular.PointChains

/-!
# The chain map into the cone of the Borel projection on a generator of degree `0`

Let `E` be a space with a jointly continuous action of the circle whose orbit projection is a
principal bundle, `e` a section, `τ` an ordered triangulation and `w` an orientation of the model
circle, as for `SymplecticGeometry.CircleMFSet.toCircleChains`. For a circle pair `P` with ambient
space `X`, let `g = (f, σ)` be a generator of degree `0` of the equivariant chains, with point
$v = (\sigma(\ast, 0), e_f(\ast, 0))$ of $E(X) = X \times F$. This file shows that the image of
`g` under `toCircleChains`, a cycle of the cone `(circleChains R).obj P` in cochain degree `-1`,
differs from the cycle `SymplecticGeometry.circleChains.fibreCycle R P v w` of the fibre circle
through `v` by the differential of an element of the cone in cochain degree `-2`.

The two components of the image of `g` are $-T$ and $(k_g)_* D_f$, where $T$ is the image of `g`
under the transfer through `τ` and $k_g : \Delta^0 \to B(X)$ is the point $\pi(v)$; those of the
fibre cycle are $-a_v$ and $b_v$, with $a_v$ the orbit cycle of `v` and $b_v$ the `2`-chain over
the fibre circle. By
`SymplecticGeometry.CircleMFSet.exists_transferTriangulation_f_zero_chainsLof_eq_orbitCycle_add_d`,
$T = a_v + d(\rho_v)_* c$ for a `2`-chain `c` of the circle and its orbit map $\rho_v$. The
singular `2`-chain $(k_g)_* D_f - b_v - \pi_* (\rho_v)_* c$ of $B(X)$ is a cycle, and all three
of its terms are pushed forward from a one-point space along the constant map at $\pi(v)$, since
$\pi \circ \rho_v$ is constant. On a point the differential out of degree `2` is injective
(`SymplecticGeometry.bijective_pointSingularChains_d`), so that chain is zero
(`SymplecticGeometry.singularChains_map_eq_zero_of_d_eq_zero`). Hence the element
$((\rho_v)_* c, 0)$ of the cone has the required differential.

Take now for `w` the generator `SymplecticGeometry.circleChains.complexCircleOrientation`, and let
the subspace of `P` be empty. Since `(thomComparison R).app P` is a chain map, it sends the
boundary above to a boundary of `(baseChains R).obj P`, and
`circleChains.exists_d_eq_thomComparison_app_f_fibreCycle_complexCircleOrientation_sub`
compares the image of the fibre cycle with the class of the point $\pi(v)$. So the image of `g`
under `toCircleChains` followed by the comparison map is `baseChainsPointClass R P π(v) 1` up
to a boundary.

This brings the comparison back to the simplex. The image of `g` under `toCircleChains` followed
by `thomComparison` is the push-forward along $k_g$ of the carrier chain $c_g$
(`SymplecticGeometry.CircleMFSet.thomComparison_app_f_toCircleChains_f_chainsLof`), and
$c_g = a\,\iota_0$ for the identity simplex $\iota_0$ of $\Delta^0$ and some $a \in R$. The
augmentation `SymplecticGeometry.circleChains.baseChainsAugmentation` vanishes on boundaries, is
`1` on the class of a point and $a$ on the push-forward of $a\,\iota_0$, so $a = 1$.

## Main results

* `SymplecticGeometry.CircleMFSet.exists_d_eq_toCircleChains_f_chainsLof_sub_fibreCycle`: the image
  of a generator of degree `0` under `toCircleChains` is the fibre cycle of its point up to the
  differential of an element of the cone.
* `exists_d_eq_thomComparison_app_f_toCircleChains_complexCircleOrientation_f_chainsLof_sub`:
  with `complexCircleOrientation` and an empty subspace, the image of such a generator under
  `toCircleChains` followed by `thomComparison` is the class of the point $\pi(v)$ of $B(X)$ up
  to a boundary.
* `SymplecticGeometry.CircleMFSet.toCircleChainsCarrier_complexCircleOrientation_zero`: in that
  case the carrier chain of the generator is the identity simplex of $\Delta^0$ with
  coefficient `1`.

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

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- The step in the chains of the base: for a generator `(f, σ)` of degree `0` with point `v`,
and a `2`-chain `b` of the circle such that the transfer of the generator is the orbit cycle of
`v` plus the boundary of $(\rho_v)_* b$, the pushforward of the filling chain along $k_g$ is the
chain over the fibre circle of `v` plus $\pi_* (\rho_v)_* b$. -/
private theorem singularChains_map_fibreFillingChain_eq
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩)
    (b : ((singularChains R).obj (TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle))).X 2)
    (hb : (((transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w).f 0).hom
          (MFSet.Family.chainsLof R
            (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
            (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) :
          ((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).X 1) =
        orbitCycle (CirclePair.forget.obj (circleBorel.total.obj P)).fst R
            ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
              ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1 w +
          ((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).d 2 1
            (((singularChains R).map (circleOrbitMap
              (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst)
              ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
                ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1)).f 2 b)) :
    ((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} 0)) (TopCat.ofHom
        ((pairSectionBorelFamilyHom P e).app _ σ))).f 2 (fibreFillingChain τ hτ R w f) =
      circleChains.singularFibrePointChain R P
          ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
            ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1 w +
        ((singularChains R).map (TopPair.Hom.fst (circleBorel.app P))).f 2
          (((singularChains R).map (circleOrbitMap
            (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst)
            ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
              ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1)).f 2 b) := by
  set v : (CirclePair.forget.obj (circleBorel.total.obj P)).fst :=
    ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
      ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1
  set c : TopCat.of PUnit.{1} ⟶ (circleBorel.base.obj P).fst :=
    TopCat.ofHom (ContinuousMap.const _ (TopPair.Hom.fst (circleBorel.app P) v))
  -- The map `k_g` and the Borel projection after the orbit map of `v` factor through the point.
  have hk : TopCat.ofHom ((pairSectionBorelFamilyHom P e).app _ σ) =
      TopCat.ofHom (ContinuousMap.const (PLCell.simplex.{0} 0) PUnit.unit) ≫ c := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain rfl : p = (default : PLCell.simplex.{0} 0) :=
      Subsingleton.elim (α := PLCell.simplex.{0} 0) _ _
    refine (pairSectionBorelFamilyHom_app_apply P e _ σ _).trans
      (Eq.trans ?_ ((app_fst_apply v).trans (quotientMap_apply P v)).symm)
    exact congrArg (Quotient.mk _)
      (congrArg Prod.fst (EquivariantCellMap.pair_map_apply σ (e.val _) _)).symm
  have hρ : circleOrbitMap v ≫ TopPair.Hom.fst (circleBorel.app P) =
      (TopCat.ofHom (ContinuousMap.const _ PUnit.unit) :
        TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle) ⟶ TopCat.of PUnit.{1}) ≫ c := by
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    rw [ConcreteCategory.comp_apply, circleOrbitMap_apply]
    exact app_fst_smul _ v
  have hπ : (TopPair.Hom.fst (circleBorel.app P) :
      TopCat.of ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace) ⟶
        (circleBorel.base.obj P).fst) =
      TopCat.orbitRelQuotientMk Circle
        ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace) :=
    ConcreteCategory.hom_ext _ _ fun x ↦ (app_fst_apply x).trans
      ((quotientMap_apply P x).trans (TopCat.orbitRelQuotientMk_apply Circle
        (X := (CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace) x).symm)
  -- The image of the transfer of the generator in the base is `(k_g)_* P_f`.
  have hT := transferTriangulation_f_map_orbitRelQuotientMk_chainsLof R
    (CirclePair.forget.obj P).fst e τ hτ w f σ 1
  rw [← hπ, one_smul] at hT
  -- The boundary of `(k_g)_* D_f`.
  have hK := singularChains_d_map_fibreFillingChain_zero P R e τ hτ w f σ 1
  simp only [one_smul] at hK
  set t : TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle) ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  -- The chain `(k_g)_* D_f - b_v - π_* (ρ_v)_* b` is pushed forward from the point along `c`.
  have hz : ((singularChains R).map c).f 2
      (((singularChains R).map (TopCat.ofHom
          (ContinuousMap.const (PLCell.simplex.{0} 0) PUnit.unit))).f 2
          (fibreFillingChain τ hτ R w f) -
        orbitCyclePointChain R (TopCat.of PUnit.{1}) w - ((singularChains R).map t).f 2 b) =
      ((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} 0)) (TopCat.ofHom
          ((pairSectionBorelFamilyHom P e).app _ σ))).f 2 (fibreFillingChain τ hτ R w f) -
        circleChains.singularFibrePointChain R P v w -
        ((singularChains R).map (TopPair.Hom.fst (circleBorel.app P))).f 2
          (((singularChains R).map (circleOrbitMap v)).f 2 b) := by
    rw [map_sub, map_sub, hk, circleChains.singularFibrePointChain_apply, Functor.map_comp,
      HomologicalComplex.comp_f, ModuleCat.comp_apply]
    congr 1
    have h := congrArg (fun φ => ((singularChains R).map φ).f 2 b) hρ
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
    exact h.symm.trans (by rw [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply])
  -- That chain is a cycle, by the boundaries of its three terms.
  have hd := singularChains_map_eq_zero_of_d_eq_zero c (n := 1) even_two (x := _) (by
    rw [hz, map_sub, map_sub, hK, circleChains.singularChains_d_singularFibrePointChain,
      HomologicalComplex.Hom.comm_apply]
    erw [eq_sub_of_add_eq' hb.symm]
    erw [map_sub]
    rw [sub_sub_sub_cancel_right, sub_eq_zero, pairSectionBorelFamilyHom_def]
    exact hT.symm)
  rw [hz, sub_sub, sub_eq_zero] at hd
  exact hd

/-- The orbit map of the point `v` of $X \times F$ for the product action is its orbit map for
the action on the ambient space of the total Borel pair of `P`. -/
private theorem circleOrbitMap_prod_eq
    (v : (CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace) :
    (circleOrbitMap
      (Y := TopCat.of ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace)) v :
        _ ⟶ (CirclePair.forget.obj (circleBorel.total.obj P)).fst) =
      circleOrbitMap (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst) v :=
  ConcreteCategory.hom_ext _ _ fun u => by
    rw [circleOrbitMap_apply]
    exact (total_smul_eq _ v).symm.trans
      (circleOrbitMap_apply (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst) v u).symm

/-- The first component of the image of a generator `(f, σ)` of degree `0` under
`toCircleChains` is minus the relative chain of its transfer through `τ`. -/
private theorem fst_toCircleChains_f_chainsLof_zero
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩) :
    (circleChains.fst R P).val.v (-1) 0 (by norm_num) ((toCircleChains P R e τ hτ w).f (-1)
      ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso
        (embeddingUpIntLE (-1)) (i := 0) (i' := -1) rfl).inv
        (MFSet.Family.chainsLof R
          (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) =
      -(circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (circleBorel.total.obj P))).f 0
        ((((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).extendXIso
          (embeddingUpIntLE 1) (i := 1) (i' := 0) rfl).inv
          (((transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w).f 0).hom
            (MFSet.Family.chainsLof R
              (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
              (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) := by
  have he : (singularChains R).map (eqToHom (forget_obj_total_fst P).symm) = 𝟙 _ := by
    rw [eqToHom_map]
    rfl
  rw [← ModuleCat.comp_apply, toCircleChains_f_fst_v,
    transferTriangulationCocycle_v P R e τ hτ w 0 (p := -1) (q := 0) rfl rfl]
  simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply,
    HomologicalComplex.extendMap_f _ _ (show (embeddingUpIntLE 1).f 1 = 0 from rfl)]
  simp only [he, HomologicalComplex.id_f, Nat.cast_zero, zero_add, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_smul, one_smul]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  -- The identity of the chains of `X × F`, typed as the chains of the total pair of `P`, is
  -- composed by definition.
  rfl

/-- The second component of the image of a generator `(f, σ)` of degree `0` under
`toCircleChains` is the relative chain of $(k_g)_* D_f$. -/
private theorem snd_toCircleChains_f_chainsLof_zero
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩) :
    (circleChains.snd R P).v (-1) (-1) (add_zero _) ((toCircleChains P R e τ hτ w).f (-1)
      ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso
        (embeddingUpIntLE (-1)) (i := 0) (i' := -1) rfl).inv
        (MFSet.Family.chainsLof R
          (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) =
      (circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f (-1)
        ((((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso
          (embeddingUpIntLE 1) (i := 2) (i' := -1) rfl).inv
          (((singularChains R).map (X := TopCat.of (PLCell.simplex.{0} 0)) (TopCat.ofHom
            ((pairSectionBorelFamilyHom P e).app _ σ))).f 2 (fibreFillingChain τ hτ R w f))) := by
  rw [← ModuleCat.comp_apply, toCircleChains_f_snd_v]
  exact (fibreFillingCochain_v_chainsLof P R e τ hτ w 0 (p := -1) (q := -1) rfl rfl
    (add_zero _) f σ 1).trans (one_smul _ _)

/-- **`toCircleChains` on a generator of degree `0` is the fibre cycle of its point, up to a
boundary** [Pardon2016, §8.7, proof of Lemma 8.7.10]. For a circle pair `P` with ambient space
`X`, let `g` be the generator of degree `0` of the equivariant chains of `simplicial hE` on `X`
with index a singular `0`-simplex `f` of `E/S¹` and an equivariant map `σ` over it, and let
$v = (\sigma(\ast, 0), e_f(\ast, 0))$ be its point of $E(X) = X \times F$. The image of `g`, with
the standard orientation and read in cochain degree `-1`, under `toCircleChains P R e τ hτ w`
differs from the cycle `circleChains.fibreCycle R P v w` of the fibre circle through `v` by the
differential of an element of the cone `(circleChains R).obj P` in cochain degree `-2`. -/
theorem exists_d_eq_toCircleChains_f_chainsLof_sub_fibreCycle
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩) :
    ∃ x : ((circleChains R).obj P).X (-2),
      ((circleChains R).obj P).d (-2) (-1) x =
        (toCircleChains P R e τ hτ w).f (-1)
          ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso
            (embeddingUpIntLE (-1)) (i := 0) (i' := -1) rfl).inv
            (MFSet.Family.chainsLof R
              (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
              (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤))) -
        circleChains.fibreCycle R P
          ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
            ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1 w := by
  set v : (CirclePair.forget.obj (circleBorel.total.obj P)).fst :=
    ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
      ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1
  -- The transfer of the generator is the orbit cycle of `v` plus the boundary of `(ρ_v)_* b`.
  obtain ⟨b, hb⟩ := exists_transferTriangulation_f_zero_chainsLof_eq_orbitCycle_add_d R
    (CirclePair.forget.obj P).fst e τ hτ w f σ
  have hρ := circleOrbitMap_prod_eq P v
  have hb' : (((transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w).f 0).hom
          (MFSet.Family.chainsLof R
            (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
            (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) :
          ((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).X 1) =
        orbitCycle (CirclePair.forget.obj (circleBorel.total.obj P)).fst R v w +
          ((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).d 2 1
            (((singularChains R).map (circleOrbitMap
              (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst) v)).f 2 b) :=
    hb.trans (congrArg₂ (· + ·)
      ((orbitCycle_apply
          (Y := TopCat.of ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace)) v
          w).trans ((congrArg (fun φ => ((singularChains R).map φ).f 1
        (TopCat.uliftIntCastChainsHom.{0, 0} R (TopCat.of PLCell.circle) 1
          (PLCell.circle.fundamentalSingularChain ⊤ w))) hρ).trans
        (orbitCycle_apply (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst) v
          w).symm))
      (congrArg
        (((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).d 2 1)
        (congrArg (fun φ => ((singularChains R).map φ).f 2 b) hρ)))
  -- An element of the cone is the sum of the images of its two components.
  have hext : ∀ z : ((circleChains R).obj P).X (-1),
      (circleChains.inl R P).v 0 (-1) (by norm_num)
          ((circleChains.fst R P).val.v (-1) 0 (by norm_num) z) +
        (circleChains.inr R P).f (-1) ((circleChains.snd R P).v (-1) (-1) (add_zero _) z) = z :=
    fun z => by
      have := congrArg (fun φ => φ z) (circleChains.id_X R P (-1) 0 (by norm_num))
      simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply,
        ModuleCat.id_apply] using this
  -- The element `((ρ_v)_* b, 0)` of the cone.
  refine ⟨(circleChains.inl R P).v (-1) (-2) (by norm_num)
    ((circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (circleBorel.total.obj P))).f (-1)
      ((((singularChains R).obj (CirclePair.forget.obj (circleBorel.total.obj P)).fst).extendXIso
        (embeddingUpIntLE 1) (i := 2) (i' := -1) rfl).inv
        (((singularChains R).map (circleOrbitMap
          (Y := (CirclePair.forget.obj (circleBorel.total.obj P)).fst) v)).f 2 b))), ?_⟩
  rw [← hext (((toCircleChains P R e τ hτ w).f (-1)) _),
    fst_toCircleChains_f_chainsLof_zero, snd_toCircleChains_f_chainsLof_zero, hb',
    singularChains_map_fibreFillingChain_eq P R e τ hτ w f σ b hb',
    circleChains.fibreCycle_apply, circleChains.orbitChain_apply,
    circleChains.fibrePointChain_apply,
    circleChains.inl_v_d_apply _ _ (-1) (-2) 0 (by norm_num) (by norm_num),
    circleChains.d_chainsFunctorπ_f_extendXIso_inv 1 _ (i := 2) (j := 1) (i' := -1) (j' := 0)
      rfl rfl,
    circleChains.borelChainMap_app]
  erw [circleChains.chainsFunctor_map_chainsFunctorπ_f_extendXIso_inv]
  simp only [map_add, map_neg]
  abel

/-- **`toCircleChains` followed by the comparison map, on a generator of degree `0`, is the point
class up to a boundary** [Pardon2016, §8.7, proof of Lemma 8.7.10]. For a circle pair `P` with
empty subspace and ambient space `X`, let `g` be the generator of degree `0` of the equivariant
chains of `simplicial hE` on `X` with index a singular `0`-simplex `f` of `E/S¹` and an
equivariant map `σ` over it, and let $v = (\sigma(\ast, 0), e_f(\ast, 0))$ be its point of
$E(X) = X \times F$. The image of `g`, with the standard orientation and read in cochain degree
`-1`, under `toCircleChains P R e τ hτ complexCircleOrientation` followed by
`(thomComparison R).app P` differs from the class `baseChainsPointClass R P (quotientMap P v) 1`
of the point $\pi(v)$ of $B(X)$ by the differential of an element of `(baseChains R).obj P` in
degree `-2`. -/
theorem exists_d_eq_thomComparison_app_f_toCircleChains_complexCircleOrientation_f_chainsLof_sub
    [IsEmpty (CirclePair.forget.obj P).snd]
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩) :
    ∃ y : ((circleChains.baseChains R).obj P).X (-2),
      ((circleChains.baseChains R).obj P).d (-2) (-1) y =
        ((circleChains.thomComparison R).app P).f (-1)
          ((toCircleChains P R e τ hτ circleChains.complexCircleOrientation).f (-1)
            ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso
              (embeddingUpIntLE (-1)) (i := 0) (i' := -1) rfl).inv
              (MFSet.Family.chainsLof R
                (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                  ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator 0)
                (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) -
        circleChains.baseChainsPointClass R P (quotientMap P
          ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
            ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1) 1 := by
  obtain ⟨x, hx⟩ := exists_d_eq_toCircleChains_f_chainsLof_sub_fibreCycle P R e τ hτ
    circleChains.complexCircleOrientation f σ
  obtain ⟨y, hy⟩ :=
    circleChains.exists_d_eq_thomComparison_app_f_fibreCycle_complexCircleOrientation_sub
      (K := R) ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
        ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1
  refine ⟨((circleChains.thomComparison R).app P).f (-2) x + y, ?_⟩
  rw [map_add, hy, HomologicalComplex.Hom.comm_apply, hx, map_sub]
  abel


/-- **The carrier chain of a generator of degree `0` is the point** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a circle pair `P` with empty subspace and a generator `g = (f, σ)` of degree
`0` of the equivariant chains of `simplicial hE`, the carrier chain
`toCircleChainsCarrier P R e τ hτ complexCircleOrientation f σ`, a singular `0`-chain of
$\Delta^0$, is the identity simplex `MFSet.identitySimplex 0` with coefficient `1`.

Every `0`-chain of $\Delta^0$ is `a` times that simplex. Its push-forward along $k_g$ is the image
of `g` under `toCircleChains` followed by `thomComparison`
(`thomComparison_app_f_toCircleChains_f_chainsLof`), which differs from the class of a point by a
boundary
(`exists_d_eq_thomComparison_app_f_toCircleChains_complexCircleOrientation_f_chainsLof_sub`);
applying the augmentation `circleChains.baseChainsAugmentation`, zero on boundaries and `1` on a
point, gives `a = 1`. -/
theorem toCircleChainsCarrier_complexCircleOrientation_zero
    [IsEmpty (CirclePair.forget.obj P).snd]
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨0⟩, f⟩) :
    toCircleChainsCarrier P R e τ hτ circleChains.complexCircleOrientation f σ =
      simplexChain (MFSet.identitySimplex 0) 1 := by
  obtain ⟨a, hc⟩ : ∃ a : R, toCircleChainsCarrier P R e τ hτ circleChains.complexCircleOrientation
      f σ = simplexChain (MFSet.identitySimplex 0) a :=
    ⟨_, (eq_smul_pointSingularChain _).trans (simplexChain_eq_smul_pointSingularChain R _ _ _).symm⟩
  rw [hc]
  congr 1
  obtain ⟨y, hy⟩ :=
    exists_d_eq_thomComparison_app_f_toCircleChains_complexCircleOrientation_f_chainsLof_sub
      P R e τ hτ f σ
  have h1 := congrArg (circleChains.baseChainsAugmentation R P) hy
  rw [circleChains.d_comp_baseChainsAugmentation_apply, map_sub,
    circleChains.baseChainsPointClass_comp_baseChainsAugmentation_apply] at h1
  have hx := thomComparison_app_f_toCircleChains_f_chainsLof P R e τ hτ
    circleChains.complexCircleOrientation 0 (p := -1) rfl rfl f σ 1
  rw [hx, one_smul,
    circleChains.baseChainsAugmentation_extendXIso_inv_extendXIso_inv_singularChainComplexπ_f, hc,
    singularChains_map_f_simplexChain] at h1
  -- The augmentation of the chain of a simplex with coefficient `a` is `a`.
  have hε := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_cycles₀Iso_inv_homologyπ_assoc (R := ModuleCat.of R R)
      ((TopCat.toSSet.map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        ((pairSectionBorelFamilyHom P e).app _ σ))).app _ (MFSet.identitySimplex 0))
      ((TopCat.toSSet.obj (circleBorel.base.obj P).fst).homology₀ε (ModuleCat.of R R))) a
  rw [SSet.ιHomology₀_homology₀ε] at hε
  -- `simplexChain` unfolds to `SSet.ιChainComplex` applied to `a`, which `rw` does not see.
  erw [hε] at h1
  exact sub_eq_zero.1 h1.symm

end CircleMFSet

end SymplecticGeometry

end
