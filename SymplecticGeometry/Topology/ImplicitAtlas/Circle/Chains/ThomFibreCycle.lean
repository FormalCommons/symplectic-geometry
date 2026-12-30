/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Augmentation
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.PushforwardAugmentation
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.QuasiIso

/-!
# A relative cycle of the Thom pair over a fibre circle

For a circle pair `P` with pair $(Y, \emptyset)$, a point $v$ of $E(Y)$ and an element `w` of the
orientation module of the model circle, this file builds a relative singular `2`-cycle
$z_R(P, v, w)$ of the Thom pair $(L_Y, L_Y \setminus 0)$ of the Borel line bundle
(`TauCeti.thomPair`), with coefficients in a ring `R`. It is the image, under the map of pairs
$(L_Y, \emptyset) \to (L_Y, L_Y \setminus 0)$ (`circleBorel.lineBundlePairToThomPair`), of
$-H_1(a_v) + s_* b$ in the relative chains of $(L_Y, \emptyset)$, where

* $a_v$ is the orbit cycle `SymplecticGeometry.orbitCycle _ R v w`, a singular `1`-cycle of $E(Y)$;
* $H$ is the chain homotopy of relative singular chains induced by the fibrewise homotopy
  `circleBorel.sphereBundleHomotopy P`, from the Borel projection $\pi$ followed by the zero
  section $s$ to the inclusion $\iota$ of $E(Y)$ as the unit circle bundle;
* $b$ is the pushforward along the constant map at $\pi(v)$ of the `2`-chain
  `SymplecticGeometry.orbitCyclePointChain` of a point, the singular `2`-chain of $B(Y)$ behind
  `circleChains.fibrePointChain`, whose differential is $\pi_* a_v$
  (`SymplecticGeometry.singularChains_d_map_const_orbitCyclePointChain`).

This is `circleChains.thomFibreCycle R P v w`, additive in `w`
(`circleChains.thomFibreCycle_apply`). It is a relative cycle
(`circleChains.d_thomFibreCycle`): since $a_v$ is a cycle, the homotopy formula gives
$d H_1(a_v) = s_* \pi_* a_v - \iota_* a_v$, and $d\, s_* b = s_* \pi_* a_v$, so the differential
of $-H_1(a_v) + s_* b$ is $\iota_* a_v$; and $\iota$ followed by the map into the Thom pair lands
in the complement of the zero section, so it induces the zero map of relative chains
(`circleBorel.singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair`, by Tau
Ceti's `TopPair.singularChainComplexMap_eq_zero_of_fac`), as in
`circleBorel.chainComplexMap_sphereBundleIncl_comp_thomCochain`. The homotopy formula is that of
Mathlib's `Homotopy`, `f = d h + h d + g`, so `H` enters with a minus sign.

For a commutative ring `K`, this cycle computes the augmentation of the comparison map on the cycle
of the fibre circle (`circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle`): the
augmentation `circleChains.baseChainsAugmentation K P` of the image of
`circleChains.fibreCycle K P v w` under `circleChains.thomComparison K` is the value of the Thom
cocycle `circleBorel.thomCocycle K P` on $z_K(P, v, w)$. The cycle of the fibre circle is
$(-a_v, b)$ in the cone, and the comparison map sends it to $p_*(-H_1(a_v) ⌢ \tau) +
p_*(s_* b ⌢ \tau)$ (`circleChains.inl_v_thomComparison_app_f`,
`circleChains.inr_thomComparison_app`); read through the Thom pair
(`circleChains.thomCapMap_eq_pushforwardCapChainMap_thomPair`) this is $p_*(z ⌢ \tau)$ for the
relative cocycle $\tau$, a `0`-chain of $B(Y)$, whose augmentation is $\tau(z)$
(`TopPair.pushforwardCapChainMap_f_comp_homology₀ε_of_eq`). The augmentation of a `0`-chain of
$B(Y)$ read in degree `-1` of `circleChains.baseChains K` is that of its homology class, by
`singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsAugmentation`.

## Main definitions

* `SymplecticGeometry.circleChains.thomFibreCycle R P v`: the relative `2`-chain $z_R(P, v, w)$
  of the Thom pair, as an additive map in `w`.

## Main results

* `SymplecticGeometry.circleChains.d_thomFibreCycle`: it is a relative cycle.
* `SymplecticGeometry.circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle`: the
  Thom cocycle on it is the augmentation of the comparison map on the cycle of the fibre circle.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative chains and
  the chain homotopy of a homotopy, and the augmentation).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Thom pair of a vector bundle).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry.circleChains

open CategoryTheory TauCeti HomologicalComplex CirclePair circleBorel PLCell

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (R : Type u) [Ring R] (P : CirclePair.{u}) [IsEmpty (CirclePair.forget.obj P).snd]

/-- The cycle property of `thomFibreCycle`, for any relative cycle `x` of the total pair in degree
`1` and any relative chain `y` of the Borel pair in degree `2` with $dy = \pi_* x$. -/
private lemma d_singularChainComplexMap_lineBundlePairToThomPair_neg_hom_add
    (x : (((total ⋙ forget).obj P).singularChainComplex (ModuleCat.of R R)).X 1)
    (y : ((base.obj P).singularChainComplex (ModuleCat.of R R)).X 2)
    (hx : (((total ⋙ forget).obj P).singularChainComplex (ModuleCat.of R R)).d 1 0 x = 0)
    (hy : ((base.obj P).singularChainComplex (ModuleCat.of R R)).d 2 1 y =
      (TopPair.singularChainComplexMap (circleBorel.app P) (ModuleCat.of R R)).f 1 x) :
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of R R)).d 2 1
      ((TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R)).f 2
        (-((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).hom 1 2 x +
          (TopPair.singularChainComplexMap (lineBundleZeroSection.app P)
            (ModuleCat.of R R)).f 2 y)) = 0 := by
  -- The homotopy formula at the cycle `x`: `f x = d (H x) + g x`.
  have hH := ((sphereBundleHomotopy P).singularChainComplexMap
    (ModuleCat.of R R)).d_hom_apply_of_d_eq_zero x hx
  have hf : (TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
      (ModuleCat.of R R)).f 1 x = (TopPair.singularChainComplexMap (lineBundleZeroSection.app P)
        (ModuleCat.of R R)).f 1
        ((TopPair.singularChainComplexMap (circleBorel.app P) (ModuleCat.of R R)).f 1 x) := by
    rw [TopPair.singularChainComplexMap_comp, comp_f, ModuleCat.comp_apply]
  rw [hf] at hH
  rw [Hom.comm_apply, map_add, map_neg, Hom.comm_apply, hy, hH, neg_sub, sub_add_cancel,
    ← ModuleCat.comp_apply, ← comp_f, ← TopPair.singularChainComplexMap_comp,
    singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair, zero_f]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

variable (v : (forget.obj (total.obj P)).fst)

/-- **The relative cycle of the Thom pair over a fibre circle**: for a point `v` of $E(Y)$, the
image under the map of pairs `lineBundlePairToThomPair P` of $-H_1(a_v) + s_* b$, a relative
singular `2`-chain of the Thom pair $(L_Y, L_Y \setminus 0)$. Here $a_v$ is the orbit cycle
`orbitCycle _ R v w` read in relative chains, $H$ the chain homotopy of
`sphereBundleHomotopy P`, $s$ the zero section `lineBundleZeroSection.app P`, and $b$ the
pushforward of `orbitCyclePointChain` along the constant map at $\pi(v)$, read in relative
chains. It is additive in `w`, and a relative cycle (`d_thomFibreCycle`). -/
def thomFibreCycle :
    circle.orientation ⊤ →+
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of R R)).X 2 :=
  ((TopPair.singularChainComplexMap (lineBundlePairToThomPair P)
      (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp <|
    -((((sphereBundleHomotopy P).singularChainComplexMap
          (ModuleCat.of R R)).hom 1 2).hom.toAddMonoidHom.comp <|
        (((forget.obj (total.obj P)).singularChainComplexπ
          (ModuleCat.of R R)).f 1).hom.toAddMonoidHom.comp
          (orbitCycle (forget.obj (total.obj P)).fst R v)) +
      (((TopPair.singularChainComplexMap (lineBundleZeroSection.app P)
          (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp <|
        (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp <|
          (((singularChains R).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
            (TopPair.Hom.fst (circleBorel.app P) v)))).f 2).hom.toAddMonoidHom.comp
            (orbitCyclePointChain R (TopCat.of PUnit.{u + 1})))

variable {R P}

lemma thomFibreCycle_apply (w : circle.orientation ⊤) :
    thomFibreCycle R P v w =
      (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R)).f 2
        (-((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).hom 1 2
            (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f 1
              (orbitCycle (forget.obj (total.obj P)).fst R v w)) +
          (TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R)).f 2
            (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 2
              (((singularChains R).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
                (TopPair.Hom.fst (circleBorel.app P) v)))).f 2
                (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w)))) :=
  (rfl)

/-- **The chain over a fibre circle is a relative cycle of the Thom pair**: the differential of
the relative singular chains of the Thom pair sends `thomFibreCycle R P v w` to zero. -/
theorem d_thomFibreCycle (w : circle.orientation ⊤) :
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of R R)).d 2 1
      (thomFibreCycle R P v w) = 0 := by
  -- The image under `π` of the orbit cycle. The naturality square is stated for composites whose
  -- middle objects `rw` cannot match here (the ambient chains of a pair are the singular chains of
  -- its ambient space only by unfolding `TopPair.toSSetPair`), so it is applied by `exact`, which
  -- also reads `(f ≫ g).f 1 a` as `g.f 1 (f.f 1 a)`.
  have hn : ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 1
      (((singularChains R).map (TopPair.Hom.fst (circleBorel.app P))).f 1
        (orbitCycle (forget.obj (total.obj P)).fst R v w)) =
      (TopPair.singularChainComplexMap (circleBorel.app P) (ModuleCat.of R R)).f 1
        (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f 1
          (orbitCycle (forget.obj (total.obj P)).fst R v w)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality (circleBorel.app P) (ModuleCat.of R R)) 1) _
  rw [thomFibreCycle_apply]
  refine d_singularChainComplexMap_lineBundlePairToThomPair_neg_hom_add (R := R) (P := P) _ _ ?_ ?_
  · exact (Hom.comm_apply _ 1 0 _).trans
      ((congrArg _ (singularChains_d_orbitCycle v w)).trans (map_zero _))
  · exact (Hom.comm_apply _ 2 1 _).trans ((congrArg _
      (singularChains_d_map_const_orbitCyclePointChain _ v (fun g ↦ app_fst_smul g v) w)).trans
        hn)


section Augmentation

variable {K : Type u} [CommRing K]

omit [IsEmpty (forget.obj P).snd] in
/-- The orbit chain of `v`, read in the relative chains of the total pair in chain degree `1`, is
the image of the orbit cycle under the quotient map to relative chains. -/
private lemma extendXIso_hom_orbitChain (w : circle.orientation ⊤) :
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K)).obj
      (forget.obj (total.obj P)) |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := 1) (i' := 0)
        rfl).hom (orbitChain K (total.obj P) v w) =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
        (forget.obj (total.obj P)) (ModuleCat.of K K)).symm).f 1
        (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of K K)).f 1
          (orbitCycle (forget.obj (total.obj P)).fst K v w)) := by
  rw [orbitChain_apply, chainsFunctorπ_def,
    extendMap_f _ _ (show (ComplexShape.embeddingUpIntLE 1).f 1 = 0 from rfl)]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  -- The remaining inverse and forward maps are those of the extensions of two complexes that agree
  -- by definition (the singular chains of the ambient space, and the ambient chains of the pair),
  -- so they are cancelled by a term.
  exact congrArg (fun x ↦ (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of K K) ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm).f 1) x)
    (Iso.inv_hom_id_apply (((singularChains K).obj (forget.obj (total.obj P)).fst).extendXIso
      (ComplexShape.embeddingUpIntLE 1) (i := 1) (i' := 0) rfl) _)

omit [IsEmpty (forget.obj P).snd] in
/-- The chain `fibrePointChain K P v w`, read in the relative chains of the Borel pair in chain
degree `2`, is the image of the pushed-forward `2`-chain under the quotient map to relative
chains. -/
private lemma extendXIso_hom_fibrePointChain (w : circle.orientation ⊤) :
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K)).obj
      (base.obj P) |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := 2) (i' := -1) rfl).hom
        (fibrePointChain K P v w) =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
        (base.obj P) (ModuleCat.of K K)).symm).f 2
        (((base.obj P).singularChainComplexπ (ModuleCat.of K K)).f 2
          (((singularChains K).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
            (TopPair.Hom.fst (circleBorel.app P) v)))).f 2
            (orbitCyclePointChain K (TopCat.of PUnit.{u + 1}) w))) := by
  rw [fibrePointChain_apply, chainsFunctorπ_def,
    extendMap_f _ _ (show (ComplexShape.embeddingUpIntLE 1).f 2 = -1 from rfl)]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  -- As in `extendXIso_hom_orbitChain`.
  exact congrArg (fun x ↦ (((base.obj P).singularChainComplexπ (ModuleCat.of K K) ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm).f 2) x)
    (Iso.inv_hom_id_apply (((singularChains K).obj (base.obj P).fst).extendXIso
      (ComplexShape.embeddingUpIntLE 1) (i := 2) (i' := -1) rfl) _)

omit [IsEmpty (forget.obj P).snd] in
/-- The extended homotopy of `thomComparisonHomotopy` sends the negative of the orbit chain of `v`
to the image under `thomCapMap` of $-H_1(a_v)$. -/
private lemma thomComparisonHomotopy_extend_hom_neg_orbitChain (w : circle.orientation ⊤) :
    ((thomComparisonHomotopy K P).extend (ComplexShape.embeddingUpIntLE 1)).hom 0 (-1)
      (-orbitChain K (total.obj P) v w) =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := 2) (i' := -1) rfl).inv
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap K P).f 2
          (-((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of K K)).hom 1 2
            (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of K K)).f 1
              (orbitCycle (forget.obj (total.obj P)).fst K v w)))) := by
  -- The casts between the two forms of the relative chains of the total pair cancel.
  have hc (y) : (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
      ((total ⋙ forget).obj P) (ModuleCat.of K K))).f 1
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
          ((total ⋙ forget).obj P) (ModuleCat.of K K)).symm).f 1 y) = y := by
    rw [← ModuleCat.comp_apply, ← comp_f, eqToHom_trans, eqToHom_refl, id_f, ModuleCat.id_apply]
  rw [Homotopy.extend_hom_eq _ _ (show (ComplexShape.embeddingUpIntLE 1).f 1 = 0 from rfl)
    (show (ComplexShape.embeddingUpIntLE 1).f 2 = -1 from rfl), thomComparisonHomotopy_def,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, map_neg, map_neg, map_neg]
  congr 1
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    extendXIso_hom_orbitChain]
  congr 1
  rw [Category.assoc, ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact congrArg (fun y ↦ (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫
    thomCapMap K P).f 2 (((sphereBundleHomotopy P).singularChainComplexMap
      (ModuleCat.of K K)).hom 1 2 y)) (hc _)

omit [IsEmpty (forget.obj P).snd] in
/-- `thomComparisonInr` sends `fibrePointChain K P v w` to the image under `thomCapMap` of $s_* b$.
-/
private lemma thomComparisonInr_f_fibrePointChain (w : circle.orientation ⊤) :
    (thomComparisonInr K P).f (-1) (fibrePointChain K P v w) =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := 2) (i' := -1) rfl).inv
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap K P).f 2
          ((TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of K K)).f 2
            (((base.obj P).singularChainComplexπ (ModuleCat.of K K)).f 2
              (((singularChains K).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
                (TopPair.Hom.fst (circleBorel.app P) v)))).f 2
                (orbitCyclePointChain K (TopCat.of PUnit.{u + 1}) w))))) := by
  -- The casts between the two forms of the relative chains of the Borel pair cancel.
  have hc (y) : (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
      (base.obj P) (ModuleCat.of K K))).f 2
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} K)
          (base.obj P) (ModuleCat.of K K)).symm).f 2 y) = y := by
    rw [← ModuleCat.comp_apply, ← comp_f, eqToHom_trans, eqToHom_refl, id_f, ModuleCat.id_apply]
  rw [thomComparisonInr_def,
    extendMap_f _ _ (show (ComplexShape.embeddingUpIntLE 1).f 2 = -1 from rfl)]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, extendXIso_hom_fibrePointChain]
  rw [TopPair.singularChainComplexFunctor_obj_map]
  exact congrArg (fun y ↦ ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj
    (ModuleCat.of K K)).obj (base.obj P)).extend (ComplexShape.embeddingDownAdd
      (Module.finrank ℝ (ULift.{u} ℂ))) |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := 2)
        (i' := -1) rfl).inv
    ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap K P).f 2
      ((TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of K K)).f 2 y)))
    (hc _)

variable {v} in
/-- The augmentation of a singular `0`-chain `y` of $B(Y)$, read in a degree `m = 0 + 2` of its
extension along `ComplexShape.embeddingDownAdd 2` and sent to `(baseChains K).obj P` in degree
`-1`, is the augmentation of the homology class of `y`. -/
private lemma baseChainsAugmentation_extendXIso_inv_extendMap_f (m : ℕ)
    (hm : 0 + Module.finrank ℝ (ULift.{u} ℂ) = m) (h : (ComplexShape.embeddingUpIntLE 1).f m = -1)
    (y : (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of K K)).extend
      (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))).X m) :
    baseChainsAugmentation K P
      (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) h).inv
        ((extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of K K)) _ ≫
          extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _).f m y)) =
      (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of K K)).cycles₀Iso.inv ≫
        ((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of K K)).homologyπ 0 ≫
          (TopCat.toSSet.obj (base.obj P).fst).homology₀ε (ModuleCat.of K K))
        ((((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of K K)).extendXIso
          _ ((ComplexShape.embeddingDownAdd_f _ 0).trans hm)).hom y) := by
  subst hm
  rw [comp_f, extendMap_f _ _ (ComplexShape.embeddingDownAdd_f _ 0),
    extendMap_f _ _ (ComplexShape.embeddingDownAdd_f _ 0)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have := ConcreteCategory.congr_hom
    (singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsAugmentation
      (R := K) (P := P)) ((((TopCat.toSSet.obj (base.obj P).fst).chainComplex
        (ModuleCat.of K K)).extendXIso _ (ComplexShape.embeddingDownAdd_f _ 0)).hom y)
  rw [relChainsXZeroIsoBaseChainsX_hom] at this
  -- The two sides differ in how they write the singular chains of $B(Y)$ and its homology, which
  -- agree by definition, and in a cast along `baseChains_obj`, which holds by `rfl`.
  exact this

/-- **The augmentation of the comparison map on the cycle of a fibre circle is the Thom cocycle**:
for a circle pair `P` with empty subspace, a point `v` of $E(Y)$ and `w` in the orientation module
of the model circle, the augmentation `baseChainsAugmentation K P` of the image under the
comparison map `thomComparison K` of the cycle `fibreCycle K P v w` of the cone is the value of the
relative Thom cocycle `thomCocycle K P` on the relative `2`-cycle `thomFibreCycle K P v w` of the
Thom pair (read in degree `finrank ℝ (ULift ℂ)`, which is `2`). -/
theorem baseChainsAugmentation_thomComparison_app_f_fibreCycle (w : circle.orientation ⊤) :
    baseChainsAugmentation K P (((thomComparison K).app P).f (-1) (fibreCycle K P v w)) =
      ((((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of K K)).XIsoOfEq
          (by simp : 2 = Module.finrank ℝ (ULift.{u} ℂ))).hom ≫
        ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).iCycles _ (thomCocycle K P)) (thomFibreCycle K P v w) := by
  have hl (x) : ((thomComparison K).app P).f (-1) ((inl K P).v 0 (-1) (by norm_num) x) =
      ((thomComparisonHomotopy K P).extend (ComplexShape.embeddingUpIntLE 1)).hom 0 (-1) x :=
    ConcreteCategory.congr_hom (inl_v_thomComparison_app_f K P (-1)) x
  have hr (x) : ((thomComparison K).app P).f (-1) ((inr K P).f (-1) x) =
      (thomComparisonInr K P).f (-1) x := by
    rw [← ModuleCat.comp_apply, ← comp_f, inr_thomComparison_app]
  -- The cap map through the Thom pair.
  have hT : eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap K P =
      TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of K K) ≫
        (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
          (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of K K) _
          (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
            (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K P))
          (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle K P)) ≫
        extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of K K)) _ ≫
        extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ := by
    rw [thomCapMap_eq_pushforwardCapChainMap_thomPair, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  -- The augmentation of the image of a relative `2`-chain `z` of the Thom pair is `τ z`.
  have key (z) := (baseChainsAugmentation_extendXIso_inv_extendMap_f (K := K) (P := P) 2 (by simp)
    rfl _).trans (ConcreteCategory.congr_hom
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap_f_comp_homology₀ε_of_eq
        (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K P))
        (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle K P)) 2 (by simp)) z)
  rw [fibreCycle_apply, map_add, map_add, hl, hr, thomComparisonHomotopy_extend_hom_neg_orbitChain,
    thomComparisonInr_f_fibrePointChain, hT, thomFibreCycle_apply, map_add, map_add]
  exact congrArg₂ (· + ·) (key _) (key _)

end Augmentation

end SymplecticGeometry.circleChains

end
