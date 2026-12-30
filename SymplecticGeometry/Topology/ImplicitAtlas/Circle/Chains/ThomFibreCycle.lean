/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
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
(`circleChains.singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair`, by Tau
Ceti's `TopPair.singularChainComplexMap_eq_zero_of_fac`), as in
`circleBorel.chainComplexMap_sphereBundleIncl_comp_thomCochain`. The homotopy formula is that of
Mathlib's `Homotopy`, `f = d h + h d + g`, so `H` enters with a minus sign.

## Main definitions

* `SymplecticGeometry.circleChains.thomFibreCycle R P v`: the relative `2`-chain $z_R(P, v, w)$
  of the Thom pair, as an additive map in `w`.

## Main results

* `SymplecticGeometry.circleChains.d_thomFibreCycle`: it is a relative cycle.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative chains and
  the chain homotopy of a homotopy).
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

/-- **The inclusion of the unit circle bundle vanishes in the relative chains of the Thom pair**:
when the subspace of `P` is empty, the inclusion of $E(Y)$ as the unit circle bundle, followed by
the map into the Thom pair, lands in the complement of the zero section, so it induces the zero map
of relative singular chains. -/
theorem singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair {C : Type*}
    [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C] (M : C) :
    TopPair.singularChainComplexMap (sphereBundleIncl.app P ≫ lineBundlePairToThomPair P) M =
      0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac _ M (sphereBundleComplIncl P) <| by
    rw [TopPair.Hom.fst_comp, sphereBundleIncl_app_fst, lineBundlePairToThomPair_fst]
    exact (sphereBundleComplIncl_comp_map P).trans (Category.comp_id _).symm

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
  -- The homotopy formula at `x`: `f x = d (H x) + g x`.
  have hH := congrArg (fun φ ↦ φ x) (congrArg ModuleCat.Hom.hom
    (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).comm 1))
  simp only [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl), ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hH
  have hf : (TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
      (ModuleCat.of R R)).f 1 x = (TopPair.singularChainComplexMap (lineBundleZeroSection.app P)
        (ModuleCat.of R R)).f 1
        ((TopPair.singularChainComplexMap (circleBorel.app P) (ModuleCat.of R R)).f 1 x) := by
    rw [TopPair.singularChainComplexMap_comp, comp_f, ModuleCat.comp_apply]
  rw [hx, map_zero, zero_add, hf] at hH
  rw [Hom.comm_apply, map_add, map_neg, Hom.comm_apply, hy, hH, neg_add_cancel_left,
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

end SymplecticGeometry.circleChains

end
