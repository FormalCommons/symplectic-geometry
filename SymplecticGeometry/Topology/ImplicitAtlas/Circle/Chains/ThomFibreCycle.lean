/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Augmentation
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.PushforwardAugmentation
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.QuasiIso
import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ModelThomCycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberEquiv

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
* $b$ is the singular `2`-chain `circleChains.singularFibrePointChain R P v w` of $B(Y)$ behind
  `circleChains.fibrePointChain`, the pushforward along the constant map at $\pi(v)$ of the
  `2`-chain `SymplecticGeometry.orbitCyclePointChain` of a point, whose differential is
  $\pi_* a_v$ (`circleChains.singularChains_d_singularFibrePointChain`).

This is `circleChains.thomFibreCycle R P v w`, additive in `w`
(`circleChains.thomFibreCycle_apply`). It is a relative cycle
(`circleChains.d_thomFibreCycle`): since $a_v$ is a cycle, the homotopy formula gives
$d H_1(a_v) = s_* \pi_* a_v - \iota_* a_v$, and $d\, s_* b = s_* \pi_* a_v$, so the differential
of $-H_1(a_v) + s_* b$ is $\iota_* a_v$; and $\iota$ followed by the map into the Thom pair lands
in the complement of the zero section, so it induces the zero map of relative chains
(`circleBorel.singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair`, by Tau
Ceti's `TopPair.singularChainComplexMap_eq_zero_of_fac`), as in
`circleBorel.chainComplexMap_sphereBundleIncl_comp_thomCochain`. This argument, for any homotopy
of maps of pairs, is `TopPair.Homotopy.d_singularChainComplexMap_f_neg_hom_add`. The homotopy
formula is that of Mathlib's `Homotopy`, `f = d h + h d + g`, so `H` enters with a minus sign.

The cycle commutes with a change of coefficients along a ring homomorphism `f : R →+* S`
(`circleChains.restrictScalarsChainMap_f_thomFibreCycle`): the change of coefficients
`SSetPair.restrictScalarsChainMap` sends $z_R(P, v, w)$ to $z_S(P, v, w)$. Term by term, it
commutes with the chain maps of maps of pairs and of spaces
(`SSetPair.chainComplexMap_f_restrictScalarsChainMap`,
`SSet.chainComplexMap_f_restrictScalarsChainMap`), with the quotient maps onto relative chains
(`SSetPair.chainComplexπ_f_restrictScalarsChainMap_f`), with the chain homotopy of a homotopy of
pairs (`TopPair.Homotopy.restrictScalarsChainMap_f_comp_singularChainComplexMap_hom`), and it
sends the orbit cycle and `SymplecticGeometry.orbitCyclePointChain` over `R` to those over `S`
(`SymplecticGeometry.restrictScalarsChainMap_f_orbitCycle`,
`SymplecticGeometry.restrictScalarsChainMap_f_orbitCyclePointChain`).

The cycle lives in one fibre: it is the image of the model relative cycle
`circleChains.modelThomCycle R w` of $(\mathbb C, \mathbb C \setminus 0)$ under the fibre map
$c \mapsto [v, c]$ through `v`, as a map of pairs into the Thom pair
(`circleBorel.fiberEquivThomPairMap P v`), with no sign
(`circleChains.singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle`). Indeed, since
$[u \cdot v, 1] = [v, u]$ (`circleBorel.coe_sphereBundleHomeomorph_smul`), the orbit map
$u \mapsto u \cdot v$ of the unit circle sends the orbit cycle of `1` to $a_v$
(`SymplecticGeometry.singularChains_map_orbitCycle`), and along it `sphereBundleHomotopy P`,
followed by the map into the Thom pair, is the straight-line homotopy of `ULift ℂ` followed by the
fibre map; so the chain homotopies correspond
(`TopPair.Homotopy.singularChainComplexMap_hom_comm_comp`). The constant map at `0` followed by the
fibre map is the constant map at $\pi(v)$ followed by $s$, which matches the two point chains.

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
`circleChains.baseChainsAugmentation_extendXIso_inv_extendMap_f`. The images of the orbit chain
and of `circleChains.fibrePointChain` in the relative chains are read off with
`circleChains.extendXIso_hom_chainsFunctorπ_f_extendXIso_inv`.

The Thom cocycles over different rings are chosen separately, but the augmentation on the cycle of
the fibre circle does not see the choice: it is the image of the same number computed over
`ULift ℤ` (`circleChains.map_baseChainsAugmentation_thomComparison_app_f_fibreCycle`), hence the
cast of an integer
(`circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_intCast`). Indeed, both
augmentations are values of Thom cocycles on the cycles $z$ over `K` and over `ULift ℤ`, the
first is the change of coefficients of the second, and the Thom cocycles over `K` and over
`ULift ℤ` agree on such cycles up to that change
(`TopPair.XIsoOfEq_hom_comp_iCycles_apply_restrictScalarsChainMap_f`, applied to the classes of
both Thom cocycles, `circleBorel.homologyπ_thomCocycle_eq_singularCohomologyIntCast`).

## Main definitions

* `SymplecticGeometry.circleChains.thomFibreCycle R P v`: the relative `2`-chain $z_R(P, v, w)$
  of the Thom pair, as an additive map in `w`.

## Main results

* `SymplecticGeometry.circleChains.d_thomFibreCycle`: it is a relative cycle.
* `SymplecticGeometry.circleChains.restrictScalarsChainMap_f_thomFibreCycle`: it commutes with a
  change of coefficients.
* `SymplecticGeometry.circleChains.singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle`:
  it is the image of the model cycle of $(\mathbb C, \mathbb C \setminus 0)$ under the fibre map
  through `v`.
* `SymplecticGeometry.circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle`: the
  Thom cocycle on it is the augmentation of the comparison map on the cycle of the fibre circle.
* `SymplecticGeometry.circleChains.map_baseChainsAugmentation_thomComparison_app_f_fibreCycle`:
  that augmentation is the image of the one over `ULift ℤ`, so it is the cast of an integer
  (`circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_intCast`).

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

open CategoryTheory MonoidalCategory TauCeti HomologicalComplex CirclePair circleBorel PLCell

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (R : Type u) [Ring R] (P : CirclePair.{u}) [IsEmpty (CirclePair.forget.obj P).snd]

variable (v : (forget.obj (total.obj P)).fst)

/-- **The relative cycle of the Thom pair over a fibre circle**: for a point `v` of $E(Y)$, the
image under the map of pairs `lineBundlePairToThomPair P` of $-H_1(a_v) + s_* b$, a relative
singular `2`-chain of the Thom pair $(L_Y, L_Y \setminus 0)$. Here $a_v$ is the orbit cycle
`orbitCycle _ R v w` read in relative chains, $H$ the chain homotopy of
`sphereBundleHomotopy P`, $s$ the zero section `lineBundleZeroSection.app P`, and $b$ the singular
chain `singularFibrePointChain R P v w` of $B(Y)$ over the fibre circle, read in relative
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
        (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp
          (singularFibrePointChain R P v))

variable {R P}

lemma thomFibreCycle_apply (w : circle.orientation ⊤) :
    thomFibreCycle R P v w =
      (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R)).f 2
        (-((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).hom 1 2
            (((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f 1
              (orbitCycle (forget.obj (total.obj P)).fst R v w)) +
          (TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R)).f 2
            (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 2
              (singularFibrePointChain R P v w))) :=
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
  refine TopPair.Homotopy.d_singularChainComplexMap_f_neg_hom_add (ModuleCat.of R R)
    (sphereBundleHomotopy P) (lineBundlePairToThomPair P)
    (singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair (P := P) _) (n := 1)
    _ _ ?_ ?_
  · exact (Hom.comm_apply _ 1 0 _).trans
      ((congrArg _ (singularChains_d_orbitCycle v w)).trans (map_zero _))
  · exact (Hom.comm_apply _ 2 1 _).trans ((congrArg _
      (singularChains_d_singularFibrePointChain v w)).trans hn)

section RestrictScalars

variable {S : Type u} [Ring S]

/-- **The relative cycle over a fibre circle commutes with a change of coefficients**: the change
of coefficients along a ring homomorphism `f : R →+* S` (`SSetPair.restrictScalarsChainMap` along
`ModuleCat.unitToRestrictScalars f`) on the relative chains of the Thom pair sends
`thomFibreCycle R P v w` to `thomFibreCycle S P v w`. -/
theorem restrictScalarsChainMap_f_thomFibreCycle (f : R →+* S) (w : circle.orientation ⊤) :
    (SSetPair.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
      (TopPair.toSSetPair.obj (thomPair (ULift.{u} ℂ) (lineBundle P)))).f 2
      (thomFibreCycle R P v w) = thomFibreCycle S P v w := by
  rw [thomFibreCycle_apply, thomFibreCycle_apply,
    SSetPair.chainComplexMap_f_restrictScalarsChainMap_apply, map_add, map_neg,
    ← TopPair.Homotopy.restrictScalarsChainMap_f_comp_singularChainComplexMap_hom_apply,
    singularFibrePointChain_apply, singularFibrePointChain_apply]
  -- The source pair of `sphereBundleHomotopy P` is `(total ⋙ forget).obj P`, which `rw` does not
  -- match with `forget.obj (total.obj P)`, so the two summands are closed as terms.
  refine congrArg _ (congrArg₂ (· + ·) (congrArg _ (congrArg _ ?_)) ?_)
  · exact (SSetPair.chainComplexπ_f_restrictScalarsChainMap_f_apply f _
      (TopPair.toSSetPair.obj (forget.obj (total.obj P))) 1 _).trans
      (congrArg _ (restrictScalarsChainMap_f_orbitCycle f v w))
  · exact (SSetPair.chainComplexMap_f_restrictScalarsChainMap_apply f _
      (TopPair.toSSetPair.map _) 2 _).trans (congrArg _
      ((SSetPair.chainComplexπ_f_restrictScalarsChainMap_f_apply f _
        (TopPair.toSSetPair.obj _) 2 _).trans (congrArg _
      ((SSet.chainComplexMap_f_restrictScalarsChainMap_apply f _ (TopCat.toSSet.map _) 2 _).trans
        (congrArg _ (restrictScalarsChainMap_f_orbitCyclePointChain f w))))))

end RestrictScalars

section Model

/-! ### The image of the model cycle under the fibre map through `v` -/

omit [IsEmpty (forget.obj P).snd] in
/-- The orbit map `u ↦ u • v` of `v`, as a map of pairs from the unit circle of `ULift ℂ` with
empty subspace to $(E(Y), E(Y'))$. -/
private def orbitPairMap :
    TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle))) ⟶ (total ⋙ forget).obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom (X := TopCat.of (ULift.{u} Circle))
    (Y := (forget.obj (total.obj P)).fst) ⟨fun y ↦ y.down • v,
      continuous_uliftDown.smul continuous_const⟩) (Set.mapsTo_empty _ _)

omit [IsEmpty (forget.obj P).snd] in
private lemma orbitPairMap_fst_apply (y : ULift.{u} Circle) :
    TopPair.Hom.fst (orbitPairMap v) y = (y.down • v : (forget.obj (total.obj P)).fst) :=
  (TopPair.ofSubsetLift_fst_apply _ _ y).trans (TopCat.ofHom_apply _ _)

/-- The constant map at $\pi(v)$, as a map of pairs from the point with empty subspace to the
Borel pair $(B(Y), B(Y'))$. -/
private def pointPairMap : TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1})) ⟶ base.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
    (TopPair.Hom.fst (circleBorel.app P) v))) (Set.mapsTo_empty _ _)

omit [IsEmpty (forget.obj P).snd] in
private lemma pointPairMap_fst :
    TopPair.Hom.fst (pointPairMap v) = TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
      (TopPair.Hom.fst (circleBorel.app P) v)) :=
  TopPair.ofSubsetLift_fst _ _

/-- On the orbit of `v`, the homotopy `sphereBundleHomotopy P` followed by the map into the Thom
pair is the straight-line homotopy of `ULift ℂ` followed by the fibre map through `v`: both send
`(t, u)` to $[v, t u]$. -/
private lemma orbitPairMap_whiskerRight_sphereBundleHomotopy :
    TopPair.Hom.fst (orbitPairMap v) ▷ TopCat.I ≫ (sphereBundleHomotopy P).fst.h ≫
        TopPair.Hom.fst (lineBundlePairToThomPair P) =
      unitCircleHomotopy.fst.h ≫ TopPair.Hom.fst (fiberEquivThomPairMap P v) := by
  have key (t : unitInterval) (y : ULift.{u} Circle) :
      (sphereBundleHomotopy P).fst (t, (y.down • v : (forget.obj (total.obj P)).fst)) =
        TopPair.Hom.fst (fiberEquivThomPairMap P v) ⟨(t : ℝ) * (y.down : ℂ)⟩ := by
    -- The action on $E(Y)$ as the ambient space of `total.obj P` is that on `totalSpace P`.
    have hs : (y.down • v : (forget.obj (total.obj P)).fst) =
        @HSMul.hSMul Circle (totalSpace P) (totalSpace P) _ y.down v := by
      rw [smul_def]
      exact (total_act_fst_apply _ v).trans (totalSpace.ext (smul_fst P _ v).symm rfl)
    rw [hs, sphereBundleHomotopy_fst_apply]
    dsimp only
    rw [coe_sphereBundleHomeomorph_smul v y.down, fiberEquivThomPairMap_fst_apply v]
    congr 1
    refine ((fiberEquiv P v).map_smul_of_tower (t : ℝ) _).symm.trans (congrArg _ ?_)
    exact ULift.ext (by simp [Complex.real_smul])
  ext p
  exact (lineBundlePairToThomPair_fst_apply P _).trans <|
    ((congrArg (fun x ↦ (sphereBundleHomotopy P).fst (_, x)) (orbitPairMap_fst_apply v p.1)).trans
      (key _ _)).trans
      (congrArg _ (unitCircleHomotopy_fst_apply (TopCat.I.homeomorph p.2, p.1)).symm)

omit [IsEmpty (forget.obj P).snd] in
/-- The orbit map of `v` sends the orbit cycle of `1`, read in relative chains, to that of `v`. -/
private lemma singularChainComplexMap_orbitPairMap_f_orbitCycle {R : Type u} [Ring R]
    (w : circle.orientation ⊤) :
    (TopPair.singularChainComplexMap (orbitPairMap v) (ModuleCat.of R R)).f 1
        (((TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).singularChainComplexπ
          (ModuleCat.of R R)).f 1 (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) =
      ((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f 1
        (orbitCycle (forget.obj (total.obj P)).fst R v w) := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (TopPair.singularChainComplexπ_pair_naturality (orbitPairMap v) (ModuleCat.of R R)) 1)
      _).symm.trans (congrArg _ ((singularChains_map_orbitCycle
        (Y := TopCat.of (ULift.{u} Circle)) (Z := (forget.obj (total.obj P)).fst)
        (TopPair.Hom.fst (orbitPairMap v)) (fun g y ↦ ?_) _ w).trans ?_))
  · rw [orbitPairMap_fst_apply, orbitPairMap_fst_apply, ULift.smul_down, smul_eq_mul, mul_smul]
  · rw [orbitPairMap_fst_apply, one_smul]

/-- The constant map at `0` followed by the fibre map through `v` is the constant map at
$\pi(v)$ followed by the zero section and the map into the Thom pair. -/
private lemma pointToZero_comp_fiberEquivThomPairMap :
    pointToZero ≫ fiberEquivThomPairMap P v =
      pointPairMap v ≫ lineBundleZeroSection.app P ≫ lineBundlePairToThomPair P := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  have hx : TopPair.Hom.fst (pointPairMap v) x = TopPair.Hom.fst (circleBorel.app P) v :=
    (TopPair.ofSubsetLift_fst_apply _ _ x).trans (TopCat.ofHom_apply _ _)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app,
    TopCat.comp_app, TopCat.comp_app, pointToZero_fst_apply, lineBundlePairToThomPair_fst_apply P,
    lineBundleZeroSection_app_fst_apply, hx]
  exact (fiberEquivThomPairMap_fst_apply_zero v).trans
    (congrArg _ ((app_fst_apply v).trans (quotientMap_apply P v)).symm)

/-- **The relative cycle over a fibre circle is the image of the model cycle**: the map of pairs
`fiberEquivThomPairMap P v`, $c \mapsto [v, c]$ from $(\mathbb C, \mathbb C \setminus 0)$ to the
Thom pair, sends the model relative cycle `modelThomCycle R w` to `thomFibreCycle R P v w`, with
no sign. -/
theorem singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle
    (w : circle.orientation ⊤) :
    (TopPair.singularChainComplexMap (fiberEquivThomPairMap P v) (ModuleCat.of R R)).f 2
      (modelThomCycle R w) = thomFibreCycle R P v w := by
  -- The images of the two point chains.
  have hb : (TopPair.singularChainComplexMap (fiberEquivThomPairMap P v) (ModuleCat.of R R)).f 2
      ((TopPair.singularChainComplexMap pointToZero.{u} (ModuleCat.of R R)).f 2
        (((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
          (ModuleCat.of R R)).f 2 (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w))) =
      (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R)).f 2
        ((TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R)).f 2
          (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 2
            (singularFibrePointChain R P v w))) := by
    have e := congrArg (fun φ ↦ (TopPair.singularChainComplexMap φ (ModuleCat.of R R)).f 2
      (((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
          (ModuleCat.of R R)).f 2 (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w)))
      (pointToZero_comp_fiberEquivThomPairMap v)
    simp only [TopPair.singularChainComplexMap_comp, comp_f, ModuleCat.comp_apply] at e
    rw [singularFibrePointChain_apply, ← pointPairMap_fst, e]
    congr 2
    exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality (pointPairMap v) (ModuleCat.of R R)) 2)
        _).symm
  rw [modelThomCycle_apply, thomFibreCycle_apply, map_add, map_neg, map_add, map_neg, hb,
    ← singularChainComplexMap_orbitPairMap_f_orbitCycle]
  congr 2
  exact (ConcreteCategory.congr_hom (TopPair.Homotopy.singularChainComplexMap_hom_comm_comp
    unitCircleHomotopy (sphereBundleHomotopy P) (lineBundlePairToThomPair P)
    (orbitPairMap_whiskerRight_sphereBundleHomotopy v) (ModuleCat.of R R) 1 2) _).symm

end Model

section Augmentation

variable {K : Type u} [CommRing K]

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
  rw [Homotopy.extend_hom_eq _ _ (show (ComplexShape.embeddingUpIntLE 1).f 1 = 0 from rfl)
    (show (ComplexShape.embeddingUpIntLE 1).f 2 = -1 from rfl), thomComparisonHomotopy_def,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, map_neg, map_neg, map_neg, orbitChain_apply]
  congr 1
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    extendXIso_hom_chainsFunctorπ_f_extendXIso_inv]
  congr 1
  simp only [Functor.comp_obj, comp_f, eqToHom_f, ← ConcreteCategory.comp_apply, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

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
              (singularFibrePointChain K P v w)))) := by
  rw [thomComparisonInr_def, fibrePointChain_apply,
    extendMap_f _ _ (show (ComplexShape.embeddingUpIntLE 1).f 2 = -1 from rfl)]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, extendXIso_hom_chainsFunctorπ_f_extendXIso_inv]
  rw [TopPair.singularChainComplexFunctor_obj_map]
  congr 1
  simp only [comp_f, eqToHom_f, ← ConcreteCategory.comp_apply, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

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
  -- The augmentation of the image of a relative `2`-chain `z` of the Thom pair is `τ z`.
  have key (z) := (baseChainsAugmentation_extendXIso_inv_extendMap_f (R := K) (P := P) 2 (by simp)
    rfl _).trans (ConcreteCategory.congr_hom
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap_f_comp_homology₀ε_of_eq
        (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K P))
        (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle K P)) 2 (by simp)) z)
  rw [fibreCycle_apply, map_add, map_add, hl, hr, thomComparisonHomotopy_extend_hom_neg_orbitChain,
    thomComparisonInr_f_fibrePointChain, eqToHom_comp_thomCapMap, thomFibreCycle_apply, map_add,
    map_add]
  exact congrArg₂ (· + ·) (key _) (key _)

/-- **The augmentation of the comparison map on the cycle of a fibre circle comes from
`ULift ℤ`**: for a circle pair `P` with empty subspace, a point `v` of $E(Y)$, `w` in the
orientation module of the model circle and a ring homomorphism `f : ULift ℤ →+* K` (necessarily
the cast), the augmentation `baseChainsAugmentation K P` of the image under `thomComparison K` of
`fibreCycle K P v w` is the image under `f` of the same number computed over `ULift ℤ`. -/
theorem map_baseChainsAugmentation_thomComparison_app_f_fibreCycle (f : ULift.{u} ℤ →+* K)
    (w : circle.orientation ⊤) :
    f (baseChainsAugmentation (ULift.{u} ℤ) P
        (((thomComparison (ULift.{u} ℤ)).app P).f (-1) (fibreCycle (ULift.{u} ℤ) P v w))) =
      baseChainsAugmentation K P (((thomComparison K).app P).f (-1) (fibreCycle K P v w)) := by
  rw [baseChainsAugmentation_thomComparison_app_f_fibreCycle,
    baseChainsAugmentation_thomComparison_app_f_fibreCycle,
    ← restrictScalarsChainMap_f_thomFibreCycle v f]
  exact (TopPair.XIsoOfEq_hom_comp_iCycles_apply_restrictScalarsChainMap_f K f _ _
    (homologyπ_thomCocycle_eq_singularCohomologyIntCast K P) _
    (homologyπ_thomCocycle_eq_singularCohomologyIntCast (ULift.{u} ℤ) P)
    _ (ChainComplex.next_nat_succ 1) _ (d_thomFibreCycle v w)).symm

/-- **The augmentation of the comparison map on the cycle of a fibre circle is an integer**: the
augmentation `baseChainsAugmentation K P` of the image under `thomComparison K` of
`fibreCycle K P v w` is the cast to `K` of the integer that the same construction gives over
`ULift ℤ`. -/
theorem baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_intCast
    (w : circle.orientation ⊤) :
    baseChainsAugmentation K P (((thomComparison K).app P).f (-1) (fibreCycle K P v w)) =
      ((baseChainsAugmentation (ULift.{u} ℤ) P
        (((thomComparison (ULift.{u} ℤ)).app P).f (-1) (fibreCycle (ULift.{u} ℤ) P v w))).down :
          K) := by
  rw [← map_baseChainsAugmentation_thomComparison_app_f_fibreCycle v (ULift.intCastRingHom K) w,
    ULift.intCastRingHom_apply]

end Augmentation

end SymplecticGeometry.circleChains

end
