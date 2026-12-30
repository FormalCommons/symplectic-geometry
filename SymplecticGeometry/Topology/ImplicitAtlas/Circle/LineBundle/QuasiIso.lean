/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
import SymplecticGeometry.Topology.VectorBundle.SphereBundle.Chains

/-!
# The singular chains of the Borel line bundle

For a circle pair `P` with pair $(Y, Y')$, the zero section $s : B(Y) \to L_Y$ of the Borel line
bundle and the inclusion $j : E(Y) \to L_Y \setminus 0$ of $E(Y)$ as the unit circle bundle in the
complement of the zero section both induce quasi-isomorphisms of singular chains:

* the zero section is a homotopy equivalence of pairs from $(B(Y), B(Y'))$ to
  $(L_Y, L_Y|_{B(Y')})$, with homotopy inverse the projection: the projection after the zero
  section is the identity
  (`SymplecticGeometry.circleBorel.lineBundleZeroSection_comp_lineBundleProj`), and the zero
  section after the projection is homotopic to the identity by the fibrewise
  contraction `SymplecticGeometry.circleBorel.lineBundleHomotopy`. So the relative singular chain
  maps of the two are inverse chain homotopy equivalences, with coefficients in any object of a
  preadditive category with coproducts, by `TopPair.singularChainComplexHomotopyEquiv`
  (`SymplecticGeometry.circleBorel.lineBundleZeroSectionChainHomotopyEquiv`), and both are
  quasi-isomorphisms
  (`SymplecticGeometry.circleBorel.quasiIso_singularChainComplexMap_lineBundleZeroSection`,
  `SymplecticGeometry.circleBorel.quasiIso_singularChainComplexMap_lineBundleProj`);
* the inclusion `SymplecticGeometry.circleBorel.sphereBundleComplIncl P` is the homeomorphism
  `SymplecticGeometry.circleBorel.sphereBundleHomeomorph` onto the unit circle bundle followed by
  Tau Ceti's inclusion `TauCeti.sphereBundleInclusion` into the complement of the zero section;
  followed in turn by the inclusion of that complement into $L_Y$, it is
  `SymplecticGeometry.circleBorel.sphereBundleInclHom P`
  (`SymplecticGeometry.circleBorel.sphereBundleComplIncl_comp_map`). It induces a
  quasi-isomorphism of absolute singular chains with coefficients in any module
  (`SymplecticGeometry.circleBorel.quasiIso_chainComplexMap_sphereBundleComplIncl`), since the
  homeomorphism does and, for any vector bundle with a continuous fibre norm, so does Tau Ceti's
  inclusion (`TauCeti.quasiIso_chainComplexMap_sphereBundleInclusion`). When the subspace of `P`
  is empty, the inclusion of $E(Y)$ as the unit circle bundle, followed by the map into the Thom
  pair, factors through `sphereBundleComplIncl P`, so it induces the zero map of relative singular
  chains (`circleBorel.singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair`,
  by Tau Ceti's `TopPair.singularChainComplexMap_eq_zero_of_fac`).

## Main definitions

* `SymplecticGeometry.circleBorel.lineBundleZeroSectionChainHomotopyEquiv`: the chain homotopy
  equivalence of relative singular chains given by the zero section and the projection.
* `SymplecticGeometry.circleBorel.sphereBundleComplIncl`: the inclusion of $E(Y)$ into the
  complement of the zero section of the Borel line bundle, `x ↦ [x, 1]`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the disc and sphere bundles of a vector bundle).
-/

public section

noncomputable section

universe w v u

open Bundle CategoryTheory Limits TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

/-! ### The zero section -/

section ZeroSection

variable (P : CirclePair.{u}) {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C]
  (R : C)

/-- **The zero section of the Borel line bundle is a chain homotopy equivalence** of relative
singular chains, from those of $(B(Y), B(Y'))$ to those of $(L_Y, L_Y|_{B(Y')})$, with inverse
the chain map of the projection: the projection after the zero section is the identity, and the
zero section after the projection is deformed into the identity of the pair of the line bundle
by the fibrewise contraction `lineBundleHomotopy P`. -/
def lineBundleZeroSectionChainHomotopyEquiv :
    HomotopyEquiv ((base.obj P).singularChainComplex R)
      ((lineBundlePair.obj P).singularChainComplex R) :=
  TopPair.singularChainComplexHomotopyEquiv (lineBundleZeroSection.app P) (lineBundleProj.app P)
    (.ofEq (by
      rw [← NatTrans.comp_app, lineBundleZeroSection_comp_lineBundleProj, NatTrans.id_app]))
    (lineBundleHomotopy P) R

@[simp]
theorem lineBundleZeroSectionChainHomotopyEquiv_hom :
    (lineBundleZeroSectionChainHomotopyEquiv P R).hom =
      TopPair.singularChainComplexMap (lineBundleZeroSection.app P) R := by
  rw [lineBundleZeroSectionChainHomotopyEquiv, TopPair.singularChainComplexHomotopyEquiv_hom]

@[simp]
theorem lineBundleZeroSectionChainHomotopyEquiv_inv :
    (lineBundleZeroSectionChainHomotopyEquiv P R).inv =
      TopPair.singularChainComplexMap (lineBundleProj.app P) R := by
  rw [lineBundleZeroSectionChainHomotopyEquiv, TopPair.singularChainComplexHomotopyEquiv_inv]

variable [CategoryWithHomology C]

/-- **The zero section of the Borel line bundle induces a quasi-isomorphism** from the relative
singular chains of $(B(Y), B(Y'))$ to those of $(L_Y, L_Y|_{B(Y')})$. -/
theorem quasiIso_singularChainComplexMap_lineBundleZeroSection :
    QuasiIso (TopPair.singularChainComplexMap (lineBundleZeroSection.app P) R) := by
  rw [← lineBundleZeroSectionChainHomotopyEquiv_hom]
  exact (lineBundleZeroSectionChainHomotopyEquiv P R).quasiIso_hom

/-- **The projection of the Borel line bundle induces a quasi-isomorphism** from the relative
singular chains of $(L_Y, L_Y|_{B(Y')})$ to those of $(B(Y), B(Y'))$. -/
theorem quasiIso_singularChainComplexMap_lineBundleProj :
    QuasiIso (TopPair.singularChainComplexMap (lineBundleProj.app P) R) := by
  rw [← lineBundleZeroSectionChainHomotopyEquiv_inv]
  exact (lineBundleZeroSectionChainHomotopyEquiv P R).quasiIso_inv

end ZeroSection

/-! ### The unit circle bundle in the complement of the zero section -/

section SphereBundle

variable (P : CirclePair.{u})

/-- **The inclusion of $E(Y)$ into the complement of the zero section** of the Borel line bundle,
`x ↦ [x, 1]`: the homeomorphism `sphereBundleHomeomorph P` onto the unit circle bundle, followed
by Tau Ceti's inclusion `sphereBundleInclusion` of the unit sphere bundle into the subspace of the
Thom pair. -/
def sphereBundleComplIncl : totalSpace P ⟶ (thomPair (ULift.{u} ℂ) (lineBundle P)).snd :=
  TopCat.ofHom (sphereBundleHomeomorph P).toContinuousMap ≫
    sphereBundleInclusion (ULift.{u} ℂ) (lineBundle P)

theorem sphereBundleComplIncl_def :
    sphereBundleComplIncl P = TopCat.ofHom (sphereBundleHomeomorph P).toContinuousMap ≫
      sphereBundleInclusion (ULift.{u} ℂ) (lineBundle P) :=
  (rfl)

/- Not `@[simp]`: `simp` rewrites the target `(thomPair _ _).snd` of `sphereBundleComplIncl P`,
the source of an arrow (`CategoryTheory.MorphismProperty.Arrow.mk_left`), in the types of the left
side. -/
/-- The inclusion of $E(Y)$ into the complement of the zero section sends `x` to the class
`[x, 1]`, the point `sphereBundleHomeomorph P x` of the unit circle bundle. -/
theorem coe_sphereBundleComplIncl_apply (x : totalSpace P) :
    @Subtype.val _ (· ∈ zeroSectionCompl (ULift.{u} ℂ) (lineBundle P))
        (sphereBundleComplIncl P x) =
      sphereBundleHomeomorph P x :=
  coe_sphereBundleInclusion_apply _ _ _

/-- The inclusion of $E(Y)$ into the complement of the zero section, followed by the inclusion of
the complement into the Borel line bundle, is the inclusion `sphereBundleInclHom P` of $E(Y)$ as
the unit circle bundle. -/
@[reassoc]
theorem sphereBundleComplIncl_comp_map :
    sphereBundleComplIncl P ≫ (thomPair (ULift.{u} ℂ) (lineBundle P)).map =
      sphereBundleInclHom P :=
  TopCat.ext fun x ↦ by
    rw [TopCat.comp_app, sphereBundleInclHom_apply]
    exact coe_sphereBundleComplIncl_apply P x

/-- **The inclusion of $E(Y)$ into the complement of the zero section of the Borel line bundle
induces a quasi-isomorphism of singular chains**, with coefficients in any module `R`: it is the
homeomorphism `sphereBundleHomeomorph P` onto the unit circle bundle followed by Tau Ceti's
inclusion `sphereBundleInclusion`, which induces a quasi-isomorphism by
`TauCeti.quasiIso_chainComplexMap_sphereBundleInclusion`. -/
theorem quasiIso_chainComplexMap_sphereBundleComplIncl {A : Type*} [Ring A]
    (R : ModuleCat.{u} A) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (sphereBundleComplIncl P)) R) := by
  have := quasiIso_chainComplexMap_sphereBundleInclusion (ULift.{u} ℂ) (lineBundle P)
    ContinuousFiberNorm.continuous_norm R
  have : IsIso (TopCat.ofHom (sphereBundleHomeomorph P).toContinuousMap) :=
    (TopCat.isoOfHomeo (X := totalSpace P) (Y := TopCat.of (sphereBundle _ _))
      (sphereBundleHomeomorph P)).isIso_hom
  simp only [sphereBundleComplIncl_def, SSet.chainComplexMap, Functor.map_comp]
  infer_instance

/-- **The inclusion of the unit circle bundle vanishes in the relative chains of the Thom pair**:
when the subspace of `P` is empty, the inclusion of $E(Y)$ as the unit circle bundle, followed by
the map into the Thom pair, lands in the complement of the zero section, so it induces the zero map
of relative singular chains. -/
theorem singularChainComplexMap_sphereBundleIncl_comp_lineBundlePairToThomPair
    [IsEmpty (CirclePair.forget.obj P).snd] {C : Type*} [Category C] [HasCoproducts.{u} C]
    [Preadditive C] (M : C) :
    TopPair.singularChainComplexMap (sphereBundleIncl.app P ≫ lineBundlePairToThomPair P) M =
      0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac _ M (sphereBundleComplIncl P) <| by
    rw [TopPair.Hom.fst_comp, sphereBundleIncl_app_fst, lineBundlePairToThomPair_fst]
    exact (sphereBundleComplIncl_comp_map P).trans (Category.comp_id _).symm

end SphereBundle

end circleBorel

end SymplecticGeometry

end
