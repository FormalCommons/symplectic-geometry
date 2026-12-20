/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Pair
public import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
public import SymplecticGeometry.Topology.VectorBundle.Smul

/-!
# The fibrewise homotopies of the pair of the Borel line bundle

For a circle pair `P` with pair $(Y, Y')$, the pair $(L_Y, L_Y|_{B(Y')})$ of the Borel line bundle
(`SymplecticGeometry.circleBorel.lineBundlePair`) is related to the Borel pairs by the zero
section, the projection and the inclusion of $E(Y)$ as the unit circle bundle
(`Circle/LineBundle/Pair.lean`). This file gives two homotopies of maps of pairs between them,
both the fibrewise straight line `TauCeti.VectorBundle.scaleHomotopy`, built as homotopies of
maps of pairs by `SymplecticGeometry.circleBorel.lineBundlePairScaleHomotopy`:

* `SymplecticGeometry.circleBorel.sphereBundleHomotopy P`, from the Borel projection
  $\pi : (E(Y), E(Y')) \to (B(Y), B(Y'))$ followed by the zero section to the inclusion of the
  unit circle bundle: `(t, x) ↦ t • [x, 1]`;
* `SymplecticGeometry.circleBorel.lineBundleHomotopy P`, from the projection of the line bundle
  followed by the zero section to the identity of the pair: `(t, v) ↦ t • v`.

Both keep the vectors over $B(Y')$ over $B(Y')$, since they move in fibres. They commute with the
maps induced by an equivariant map of circle pairs `f : P ⟶ Q`, because `lineBundleMap f` is
linear on fibres (`SymplecticGeometry.circleBorel.lineBundleMap_smul`):
`SymplecticGeometry.circleBorel.sphereBundleHomotopy_naturality` and
`SymplecticGeometry.circleBorel.lineBundleHomotopy_naturality`. Hence, by
`TopPair.Homotopy.singularChainComplexMap_hom_comm`, the chain homotopies of relative singular
chains that they induce are natural in `P`
(`SymplecticGeometry.circleBorel.sphereBundleHomotopy_singularChainComplexMap_hom_comm` and
`SymplecticGeometry.circleBorel.lineBundleHomotopy_singularChainComplexMap_hom_comm`).

## Main definitions

* `SymplecticGeometry.circleBorel.sphereBundleHomotopy`: the homotopy of maps of pairs from
  `circleBorel.app P ≫ lineBundleZeroSection.app P` to `sphereBundleIncl.app P`.
* `SymplecticGeometry.circleBorel.lineBundleHomotopy`: the homotopy of maps of pairs from
  `lineBundleProj.app P ≫ lineBundleZeroSection.app P` to the identity of `lineBundlePair.obj P`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the disc and sphere bundles of a vector bundle).
-/

public section

noncomputable section

universe w u

open Bundle CategoryTheory Limits MonoidalCategory TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable {P Q : CirclePair.{u}}

/-- **The maps of Borel line bundles commute with fibrewise scaling**, since they are linear on
fibres: `lineBundleMap f (t • v) = t • lineBundleMap f v` for a real number `t`. -/
theorem lineBundleMap_smul (f : P ⟶ Q) (t : ℝ) (v : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :
    lineBundleMap f (TotalSpace.mk' (ULift.{u} ℂ) v.proj (t • v.snd)) =
      TotalSpace.mk' (ULift.{u} ℂ) (lineBundleMap f v).proj (t • (lineBundleMap f v).snd) := by
  rw [lineBundleMap_eq_lineBundleMapEquiv, lineBundleMap_eq_lineBundleMapEquiv]
  dsimp only
  rw [← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearEquiv.coe_coe]

variable (P) in
/-- The fibrewise straight line `(t, x) ↦ t • φ x` as a homotopy of maps of pairs into the pair
of the Borel line bundle, from a map of pairs `f₀` that is `x ↦ 0_{π (φ x)}` on ambient spaces to
one `f₁` that is `φ`, when `φ` sends the subspace of `T` over $B(Y')$. -/
def lineBundlePairScaleHomotopy {T : TopPair.{u}}
    (φ : T.fst ⟶ TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P)))
    (hφ : ∀ s, (φ (T.map s)).proj ∈ baseSubset P) {f₀ f₁ : T ⟶ lineBundlePair.obj P}
    (h₀ : ∀ x, TopPair.Hom.fst f₀ x = zeroSection (ULift.{u} ℂ) (lineBundle P) (φ x).proj)
    (h₁ : ∀ x, TopPair.Hom.fst f₁ x = φ x) : TopPair.Homotopy f₀ f₁ where
  fst := (VectorBundle.scaleHomotopy φ.hom).cast (ContinuousMap.ext fun x ↦ (h₀ x).symm)
    (ContinuousMap.ext fun x ↦ (h₁ x).symm)
  snd :=
    { toFun p := ⟨VectorBundle.scaleHomotopy φ.hom (p.1, T.map p.2),
      mem_lineBundleSubset_iff.2 (Eq.mpr (congrArg (· ∈ baseSubset P)
        (VectorBundle.proj_scaleHomotopy φ.hom (p.1, T.map p.2))) (hφ p.2))⟩
      continuous_toFun := ((VectorBundle.scaleHomotopy φ.hom).continuous.comp
        (continuous_fst.prodMk (T.map.hom.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left s := Subtype.ext <| ((VectorBundle.scaleHomotopy φ.hom).apply_zero _).trans
        ((h₀ _).symm.trans (TopPair.Hom.w_apply f₀ s).symm)
      map_one_left s := Subtype.ext <| ((VectorBundle.scaleHomotopy φ.hom).apply_one _).trans
        ((h₁ _).symm.trans (TopPair.Hom.w_apply f₁ s).symm) }
  -- Both sides send `(s, t)` to the vector `t • φ s`: the second homotopy is the first on the
  -- subspace, by its definition.
  w := by
    ext p
    rfl

variable (P) in
/-- On ambient spaces, `lineBundlePairScaleHomotopy` sends `(t, x)` to `t • φ x`. -/
theorem lineBundlePairScaleHomotopy_fst_apply {T : TopPair.{u}}
    (φ : T.fst ⟶ TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P)))
    (hφ : ∀ s, (φ (T.map s)).proj ∈ baseSubset P) {f₀ f₁ : T ⟶ lineBundlePair.obj P}
    (h₀ : ∀ x, TopPair.Hom.fst f₀ x = zeroSection (ULift.{u} ℂ) (lineBundle P) (φ x).proj)
    (h₁ : ∀ x, TopPair.Hom.fst f₁ x = φ x) (p : unitInterval × T.fst) :
    (lineBundlePairScaleHomotopy P φ hφ h₀ h₁).fst p =
      TotalSpace.mk' (ULift.{u} ℂ) (φ p.2).proj ((p.1 : ℝ) • (φ p.2).snd) :=
  (ContinuousMap.Homotopy.cast_apply (VectorBundle.scaleHomotopy φ.hom)
    (ContinuousMap.ext fun x ↦ (h₀ x).symm) (ContinuousMap.ext fun x ↦ (h₁ x).symm) p).trans
    (VectorBundle.scaleHomotopy_apply φ.hom p)

/-! ### The homotopy from the zero section under the Borel projection to the circle bundle -/

variable (P) in
/-- **The homotopy from the zero section under the Borel projection to the unit circle bundle**,
as a homotopy of maps of pairs from $(E(Y), E(Y'))$ to the pair of the Borel line bundle: the
fibrewise straight line `(t, x) ↦ t • [x, 1]` (`TauCeti.VectorBundle.scaleHomotopy`) from
`circleBorel.app P ≫ lineBundleZeroSection.app P`, `x ↦ 0_{π x}`, to the inclusion
`sphereBundleIncl.app P`, `x ↦ [x, 1]`. -/
def sphereBundleHomotopy :
    TopPair.Homotopy (circleBorel.app P ≫ lineBundleZeroSection.app P) (sphereBundleIncl.app P) :=
  lineBundlePairScaleHomotopy P (sphereBundleInclHom P) (fun (s : totalSubset P) ↦
    mem_lineBundleSubset_iff.1 (mapsTo_sphereBundleInclHom P s.property))
    (fun x ↦ by
      rw [TopPair.Hom.fst_comp, TopCat.comp_app, app_fst_apply]
      exact (lineBundleZeroSection_app_fst_apply (quotientMap P x)).trans (congrArg _
        ((proj_sphereBundleHomeomorph x).symm.trans
          (congrArg TotalSpace.proj (sphereBundleInclHom_apply x).symm))))
    (fun x ↦ (sphereBundleIncl_app_fst_apply x).trans (sphereBundleInclHom_apply x).symm)

/-- On ambient spaces, the homotopy sends `(t, x)` to `t • [x, 1]`, the vector `t` of the fibre
over the orbit of `x`. -/
theorem sphereBundleHomotopy_fst_apply (p : unitInterval × totalSpace P) :
    (sphereBundleHomotopy P).fst p =
      TotalSpace.mk' (ULift.{u} ℂ) (sphereBundleHomeomorph P p.2 : TotalSpace _ _).proj
        ((p.1 : ℝ) • (sphereBundleHomeomorph P p.2 : TotalSpace (ULift.{u} ℂ) _).snd) :=
  by
    rw [sphereBundleHomotopy]
    erw [lineBundlePairScaleHomotopy_fst_apply, sphereBundleInclHom_apply]

/-- **Naturality of the homotopy to the circle bundle**: it commutes, on ambient spaces, with the
maps $E(Y) \to E(Z)$ and $L_Y \to L_Z$ induced by an equivariant map of circle pairs `f`. This is
the hypothesis of `TopPair.Homotopy.singularChainComplexMap_hom_comm`. -/
theorem sphereBundleHomotopy_naturality (f : P ⟶ Q) :
    TopPair.Hom.fst ((total ⋙ CirclePair.forget).map f) ▷ TopCat.I ≫
        (sphereBundleHomotopy Q).fst.h =
      (sphereBundleHomotopy P).fst.h ≫ TopPair.Hom.fst (lineBundlePair.map f) := by
  ext p
  rw [TopCat.comp_app, TopCat.comp_app, TopCat.Homotopy.h_hom_apply, TopCat.Homotopy.h_hom_apply,
    TopCat.whiskerRight_apply]
  erw [sphereBundleHomotopy_fst_apply, sphereBundleHomotopy_fst_apply, lineBundlePair_map_fst_apply,
    Functor.comp_map, total_map_fst]
  dsimp only
  rw [lineBundleMap_smul]
  exact congrArg (fun w : TotalSpace (ULift.{u} ℂ) (lineBundle Q) ↦
    TotalSpace.mk' (ULift.{u} ℂ) w.proj ((TopCat.I.homeomorph p.2 : ℝ) • w.snd))
    (lineBundleMap_sphereBundleHomeomorph f p.1).symm

/-- **The chain homotopies of the homotopies to the circle bundle are natural** in equivariant
maps of circle pairs `f : P ⟶ Q`: they commute with the relative singular chain maps of
$(E(Y), E(Y')) \to (E(Z), E(Z'))$ and of the map of Borel line bundle pairs. -/
@[reassoc]
theorem sphereBundleHomotopy_singularChainComplexMap_hom_comm {C : Type w} [Category C]
    [Preadditive C] [HasCoproducts.{u} C] (f : P ⟶ Q) (R : C) (p q : ℕ) :
    (((total ⋙ CirclePair.forget).obj P).singularChainComplexMap
          ((total ⋙ CirclePair.forget).map f) R).f p ≫
        ((sphereBundleHomotopy Q).singularChainComplexMap R).hom p q =
      ((sphereBundleHomotopy P).singularChainComplexMap R).hom p q ≫
        ((lineBundlePair.obj P).singularChainComplexMap (lineBundlePair.map f) R).f q :=
  TopPair.Homotopy.singularChainComplexMap_hom_comm _ _ (sphereBundleHomotopy_naturality f) R p q

/-! ### The homotopy from the projection followed by the zero section to the identity -/

variable (P) in
/-- **The fibrewise contraction of the Borel line bundle**, as a homotopy of maps of pairs from
the pair of the line bundle to itself: the fibrewise straight line `(t, v) ↦ t • v`
(`TauCeti.VectorBundle.scaleHomotopy`) from `lineBundleProj.app P ≫ lineBundleZeroSection.app P`,
`v ↦ 0_{π v}`, to the identity. -/
def lineBundleHomotopy :
    TopPair.Homotopy (lineBundleProj.app P ≫ lineBundleZeroSection.app P)
      (𝟙 (lineBundlePair.obj P)) :=
  lineBundlePairScaleHomotopy P (𝟙 _)
    (fun (s : lineBundleSubset P) ↦ mem_lineBundleSubset_iff.1 s.property)
    (fun v ↦ by
      rw [TopPair.Hom.fst_comp, TopCat.comp_app, lineBundleProj_app_fst_apply]
      exact lineBundleZeroSection_app_fst_apply _)
    (fun v ↦ by rw [TopPair.Hom.fst_id, TopCat.id_app]; exact (TopCat.id_app _ v).symm)

/-- On ambient spaces, the fibrewise contraction sends `(t, v)` to `t • v`. -/
theorem lineBundleHomotopy_fst_apply (p : unitInterval × (lineBundlePair.obj P).fst) :
    (lineBundleHomotopy P).fst p =
      TotalSpace.mk' (ULift.{u} ℂ) (p.2 : TotalSpace (ULift.{u} ℂ) (lineBundle P)).proj
        ((p.1 : ℝ) • (p.2 : TotalSpace (ULift.{u} ℂ) (lineBundle P)).snd) :=
  lineBundlePairScaleHomotopy_fst_apply _ _ _ _ _ p

/-- **Naturality of the fibrewise contraction**: it commutes, on ambient spaces, with the map
$L_Y \to L_Z$ induced by an equivariant map of circle pairs `f`. This is the hypothesis of
`TopPair.Homotopy.singularChainComplexMap_hom_comm`. -/
theorem lineBundleHomotopy_naturality (f : P ⟶ Q) :
    TopPair.Hom.fst (lineBundlePair.map f) ▷ TopCat.I ≫ (lineBundleHomotopy Q).fst.h =
      (lineBundleHomotopy P).fst.h ≫ TopPair.Hom.fst (lineBundlePair.map f) := by
  ext p
  rw [TopCat.comp_app, TopCat.comp_app, TopCat.Homotopy.h_hom_apply, TopCat.Homotopy.h_hom_apply,
    TopCat.whiskerRight_apply]
  erw [lineBundleHomotopy_fst_apply, lineBundleHomotopy_fst_apply, lineBundlePair_map_fst_apply,
    lineBundlePair_map_fst_apply]
  dsimp only
  exact (lineBundleMap_smul f _ _).symm

/-- **The chain homotopies of the fibrewise contractions are natural** in equivariant maps of
circle pairs `f : P ⟶ Q`: they commute with the relative singular chain maps of the map of
Borel line bundle pairs. -/
@[reassoc]
theorem lineBundleHomotopy_singularChainComplexMap_hom_comm {C : Type w} [Category C]
    [Preadditive C] [HasCoproducts.{u} C] (f : P ⟶ Q) (R : C) (p q : ℕ) :
    ((lineBundlePair.obj P).singularChainComplexMap (lineBundlePair.map f) R).f p ≫
        ((lineBundleHomotopy Q).singularChainComplexMap R).hom p q =
      ((lineBundleHomotopy P).singularChainComplexMap R).hom p q ≫
        ((lineBundlePair.obj P).singularChainComplexMap (lineBundlePair.map f) R).f q :=
  TopPair.Homotopy.singularChainComplexMap_hom_comm _ _ (lineBundleHomotopy_naturality f) R p q

end circleBorel

end SymplecticGeometry

end
