/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossAt
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Naturality, associativity and commutativity of the cross identification of orientation lines

For finite-dimensional real normed spaces `E` and `F` and a commutative ring `k`, Tau Ceti
identifies `(k ⊗ o_E) ⊗ (k ⊗ o_F)` with `k ⊗ o_(E × F)` through the cross product of local
homology at the origin (`TauCeti.baseChangeOrientationModuleCrossEquiv`), and identifies
`o_E` with `o_E'` along a linear equivalence `f : E ≃ₗ[ℝ] E'`
(`LinearEquiv.orientationModuleEquiv`). This file shows that the first identification is natural
in the second: for linear equivalences `f : E ≃ E'` and `g : F ≃ F'`, the cross identification of
the images of `x` and `y` under `f` and `g` is the image under `f × g` of the cross identification
of `x` and `y`
(`TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_baseChange_orientationModuleEquiv`,
and `TauCeti.congr_trans_baseChangeOrientationModuleCrossEquiv` for the linear equivalences). Every
dimension is allowed, zero included.

Two naturality statements of local homology at the origin enter.

* **The isomorphisms selected by orientations.** For a continuous linear equivalence `f` and an
  orientation `ω`, the map of pairs induced by `f` carries the local homology isomorphism selected
  by `ω` to the one selected by `f_* ω`
  (`Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom`, in
  `SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear`).
* **The cross product.** The cross product of local homology at the origin
  (`TauCeti.singularHomologyComplZeroPairCross`) is natural in continuous linear equivalences of
  both factors (`TauCeti.singularHomologyComplZeroPairCross_naturality`). It is the cross product
  of the pairs `(E, E ∖ 0)` and `(F, F ∖ 0)` followed by the identification of their product with
  `(E × F, E × F ∖ 0)`, so this follows from the naturality of the cross product of pairs
  (`TopCat.singularHomologyCrossRelPair_naturality`) and that of the identification
  (`TauCeti.complZeroProdPairIso_hom_naturality`).

For the main result, choose orientations `ω_E`, `ω_F` and `Ω` of `E`, `F` and `E × F`. The cross
identification sends the generator selected by `ω_E` times the one selected by `ω_F` to a
multiple `c • u_Ω` of the generator selected by `Ω`, where `c` is read off through the local
homology isomorphisms of the three orientations. A linear equivalence carries the generator
selected by an orientation to the one selected by its image
(`LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv`), and the two
naturality statements above show that `c` does not change when `ω_E`, `ω_F` and `Ω` are replaced
by their images under `f`, `g` and `f × g`.

**Associativity.** For a third space `G`, the cross identification is associative: identifying
`((k ⊗ o_E) ⊗ (k ⊗ o_F)) ⊗ (k ⊗ o_G)` with `k ⊗ o_(E × (F × G))` through `(E × F) × G` and then
along `(E × F) × G ≃ E × (F × G)` agrees with reassociating the tensor product and identifying
through `F × G`
(`TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_assoc`,
and `TauCeti.baseChangeOrientationModuleCrossEquiv_assoc` for the linear
equivalences). It comes from the associativity of the cross product of local homology at the
origin (`TauCeti.singularHomologyComplZeroPairCross_assoc`), and with the coefficients multiplied
afterwards (`TauCeti.singularHomologyComplZeroPairCross_mul_assoc`). The first is the
associativity of the cross product of pairs at complements of points
(`TopCat.singularHomologyCrossRelPair_compl_singleton_assoc`) at the origins, and the second is
that of the cross product of local homology at points with a multiplication of the coefficients
(`SymplecticGeometry.localHomologyMulCrossAt_assoc`) at the origins, once `complZeroProdPairIso`
and the map of the associator are written as maps of pairs. On generators,
the coefficients `c` above then satisfy `c_(E,F) c_(E × F, G) = c_(F,G) c_(E, F × G)`, the
orientation of `E × (F × G)` being the image of that of `(E × F) × G`.

**Graded commutativity.** The identification along the exchange `E × F ≃ F × E` sends the cross
identification of `x ⊗ y` to `(-1)^(dim E · dim F)` times that of `y ⊗ x`
(`TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_comm`, and
`TauCeti.baseChangeOrientationModuleCrossEquiv_comm` for the linear equivalences). The proof
follows that of associativity: the cross product of local homology at the origin with the
coefficients multiplied is graded commutative
(`TauCeti.singularHomologyComplZeroPairCross_mul_comm`), which is the graded commutativity of the
cross product of local homology at points
(`SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap`) at the origins, so
the coefficients satisfy `c_(F,E) = (-1)^(dim E · dim F) c_(E,F)`, the orientation of `F × E`
being the image of that of `E × F`. Tau Ceti has this sign only for local orientations of
positive-dimensional spaces (`TauCeti.LocalOrientation.coe_map_prodComm_prod`).

The cross identification is also read as an isomorphism in `ModuleCat k` whose source is the
monoidal product of `k ⊗ o_E` and `k ⊗ o_F` (`TauCeti.baseChangeOrientationModuleCrossIso`), so
that its precomposition lands in the internal hom out of that monoidal product, where the currying
of internal homs starts.

The three laws are also stated for the inverse of the cross identification, which splits
`k ⊗ o_(E × F)` into two factors
(`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_congr`, with the special cases
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_rTensor` and
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor` for one factor, and
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_assoc`,
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_comm`).

## Main results

* `TauCeti.singularHomologyComplZeroPairCross_naturality`: naturality of the cross product of
  local homology at the origin in continuous linear equivalences.
* `TauCeti.singularHomologyComplZeroPairCross_assoc`,
  `TauCeti.singularHomologyComplZeroPairCross_mul_assoc`: its associativity.
* `TauCeti.singularHomologyComplZeroPairCross_mul_comm`: its graded commutativity, with the
  coefficients multiplied.
* `TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_baseChange_orientationModuleEquiv`,
  `TauCeti.congr_trans_baseChangeOrientationModuleCrossEquiv`: naturality of the cross
  identification of orientation lines in linear equivalences.
* `TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_assoc`,
  `TauCeti.baseChangeOrientationModuleCrossEquiv_assoc`: associativity of
  the cross identification of orientation lines.
* `TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_comm`,
  `TauCeti.baseChangeOrientationModuleCrossEquiv_comm`: its graded commutativity, with the sign
  `(-1)^(dim E · dim F)`.
* `TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_congr`,
  `TauCeti.baseChangeOrientationModuleCrossEquiv_symm_assoc`,
  `TauCeti.baseChangeOrientationModuleCrossEquiv_symm_comm`: the same for its inverse.
* `TauCeti.baseChangeOrientationModuleCrossIso`: the cross identification as an isomorphism of
  `ModuleCat k` out of the monoidal product.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Module MonoidalCategory TauCeti
open scoped TensorProduct

universe w

namespace TauCeti

section

variable (E F : Type w) [TopologicalSpace E] [Zero E] [TopologicalSpace F] [Zero F]

/-- The identification `complZeroProdPairIso` of the product of the pairs `(E, E ∖ 0)` and
`(F, F ∖ 0)` with `(E × F, E × F ∖ 0)` is the identity on points. -/
theorem complZeroProdPairIso_hom_fst_apply (z : ↑(TopCat.of E ⊗ TopCat.of F)) :
    TopPair.Hom.fst (complZeroProdPairIso E F).hom z = (z.1, z.2) :=
  TopPair.ofSubsetIso_hom_fst_apply _ _ z

/-- The identification `complZeroProdPairIso` is the map of pairs given by the identification
`TopCat.tensorObjIsoProd` of the product in `TopCat` with the product of spaces. -/
theorem complZeroProdPairIso_hom_eq_ofSubsetMap :
    (complZeroProdPairIso E F).hom = TopPair.ofSubsetMap (TopCat.tensorObjIsoProd E F).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl (0 : E) (0 : F)) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ by
    rw [complZeroProdPairIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply,
      TopCat.tensorObjIsoProd_hom_eq_id]
    rfl)

end

variable {k : Type w} [CommRing k]
  {E E' F F' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- **Naturality of `complZeroProdPairIso`** in continuous linear equivalences: for
`f : E ≃L[ℝ] E'` and `g : F ≃L[ℝ] F'`, the product of the maps of pairs induced by `f` and `g`,
followed by the identification for `E'` and `F'`, is the identification for `E` and `F` followed
by the map of pairs induced by `f × g`. -/
@[reassoc]
theorem complZeroProdPairIso_hom_naturality (f : E ≃L[ℝ] E') (g : F ≃L[ℝ] F') :
    TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass (f : E →L[ℝ] E')) ⊗ₘ
        TopCat.ofHom (ContinuousMap.ofClass (g : F →L[ℝ] F')))
        (TopCat.mapsTo_tensorHom_preimage_union _ _ f.mapsTo_compl_zero g.mapsTo_compl_zero) ≫
        (complZeroProdPairIso E' F').hom =
      (complZeroProdPairIso E F).hom ≫ (f.prodCongr g).complZeroPairIso.hom := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, comp_apply, comp_apply,
    TopPair.ofSubsetMap_fst_apply, TopCat.tensor_apply, complZeroProdPairIso_hom_fst_apply,
    complZeroProdPairIso_hom_fst_apply E' F' (_, _),
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
  simp

/-- **The cross product of local homology at the origin is natural in continuous linear
equivalences**: for `f : E ≃L[ℝ] E'` and `g : F ≃L[ℝ] F'`, the cross product of the images of two
classes under the maps of pairs induced by `f` and `g` is the image of their cross product under
the map of pairs induced by `f × g`. -/
@[reassoc]
theorem singularHomologyComplZeroPairCross_naturality (f : E ≃L[ℝ] E') (g : F ≃L[ℝ] F')
    (R S : ModuleCat.{w} k) (m n N : ℕ) (h : m + n = N) :
    (TopPair.singularHomologyMap f.complZeroPairIso.hom R m ⊗ₘ
        TopPair.singularHomologyMap g.complZeroPairIso.hom S n) ≫
        singularHomologyComplZeroPairCross E' F' R S m n N h =
      singularHomologyComplZeroPairCross E F R S m n N h ≫
        TopPair.singularHomologyMap (f.prodCongr g).complZeroPairIso.hom
          (R ⊗ S : ModuleCat.{w} k) N := by
  simp only [singularHomologyComplZeroPairCross_def, ← Category.assoc,
    ← TopCat.singularHomologyCrossRelPair_def, TopPair.singularHomologyMapIso_hom]
  rw [f.complZeroPairIso_hom, g.complZeroPairIso_hom, Category.assoc, Category.assoc,
    ← TopPair.singularHomologyMap_comp, ← complZeroProdPairIso_hom_naturality,
    TopPair.singularHomologyMap_comp]
  exact TopCat.singularHomologyCrossRelPair_naturality_assoc ..

variable {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Associativity of the cross product of local homology at the origin.** For classes
`a ∈ H_p(E, E ∖ 0; R)`, `b ∈ H_q(F, F ∖ 0; S)` and `c ∈ H_r(G, G ∖ 0; T)`, the map induced by the
coefficient associator `(R ⊗ S) ⊗ T ≅ R ⊗ (S ⊗ T)` and by the map of pairs of the linear
equivalence `(E × F) × G ≃ E × (F × G)` sends `(a × b) × c` to `a × (b × c)`, with no sign. -/
@[reassoc]
theorem singularHomologyComplZeroPairCross_assoc (R S T : ModuleCat.{w} k)
    (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n)
    (hn' : p + qr = n) :
    singularHomologyComplZeroPairCross E F R S p q pq hpq ▷
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomology T r ≫
      singularHomologyComplZeroPairCross (E × F) G (R ⊗ S) T pq r n hn ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ((E × F) × G)))).singularHomologyCoefficientMap
          (α_ R S T).hom n ≫
          TopPair.singularHomologyMap (ContinuousLinearEquiv.prodAssoc ℝ E F G).complZeroPairIso.hom
            (R ⊗ (S ⊗ T)) n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology R p ◁
          singularHomologyComplZeroPairCross F G S T q r qr hqr ≫
        singularHomologyComplZeroPairCross E (F × G) R (S ⊗ T) p qr n hn' := by
  -- The associativity of the cross product at the complements of the origins, after writing
  -- `complZeroProdPairIso` and the map of the associator as maps of pairs.
  have h := TopCat.singularHomologyCrossRelPair_compl_singleton_assoc (0 : E) (0 : F) (0 : G)
    p q r pq qr n hpq hqr hn hn' R S T
  simp only [TopPair.prodComplSingletonIso_hom] at h
  simp only [singularHomologyComplZeroPairCross_def, ← Category.assoc,
    ← TopCat.singularHomologyCrossRelPair_def, TopPair.singularHomologyMapIso_hom]
  simp only [complZeroProdPairIso_hom_eq_ofSubsetMap, ContinuousLinearEquiv.complZeroPairIso_hom,
    Category.assoc]
  exact h

/-- **Associativity of the cross product at the origin followed by a multiplication.** Let
`μ : R ⊗ R ⟶ R` be associative, `(μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ`, and write `a × b`
for the cross product of local homology at the origin with coefficients in `R` followed by the
map induced by `μ`. Then the map of pairs of the linear equivalence `(E × F) × G ≃ E × (F × G)`
sends `(a × b) × c` to `a × (b × c)`. -/
theorem singularHomologyComplZeroPairCross_mul_assoc {R : ModuleCat.{w} k} (μ : R ⊗ R ⟶ R)
    (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ)
    (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n)
    (hn' : p + qr = n) :
    (singularHomologyComplZeroPairCross E F R R p q pq hpq ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap μ pq) ▷
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomology R r ≫
      singularHomologyComplZeroPairCross (E × F) G R R pq r n hn ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ((E × F) × G)))).singularHomologyCoefficientMap
          μ n ≫
          TopPair.singularHomologyMap (ContinuousLinearEquiv.prodAssoc ℝ E F G).complZeroPairIso.hom
            R n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology R p ◁
          (singularHomologyComplZeroPairCross F G R R q r qr hqr ≫
            (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (F × G)))).singularHomologyCoefficientMap
              μ qr) ≫
        singularHomologyComplZeroPairCross E (F × G) R R p qr n hn' ≫
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × (F × G))))).singularHomologyCoefficientMap
            μ n := by
  -- The associativity of the cross product of local homology at the origins.
  have h := SymplecticGeometry.localHomologyMulCrossAt_assoc μ hμ (0 : E) (0 : F) (0 : G)
    p q r pq qr n hpq hqr hn hn'
  simp only [
    SymplecticGeometry.localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    localHomologyMap_def,
    TopPair.prodComplSingletonIso_hom] at h
  simp only [singularHomologyComplZeroPairCross_def, ← Category.assoc,
    ← TopCat.singularHomologyCrossRelPair_def, TopPair.singularHomologyMapIso_hom]
  simp only [complZeroProdPairIso_hom_eq_ofSubsetMap, ContinuousLinearEquiv.complZeroPairIso_hom,
    Category.assoc]
  exact h

/-- **Graded commutativity of the cross product at the origin followed by a multiplication.** Let
`μ : R ⊗ R ⟶ R` be commutative, `(β_ R R).hom ≫ μ = μ`, and write `a × b` for the cross product
of local homology at the origin with coefficients in `R` followed by the map induced by `μ`. Then
for `a ∈ H_p(E, E ∖ 0; R)` and `b ∈ H_q(F, F ∖ 0; R)`, the map of pairs of the linear equivalence
`E × F ≃ F × E` sends `a × b` to `(-1)^(p q) • b × a`. -/
theorem singularHomologyComplZeroPairCross_mul_comm {R : ModuleCat.{w} k} (μ : R ⊗ R ⟶ R)
    (hμ : (β_ R R).hom ≫ μ = μ) (p q n : ℕ) (h : p + q = n) (h' : q + p = n) :
    singularHomologyComplZeroPairCross E F R R p q n h ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap μ n ≫
        TopPair.singularHomologyMap (ContinuousLinearEquiv.prodComm ℝ E F).complZeroPairIso.hom
          R n =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫ singularHomologyComplZeroPairCross F E R R q p n h' ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (F × E)))).singularHomologyCoefficientMap
          μ n) := by
  -- The graded commutativity of the cross product of local homology at the origins.
  -- Term mode: `rw [localHomologyMap_def]` finds no instance of its left side in this law, which
  -- is type-correct only up to unfolding; `congrArg` checks the equation up to unfolding.
  have hc := (congrArg (_ ≫ ·) (localHomologyMap_def _ _ _ _)).symm.trans
    (SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap μ hμ
      (0 : E) (0 : F) p q n h)
  simp only [
    SymplecticGeometry.localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    TopPair.prodComplSingletonIso_hom, Category.assoc] at hc
  simp only [singularHomologyComplZeroPairCross_def, ← Category.assoc,
    ← TopCat.singularHomologyCrossRelPair_def, TopPair.singularHomologyMapIso_hom]
  simp only [complZeroProdPairIso_hom_eq_ofSubsetMap, ContinuousLinearEquiv.complZeroPairIso_hom,
    Category.assoc]
  exact hc

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ F'] [FiniteDimensional ℝ G]

variable (k) in
/-- The coefficient in `k` of the cross product of the generators of local homology selected by
orientations `ωE` of `E` and `ωF` of `F`, read through the isomorphism selected by an orientation
`Ω` of `E × F`. -/
private def crossCoeff {m n N : ℕ} (h : m + n = N)
    (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m)
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n)
    (Ω : Orientation ℝ (E × F) (Fin N)) (hEF : finrank ℝ (E × F) = N) : k :=
  (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) Ω hEF).hom
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom N
      (singularHomologyComplZeroPairCross E F (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
        m n N h
        ((Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE hE).inv 1 ⊗ₜ
          (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF hF).inv 1)))

/-- The coefficient does not change when the orientations are reindexed along equalities of the
degrees. -/
private theorem crossCoeff_reindex {m n N m' n' N' : ℕ} (h : m + n = N) (h' : m' + n' = N')
    (hm : m = m') (hn : n = n') (hN : N = N')
    (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m) (hE' : finrank ℝ E = m')
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n) (hF' : finrank ℝ F = n')
    (Ω : Orientation ℝ (E × F) (Fin N)) (hEF : finrank ℝ (E × F) = N)
    (hEF' : finrank ℝ (E × F) = N') :
    crossCoeff k h' (Orientation.reindex ℝ E (finCongr hm) ωE) hE'
        (Orientation.reindex ℝ F (finCongr hn) ωF) hF'
        (Orientation.reindex ℝ (E × F) (finCongr hN) Ω) hEF' =
      crossCoeff k h ωE hE ωF hF Ω hEF := by
  subst hm hn hN
  simp [finCongr_refl, Orientation.reindex_refl]

/-- The coefficient does not change when the orientations are carried along continuous linear
equivalences `f`, `g` and `f × g`. -/
private theorem crossCoeff_map (f : E ≃L[ℝ] E') (g : F ≃L[ℝ] F') {m n N : ℕ} (h : m + n = N)
    (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m) (hE' : finrank ℝ E' = m)
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n) (hF' : finrank ℝ F' = n)
    (Ω : Orientation ℝ (E × F) (Fin N)) (hEF : finrank ℝ (E × F) = N)
    (hEF' : finrank ℝ (E' × F') = N) :
    crossCoeff k h (ωE.map _ f.toLinearEquiv) hE' (ωF.map _ g.toLinearEquiv) hF'
        (Ω.map _ (f.prodCongr g).toLinearEquiv) hEF' =
      crossCoeff k h ωE hE ωF hF Ω hEF := by
  have key : (TopPair.singularHomologyMap f.complZeroPairIso.hom (𝟙_ (ModuleCat.{w} k)) m ⊗ₘ
        TopPair.singularHomologyMap g.complZeroPairIso.hom (𝟙_ (ModuleCat.{w} k)) n) ≫
        singularHomologyComplZeroPairCross E' F' (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          m n N h ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E' × F')))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom N ≫
        (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k))
          (Ω.map _ (f.prodCongr g).toLinearEquiv) hEF').hom =
      singularHomologyComplZeroPairCross E F (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          m n N h ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom N ≫
        (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) Ω hEF).hom := by
    rw [singularHomologyComplZeroPairCross_naturality_assoc,
      TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom]
  rw [crossCoeff, crossCoeff,
    ← Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom _ f ωE hE hE',
    ← Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom _ g ωF hF hF']
  simpa using ConcreteCategory.congr_hom key
    ((Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE hE).inv 1 ⊗ₜ
      (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF hF).inv 1)

/-- The cross product of the generators selected by `ωE` and `ωF`, with the coefficients
multiplied, is `crossCoeff` times the generator selected by `Ω`. -/
private theorem singularHomologyCoefficientMap_cross_eq_crossCoeff_smul {m n N : ℕ}
    (h : m + n = N) (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m)
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n)
    (Ω : Orientation ℝ (E × F) (Fin N)) (hEF : finrank ℝ (E × F) = N) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom N
        (singularHomologyComplZeroPairCross E F (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          m n N h
          ((Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE hE).inv 1 ⊗ₜ
            (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF hF).inv 1)) =
      crossCoeff k h ωE hE ωF hF Ω hEF •
        (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) Ω hEF).inv 1 := by
  rw [← map_smul, smul_eq_mul, mul_one, crossCoeff, Iso.hom_inv_id_apply]

/-- The coefficients of the cross product are associative: the coefficient of `(u_E × u_F) × u_G`
in the generator selected by `Ω` is that of `u_E × (u_F × u_G)` in the generator selected by the
image of `Ω` under `(E × F) × G ≃ E × (F × G)`, where `u_E`, `u_F`, `u_G` are the generators
selected by `ωE`, `ωF`, `ωG`, and the inner products are read through `ΩEF` and `ΩFG`. -/
private theorem crossCoeff_mul_crossCoeff {m n r mn nr N : ℕ} (hmn : m + n = mn)
    (hnr : n + r = nr) (hN : mn + r = N) (hN' : m + nr = N)
    (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m)
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n)
    (ωG : Orientation ℝ G (Fin r)) (hG : finrank ℝ G = r)
    (ΩEF : Orientation ℝ (E × F) (Fin mn)) (hEF : finrank ℝ (E × F) = mn)
    (ΩFG : Orientation ℝ (F × G) (Fin nr)) (hFG : finrank ℝ (F × G) = nr)
    (Ω : Orientation ℝ ((E × F) × G) (Fin N)) (hΩ : finrank ℝ ((E × F) × G) = N)
    (hΩ' : finrank ℝ (E × (F × G)) = N) :
    crossCoeff k hmn ωE hE ωF hF ΩEF hEF * crossCoeff k hN ΩEF hEF ωG hG Ω hΩ =
      crossCoeff k hnr ωF hF ωG hG ΩFG hFG *
        crossCoeff k hN' ωE hE ΩFG hFG
          (Ω.map _ (ContinuousLinearEquiv.prodAssoc ℝ E F G).toLinearEquiv) hΩ' := by
  have key := ConcreteCategory.congr_hom
    (singularHomologyComplZeroPairCross_mul_assoc (E := E) (F := F) (G := G)
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      (by rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc])
      m n r mn nr N hmn hnr hN hN')
    (((Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE hE).inv 1 ⊗ₜ
      (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF hF).inv 1) ⊗ₜ
      (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωG hG).inv 1)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    ConcreteCategory.comp_apply] at key
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    singularHomologyCoefficientMap_cross_eq_crossCoeff_smul hmn ωE hE ωF hF ΩEF hEF,
    singularHomologyCoefficientMap_cross_eq_crossCoeff_smul hnr ωF hF ωG hG ΩFG hFG,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] at key
  simp only [map_smul] at key
  have hmap := ConcreteCategory.congr_hom
    (Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom
      (𝟙_ (ModuleCat.{w} k)) (ContinuousLinearEquiv.prodAssoc ℝ E F G) Ω hΩ hΩ')
  have h := congrArg (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k))
    (Ω.map _ (ContinuousLinearEquiv.prodAssoc ℝ E F G).toLinearEquiv) hΩ').hom key
  rw [map_smul, map_smul] at h
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap] at h
  simpa only [crossCoeff, smul_eq_mul] using h

/-- The coefficients of the cross product are graded commutative: the coefficient of `u_E × u_F`
in the generator selected by `Ω` is `(-1)^(m n)` times that of `u_F × u_E` in the generator
selected by the image of `Ω` under `E × F ≃ F × E`, where `u_E` and `u_F` are the generators
selected by `ωE` and `ωF`. -/
private theorem crossCoeff_comm {m n N : ℕ} (h : m + n = N) (h' : n + m = N)
    (ωE : Orientation ℝ E (Fin m)) (hE : finrank ℝ E = m)
    (ωF : Orientation ℝ F (Fin n)) (hF : finrank ℝ F = n)
    (Ω : Orientation ℝ (E × F) (Fin N)) (hEF : finrank ℝ (E × F) = N)
    (hFE : finrank ℝ (F × E) = N) :
    crossCoeff k h ωE hE ωF hF Ω hEF =
      (((-1 : kˣ) ^ (m * n) : kˣ) : k) * crossCoeff k h' ωF hF ωE hE
        (Ω.map _ (ContinuousLinearEquiv.prodComm ℝ E F).toLinearEquiv) hFE := by
  have key := ConcreteCategory.congr_hom
    (singularHomologyComplZeroPairCross_mul_comm (E := E) (F := F)
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom (by rw [braiding_leftUnitor, unitors_equal]) m n N h h')
    ((Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE hE).inv 1 ⊗ₜ
      (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF hF).inv 1)
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.smul_apply,
    LinearMap.comp_apply] at key
  rw [singularHomologyCoefficientMap_cross_eq_crossCoeff_smul h ωE hE ωF hF Ω hEF, map_smul,
    ModuleCat.MonoidalCategory.braiding_hom_apply,
    singularHomologyCoefficientMap_cross_eq_crossCoeff_smul h' ωF hF ωE hE
      (Ω.map _ (ContinuousLinearEquiv.prodComm ℝ E F).toLinearEquiv) hFE] at key
  have hmap := ConcreteCategory.congr_hom
    (Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom
      (𝟙_ (ModuleCat.{w} k)) (ContinuousLinearEquiv.prodComm ℝ E F) Ω hEF hFE)
  have hk := congrArg (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k))
    (Ω.map _ (ContinuousLinearEquiv.prodComm ℝ E F).toLinearEquiv) hFE).hom key
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [map_smul, map_zsmul, map_smul, hmap, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at hk
  simp only [smul_eq_mul, mul_one, zsmul_eq_mul] at hk
  push_cast at hk ⊢
  exact hk

variable (k E F) in
/-- The cross identification sends the product of the generators selected by `ωE` and `ωF` to
the coefficient `crossCoeff` times the generator selected by `Ω`. -/
private theorem baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one
    (ωE : Orientation ℝ E (Fin (finrank ℝ E))) (ωF : Orientation ℝ F (Fin (finrank ℝ F)))
    (Ω : Orientation ℝ (E × F) (Fin (finrank ℝ (E × F)))) :
    baseChangeOrientationModuleCrossEquiv k E F
        ((Orientation.baseChangeOrientationModuleEquiv k ωE).symm 1 ⊗ₜ
          (Orientation.baseChangeOrientationModuleEquiv k ωF).symm 1) =
      crossCoeff k finrank_prod.symm ωE rfl ωF rfl Ω rfl •
        (Orientation.baseChangeOrientationModuleEquiv k Ω).symm 1 := by
  apply (baseChangeOrientationModuleLocalHomologyEquiv k (E × F)).injective
  rw [baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul,
    map_smul,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    ← map_smul, smul_eq_mul, mul_one, crossCoeff, Iso.hom_inv_id_apply]

variable (k) in
/-- **Naturality of the cross identification of orientation lines in linear equivalences.** For
linear equivalences `f : E ≃ₗ[ℝ] E'` and `g : F ≃ₗ[ℝ] F'` of finite-dimensional real normed spaces,
the identification `(k ⊗ o_E') ⊗ (k ⊗ o_F') ≃ k ⊗ o_(E' × F')` induced by the cross product sends
`f_* x ⊗ g_* y` to the image under `(f × g)_*` of the element that the identification for `E` and
`F` assigns to `x ⊗ y`. Here `f_*` is the scalar extension to `k` of the identification
`o_E ≃ o_E'` along `f`. Every dimension is allowed, zero included. -/
theorem baseChangeOrientationModuleCrossEquiv_tmul_baseChange_orientationModuleEquiv
    (f : E ≃ₗ[ℝ] E') (g : F ≃ₗ[ℝ] F') (x : k ⊗[ℤ] orientationModule E)
    (y : k ⊗[ℤ] orientationModule F) :
    baseChangeOrientationModuleCrossEquiv k E' F'
        (f.orientationModuleEquiv.baseChange ℤ k _ _ x ⊗ₜ
          g.orientationModuleEquiv.baseChange ℤ k _ _ y) =
      (f.prodCongr g).orientationModuleEquiv.baseChange ℤ k _ _
        (baseChangeOrientationModuleCrossEquiv k E F (x ⊗ₜ y)) := by
  set ωE := (Module.finBasis ℝ E).orientation
  set ωF := (Module.finBasis ℝ F).orientation
  set Ω := (Module.finBasis ℝ (E × F)).orientation
  rw [← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωE) x,
    ← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωF) y]
  simp only [TensorProduct.smul_tmul_smul, map_smul]
  congr 1
  rw [LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E' F' _ _
      ((f.prodCongr g).mapOrientation Ω),
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E F ωE ωF Ω, map_smul,
    LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm]
  congr 1
  -- The coefficients agree: after reindexing the orientations, by `crossCoeff_map`.
  have hc := crossCoeff_map (k := k) f.toContinuousLinearEquiv g.toContinuousLinearEquiv
    finrank_prod.symm ωE rfl f.finrank_eq.symm ωF rfl g.finrank_eq.symm Ω rfl
    ((f.prodCongr g).finrank_eq.symm)
  have hP : (f.toContinuousLinearEquiv.prodCongr g.toContinuousLinearEquiv).toLinearEquiv =
      f.prodCongr g := by
    ext <;> simp
  rw [hP, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv] at hc
  rw [← hc, LinearEquiv.mapOrientation_apply, LinearEquiv.mapOrientation_apply,
    LinearEquiv.mapOrientation_apply]
  exact crossCoeff_reindex (k := k) _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable (k) in
/-- **Naturality of the cross identification of orientation lines**, as linear equivalences: the
tensor product of the identifications along `f : E ≃ₗ[ℝ] E'` and `g : F ≃ₗ[ℝ] F'`, followed by the
cross identification for `E'` and `F'`, is the cross identification for `E` and `F` followed by
the identification along `f × g`. -/
theorem congr_trans_baseChangeOrientationModuleCrossEquiv (f : E ≃ₗ[ℝ] E') (g : F ≃ₗ[ℝ] F') :
    (TensorProduct.congr (f.orientationModuleEquiv.baseChange ℤ k _ _)
        (g.orientationModuleEquiv.baseChange ℤ k _ _)).trans
        (baseChangeOrientationModuleCrossEquiv k E' F') =
      (baseChangeOrientationModuleCrossEquiv k E F).trans
        ((f.prodCongr g).orientationModuleEquiv.baseChange ℤ k _ _) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ ?_)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    baseChangeOrientationModuleCrossEquiv_tmul_baseChange_orientationModuleEquiv]

variable (k) in
/-- **Associativity of the cross identification of orientation lines.** For finite-dimensional
real normed spaces `E`, `F` and `G`, identifying `((k ⊗ o_E) ⊗ (k ⊗ o_F)) ⊗ (k ⊗ o_G)` with
`k ⊗ o_(E × (F × G))` through `(E × F) × G`, followed by the identification along
`(E × F) × G ≃ E × (F × G)`, gives the same element as identifying through `F × G` after
reassociating the tensor product: `a_*((x × y) × z) = x × (y × z)`, where `a_*` is the scalar
extension to `k` of the identification `o_((E × F) × G) ≃ o_(E × (F × G))`. Every dimension is
allowed, zero included. -/
theorem baseChangeOrientationModuleCrossEquiv_tmul_assoc
    (x : k ⊗[ℤ] orientationModule E) (y : k ⊗[ℤ] orientationModule F)
    (z : k ⊗[ℤ] orientationModule G) :
    (LinearEquiv.prodAssoc ℝ E F G).orientationModuleEquiv.baseChange ℤ k _ _
        (baseChangeOrientationModuleCrossEquiv k (E × F) G
          (baseChangeOrientationModuleCrossEquiv k E F (x ⊗ₜ y) ⊗ₜ z)) =
      baseChangeOrientationModuleCrossEquiv k E (F × G)
        (x ⊗ₜ baseChangeOrientationModuleCrossEquiv k F G (y ⊗ₜ z)) := by
  set ωE := (Module.finBasis ℝ E).orientation
  set ωF := (Module.finBasis ℝ F).orientation
  set ωG := (Module.finBasis ℝ G).orientation
  set ΩEF := (Module.finBasis ℝ (E × F)).orientation
  set ΩFG := (Module.finBasis ℝ (F × G)).orientation
  set Ω := (Module.finBasis ℝ ((E × F) × G)).orientation
  rw [← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωE) x,
    ← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωF) y,
    ← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωG) z]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_smul, baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E F ωE ωF ΩEF,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k F G ωF ωG ΩFG,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k (E × F) G ΩEF ωG Ω,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E (F × G) ωE ΩFG
      ((LinearEquiv.prodAssoc ℝ E F G).mapOrientation Ω),
    LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    smul_smul]
  congr 1
  -- The coefficients agree by `crossCoeff_mul_crossCoeff`, after reindexing the orientation of
  -- `E × (F × G)`.
  have hN' : finrank ℝ E + finrank ℝ (F × G) = finrank ℝ ((E × F) × G) := by
    simp only [finrank_prod]
    omega
  have hΩ' := (LinearEquiv.prodAssoc ℝ E F G).finrank_eq.symm
  have hc := crossCoeff_mul_crossCoeff (k := k) finrank_prod.symm finrank_prod.symm
    finrank_prod.symm hN' ωE rfl ωF rfl ωG rfl ΩEF rfl ΩFG rfl Ω rfl hΩ'
  have hr := crossCoeff_reindex (k := k) hN' finrank_prod.symm rfl rfl
    (LinearEquiv.prodAssoc ℝ E F G).finrank_eq ωE rfl rfl ΩFG rfl rfl
    (Ω.map _ (LinearEquiv.prodAssoc ℝ E F G)) hΩ' rfl
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hr
  rw [← LinearEquiv.mapOrientation_apply] at hr
  rw [ContinuousLinearEquiv.prodAssoc_toLinearEquiv] at hc
  rw [hr]
  linear_combination
    (Orientation.baseChangeOrientationModuleEquiv k ωG z *
      Orientation.baseChangeOrientationModuleEquiv k ωF y *
        Orientation.baseChangeOrientationModuleEquiv k ωE x) * hc

variable (k) in
/-- **Associativity of the cross identification of orientation lines**, as linear equivalences:
the identification of `((k ⊗ o_E) ⊗ (k ⊗ o_F)) ⊗ (k ⊗ o_G)` with `k ⊗ o_(E × (F × G))` through
`(E × F) × G`, followed by the identification along `(E × F) × G ≃ E × (F × G)`, is the
associator of the tensor product followed by the identification through `F × G`. -/
theorem baseChangeOrientationModuleCrossEquiv_assoc :
    (((baseChangeOrientationModuleCrossEquiv k E F).rTensor
        (k ⊗[ℤ] orientationModule G)).trans
        (baseChangeOrientationModuleCrossEquiv k (E × F) G)).trans
        ((LinearEquiv.prodAssoc ℝ E F G).orientationModuleEquiv.baseChange ℤ k _ _) =
      (TensorProduct.assoc k _ _ _).trans
        (((baseChangeOrientationModuleCrossEquiv k F G).lTensor
          (k ⊗[ℤ] orientationModule E)).trans
          (baseChangeOrientationModuleCrossEquiv k E (F × G))) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z ↦ ?_)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    LinearEquiv.lTensor_tmul, TensorProduct.assoc_tmul,
    baseChangeOrientationModuleCrossEquiv_tmul_assoc]


variable (k) in
/-- **Naturality of the inverse of the cross identification of orientation lines**: for linear
equivalences `f : E ≃ₗ[ℝ] E'` and `g : F ≃ₗ[ℝ] F'`, splitting `k ⊗ o_(E × F)` by the inverse of the
cross identification and then applying the scalar extensions of the identifications along `f`
and `g` to the two factors is the identification along `f × g` followed by the inverse of the
cross identification for `E'` and `F'`. -/
theorem baseChangeOrientationModuleCrossEquiv_symm_trans_congr (f : E ≃ₗ[ℝ] E')
    (g : F ≃ₗ[ℝ] F') :
    (baseChangeOrientationModuleCrossEquiv k E F).symm ≪≫ₗ
        TensorProduct.congr (f.orientationModuleEquiv.baseChange ℤ k _ _)
          (g.orientationModuleEquiv.baseChange ℤ k _ _) =
      (f.prodCongr g).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k E' F').symm := by
  ext x
  have h := LinearEquiv.congr_fun (congr_trans_baseChangeOrientationModuleCrossEquiv k f g)
    ((baseChangeOrientationModuleCrossEquiv k E F).symm x)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply, h]

variable (k) in
/-- The inverse of the cross identification of orientation lines is natural in a linear
equivalence `f : E ≃ₗ[ℝ] E'` of the first factor: applying the identification along `f` to the
first factor after splitting is splitting after the identification along `f × id_F`. -/
theorem baseChangeOrientationModuleCrossEquiv_symm_trans_rTensor (f : E ≃ₗ[ℝ] E') :
    (baseChangeOrientationModuleCrossEquiv k E F).symm ≪≫ₗ
        (f.orientationModuleEquiv.baseChange ℤ k _ _).rTensor _ =
      (f.prodCongr (LinearEquiv.refl ℝ F)).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k E' F).symm := by
  rw [← baseChangeOrientationModuleCrossEquiv_symm_trans_congr,
    LinearEquiv.orientationModuleEquiv_refl, ← LinearEquiv.one_eq_refl,
    LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl, ← LinearEquiv.rTensor_trans_lTensor,
    LinearEquiv.lTensor_refl, LinearEquiv.trans_refl]

variable (k) in
/-- The inverse of the cross identification of orientation lines is natural in a linear
equivalence `g : F ≃ₗ[ℝ] F'` of the second factor: applying the identification along `g` to the
second factor after splitting is splitting after the identification along `id_E × g`. -/
theorem baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor (g : F ≃ₗ[ℝ] F') :
    (baseChangeOrientationModuleCrossEquiv k E F).symm ≪≫ₗ
        (g.orientationModuleEquiv.baseChange ℤ k _ _).lTensor _ =
      ((LinearEquiv.refl ℝ E).prodCongr g).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k E F').symm := by
  rw [← baseChangeOrientationModuleCrossEquiv_symm_trans_congr,
    LinearEquiv.orientationModuleEquiv_refl, ← LinearEquiv.one_eq_refl,
    LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl, ← LinearEquiv.rTensor_trans_lTensor,
    LinearEquiv.rTensor_refl, LinearEquiv.refl_trans]

variable (k) in
/-- **Associativity of the inverse of the cross identification of orientation lines**: splitting
`k ⊗ o_((E × F) × G)` through `E × F` into three factors and reassociating the tensor product
agrees with identifying along `(E × F) × G ≃ E × (F × G)` and splitting through `F × G`. -/
theorem baseChangeOrientationModuleCrossEquiv_symm_assoc :
    (baseChangeOrientationModuleCrossEquiv k (E × F) G).symm ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k E F).symm.rTensor _ ≪≫ₗ
        TensorProduct.assoc k _ _ _ =
      (LinearEquiv.prodAssoc ℝ E F G).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k E (F × G)).symm ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k F G).symm.lTensor _ := by
  ext x
  have h := LinearEquiv.congr_fun (congrArg LinearEquiv.symm
    (baseChangeOrientationModuleCrossEquiv_assoc k (E := E) (F := F) (G := G)))
    ((LinearEquiv.prodAssoc ℝ E F G).orientationModuleEquiv.baseChange ℤ k _ _ x)
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_rTensor, LinearEquiv.symm_lTensor] at h
  simp only [LinearEquiv.trans_apply, h, LinearEquiv.apply_symm_apply]

variable (k) in
/-- **Graded commutativity of the cross identification of orientation lines.** For
finite-dimensional real normed spaces `E` and `F`, the scalar extension to `k` of the
identification `o_(E × F) ≃ o_(F × E)` along the exchange `E × F ≃ F × E` sends the element that
the cross identification assigns to `x ⊗ y` to `(-1)^(dim E · dim F)` times the element that it
assigns to `y ⊗ x`. Every dimension is allowed, zero included. -/
theorem baseChangeOrientationModuleCrossEquiv_tmul_comm (x : k ⊗[ℤ] orientationModule E)
    (y : k ⊗[ℤ] orientationModule F) :
    (LinearEquiv.prodComm ℝ E F).orientationModuleEquiv.baseChange ℤ k _ _
        (baseChangeOrientationModuleCrossEquiv k E F (x ⊗ₜ y)) =
      ((-1 : kˣ) ^ (finrank ℝ E * finrank ℝ F)) •
        baseChangeOrientationModuleCrossEquiv k F E (y ⊗ₜ x) := by
  set ωE := (Module.finBasis ℝ E).orientation
  set ωF := (Module.finBasis ℝ F).orientation
  set Ω := (Module.finBasis ℝ (E × F)).orientation
  rw [← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωE) x,
    ← LinearEquiv.apply_smul_symm_one (Orientation.baseChangeOrientationModuleEquiv k ωF) y]
  simp only [TensorProduct.smul_tmul_smul, map_smul,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E F ωE ωF Ω,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k F E ωF ωE
      ((LinearEquiv.prodComm ℝ E F).mapOrientation Ω),
    LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    Units.smul_def, smul_smul]
  congr 1
  -- The coefficients agree by `crossCoeff_comm`, after reindexing the orientation of `F × E`.
  have h' : finrank ℝ F + finrank ℝ E = finrank ℝ (E × F) := by
    rw [finrank_prod, add_comm]
  have hFE := (LinearEquiv.prodComm ℝ E F).finrank_eq.symm
  have hc := crossCoeff_comm (k := k) finrank_prod.symm h' ωE rfl ωF rfl Ω rfl hFE
  have hr := crossCoeff_reindex (k := k) h' finrank_prod.symm rfl rfl
    (LinearEquiv.prodComm ℝ E F).finrank_eq ωF rfl rfl ωE rfl rfl
    (Ω.map _ (LinearEquiv.prodComm ℝ E F)) hFE rfl
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hr
  rw [← LinearEquiv.mapOrientation_apply] at hr
  rw [ContinuousLinearEquiv.prodComm_toLinearEquiv] at hc
  rw [hr, hc]
  ring

variable (k) in
/-- **Graded commutativity of the cross identification of orientation lines**, as linear
equivalences: the cross identification for `E` and `F` followed by the identification along
`E × F ≃ F × E` is the exchange of the tensor factors, followed by the cross identification for
`F` and `E` and by multiplication with `(-1)^(dim E · dim F)`. -/
theorem baseChangeOrientationModuleCrossEquiv_comm :
    baseChangeOrientationModuleCrossEquiv k E F ≪≫ₗ
        (LinearEquiv.prodComm ℝ E F).orientationModuleEquiv.baseChange ℤ k _ _ =
      TensorProduct.comm k _ _ ≪≫ₗ baseChangeOrientationModuleCrossEquiv k F E ≪≫ₗ
        LinearEquiv.smulOfUnit ((-1 : kˣ) ^ (finrank ℝ E * finrank ℝ F)) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ ?_)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    LinearEquiv.smulOfUnit_apply, baseChangeOrientationModuleCrossEquiv_tmul_comm, Units.smul_def]

variable (k) in
/-- **Graded commutativity of the inverse of the cross identification of orientation lines**:
splitting `k ⊗ o_(E × F)` into two factors, exchanging them and multiplying with
`(-1)^(dim E · dim F)` agrees with identifying along `E × F ≃ F × E` and splitting through
`F × E`. -/
theorem baseChangeOrientationModuleCrossEquiv_symm_comm :
    (baseChangeOrientationModuleCrossEquiv k E F).symm ≪≫ₗ TensorProduct.comm k _ _ ≪≫ₗ
        LinearEquiv.smulOfUnit ((-1 : kˣ) ^ (finrank ℝ E * finrank ℝ F)) =
      (LinearEquiv.prodComm ℝ E F).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k F E).symm := by
  ext x
  have h := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_comm k (E := E) (F := F))
    ((baseChangeOrientationModuleCrossEquiv k E F).symm x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.smulOfUnit_apply] at h ⊢
  rw [h, map_smul, LinearEquiv.symm_apply_apply]

variable (k E F) in
/-- **The cross identification of orientation lines as an isomorphism of `k`-modules out of the
monoidal product**: `TauCeti.baseChangeOrientationModuleCrossEquiv k E F`, read as an isomorphism
`(k ⊗ o_E) ⊗ (k ⊗ o_F) ≅ k ⊗ o_(E × F)` in `ModuleCat k` whose source is the monoidal product of
the two factors. Its precomposition `MonoidalClosed.pre` therefore lands in `ihom` of that
monoidal product, where the currying of internal homs starts. -/
def baseChangeOrientationModuleCrossIso :
    ModuleCat.of k (k ⊗[ℤ] orientationModule E) ⊗ ModuleCat.of k (k ⊗[ℤ] orientationModule F) ≅
      ModuleCat.of k (k ⊗[ℤ] orientationModule (E × F)) :=
  (baseChangeOrientationModuleCrossEquiv k E F).toModuleIsoOfTensor

variable (k E F) in
/-- The forward map of `baseChangeOrientationModuleCrossIso` is the cross identification
`TauCeti.baseChangeOrientationModuleCrossEquiv`. -/
@[simp]
theorem baseChangeOrientationModuleCrossIso_hom_hom :
    (baseChangeOrientationModuleCrossIso k E F).hom.hom =
      (baseChangeOrientationModuleCrossEquiv k E F).toLinearMap :=
  LinearEquiv.toModuleIsoOfTensor_hom_hom _

variable (k E F) in
/-- The inverse map of `baseChangeOrientationModuleCrossIso` is the inverse of the cross
identification `TauCeti.baseChangeOrientationModuleCrossEquiv`. -/
@[simp]
theorem baseChangeOrientationModuleCrossIso_inv_hom :
    (baseChangeOrientationModuleCrossIso k E F).inv.hom =
      (baseChangeOrientationModuleCrossEquiv k E F).symm.toLinearMap :=
  LinearEquiv.toModuleIsoOfTensor_inv_hom _

end TauCeti

end
