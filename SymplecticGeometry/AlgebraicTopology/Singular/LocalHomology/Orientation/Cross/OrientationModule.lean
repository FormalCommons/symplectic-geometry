/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear

/-!
# Naturality of the cross identification of orientation lines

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

## Main results

* `TauCeti.singularHomologyComplZeroPairCross_naturality`: naturality of the cross product of
  local homology at the origin in continuous linear equivalences.
* `TauCeti.baseChangeOrientationModuleCrossEquiv_tmul_baseChange_orientationModuleEquiv`,
  `TauCeti.congr_trans_baseChangeOrientationModuleCrossEquiv`: naturality of the cross
  identification of orientation lines in linear equivalences.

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
    TopPair.Hom.fst (complZeroProdPairIso E F).hom z = (z.1, z.2) := by
  -- `complZeroProdPairIso` is `TopPair.ofSubsetIso` of the identity homeomorphism of `E × F`, and
  -- the cartesian product of `TopCat` is `E × F`, on which the identity sends `z` to `(z.1, z.2)`.
  exact (congrArg (fun φ ↦ TopPair.Hom.fst φ z) (TopPair.ofSubsetIso_hom
    (X := TopCat.of E ⊗ TopCat.of F) (Y := TopCat.of (E × F)) (Homeomorph.refl (E × F)) _)).trans
      (TopPair.ofSubsetMap_fst_apply _ _ z)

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ F']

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
  -- Every element of `k ⊗ o_G` is a multiple of the generator selected by an orientation `ω`.
  have hgen {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (ω : Orientation ℝ G (Fin (finrank ℝ G))) (z : k ⊗[ℤ] orientationModule G) :
      z = Orientation.baseChangeOrientationModuleEquiv k ω z •
        (Orientation.baseChangeOrientationModuleEquiv k ω).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  -- A linear equivalence carries the generator selected by `ω` to the one selected by `f_* ω`.
  have hmap {G G' : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] (e : G ≃ₗ[ℝ] G')
      (ω : Orientation ℝ G (Fin (finrank ℝ G))) :
      e.orientationModuleEquiv.baseChange ℤ k _ _
          ((Orientation.baseChangeOrientationModuleEquiv k ω).symm 1) =
        (Orientation.baseChangeOrientationModuleEquiv k (e.mapOrientation ω)).symm 1 := by
    rw [LinearEquiv.eq_symm_apply,
      LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv,
      LinearEquiv.apply_symm_apply]
  rw [hgen ωE x, hgen ωF y]
  simp only [TensorProduct.smul_tmul_smul, map_smul]
  congr 1
  rw [hmap, hmap,
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E' F' _ _
      ((f.prodCongr g).mapOrientation Ω),
    baseChangeOrientationModuleCrossEquiv_symm_one_tmul_symm_one k E F ωE ωF Ω, map_smul, hmap]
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

end TauCeti

end
