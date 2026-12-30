/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.Topology.Homeomorph.Action

/-!
# Local homology isomorphisms of orientations and linear equivalences

For a finite-dimensional real normed space `F` of dimension `d` and an orientation `ω` of `F`, Tau
Ceti's `Orientation.localHomologyIso` is the isomorphism `H_d(F, F ∖ 0; R) ≅ R` selected by `ω`,
for any coefficient object `R`. This file shows that these isomorphisms are natural in continuous
linear equivalences: for `f : F ≃L[ℝ] G`, the map of pairs `(F, F ∖ 0) ⟶ (G, G ∖ 0)` induced by `f`
carries the isomorphism selected by `ω` to the one selected by `f_* ω`
(`Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom`,
`Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom`). Every dimension is
allowed, zero included.

In positive dimension the proof is that of Tau Ceti's `Orientation.localOrientation_map`, which
states the same for the coefficients `ULift ℤ`, here for all coefficients. In dimension zero both
isomorphisms send the class of the origin to `1`
(`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass`), and
maps of pairs preserve point classes (`TauCeti.localHomologyPointClass_map`).

With integral coefficients, the local orientation selected by `ω` generates the local homology:
every class is an integer multiple of it, the integer being read off by the oriented local
homology isomorphism of the identity chart (`Orientation.eq_zsmul_localOrientation`).

## Main results

* `Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom`: naturality of the
  local homology isomorphisms selected by orientations, in every dimension.
* `Orientation.singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom`: the same
  naturality, stated with the forward isomorphisms.
* `Orientation.localHomologyIso_inv_comp_eqToHom`: a change of degree of these isomorphisms is a
  reindexing of the orientation.
* `Orientation.eq_zsmul_localOrientation`: in an inner product space, an integral class of
  `Hₙ₊₁(X, X ∖ {0})` is its image under the oriented local homology isomorphism of the identity
  chart times the local orientation selected by the orientation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Module TauCeti

universe w

namespace Orientation

variable {C : Type*} [Category C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)
  {F G : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Naturality of the local homology isomorphisms selected by orientations.** For a continuous
linear equivalence `f : F ≃L[ℝ] G` and an orientation `ω` of `F`, the inverse of the isomorphism
`H_d(F, F ∖ 0; R) ≅ R` selected by `ω`, followed by the map of pairs induced by `f`, is the inverse
of the isomorphism `H_d(G, G ∖ 0; R) ≅ R` selected by `f_* ω`. This holds in every dimension `d`,
zero included. -/
theorem localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom (f : F ≃L[ℝ] G) {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) (hG : finrank ℝ G = d) :
    (localHomologyIso R ω hF).inv ≫ TopPair.singularHomologyMap f.complZeroPairIso.hom R d =
      (localHomologyIso R (ω.map _ f.toLinearEquiv) hG).inv := by
  match d, ω, hF, hG with
  | 0, ω, hF, hG =>
    have hpos : ∀ ω' : Orientation ℝ F (Fin 0), ω' = positiveOrientation →
        (localHomologyIso R ω' hF).inv ≫
            TopPair.singularHomologyMap f.complZeroPairIso.hom R 0 =
          (localHomologyIso R (ω'.map _ f.toLinearEquiv) hG).inv := by
      rintro _ rfl
      rw [map_positiveOrientation_of_isEmpty, localHomologyIso_positiveOrientation,
        localHomologyIso_positiveOrientation,
        singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
        singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
        ContinuousLinearEquiv.complZeroPairIso_hom]
      -- typed with `ContinuousMap.ofClass`, so that `rw [localHomologyMap_def]` below matches `h`
      have h : (ContinuousMap.ofClass (f : F →L[ℝ] G)) ⁻¹' {0} ⊆ {0} :=
        f.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero f)
      have := localHomologyPointClass_map R (ContinuousMap.ofClass (f : F →L[ℝ] G)) h 0
      rw [localHomologyMap_def] at this
      convert this using 2
      simp
    rcases ω.eq_or_eq_neg positiveOrientation (by simp [hF]) with rfl | rfl
    · exact hpos _ rfl
    · rw [localHomologyIso_neg_inv, Orientation.map_neg, localHomologyIso_neg_inv,
        Preadditive.neg_comp, hpos _ rfl]
  | n + 1, ω, hF, hG =>
    let L : F ≃L[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))) :=
      ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm)
    have hω : (ω.map _ f.toLinearEquiv).map _ (f.symm.trans L).toLinearEquiv =
        ω.map _ L.toLinearEquiv := by
      have hL : f.toLinearEquiv.trans (f.symm.trans L).toLinearEquiv = L.toLinearEquiv := by
        ext x
        simp
      rw [← Orientation.map_trans, hL]
    rw [localHomologyIso_eq _ _ hG (f.symm.trans L), localHomologyIso_eq _ ω hF L, hω,
      ContinuousLinearEquiv.complZeroPairIso_trans]
    simp only [Iso.trans_inv, TopPair.singularHomologyMapIso_inv, Iso.symm_inv,
      ContinuousLinearEquiv.complZeroPairIso_symm, TopPair.singularHomologyMap_comp,
      Category.assoc]

/-- **Naturality of the local homology isomorphisms selected by orientations**, for the
isomorphisms themselves: the map of pairs induced by a continuous linear equivalence
`f : F ≃L[ℝ] G`, followed by the isomorphism `H_d(G, G ∖ 0; R) ≅ R` selected by `f_* ω`, is the
isomorphism `H_d(F, F ∖ 0; R) ≅ R` selected by `ω`, in every dimension `d`. -/
theorem singularHomologyMap_complZeroPairIso_hom_localHomologyIso_hom (f : F ≃L[ℝ] G) {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) (hG : finrank ℝ G = d) :
    TopPair.singularHomologyMap f.complZeroPairIso.hom R d ≫
        (localHomologyIso R (ω.map _ f.toLinearEquiv) hG).hom =
      (localHomologyIso R ω hF).hom := by
  rw [← cancel_epi (localHomologyIso R ω hF).inv,
    reassoc_of% localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom R f ω hF hG,
    Iso.inv_hom_id, Iso.inv_hom_id]

/-- **The local homology isomorphism of an orientation under a change of degree.** For `d = d'`
and an orientation `ω` of `F` indexed by `Fin d`, the inverse of the isomorphism
`H_d(F, F ∖ 0; R) ≅ R` selected by `ω`, followed by the change of degree, is the inverse of the
isomorphism selected by `ω` reindexed along `Fin d ≃ Fin d'`. -/
theorem localHomologyIso_inv_comp_eqToHom {d d' : ℕ} (h : d = d') (ω : Orientation ℝ F (Fin d))
    (hF : finrank ℝ F = d) :
    (localHomologyIso R ω hF).inv ≫
        eqToHom (congrArg ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology R) h) =
      (localHomologyIso R (Orientation.reindex ℝ F (finCongr h) ω) (hF.trans h)).inv := by
  subst h
  simp

section InnerProduct

variable {X : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}

/-- **An integral local homology class is its degree times the local orientation.** In a real
inner product space `X` of dimension `n + 1` with an orientation `ω`, every class `x` of
`Hₙ₊₁(X, X ∖ {0}; ℤ)` is `k` times the local orientation selected by `ω`
(`Orientation.localOrientation`), where `k` is the integer to which the oriented local homology
isomorphism of the identity chart of `X` sends `x`. -/
theorem eq_zsmul_localOrientation (ω : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1)
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of X))).singularHomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) : ModuleCat.{w} ℤ)) :
    x = ((singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ (ULift.{w} ℤ))
      (OpenPartialHomeomorph.refl X) (OpenPartialHomeomorph.mem_refl_source 0) ω hX).hom
        x).down • (ω.localOrientation hX).val := by
  set e := singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ (ULift.{w} ℤ))
    (OpenPartialHomeomorph.refl X) (OpenPartialHomeomorph.mem_refl_source 0) ω hX
  rw [localOrientation_eq_localOrientationOfOrientedChart_refl,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [map_zsmul, Iso.inv_hom_id_apply]
  ext
  simp

end InnerProduct

end Orientation

end
