/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.BoundaryMapCorner
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.CoboundaryComp
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Preadditive
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Endomorphism

/-!
# The coboundaries anticommute around a diamond

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
over a commutative ring `k` (`CellLike/Orientation/Basic.lean`). Take strata `s < t < u` and
`s < t' < u` with `¬ t ≤ t'`, `dim t = dim t' = dim s + 1` and `dim u = dim s + 2`, and suppose
that the closed stratum `Y_I^s` of `s` in the regular locus `X_I^reg` is nonempty for some `I`.

* `Orientation.baseChange_coboundary_comp_coboundary_eq_neg`: the composite of the coboundaries
  `o_s ≅ o_t ≅ o_u`, base-changed to `k`, is minus the composite through `t'`.

This is the relation asked of the coboundaries of `SymplecticGeometry.StratumLines`
(`AlgebraicTopology/Singular/StratifiedChains/Along.lean`), derived here from condition 3 of the
orientation data [Pardon2016, Definition 6.1.6].

The proof writes `normalIso I s` through each of the two middle strata
(`Orientation.normalIso_coboundary_trans`) and compares the two composites of boundary maps by the
corner lemma `regStratumBoundaryMap_comp_regStratumBoundaryMap_eq_neg`. Every endomorphism of the
invertible `ℤ`-module `o_s` is an integer multiple of the identity
(`Module.Invertible.toModuleEnd_bijective`), so the two inverse composite coboundaries differ by an
integer `n`, and `normalIso I s = -n • normalIso I s` (`CategoryTheory.MonoidalClosed.pre_zsmul`,
`CategoryTheory.sheafCompose_map_zsmul`). Since `normalIso I s` is an isomorphism, `1 + n` then
acts as zero on the orientation sheaf of `Y_I^s`, which is locally constant with value `k` on a
nonempty space, so `1 + n = 0` in `k`
(`CategoryTheory.Sheaf.IsLocallyConstantIn.smul_id_eq_zero_iff`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and §6.2 (Definition 6.2.2).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set TopCat SymplecticGeometry TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k)

/-- **The coboundaries anticommute around a diamond.** Let `S` be finite, and let `s < t < u`
and `s < t' < u` be strata with `¬ t ≤ t'`, `dim t = dim t' = dim s + 1` and
`dim u = dim t + 1 = dim t' + 1`. If the closed stratum `Y_I^s` is nonempty for some `I`, then the
base change to `k` of the composite of the coboundaries `o_s ≅ o_t ≅ o_u` is minus that of the
composite `o_s ≅ o_t' ≅ o_u`. -/
theorem baseChange_coboundary_comp_coboundary_eq_neg [Finite S] {s t t' u : S} (I : Finset A)
    (hs₀ : (σ.regStratumIic I s).Nonempty) (hst : s < t) (htu : t < u) (hst' : s < t')
    (ht'u : t' < u) (htt' : ¬t ≤ t') (hdt : dim t = dim s + 1) (hdu : dim u = dim t + 1)
    (hdt' : dim t' = dim s + 1) (hdu' : dim u = dim t' + 1) :
    ((o.coboundary hst hdt).hom ≫ (o.coboundary htu hdu).hom).hom.baseChange k =
      -((o.coboundary hst' hdt').hom ≫ (o.coboundary ht'u hdu').hom).hom.baseChange k := by
  let := 𝒜.regLocusChartedSpace I
  have := o.invertible_line s
  set e := o.coboundary hst hdt ≪≫ o.coboundary htu hdu
  set e' := o.coboundary hst' hdt' ≪≫ o.coboundary ht'u hdu'
  -- the two inverse composites differ by an integer `n`
  obtain ⟨n, hn⟩ := (Module.Invertible.toModuleEnd_bijective ℤ (o.line s)).surjective
    (e'.inv.hom ∘ₗ e.hom.hom)
  have he' := by
    have h := congr($hn ∘ₗ e.inv.hom)
    rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
      LinearMap.comp_id] at h
    exact h.symm
  have ha' : ModuleCat.ofHom (e'.inv.hom.baseChange k) =
      (n : k) • ModuleCat.ofHom (e.inv.hom.baseChange k) := by
    rw [he']
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a x =>
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply, Module.toModuleEnd_apply,
        ModuleCat.hom_ofHom, ModuleCat.hom_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
      rw [DistribSMul.toLinearMap_apply]
      convert map_zsmul (TensorProduct.mk ℤ k (o.line s) a) n (e.inv.hom x) using 2
      · refine congrArg (TensorProduct.mk ℤ k (o.line s) a) ?_
        rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]
      · rfl
  -- `normalIso I s = -n • normalIso I s`
  have h₁ := o.normalIso_coboundary_trans I hst htu hdt hdu
  have h₂ := o.normalIso_coboundary_trans I hst' ht'u hdt' hdu'
  rw [σ.regStratumBoundaryMap_comp_regStratumBoundaryMap_eq_neg I k hst hst' htu ht'u htt' hdt
    hdt' (by omega)] at h₂
  simp only [Preadditive.comp_neg] at h₂
  rw [ha', Int.cast_smul_eq_zsmul, MonoidalClosed.pre_zsmul, sheafCompose_map_zsmul,
    NatTrans.app_zsmul, Preadditive.zsmul_comp] at h₂
  have h₃ : (o.normalIso I s).hom = -(n • (o.normalIso I s).hom) := by
    conv_rhs => rw [h₁]
    exact h₂
  -- so `1 + n` acts as zero on the orientation sheaf of `Y_I^s`
  have hc : ((1 + n : ℤ) : k) • 𝟙 ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k)
      = 0 := by
    rw [Int.cast_smul_eq_zsmul, ← cancel_epi (o.normalIso I s).hom, Preadditive.comp_zsmul,
      Category.comp_id, add_zsmul, one_zsmul, Limits.comp_zero]
    nth_rw 1 [h₃]
    exact neg_add_cancel _
  have : Nonempty (σ.regStratumIic I s) := hs₀.to_subtype
  have hn1 : ((1 + n : ℤ) : k) = 0 :=
    ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_isLocallyConstant
      k).smul_id_eq_zero_iff.1 hc
  -- hence the inverse composites are opposite, and so are the composites
  have hn' : (n : k) = -1 := by
    rw [Int.cast_add, Int.cast_one] at hn1
    linear_combination hn1
  rw [hn', neg_one_smul] at ha'
  have ha : e.inv.hom.baseChange k = -e'.inv.hom.baseChange k := by
    rw [← ModuleCat.hom_ofHom (e'.inv.hom.baseChange k), ha', ModuleCat.hom_neg,
      ModuleCat.hom_ofHom]
    exact LinearMap.ext fun x ↦ by simp
  have hinv (f : o.line s ≅ o.line u) :
      f.hom.hom.baseChange k ∘ₗ f.inv.hom.baseChange k = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, f.inv_hom_id, ModuleCat.hom_id,
      LinearMap.baseChange_id]
  have hinv' : e.inv.hom.baseChange k ∘ₗ e.hom.hom.baseChange k = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, e.hom_inv_id, ModuleCat.hom_id,
      LinearMap.baseChange_id]
  have key : e'.hom.hom.baseChange k = -e.hom.hom.baseChange k := by
    rw [← LinearMap.comp_id (e'.hom.hom.baseChange k), ← hinv', ha, LinearMap.neg_comp,
      LinearMap.comp_neg, ← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
  change e.hom.hom.baseChange k = -e'.hom.hom.baseChange k
  rw [key]
  exact LinearMap.ext fun x ↦ by simp

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
