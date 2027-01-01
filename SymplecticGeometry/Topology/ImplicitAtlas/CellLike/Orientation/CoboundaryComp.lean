/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Condition 3 through two coboundaries

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
over a commutative ring `k` (`CellLike/Orientation/Basic.lean`), and let `s < t < u` be strata
with `dim t = dim s + 1` and `dim u = dim t + 1`. Write `Y_I^s` for the closed stratum of `s` in
the regular locus `X_I^reg`. This file applies the field `normalIso_coboundary` twice:

* `Orientation.normalIso_coboundary_trans`: `normalIso I s` is the precomposition with the
  inverse of the composite coboundary `o_s ≅ o_t ≅ o_u`, followed by the pullback to `Y_I^s` of
  `normalIso I u` and the composite of the two boundary maps `regStratumBoundaryMap`, from
  `Y_I^u` to `Y_I^t` and from `Y_I^t` to `Y_I^s`. The two signs `(-1)^(m_I)` of
  `normalIso_coboundary` cancel.

The composite of the boundary maps is written as in
`regStratumBoundaryMap_comp_regStratumBoundaryMap_eq_neg` (`CellLike/BoundaryMapCorner.lean`),
and everything else depends on `t` only through the composite coboundary. So for a second middle
stratum `t'`, the two expressions of `normalIso I s` differ only there, which is the step from
condition 3 to the anticommutation of the coboundaries around a square of strata.

The proof expands `normalIso I t` inside the pullback by `normalIso_coboundary`, moves the second
precomposition and the twist past the pullback along `Y_I^s → Y_I^t` (the naturality of
`TopCat.Sheaf.pullbackSheafComposeIso` in the functor and in the sheaf, and
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app` for the composite
`Y_I^s → Y_I^t → Y_I^u`), joins the two precompositions by `MonoidalClosed.pre_map` and
`LinearMap.baseChange_comp`, and identifies the iterated pullbacks by the associativity of
`TopCat.Sheaf.pullbackCompIsoOfEq`
(`TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_inv_app_comp_hom_app`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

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

variable (o : σ.Orientation k) (I : Finset A)

/-- **Condition 3 through two coboundaries.** For strata `s < t < u` with `dim t = dim s + 1`
and `dim u = dim t + 1`, `normalIso I s` is the precomposition with the inverse of the composite
coboundary `o_s ≅ o_t ≅ o_u`, followed by the pullback to the closed stratum `Y_I^s` of
`normalIso I u`, the pullback along `Y_I^s → Y_I^t` of the boundary map from `Y_I^u` to `Y_I^t`,
and the boundary map from `Y_I^t` to `Y_I^s`. There is no sign: the signs `(-1)^(m_I)` of the two
instances of `normalIso_coboundary` cancel. -/
theorem normalIso_coboundary_trans {s t u : S} (hst : s < t) (htu : t < u)
    (hdt : dim t = dim s + 1) (hdu : dim u = dim t + 1) :
    letI := 𝒜.regLocusChartedSpace I
    (o.normalIso I s).hom =
      (sheafCompose_map _ (pre (ModuleCat.ofHom
          ((o.coboundary hst hdt ≪≫ o.coboundary htu hdu).inv.hom.baseChange k)))).app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line u)))).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (hst.trans htu).le)))
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I u)))
            (by ext; simp)).app _).inv ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line u)))
            (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
                (hst.trans htu).le)))).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (hst.trans htu).le)))).map
          (o.normalIso I u).hom ≫
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) htu.le))).app _).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).map
          (σ.regStratumBoundaryMap I k htu hdu) ≫
        σ.regStratumBoundaryMap I k hst hdt := by
  let := 𝒜.regLocusChartedSpace I
  rw [o.normalIso_coboundary I hst hdt, o.normalIso_coboundary I htu hdu]
  simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, Iso.trans_inv, ModuleCat.hom_comp,
    LinearMap.baseChange_comp, ModuleCat.ofHom_comp, pre_map, sheafCompose_comp,
    NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  -- `rw` does not see through the two forms `↥(TopCat.of _)` and `↥_` of the closed stratum
  erw [(sheafCompose_map _ _).naturality_assoc]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [Functor.comp_obj]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_assoc _
      (TopCat.ofHom_inclusion_comp_ofHom_inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) htu.le))]
  simp only [Iso.app_inv]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_inv_app_comp_hom_app]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
