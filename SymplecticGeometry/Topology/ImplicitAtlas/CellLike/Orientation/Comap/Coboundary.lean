/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.NormalIso
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Compose.Prism

/-!
# The coboundary compatibility of the isomorphisms of condition 3 under a change of poset

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, `o`
orientation data of `σ` over `k`, `e : S' ≃o S` an order isomorphism, and `σ.comap e hdim hbdS`
the stratification of the same atlas by `S'` (`CellLike/Comap.lean`). This file proves that the
isomorphisms `o.comapNormalIso e hdim hbdS I s'` of `CellLike/Orientation/Comap/NormalIso.lean`
are compatible with the coboundaries of `o` at `e s' < e t'`, as the field `normalIso_coboundary`
of `CellLikeStratification.Orientation` asks of orientation data of `σ.comap e hdim hbdS` with
lines `o.line ∘ e`:

* `normalIso_coboundary_comapNormalIso`: for `s' < t'` with `dim' t' = dim' s' + 1`,
  `o.comapNormalIso e hdim hbdS I s'` is `(-1)^(∑ α ∈ I, dim E_α)` times the precomposition with
  the coboundary `o_(e s') ≅ o_(e t')`, followed by the pullback to the closed stratum of `s'` of
  `o.comapNormalIso e hdim hbdS I t'` and the boundary map of the closed strata of
  `σ.comap e hdim hbdS`.

The proof rewrites `o.normalIso I (e s')` by `o.normalIso_coboundary` at `e s' < e t'`, moves the
boundary map of `σ` to that of `σ.comap e hdim hbdS` by
`pullback_map_regStratumBoundaryMap_comp_comapRegStratumIicOrientationSheafIso_hom`
(`CellLike/RegStratumComap.lean`), and closes with the coherence of the triangular prism formed by
the closed strata of `s'`, `t'`, `e s'` and `e t'` over the regular locus,
`TopCat.Sheaf.sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp`
(`Topology/Sheaves/Compose/Prism.lean`), for the identity of the regular locus, where
`TopCat.Sheaf.pullback_map_pullbackIdIso_inv_app_comp_pullbackCompIsoOfComm_hom_app` turns its
faces into the equalities of `isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal`.
It follows `Orientation.normalIso_coboundary_relabelNormalIso`
(`CellLike/Orientation/Relabel/Coboundary.lean`) for the relabelled stratification, where the
sign needs no comparison since the atlas does not change.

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {k : Type u} [CommRing k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A)

/-- **Compatibility of condition 3 under a change of poset with the coboundaries.** For
`s' < t'` with `dim' t' = dim' s' + 1`, `o.comapNormalIso e hdim hbdS I s'` is
`(-1)^(∑ α ∈ I, dim E_α)` times the precomposition with the inverse of the coboundary of `o` at
`e s' < e t'`, followed by the pullback of `o.comapNormalIso e hdim hbdS I t'` to the closed
stratum of `s'` of `σ.comap e hdim hbdS` at `I` and the boundary map of the closed strata of
`σ.comap e hdim hbdS`: the field `normalIso_coboundary` for the orientation data of
`σ.comap e hdim hbdS` with lines `o.line ∘ e`. -/
theorem normalIso_coboundary_comapNormalIso {s' t' : S'} (hst : s' < t')
    (hst1 : dim' t' = dim' s' + 1) :
    letI := 𝒜.regLocusChartedSpace I
    (o.comapNormalIso e hdim hbdS I s').hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((o.coboundary (e.strictMono hst)
              (by rw [hdim, hdim, hst1])).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e t'))))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.comap e hdim hbdS) (I := I)
                  hst.le)))
              (g := ofHom (ContinuousMap.subtypeVal ((σ.comap e hdim hbdS).regStratumIic I t')))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e t'))))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.comap e hdim hbdS) (I := I)
                  hst.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ.comap e hdim hbdS) (I := I)
                hst.le)))).map
            (o.comapNormalIso e hdim hbdS I t').hom ≫
          (σ.comap e hdim hbdS).regStratumBoundaryMap I k hst hst1) := by
  let := 𝒜.regLocusChartedSpace I
  rw [comapNormalIso_hom, comapNormalIso_hom,
    o.normalIso_coboundary I (e.strictMono hst) (by rw [hdim, hdim, hst1])]
  simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  have h := TopCat.Sheaf.sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp
    (q := 𝟙 _) (by ext; simp) (by ext; simp)
    ((Category.comp_id _).trans
      (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I s').symm)
    ((Category.comp_id _).trans
      (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I t').symm)
    (σ.ofHom_inclusion_comp_comapRegStratumIicHomeomorph e hdim hbdS I hst.le).symm
    (pre (ModuleCat.ofHom ((o.coboundary (e.strictMono hst)
      (by rw [hdim, hdim, hst1])).inv.hom.baseChange k))) _ _
    ((Sheaf.pullbackIdIso _ _).inv.app _) (o.normalIso I (e t')).hom _ _ _ _
    (σ.pullback_map_regStratumBoundaryMap_comp_comapRegStratumIicOrientationSheafIso_hom e hdim
      hbdS I k hst hst1)
  rwa [TopCat.Sheaf.pullback_map_pullbackIdIso_inv_app_comp_pullbackCompIsoOfComm_hom_app
      (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I s'),
    TopCat.Sheaf.pullback_map_pullbackIdIso_inv_app_comp_pullbackCompIsoOfComm_hom_app
      (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I t')]
    at h

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
