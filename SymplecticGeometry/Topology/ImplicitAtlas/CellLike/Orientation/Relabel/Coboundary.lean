/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.NormalIso
import SymplecticGeometry.LinearAlgebra.Pi
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Compose.Prism

/-!
# The coboundary compatibility of the relabelled isomorphisms of condition 3

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose footprints cover `X`, and
`σ.relabel f hf` the relabelled stratification. This file proves that the isomorphisms
`o.relabelNormalIso f hf I s` of `CellLike/Orientation/Relabel/NormalIso.lean` are compatible
with the coboundaries of `o`, as the field `normalIso_coboundary` of
`CellLikeStratification.Orientation` asks of orientation data of `σ.relabel f hf`:

* `normalIso_coboundary_relabelNormalIso`: for `s < t` with `dim t = dim s + 1`,
  `o.relabelNormalIso f hf I s` is `(-1)^(∑ α ∈ I, dim E_(f α))` times the precomposition with the
  coboundary `o_s ≅ o_t`, followed by the pullback to the closed stratum of `s` of
  `o.relabelNormalIso f hf I t` and the boundary map of the closed strata of `σ.relabel f hf`.

The proof rewrites `o.normalIso (I.map f) s` by `o.normalIso_coboundary` at `f I`, moves the
boundary map of `σ` at `f I` to that of `σ.relabel f hf` by
`pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom`
(`CellLike/RegStratumRelabel.lean`), and identifies the signs through
`LinearEquiv.piFinsetMap`. What remains is a coherence of the identifications of iterated
pullbacks and of the moves of the twist out of them, for the triangular prism formed by the closed
strata of `s` and `t` of the two stratifications and their regular loci:
`TopCat.Sheaf.sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp`
(`Topology/Sheaves/Compose/Prism.lean`). The proof follows that of
`Orientation.restrictNormalIso_coboundary` (`CellLike/Orientation/Basic.lean`) for the
restriction to a closed stratum, with pullbacks in place of pushforwards.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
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
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A')

/-- **Compatibility of the relabelled condition 3 with the coboundaries.** For `s < t` with
`dim t = dim s + 1`, `o.relabelNormalIso f hf I s` is `(-1)^(∑ α ∈ I, dim E_(f α))` times the
precomposition with the inverse of the coboundary `o.coboundary hst hdim`, followed by the pullback
of `o.relabelNormalIso f hf I t` to the closed stratum of `s` of `σ.relabel f hf` at `I` and the
boundary map of the closed strata of `σ.relabel f hf`: the field `normalIso_coboundary` for the
relabelled data. -/
theorem normalIso_coboundary_relabelNormalIso {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) :
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    (o.relabelNormalIso f hf I s).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E (f α)) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((o.coboundary hst hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.relabel f hf) (I := I) hst.le)))
              (g := ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I t)))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.relabel f hf) (I := I)
                  hst.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ.relabel f hf) (I := I) hst.le)))).map
            (o.relabelNormalIso f hf I t).hom ≫
          (σ.relabel f hf).regStratumBoundaryMap I k hst hdim) := by
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (I.map f)
  have hrank : Module.finrank ℝ ((α : I) → E (f α)) =
      Module.finrank ℝ ((α : I.map f) → E α) :=
    (LinearEquiv.piFinsetMap ℝ E f I).finrank_eq
  rw [relabelNormalIso_hom, relabelNormalIso_hom, o.normalIso_coboundary (I.map f) hst hdim,
    hrank]
  simp only [Functor.map_zsmul, Preadditive.zsmul_comp]
  -- `rw` does not see through the two forms `↥(TopCat.of _)` and `↥_` of the closed stratum
  erw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  congr 1
  exact TopCat.Sheaf.sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp
    (by ext; simp) (by ext; simp)
    (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)
    (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I t)
    (σ.ofHom_inclusion_comp_relabelRegStratumIicHomeomorph f hf I hst.le).symm (pre _) _ _
    (𝒜.regLocusRelabelOrientationIso f hf k I).inv (o.normalIso (I.map f) t).hom _ _ _ _
    (σ.pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom k f hf
      I hst hdim)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
