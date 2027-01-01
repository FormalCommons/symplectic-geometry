/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Corner
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Corner

/-!
# The boundary maps of the closed strata at a corner of codimension two

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` with dimension function `dim`, and let `I` be a finite set of indices. Write `Y_I^r` for the
closed stratum `σ.regStratumIic I r` of the regular locus and `∂Y_I^r` for its boundary
`σ.regStratumIio I r` (`CellLike/ClosedStratum/Basic.lean`). Take strata `s < t < u` and
`s < t' < u` with `¬ t ≤ t'`, `dim t = dim t' = dim s + 1` and `dim u = dim s + 2`.

* `regStratumBoundaryMap_comp_regStratumBoundaryMap_eq_neg`: the composite of the boundary maps
  `regStratumBoundaryMap` from `Y_I^u` to `Y_I^t'` and from `Y_I^t'` to `Y_I^s`, with
  `TopCat.Sheaf.pullbackCompIsoOfEq` between the inverse images, is minus the same composite
  through `t`. This is the sign that the two faces of a corner of codimension two contribute in
  condition 3 of [Pardon2016, Definition 6.1.6].

The proof is the corner lemma for orientation sheaves,
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_eq_neg`, for the manifold with
boundary `(Y_I^u, ∂Y_I^u)`, the faces `Y_I^t` and `Y_I^t'` of `∂Y_I^u` and the corner `Y_I^s`.
Its hypotheses are the openness statements `isOpen_regStratumIic_diff_regStratumIio` and the
local picture `exists_mem_nhds_inter_regStratumIio_subset_union` near the interior of `Y_I^s`,
which comes from the diamond property of cell-like stratifications [Pardon2016, Lemma 6.1.5].
The corner lemma takes the dimensions of the faces and of the corner to be `n - 1` and
`n - 1 - 1` as terms, while those of the closed strata are `dim t + m_I` and `dim s + m_I`,
so the proof first states it for dimensions that are only equal to these.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Lemma 6.1.5 and Definition 6.1.6).
-/

public section

open CategoryTheory Set Topology TopCat.Sheaf

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  {s t t' u : S}

variable (I : Finset A) (k : Type u) [Ring k]

/-- **The boundary maps of the closed strata anticommute at a corner of codimension two.** Let
`S` be finite, and let `s < t < u` and `s < t' < u` be strata with `¬ t ≤ t'`,
`dim t = dim t' = dim s + 1` and `dim u = dim s + 2`. The morphism from the inverse image along
`Y_I^s → Y_I^u` of the orientation sheaf of the closed stratum `Y_I^u` to the orientation sheaf
of `Y_I^s` made of the inverse image along `Y_I^s → Y_I^t'` of the boundary map
`regStratumBoundaryMap` from `Y_I^u` to `Y_I^t'`, then the boundary map from `Y_I^t'` to `Y_I^s`,
with `TopCat.Sheaf.pullbackCompIsoOfEq` between the inverse images, is minus the same morphism
through `t`. -/
theorem regStratumBoundaryMap_comp_regStratumBoundaryMap_eq_neg [Finite S] (hst : s < t)
    (hst' : s < t') (htu : t < u) (htu' : t' < u) (htt' : ¬t ≤ t') (hdt : dim t = dim s + 1)
    (hdt' : dim t' = dim s + 1) (hdu : dim u = dim s + 2) :
    ((pullbackCompIsoOfEq (ModuleCat.{u} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst'.le)
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) htu'.le))).app _).inv ≫
      (pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst'.le)))).map
        (σ.regStratumBoundaryMap I k htu' (by omega)) ≫
      σ.regStratumBoundaryMap I k hst' hdt' =
    -(((pullbackCompIsoOfEq (ModuleCat.{u} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) htu.le))).app _).inv ≫
      (pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).map
        (σ.regStratumBoundaryMap I k htu (by omega)) ≫
      σ.regStratumBoundaryMap I k hst hdt) := by
  -- The corner lemma for dimensions of the faces and of the corner that are only equal to
  -- `n - 1` and `n - 1 - 1`.
  have key : ∀ {Y B F bF F' bF' C bC : Set (𝒜.regLocus I)} {n nF nF' nC : ℤ}
      (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF nF)
      (hF' : IsManifoldBoundaryPair F' bF' nF') (hC : IsManifoldBoundaryPair C bC nC)
      (e : nF = n - 1) (e' : nF' = n - 1) (eC : nC = nF - 1) (eC' : nC = nF' - 1)
      (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hF'B : F' ⊆ B)
      (hF'open : IsOpen ((↑) ⁻¹' (F' \ bF') : Set B)) (hCbF : C ⊆ bF)
      (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (hCbF' : C ⊆ bF')
      (hCopen' : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF'))
      (_ : ∀ y ∈ C \ bC, ∃ W ∈ 𝓝 y, W ∩ B ⊆ F ∪ F' ∧ W ∩ F ∩ F' ⊆ C),
      ((pullbackCompIsoOfEq (ModuleCat.{u} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
          (hCbF'.trans hF'.subset) (hF'B.trans hY.subset))).app _).inv ≫
        (pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
          (hCbF'.trans hF'.subset)))).map
          (IsManifoldBoundaryPair.orientationSheafBoundaryMap k hY hF' e' hF'B hF'open) ≫
        IsManifoldBoundaryPair.orientationSheafBoundaryMap k hF' hC eC' hCbF' hCopen' =
      -(((pullbackCompIsoOfEq (ModuleCat.{u} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
          (hCbF.trans hF.subset) (hFB.trans hY.subset))).app _).inv ≫
        (pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
          (hCbF.trans hF.subset)))).map
          (IsManifoldBoundaryPair.orientationSheafBoundaryMap k hY hF e hFB hFopen) ≫
        IsManifoldBoundaryPair.orientationSheafBoundaryMap k hF hC eC hCbF hCopen) := by
    intro Y B F bF F' bF' C bC n nF nF' nC hY hF hF' hC e e' eC eC' hFB hFopen hF'B hF'open
      hCbF hCopen hCbF' hCopen' hW
    subst e e' eC
    have h := IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_eq_neg k hY hF hF' hC hFB
      hFopen hF'B hF'open hCbF hCopen hCbF' hCopen' hW
    rwa [IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_def,
      IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_def] at h
  simp only [regStratumBoundaryMap_def]
  exact key (σ.isManifoldBoundaryPair_regStratumIic I u)
    (σ.isManifoldBoundaryPair_regStratumIic I t) (σ.isManifoldBoundaryPair_regStratumIic I t')
    (σ.isManifoldBoundaryPair_regStratumIic I s) _ _ _ _ (regStratumIic_subset_regStratumIio htu)
    (isOpen_regStratumIic_diff_regStratumIio htu (by omega))
    (regStratumIic_subset_regStratumIio htu')
    (isOpen_regStratumIic_diff_regStratumIio htu' (by omega))
    (regStratumIic_subset_regStratumIio hst) (isOpen_regStratumIic_diff_regStratumIio hst hdt)
    (regStratumIic_subset_regStratumIio hst') (isOpen_regStratumIic_diff_regStratumIio hst' hdt')
    fun _ hy ↦ exists_mem_nhds_inter_regStratumIio_subset_union hst hst' htu htu' htt' hdu hy.1
      hy.2

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
