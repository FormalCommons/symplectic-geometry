/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.Basic
import SymplecticGeometry.Topology.Stratification.Antisymmetrization
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# The regular locus near a boundary face of codimension one

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` by a finite preorder `S`, with dimension function `dim` and boundary faces `∂S`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`). Write `Y_I^r` for the closed stratum
`σ.regStratumIic I r` of the regular locus `X_I^reg` and `∂Y_I^r` for its boundary
`σ.regStratumIio I r`. Take a boundary face `s ∈ ∂S` with `dim s = d - 1`. This file describes
`X_I^reg` near the points of `Y_I^s ∖ ∂Y_I^s`:

* `regStratumIic_mem_nhds_of_mem_bdS`: for every stratum `t` above `s`, the closed stratum `Y_I^t`
  is a neighbourhood in `X_I^reg` of each point of `Y_I^s ∖ ∂Y_I^s`. The points of stratum at least
  `s` form an open set (`TauCeti.IsStratification.isOpen_preimage`), and since `Y_I^s` lies in
  the boundary of `X_I^reg`, all strata above `s` are equivalent
  (`TauCeti.IsCellLikeOn.antisymmRel_of_lt_of_mem`, from Tau Ceti's
  `TauCeti.IsCellLikeOn.ncard_Ioi_eq_one`, Pardon, Lemma 6.1.5).
* `regStratumIic_subset_boundary`: `Y_I^s` lies in the boundary of the manifold with boundary
  `X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus`), read in
  `X_I^reg`.
* `isOpen_regStratumIic_diff_regStratumIio_of_mem_bdS`: `Y_I^s ∖ ∂Y_I^s` is open in that boundary.
  The boundary of `X_I^reg` is a manifold of dimension `d - 1 + m_I` without boundary, and `Y_I^s`
  is a manifold with boundary of the same dimension, so this is the invariance of domain statement
  `TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff`, as in
  `isOpen_regStratumIic_diff_regStratumIio_of_dim_eq` (`CellLike/TopStratum.lean`).

These are the neighbourhood conditions under which the boundary map of a closed stratum of full
dimension at `Y_I^s` can be compared with the boundary map of `X_I^reg` itself.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.2, Lemma 6.1.5).
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS} {s t : S}

variable (I : Finset A)

/-- **The closed strata above a boundary face of codimension one.** Let `S` be finite, let
`s ∈ ∂S` be a boundary face with `dim s = d - 1`, and let `t` be a stratum above `s`. Then the
closed stratum `Y_I^t` is a neighbourhood in `X_I^reg` of every point of `Y_I^s` outside its
boundary `∂Y_I^s`. -/
theorem regStratumIic_mem_nhds_of_mem_bdS [Finite S] (hs : s ∈ bdS) (hdim : dim s = d - 1)
    (hst : s < t) {y : 𝒜.regLocus I} (hy : y ∈ σ.regStratumIic I s)
    (hy' : y ∉ σ.regStratumIio I s) : σ.regStratumIic I t ∈ 𝓝 y := by
  have h := σ.isCellLikeOn_regLocus I
  have hσ := σ.isStratification_stratum I
  rw [mem_regStratumIic_iff] at hy
  rw [mem_regStratumIio_iff] at hy'
  have hsy : s ≤ σ.stratum I y := by
    by_contra hn
    exact hy' (lt_of_le_not_ge hy hn)
  -- Every stratum above `s` is equivalent to `t`, since `y` lies in the boundary of `X_I^reg`.
  have hyB : (y : T I) ∈ 𝒜.regLocus I ∩ 𝒜.boundary I :=
    ⟨y.property, σ.preimage_stratum_Iic_subset_boundary hs I hy⟩
  have hdimy : dim (σ.stratum I y) + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) + 1 =
      d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) := by
    have := h.dim_eq_of_antisymmRel y.property le_rfl ⟨hy, hsy⟩
    omega
  have hle {r : S} (hsr : s < r) : r ≤ t :=
    (h.antisymmRel_of_lt_of_mem hσ (𝒜.isManifoldBoundaryPair_regLocus I) hyB hdimy
      (hy.trans_lt hsr) (hy.trans_lt hst)).le
  -- The neighbourhood: the points whose stratum is at least `s`.
  refine Filter.mem_of_superset
    (((hσ.isOpen_preimage (IsUpperSet.Ici s)).preimage continuous_subtypeVal).mem_nhds hsy)
    fun x hxs ↦ mem_regStratumIic_iff.2 ?_
  rw [mem_preimage, mem_preimage, mem_Ici] at hxs
  by_cases hx : σ.stratum I x ≤ s
  · exact hx.trans hst.le
  · exact hle (lt_of_le_not_ge hxs hx)

/-- The closed stratum `Y_I^s` of a boundary face `s ∈ ∂S` lies in the boundary
`X_I^reg ∩ ∂X_I` of the regular locus, read in `X_I^reg`. -/
theorem regStratumIic_subset_boundary (hs : s ∈ bdS) :
    σ.regStratumIic I s ⊆ Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) := fun y hy ↦
  ⟨y.property, σ.preimage_stratum_Iic_subset_boundary hs I (mem_regStratumIic_iff.1 hy)⟩

/-- **The interior of a boundary face of codimension one is open in the boundary.** For a
boundary face `s ∈ ∂S` with `dim s = d - 1`, the points of the closed stratum `Y_I^s` outside its
boundary `∂Y_I^s` form an open subset of the boundary `X_I^reg ∩ ∂X_I` of the regular locus. -/
theorem isOpen_regStratumIic_diff_regStratumIio_of_mem_bdS (hs : s ∈ bdS)
    (hdim : dim s = d - 1) :
    IsOpen ((↑) ⁻¹' (σ.regStratumIic I s \ σ.regStratumIio I s) :
      Set (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I))) := by
  have hR : IsManifoldBoundaryPair (univ : Set (𝒜.regLocus I))
      (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I))
      (dim s + 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) := by
    rw [hdim, sub_add_cancel]
    convert (𝒜.isManifoldBoundaryPair_regLocus I).preimage_subtypeVal subset_rfl using 1
    ext x
    simp
  have hB : IsManifoldBoundaryPair (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) :
      Set (𝒜.regLocus I)) ∅ (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) := by
    convert hR.boundary using 1
    omega
  exact (σ.isManifoldBoundaryPair_regStratumIic I s).isOpen_preimage_diff hB
    (regStratumIic_subset_boundary I hs)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
