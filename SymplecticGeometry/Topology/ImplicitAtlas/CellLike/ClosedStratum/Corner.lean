/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.Basic
import SymplecticGeometry.Topology.Stratification.Antisymmetrization
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# The closed strata of the regular loci near a corner of codimension two and an interior face

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` with dimension function `dim`, and let `I` be a finite set of indices. Take strata `s < t < u`
and `s < t' < u` with `¬ t ≤ t'` and `dim u = dim s + 2`. Write `Y_I^r` for the closed stratum
`σ.regStratumIic I r` of the regular locus `X_I^reg` and `∂Y_I^r` for its boundary
`σ.regStratumIio I r` (`CellLike/ClosedStratum/Basic.lean`).

* `exists_mem_nhds_inter_regStratumIio_subset_union`: every point `y` of the interior
  `Y_I^s ∖ ∂Y_I^s` has a neighbourhood `W` in `X_I^reg` on which `∂Y_I^u` is covered by the two
  faces `Y_I^t` and `Y_I^t'`, and on which these two faces meet only in `Y_I^s`.

This is the local picture of the closed strata at a corner of codimension two that the corner
lemma for orientation sheaves asks for. The neighbourhood is the set of points whose stratum is
at least `s`, which is open since `S` is finite. On it, every stratum of a point of `∂Y_I^u`
lies in the interval `[s, u)`, and the diamond property of cell-like stratifications (Pardon,
Lemma 6.1.5), read for a preorder at `y`
(`TauCeti.IsCellLikeOn.antisymmRel_or_antisymmRel_of_mem_Ioo`), says that up to equivalence `t`
and `t'` are the only strata strictly between `s` and `u`. Neither of `t` and `t'` lies below
the other (`TauCeti.IsCellLikeOn.not_le_of_mem_Ioo`), so a point of both faces near `y` has its
stratum in `Y_I^s`.

Since `S` is only a preorder, the hypothesis that the two faces differ is `¬ t ≤ t'` rather than
`t ≠ t'`: two distinct but equivalent strata have the same closed stratum, and then the
conclusion fails. In a poset the two hypotheses agree here, as `t ≤ t'` with `t ≠ t'` would give
`dim t < dim t'`, while both are `dim s + 1`.

The same picture, with `X_I^reg` in place of `∂Y_I^u`, holds at a face of `X_I^reg` of
codimension one that is not a boundary face. Let `𝒜` have virtual dimension `d`, and let
`s ∉ ∂S` with `dim s = d - 1` and `s < t`, `s < t'`, `¬ t ≤ t'`.

* `exists_mem_nhds_subset_union_of_notMem_bdS`: every point `y` of `Y_I^s ∖ ∂Y_I^s` has a
  neighbourhood `W` in `X_I^reg` contained in `Y_I^t ∪ Y_I^t'`, on which these two faces meet only
  in `Y_I^s`, and which misses the boundary `X_I^reg ∩ ∂X_I`.

The neighbourhood is again the set of points whose stratum is at least `s`. Since `∂S` is a lower
set not containing `s`, none of its points lies in `∂X_I`, the part of `X_I` over `∂S`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.mem_boundary_iff`). So `y` is an
interior point of the manifold with boundary `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus`) in a stratum of codimension
one, and Pardon's Lemma 6.1.5, read for a preorder
(`TauCeti.IsCellLikeOn.antisymmRel_or_antisymmRel_of_lt`), says that up to equivalence `t` and
`t'` are the only strata above `s`; neither lies below the other
(`TauCeti.IsCellLikeOn.not_le_of_lt_of_dim_add_one_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.2 and Lemma 6.1.5).
-/

public section

open Set Topology

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {I : Finset A} {s t t' u : S}

/-- **The closed strata near a corner of codimension two.** Let `S` be finite, and let
`s < t < u` and `s < t' < u` be strata with `¬ t ≤ t'` and `dim u = dim s + 2`. Every point `y`
of the closed stratum `Y_I^s` of the regular locus outside its boundary `∂Y_I^s` has a
neighbourhood `W` in `X_I^reg` such that the points of `W` in the boundary `∂Y_I^u` lie in the
closed stratum of `t` or in that of `t'`, and the points of `W` in both of these lie in `Y_I^s`. -/
theorem exists_mem_nhds_inter_regStratumIio_subset_union [Finite S] (hst : s < t)
    (hst' : s < t') (htu : t < u) (htu' : t' < u) (htt' : ¬t ≤ t') (hdim : dim u = dim s + 2)
    {y : 𝒜.regLocus I} (hy : y ∈ σ.regStratumIic I s) (hy' : y ∉ σ.regStratumIio I s) :
    ∃ W ∈ 𝓝 y, W ∩ σ.regStratumIio I u ⊆ σ.regStratumIic I t ∪ σ.regStratumIic I t' ∧
      W ∩ σ.regStratumIic I t ∩ σ.regStratumIic I t' ⊆ σ.regStratumIic I s := by
  have h := σ.isCellLikeOn_regLocus I
  have hσ := σ.isStratification_stratum I
  rw [mem_regStratumIic_iff] at hy
  rw [mem_regStratumIio_iff] at hy'
  have hsy : s ≤ σ.stratum I y := by
    by_contra hn
    exact hy' (lt_of_le_not_ge hy hn)
  -- Read the diamond property at `y`, whose stratum is equivalent to `s`.
  have hdimy := h.dim_eq_of_antisymmRel y.property le_rfl ⟨hy, hsy⟩
  have hIoo {r : S} (hsr : s < r) (hru : r < u) : r ∈ Ioo (σ.stratum I y) u :=
    ⟨hy.trans_lt hsr, hru⟩
  have hdimu : dim u + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) =
      dim (σ.stratum I y) + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) + 2 := by
    omega
  have hmem {r : S} (hsr : s < r) (hru : r < u) :=
    h.antisymmRel_or_antisymmRel_of_mem_Ioo hσ y.property (hIoo hst htu) (hIoo hst' htu') htt'
      hdimu (hIoo hsr hru)
  have ht't := h.not_le_of_mem_Ioo y.property (hIoo hst htu) (hIoo hst' htu') htt' hdimu
  -- The neighbourhood: the points whose stratum is at least `s`.
  refine ⟨Subtype.val ⁻¹' (σ.stratum I ⁻¹' Ici s),
    ((hσ.isOpen_preimage (IsUpperSet.Ici s)).preimage continuous_subtypeVal).mem_nhds hsy, ?_, ?_⟩
  · rintro x ⟨hxs, hxu⟩
    rw [mem_regStratumIio_iff] at hxu
    by_cases hx : σ.stratum I x ≤ s
    · exact .inl (mem_regStratumIic_iff.2 (hx.trans hst.le))
    · exact (hmem (lt_of_le_not_ge hxs hx) hxu).imp (mem_regStratumIic_iff.2 ·.le)
        (mem_regStratumIic_iff.2 ·.le)
  · rintro x ⟨⟨hxs, hxt⟩, hxt'⟩
    rw [mem_regStratumIic_iff] at hxt hxt' ⊢
    by_contra hx
    rcases hmem (lt_of_le_not_ge hxs hx) (lt_of_le_of_lt hxt htu) with he | he
    · exact htt' (he.ge.trans hxt')
    · exact ht't (he.ge.trans hxt)

/-- **The regular locus near an interior face of codimension one.** Let `S` be finite, let `𝒜`
have virtual dimension `d`, let `s ∉ ∂S` be a stratum with `dim s = d - 1`, and let `t` and `t'`
be strata above `s` with `¬ t ≤ t'`. Every point `y` of the closed stratum `Y_I^s` of the regular
locus outside its boundary `∂Y_I^s` has a neighbourhood `W` in `X_I^reg` that lies in the union of
the closed strata `Y_I^t` and `Y_I^t'`, whose points in both of these lie in `Y_I^s`, and which
misses the boundary `X_I^reg ∩ ∂X_I` of the regular locus.

Both `t` and `t'` then have dimension `d` (`TauCeti.IsCellLikeOn.dim_eq_of_le_of_lt`). Since `S` is
only a preorder, the hypothesis that the two differ is `¬ t ≤ t'` rather than `t ≠ t'`: two
distinct but equivalent strata have the same closed stratum, and then the second statement
fails. -/
theorem exists_mem_nhds_subset_union_of_notMem_bdS [Finite S] (hs : s ∉ bdS)
    (hdim : dim s = d - 1) (hst : s < t) (hst' : s < t') (htt' : ¬t ≤ t')
    {y : 𝒜.regLocus I} (hy : y ∈ σ.regStratumIic I s) (hy' : y ∉ σ.regStratumIio I s) :
    ∃ W ∈ 𝓝 y, W ⊆ σ.regStratumIic I t ∪ σ.regStratumIic I t' ∧
      W ∩ σ.regStratumIic I t ∩ σ.regStratumIic I t' ⊆ σ.regStratumIic I s ∧
      W ∩ Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) = ∅ := by
  have h := σ.isCellLikeOn_regLocus I
  have hσ := σ.isStratification_stratum I
  have hM := 𝒜.isManifoldBoundaryPair_regLocus I
  rw [mem_regStratumIic_iff] at hy
  rw [mem_regStratumIio_iff] at hy'
  have hsy : s ≤ σ.stratum I y := by
    by_contra hn
    exact hy' (lt_of_le_not_ge hy hn)
  -- No point whose stratum is at least `s` lies in the boundary, as `∂S` is a lower set.
  have hW {x : T I} (hx : s ≤ σ.stratum I x) : x ∉ 𝒜.boundary I := fun hxB ↦
    hs (bdS.lower hx (σ.mem_boundary_iff.1 hxB))
  have hdim' : dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) + 1 =
      d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) := by
    omega
  have hyB : (y : T I) ∉ 𝒜.regLocus I ∩ 𝒜.boundary I := fun hyB ↦ hW hsy hyB.2
  -- Up to equivalence, `t` and `t'` are the only strata above `s`.
  have hmem {r : S} (hsr : s < r) :=
    h.antisymmRel_or_antisymmRel_of_lt hσ hM y.property hyB hy hdim' hst hst' htt' hsr
  have ht't := h.not_le_of_lt_of_dim_add_one_eq hM y.property hy hdim' hst hst' htt'
  -- The neighbourhood: the points whose stratum is at least `s`.
  refine ⟨Subtype.val ⁻¹' (σ.stratum I ⁻¹' Ici s),
    ((hσ.isOpen_preimage (IsUpperSet.Ici s)).preimage continuous_subtypeVal).mem_nhds hsy,
    fun x hxs ↦ ?_, ?_, ?_⟩
  · by_cases hx : σ.stratum I x ≤ s
    · exact .inl (mem_regStratumIic_iff.2 (hx.trans hst.le))
    · exact (hmem (lt_of_le_not_ge hxs hx)).imp (mem_regStratumIic_iff.2 ·.le)
        (mem_regStratumIic_iff.2 ·.le)
  · rintro x ⟨⟨hxs, hxt⟩, hxt'⟩
    rw [mem_regStratumIic_iff] at hxt hxt' ⊢
    by_contra hx
    rcases hmem (lt_of_le_not_ge hxs hx) with he | he
    · exact htt' (he.ge.trans hxt')
    · exact ht't (he.ge.trans hxt)
  · exact eq_empty_of_forall_notMem fun x ⟨hxs, hxB⟩ ↦ hW hxs hxB.2

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
