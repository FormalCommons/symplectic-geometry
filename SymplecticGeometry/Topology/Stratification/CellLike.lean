/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# Strata of codimension two in a cell-like stratification

Let `σ : X → S` be a stratification by a finite poset, cell-like on a part `U` of `X` with
dimension function `dim` (`TauCeti.IsCellLikeOn`, Pardon, Definition 6.1.2).

* **Empty strata.** The closed stratum `U ∩ X^≤s` is empty as soon as the stratum `U ∩ σ⁻¹{s}`
  is, since the interior `U ∩ σ⁻¹{s}` of a manifold with boundary is dense in it
  (`TauCeti.IsCellLikeOn.inter_preimage_singleton_nonempty_iff`).
* **The diamond property.** If `x ∈ U` and `σ x < u` with `dim u = dim (σ x) + 2`, then exactly
  two strata `t` lie strictly between `σ x` and `u`
  (`TauCeti.IsCellLikeOn.ncard_Ioo_eq_two`), and each has dimension `dim (σ x) + 1`
  (`TauCeti.IsCellLikeOn.dim_eq_add_one_of_mem_Ioo`).

For the count, restrict `σ` to the boundary `X^<u` of the closed stratum of `u`, stratified by
`Iio u` (`TauCeti.IsCellLikeOn.restrictPreimage`). This boundary is a manifold of dimension
`dim u - 1` without boundary
(`TauCeti.IsManifoldBoundaryPair.isManifoldBoundaryPair_boundary`), in which the stratum of `x`
has codimension one, so Tau Ceti's `TauCeti.IsCellLikeOn.ncard_Ioi_eq_two` (Pardon, Lemma 6.1.5)
counts the strata above it. The same statements hold for a cell-like stratification of the whole
space (`TauCeti.IsCellLike.ncard_Ioo_eq_two` and its companions).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 6.1][Pardon2016]
-/

public section

open Set

namespace TauCeti

variable {X S : Type*} [TopologicalSpace X] [PartialOrder S] {σ : X → S} {dim : S → ℤ}

namespace IsCellLikeOn

variable {U : Set X} {x : X} {t u : S}

/-- In a cell-like stratification on `U`, the closed stratum `U ∩ X^≤s` is nonempty exactly when
the stratum `U ∩ σ⁻¹{s}` is. -/
theorem inter_preimage_singleton_nonempty_iff (h : IsCellLikeOn σ U dim) {s : S} :
    (U ∩ σ ⁻¹' {s}).Nonempty ↔ (U ∩ σ ⁻¹' Iic s).Nonempty := by
  refine ⟨fun ⟨y, hyU, hy⟩ ↦ ⟨y, hyU, (mem_singleton_iff.1 hy).le⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  -- The interior `U ∩ σ⁻¹{s}` of the closed stratum is dense in it.
  obtain ⟨z, ⟨-, hzU, hzs⟩, hz⟩ :=
    (isCellLikeOn_iff.1 h s).inter_diff_nonempty hy isOpen_univ (mem_univ y)
  exact ⟨z, hzU, (mem_Iic.1 hzs).eq_of_not_lt fun hlt ↦ hz ⟨hzU, hlt⟩⟩

/-- **Dimensions in a diamond.** In a cell-like stratification on `U`, let `x ∈ U` and let `u`
lie above `σ x` with `dim u = dim (σ x) + 2`. Then every stratum strictly between `σ x` and `u`
has dimension `dim (σ x) + 1`. -/
theorem dim_eq_add_one_of_mem_Ioo (h : IsCellLikeOn σ U dim) (hx : x ∈ U)
    (ht : t ∈ Ioo (σ x) u) (hdim : dim u = dim (σ x) + 2) : dim t = dim (σ x) + 1 := by
  -- The stratum of `t` meets `U`, since its closed stratum contains `x`.
  obtain ⟨y, hyU, hy⟩ := h.inter_preimage_singleton_nonempty_iff.2 ⟨x, hx, ht.1.le⟩
  have h₁ := h.dim_lt_of_lt hx ht.1
  have h₂ := h.dim_lt_of_lt hyU ((mem_singleton_iff.1 hy).symm ▸ ht.2)
  rw [mem_singleton_iff.1 hy] at h₂
  omega

/-- **The diamond property.** In a cell-like stratification `σ` by a finite
poset on `U`, let `x ∈ U` and let `u` lie above `σ x` with `dim u = dim (σ x) + 2`. Then exactly
two strata lie strictly between `σ x` and `u`. -/
theorem ncard_Ioo_eq_two [Finite S] (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hx : x ∈ U) (hu : σ x < u) (hdim : dim u = dim (σ x) + 2) :
    (Ioo (σ x) u).ncard = 2 := by
  -- Restrict to the boundary `X^<u` of the closed stratum of `u`, stratified by `Iio u`.
  let x' : σ ⁻¹' Iio u := ⟨x, hu⟩
  have hU : IsManifoldBoundaryPair (Subtype.val ⁻¹' U : Set (σ ⁻¹' Iio u)) ∅ (dim u - 1) := by
    have := ((isCellLikeOn_iff.1 h u).isManifoldBoundaryPair_boundary).preimage_subtypeVal
      (Z := σ ⁻¹' Iio u) inter_subset_right
    rwa [preimage_empty, preimage_inter, Subtype.coe_preimage_self, inter_univ] at this
  have hcount := (h.restrictPreimage (IsLowerSet.Iio u)).ncard_Ioi_eq_two
    (hσ.restrictPreimage (Iio u)) hU (x := x') hx (notMem_empty _) (by simp [x']; omega)
  -- The strata above `σ x` in `Iio u` are those strictly between `σ x` and `u`.
  have himage : Subtype.val '' Ioi ((Iio u).restrictPreimage σ x') = Ioo (σ x) u := by
    ext r
    exact ⟨fun ⟨r', hr', hr⟩ ↦ hr ▸ ⟨hr', r'.property⟩, fun hr ↦ ⟨⟨r, hr.2⟩, hr.1, rfl⟩⟩
  rw [← himage, ncard_image_of_injective _ Subtype.val_injective, hcount]

end IsCellLikeOn

namespace IsCellLike

variable {t u : S}

/-- In a cell-like stratification, the closed stratum `X^≤s` is empty exactly when the stratum
`σ⁻¹{s}` is. -/
theorem preimage_Iic_eq_empty_iff (h : IsCellLike σ dim) {s : S} :
    σ ⁻¹' Iic s = ∅ ↔ σ ⁻¹' {s} = ∅ := by
  simpa [not_nonempty_iff_eq_empty] using
    (h.isCellLikeOn_univ.inter_preimage_singleton_nonempty_iff (s := s)).not.symm

/-- **Dimensions in a diamond.** In a cell-like stratification, if `σ x < t < u` and
`dim u = dim (σ x) + 2`, then `dim t = dim (σ x) + 1`. -/
theorem dim_eq_add_one_of_mem_Ioo (h : IsCellLike σ dim) {x : X} (ht : t ∈ Ioo (σ x) u)
    (hdim : dim u = dim (σ x) + 2) : dim t = dim (σ x) + 1 :=
  h.isCellLikeOn_univ.dim_eq_add_one_of_mem_Ioo (mem_univ x) ht hdim

/-- **The diamond property.** In a cell-like stratification by a finite
poset, if `σ x < u` and `dim u = dim (σ x) + 2`, then exactly two strata lie strictly between
`σ x` and `u`. -/
theorem ncard_Ioo_eq_two [Finite S] (h : IsCellLike σ dim) {x : X} (hu : σ x < u)
    (hdim : dim u = dim (σ x) + 2) : (Ioo (σ x) u).ncard = 2 :=
  h.isCellLikeOn_univ.ncard_Ioo_eq_two h.isStratification (mem_univ x) hu hdim

end IsCellLike

end TauCeti

end
