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
# Strata of codimension one and two in a cell-like stratification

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
(`TauCeti.IsManifoldBoundaryPair.boundary`), in which the stratum of `x`
has codimension one, so Tau Ceti's `TauCeti.IsCellLikeOn.ncard_Ioi_eq_two` (Pardon, Lemma 6.1.5)
counts the strata above it. The same statements hold for a cell-like stratification of the whole
space (`TauCeti.IsCellLike.ncard_Ioo_eq_two` and its companions).

**Codimension one near an interior point.** For a stratification cell-like on a manifold with
boundary `(U, B)` of dimension `n` and a point `x ∈ U \ B` in the closed stratum of `s`, the
stratum of `s` has a point of `U` off `B`
(`TauCeti.IsCellLikeOn.exists_mem_preimage_singleton_notMem`); so if `dim s = n - 1`, exactly two
strata lie above `s` (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_two_of_le`), and each has dimension `n`
(`TauCeti.IsCellLikeOn.dim_eq_of_le_of_lt`). Each has a companion for a cell-like stratification
of the whole space, under `TauCeti.IsCellLike`.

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
    simpa using ((isCellLikeOn_iff.1 h u).boundary).preimage_subtypeVal
      (Z := σ ⁻¹' Iio u) inter_subset_right
  have hcount := (h.restrictPreimage (IsLowerSet.Iio u)).ncard_Ioi_eq_two
    (hσ.restrictPreimage (Iio u)) hU (x := x') hx (notMem_empty _) (by simp [x']; omega)
  -- The strata above `σ x` in `Iio u` are those strictly between `σ x` and `u`.
  have himage : Subtype.val '' Ioi ((Iio u).restrictPreimage σ x') = Ioo (σ x) u :=
    image_subtype_val_Iio_Ioi _
  rw [← himage, ncard_image_of_injective _ Subtype.val_injective, hcount]

/-- In a cell-like stratification on a manifold with boundary `(U, B)`, let `x ∈ U \ B` lie in
the closed stratum of `s`. Then the stratum of `s` has a point of `U` off `B`. -/
theorem exists_mem_preimage_singleton_notMem (h : IsCellLikeOn σ U dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) {s : S} (hs : σ x ≤ s) :
    ∃ z ∈ U, σ z = s ∧ z ∉ B := by
  -- A chart at `x` missing `B` meets the stratum of `s`, which is dense in its closure.
  obtain ⟨m, -, c, hxc, hcB⟩ := hM.exists_openPartialHomeomorph_of_notMem hx hxB
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 c.open_source
  obtain ⟨z, ⟨hzO, hzU, hzs⟩, hz⟩ :=
    (isCellLikeOn_iff.1 h s).inter_diff_nonempty ⟨hx, hs⟩ hO
      (mem_preimage.1 (hOc ▸ hxc : (⟨x, hx⟩ : U) ∈ Subtype.val ⁻¹' O))
  exact ⟨z, hzU, (mem_Iic.1 hzs).eq_of_not_lt fun hlt ↦ hz ⟨hzU, hlt⟩,
    hcB ⟨z, hzU⟩ (hOc ▸ mem_preimage.2 hzO)⟩

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, let `s`
have dimension `n - 1`, and let its closed stratum contain a point `x ∈ U`. Then every stratum
above `s` has dimension `n`. -/
theorem dim_eq_of_le_of_lt (h : IsCellLikeOn σ U dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) (ht : s < t) : dim t = n := by
  obtain ⟨z, hzU, hz⟩ := h.inter_preimage_singleton_nonempty_iff.2 ⟨x, hx, hs⟩
  rw [mem_preimage, mem_singleton_iff] at hz
  exact h.dim_eq_of_lt hM hzU (hz ▸ hdim) (hz ▸ ht)

/-- In a cell-like stratification by a finite poset on a manifold with boundary `(U, B)` of
dimension `n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point
`x ∈ U \ B`. Then exactly two strata lie above `s`. -/
theorem ncard_Ioi_eq_two_of_le [Finite S] (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    {B : Set X} {n : ℤ} (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) {s : S}
    (hs : σ x ≤ s) (hdim : dim s + 1 = n) : (Ioi s).ncard = 2 := by
  obtain ⟨z, hzU, rfl, hzB⟩ := h.exists_mem_preimage_singleton_notMem hM hx hxB hs
  exact h.ncard_Ioi_eq_two hσ hM hzU hzB hdim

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

/-- In a cell-like stratification of a manifold with boundary `(X, B)`, let `x ∉ B` lie in the
closed stratum of `s`. Then the stratum of `s` has a point off `B`. -/
theorem exists_preimage_singleton_notMem (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hxB : x ∉ B) {s : S} (hs : σ x ≤ s) :
    ∃ z, σ z = s ∧ z ∉ B := by
  obtain ⟨z, -, hz⟩ :=
    h.isCellLikeOn_univ.exists_mem_preimage_singleton_notMem hM (mem_univ x) hxB hs
  exact ⟨z, hz⟩

/-- In a cell-like stratification of a manifold with boundary `(X, B)` of dimension `n`, let `s`
have dimension `n - 1`, and let its closed stratum contain a point `x`. Then every stratum above
`s` has dimension `n`. -/
theorem dim_eq_of_le_of_lt (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) (ht : s < t) : dim t = n :=
  h.isCellLikeOn_univ.dim_eq_of_le_of_lt hM (mem_univ x) hs hdim ht

/-- In a cell-like stratification by a finite poset of a manifold with boundary `(X, B)` of
dimension `n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point `x ∉ B`.
Then exactly two strata lie above `s`. -/
theorem ncard_Ioi_eq_two_of_le [Finite S] (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hxB : x ∉ B) {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) : (Ioi s).ncard = 2 :=
  h.isCellLikeOn_univ.ncard_Ioi_eq_two_of_le h.isStratification hM (mem_univ x) hxB hs hdim

end IsCellLike

end TauCeti
