/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Order.Antisymmetrization
import SymplecticGeometry.Topology.Stratification.CellLike
import TauCeti.Topology.Stratification.Dimension

/-!
# Stratifications by a preorder and its antisymmetrization

Tau Ceti stratifies by a preorder `S` (`TauCeti.IsStratification`, `TauCeti.IsCellLikeOn`), while
Pardon (Definitions 6.1.1 and 6.1.2) stratifies by a poset. This file passes from the first to the
second: composing `σ : X → S` with the quotient map `toAntisymmetrization` to the partial order
`Antisymmetrization S (· ≤ ·)` keeps every closed stratum `σ⁻¹(Iic s)` and every boundary
`σ⁻¹(Iio s)` (`preimage_toAntisymmetrization_Iic` and `preimage_toAntisymmetrization_Iio`, in
`SymplecticGeometry/Order/Antisymmetrization.lean`), so the lemmas that Tau Ceti and this library
prove for posets apply to it.

* `TauCeti.IsStratification.toAntisymmetrization`,
  `TauCeti.IsCellLikeOn.toAntisymmetrization`: the composite with `toAntisymmetrization` is a
  stratification, and is cell-like on `U` for the dimension `dim ∘ ofAntisymmetrization`.
* `TauCeti.IsCellLikeOn.dim_ofAntisymmetrization_toAntisymmetrization`: the dimension
  `dim ∘ ofAntisymmetrization` does not depend on the choice of representatives where the closed
  stratum meets `U`, since equivalent strata then have the same dimension
  (`TauCeti.IsCellLikeOn.dim_eq_of_antisymmRel`, in
  `SymplecticGeometry/Topology/Stratification/CellLike.lean`).
* `TauCeti.IsCellLikeOn.ncard_Ioo_toAntisymmetrization_eq_two`: **the diamond property for a
  preorder, counting.** For `x ∈ U` and `u` above `σ x` with `dim u = dim (σ x) + 2`, the strata
  strictly between `σ x` and `u` form exactly two equivalence classes. This is
  `TauCeti.IsCellLikeOn.ncard_Ioo_eq_two` read in the antisymmetrization; the dimension half,
  `TauCeti.IsCellLikeOn.dim_eq_add_one_of_mem_Ioo`, holds for a preorder as it stands.
* `TauCeti.IsCellLikeOn.antisymmRel_or_antisymmRel_of_mem_Ioo`: two strata `t` and `t'` strictly
  between `σ x` and `u` as above, with `¬ t ≤ t'`, are, up to equivalence, the only ones there.
  That `¬ t' ≤ t` too is `TauCeti.IsCellLikeOn.not_le_of_mem_Ioo`, in
  `SymplecticGeometry/Topology/Stratification/CellLike.lean`.
  In a preorder the hypothesis `t ≠ t'` would not do: a stratum equivalent to `t` but distinct
  from it has the same closed stratum as `t`.
* `TauCeti.IsCellLikeOn.antisymmRel_of_lt_of_mem`: on a manifold with boundary `(U, B)` of
  dimension `n`, any two strata above the stratum of a point of `B` whose stratum has dimension
  `n - 1` are equivalent. This is Tau Ceti's `TauCeti.IsCellLikeOn.ncard_Ioi_eq_one` (Pardon,
  Lemma 6.1.5) read in the antisymmetrization.
* `TauCeti.IsCellLikeOn.ncard_Ioi_toAntisymmetrization_eq_two_of_le`,
  `TauCeti.IsCellLikeOn.antisymmRel_or_antisymmRel_of_lt`: on such a manifold with boundary, if
  the closed stratum of a stratum `s` of dimension `n - 1` contains a point of `U \ B`, the strata
  above `s` form exactly two equivalence classes, so two strata `t` and `t'` above `s` with
  `¬ t ≤ t'` are, up to equivalence, the only ones there. This is
  `TauCeti.IsCellLikeOn.ncard_Ioi_eq_two_of_le` read in the antisymmetrization.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definitions 6.1.1 and 6.1.2, Lemma 6.1.5).
-/

public section

open Set Topology

variable {S : Type*} [Preorder S]

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {σ : X → S}

/-- A stratification by a preorder descends to its antisymmetrization. -/
theorem IsStratification.toAntisymmetrization (hσ : IsStratification σ) :
    IsStratification (_root_.toAntisymmetrization (α := S) (· ≤ ·) ∘ σ) :=
  isStratification_iff.2 fun a ↦ by
    rw [preimage_comp, preimage_toAntisymmetrization_Iic]
    exact isStratification_iff.1 hσ _

namespace IsCellLikeOn

variable {U : Set X} {dim : S → ℤ}

/-- A stratification by a preorder that is cell-like on `U` for `dim` descends to its
antisymmetrization, cell-like on `U` for the dimension of a representative of each class. -/
theorem toAntisymmetrization (h : IsCellLikeOn σ U dim) :
    IsCellLikeOn (_root_.toAntisymmetrization (α := S) (· ≤ ·) ∘ σ) U
      (dim ∘ ofAntisymmetrization (· ≤ ·)) :=
  isCellLikeOn_iff.2 fun a ↦ by
    rw [preimage_comp, preimage_comp, preimage_toAntisymmetrization_Iic,
      preimage_toAntisymmetrization_Iio]
    exact isCellLikeOn_iff.1 h _

/-- In a stratification by a preorder, cell-like on `U` for `dim`, the representative of the class
of a stratum `r` whose closed stratum meets `U` has the dimension of `r`. -/
theorem dim_ofAntisymmetrization_toAntisymmetrization (h : IsCellLikeOn σ U dim) {x : X}
    (hx : x ∈ U) {r : S} (hxr : σ x ≤ r) :
    dim (ofAntisymmetrization (· ≤ ·) (_root_.toAntisymmetrization (· ≤ ·) r)) = dim r :=
  (h.dim_eq_of_antisymmRel hx hxr ((toAntisymmetrization_eq _ _ _).1
    (toAntisymmetrization_ofAntisymmetrization _ _).symm)).symm

variable [Finite S] {x : X} {t t' u : S}

/-- **The diamond property for a preorder, counting.** In a stratification by a finite preorder,
cell-like on `U` for `dim`, let `x ∈ U` and let `u` lie above `σ x` with
`dim u = dim (σ x) + 2`. Then the strata strictly between `σ x` and `u` fall into exactly two
equivalence classes: the interval between the classes of `σ x` and `u` in the antisymmetrization
has two elements. -/
theorem ncard_Ioo_toAntisymmetrization_eq_two (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) (hx : x ∈ U) (hu : σ x < u) (hdim : dim u = dim (σ x) + 2) :
    (Ioo (_root_.toAntisymmetrization (· ≤ ·) (σ x))
      (_root_.toAntisymmetrization (· ≤ ·) u)).ncard = 2 := by
  refine h.toAntisymmetrization.ncard_Ioo_eq_two hσ.toAntisymmetrization hx
    (toAntisymmetrization_lt_toAntisymmetrization_iff.2 hu) ?_
  simp only [Function.comp_apply]
  rw [h.dim_ofAntisymmetrization_toAntisymmetrization hx hu.le,
    h.dim_ofAntisymmetrization_toAntisymmetrization hx le_rfl, hdim]

/-- **The diamond property for a preorder.** In a stratification by a finite preorder, cell-like on
`U` for `dim`, let `x ∈ U`, let `u` lie above `σ x` with `dim u = dim (σ x) + 2`, and let `t`
and `t'` lie strictly between `σ x` and `u` with `¬ t ≤ t'`. Then every stratum strictly
between `σ x` and `u` is equivalent to `t` or to `t'`. -/
theorem antisymmRel_or_antisymmRel_of_mem_Ioo (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) (hx : x ∈ U) (ht : t ∈ Ioo (σ x) u) (ht' : t' ∈ Ioo (σ x) u)
    (htt' : ¬t ≤ t') (hdim : dim u = dim (σ x) + 2) {r : S} (hr : r ∈ Ioo (σ x) u) :
    AntisymmRel (· ≤ ·) r t ∨ AntisymmRel (· ≤ ·) r t' := by
  let q : S → Antisymmetrization S (· ≤ ·) := _root_.toAntisymmetrization (· ≤ ·)
  have hq {r : S} (hr : r ∈ Ioo (σ x) u) : q r ∈ Ioo (q (σ x)) (q u) :=
    ⟨toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.1,
      toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.2⟩
  have hne : q t ≠ q t' := fun he ↦ htt' ((toAntisymmetrization_eq _ _ _).1 he).le
  -- The two classes of `t` and `t'` fill the interval, which has two elements.
  have hIoo : ({q t, q t'} : Set _) = Ioo (q (σ x)) (q u) :=
    eq_of_subset_of_ncard_le (insert_subset (hq ht) (singleton_subset_iff.2 (hq ht')))
      (by rw [h.ncard_Ioo_toAntisymmetrization_eq_two hσ hx (ht.1.trans ht.2) hdim,
        ncard_pair hne])
  have hr' := hq hr
  rw [← hIoo, mem_insert_iff, mem_singleton_iff] at hr'
  exact hr'.imp (toAntisymmetrization_eq _ _ _).1 (toAntisymmetrization_eq _ _ _).1

/-- **One stratum above a boundary face, for a preorder.** In a stratification by a finite
preorder, cell-like on a manifold with boundary `(U, B)` of dimension `n` for `dim`, let `x ∈ B`
lie in a stratum of dimension `n - 1`. Then any two strata `t` and `t'` above `σ x` are
equivalent. This is `TauCeti.IsCellLikeOn.ncard_Ioi_eq_one` read in the antisymmetrization. -/
theorem antisymmRel_of_lt_of_mem (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    {B : Set X} {n : ℤ} (hU : IsManifoldBoundaryPair U B n) (hxB : x ∈ B)
    (hdim : dim (σ x) + 1 = n) (ht : σ x < t) (ht' : σ x < t') :
    AntisymmRel (· ≤ ·) t t' := by
  let q : S → Antisymmetrization S (· ≤ ·) := _root_.toAntisymmetrization (· ≤ ·)
  have hone : (Ioi (q (σ x))).ncard = 1 := by
    refine h.toAntisymmetrization.ncard_Ioi_eq_one hσ.toAntisymmetrization hU hxB ?_
    simp only [Function.comp_apply]
    rw [h.dim_ofAntisymmetrization_toAntisymmetrization (hU.subset hxB) le_rfl, hdim]
  obtain ⟨a, ha⟩ := ncard_eq_one.1 hone
  have hq {r : S} (hr : σ x < r) : q r = a := by
    rw [← mem_singleton_iff, ← ha]
    exact toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr
  exact (toAntisymmetrization_eq _ _ _).1 ((hq ht).trans (hq ht').symm)

/-- **Two strata above an interior face, for a preorder, counting.** In a stratification by a
finite preorder, cell-like on a manifold with boundary `(U, B)` of dimension `n` for `dim`, let
`s` have dimension `n - 1`, and let its closed stratum contain a point `x ∈ U \ B`. Then the
strata above `s` fall into exactly two equivalence classes. This is
`TauCeti.IsCellLikeOn.ncard_Ioi_eq_two_of_le` read in the antisymmetrization. -/
theorem ncard_Ioi_toAntisymmetrization_eq_two_of_le (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) {B : Set X} {n : ℤ} (hU : IsManifoldBoundaryPair U B n)
    (hx : x ∈ U) (hxB : x ∉ B) {s : S} (hs : σ x ≤ s) (hdim : dim s + 1 = n) :
    (Ioi (_root_.toAntisymmetrization (· ≤ ·) s)).ncard = 2 := by
  refine h.toAntisymmetrization.ncard_Ioi_eq_two_of_le hσ.toAntisymmetrization hU hx hxB
    (toAntisymmetrization_le_toAntisymmetrization_iff.2 hs) ?_
  simp only [Function.comp_apply]
  rw [h.dim_ofAntisymmetrization_toAntisymmetrization hx hs, hdim]

/-- **Two strata above an interior face, for a preorder.** In a stratification by a finite
preorder, cell-like on a manifold with boundary `(U, B)` of dimension `n` for `dim`, let `s` have
dimension `n - 1`, let its closed stratum contain a point `x ∈ U \ B`, and let `t` and `t'` lie
above `s` with `¬ t ≤ t'`. Then every stratum above `s` is equivalent to `t` or to `t'`. -/
theorem antisymmRel_or_antisymmRel_of_lt (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    {B : Set X} {n : ℤ} (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) {s : S}
    (hs : σ x ≤ s) (hdim : dim s + 1 = n) (ht : s < t) (ht' : s < t') (htt' : ¬t ≤ t') {r : S}
    (hr : s < r) : AntisymmRel (· ≤ ·) r t ∨ AntisymmRel (· ≤ ·) r t' := by
  let q : S → Antisymmetrization S (· ≤ ·) := _root_.toAntisymmetrization (· ≤ ·)
  have hq {r : S} (hr : s < r) : q r ∈ Ioi (q s) :=
    toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr
  have hne : q t ≠ q t' := fun he ↦ htt' ((toAntisymmetrization_eq _ _ _).1 he).le
  -- The two classes of `t` and `t'` fill the interval, which has two elements.
  have hIoi : ({q t, q t'} : Set _) = Ioi (q s) :=
    eq_of_subset_of_ncard_le (insert_subset (hq ht) (singleton_subset_iff.2 (hq ht')))
      (by rw [h.ncard_Ioi_toAntisymmetrization_eq_two_of_le hσ hU hx hxB hs hdim,
        ncard_pair hne])
  have hr' := hq hr
  rw [← hIoi, mem_insert_iff, mem_singleton_iff] at hr'
  exact hr'.imp (toAntisymmetrization_eq _ _ _).1 (toAntisymmetrization_eq _ _ _).1

end IsCellLikeOn

end TauCeti

end
