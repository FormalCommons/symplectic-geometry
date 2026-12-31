/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.CellLike
import TauCeti.Topology.Stratification.Dimension

/-!
# Stratifications by a preorder and its antisymmetrization

Tau Ceti stratifies by a preorder `S` (`TauCeti.IsStratification`, `TauCeti.IsCellLikeOn`), while
Pardon (Definitions 6.1.1 and 6.1.2) stratifies by a poset. This file passes from the first to the
second: composing `σ : X → S` with the quotient map `toAntisymmetrization` to the partial order
`Antisymmetrization S (· ≤ ·)` keeps every closed stratum `σ⁻¹(Iic s)` and every boundary
`σ⁻¹(Iio s)`, so the lemmas that Tau Ceti and this library prove for posets apply to it.

* `preimage_toAntisymmetrization_Iic`, `preimage_toAntisymmetrization_Iio`: the preimages of the
  intervals `Iic a` and `Iio a` of the antisymmetrization are those of a representative of `a`.
* `TauCeti.IsStratification.toAntisymmetrization`,
  `TauCeti.IsCellLikeOn.toAntisymmetrization`: the composite with `toAntisymmetrization` is a
  stratification, and is cell-like on `U` for the dimension `dim ∘ ofAntisymmetrization`.
* `TauCeti.IsCellLikeOn.dim_eq_of_antisymmRel`: two equivalent strata `r` and `r'` have the same
  closed stratum, so where that closed stratum meets `U`, invariance of dimension
  (`TauCeti.IsManifoldBoundaryPair.le_of_mem_nhdsWithin`) gives `dim r = dim r'`. Hence the
  dimension `dim ∘ ofAntisymmetrization` does not depend on the choice of representatives there
  (`TauCeti.IsCellLikeOn.dim_ofAntisymmetrization_toAntisymmetrization`).
* `TauCeti.IsCellLikeOn.antisymmRel_or_antisymmRel_of_mem_Ioo`,
  `TauCeti.IsCellLikeOn.not_le_of_mem_Ioo`: **the diamond property for a preorder.** For
  `x ∈ U` and `u` above `σ x` with `dim u = dim (σ x) + 2`, two strata `t` and `t'` strictly
  between `σ x` and `u` with `¬ t ≤ t'` are, up to equivalence, the only ones there, and
  `¬ t' ≤ t` too. This is `TauCeti.IsCellLikeOn.ncard_Ioo_eq_two` and
  `TauCeti.IsCellLikeOn.dim_eq_add_one_of_mem_Ioo` read in the antisymmetrization. In a preorder
  the hypothesis `t ≠ t'` would not do: a stratum equivalent to `t` but distinct from it has the
  same closed stratum as `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definitions 6.1.1 and 6.1.2, Lemma 6.1.5).
-/

public section

open Set Topology

variable {S : Type*} [Preorder S]

/-- The preimage of `Iic a` in the antisymmetrization is `Iic` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iic (a : Antisymmetrization S (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iic a = Iic (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_le_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

/-- The preimage of `Iio a` in the antisymmetrization is `Iio` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iio (a : Antisymmetrization S (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iio a = Iio (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_lt_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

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

/-- In a stratification by a preorder, cell-like on `U` for `dim`, two equivalent strata `r` and
`r'` (`r ≤ r'` and `r' ≤ r`) have the same dimension as soon as their common closed stratum
meets `U`. -/
theorem dim_eq_of_antisymmRel (h : IsCellLikeOn σ U dim) {x : X} (hx : x ∈ U) {r r' : S}
    (hxr : σ x ≤ r) (hr : AntisymmRel (· ≤ ·) r r') : dim r = dim r' := by
  have h₁ := isCellLikeOn_iff.1 h r
  have h₂ : IsManifoldBoundaryPair (U ∩ σ ⁻¹' Iic r) (U ∩ σ ⁻¹' Iio r) (dim r') := by
    have hIic : σ ⁻¹' Iic r = σ ⁻¹' Iic r' := by ext; simp [hr.le_congr_right]
    have hIio : σ ⁻¹' Iio r = σ ⁻¹' Iio r' := by ext; simp [hr.lt_congr_right]
    rw [hIic, hIio]
    exact isCellLikeOn_iff.1 h r'
  have hxY : x ∈ U ∩ σ ⁻¹' Iic r := ⟨hx, hxr⟩
  exact le_antisymm (h₁.le_of_mem_nhdsWithin h₂ hxY self_mem_nhdsWithin)
    (h₂.le_of_mem_nhdsWithin h₁ hxY self_mem_nhdsWithin)

/-- In a stratification by a preorder, cell-like on `U` for `dim`, the representative of the class
of a stratum `r` whose closed stratum meets `U` has the dimension of `r`. -/
theorem dim_ofAntisymmetrization_toAntisymmetrization (h : IsCellLikeOn σ U dim) {x : X}
    (hx : x ∈ U) {r : S} (hxr : σ x ≤ r) :
    dim (ofAntisymmetrization (· ≤ ·) (_root_.toAntisymmetrization (· ≤ ·) r)) = dim r :=
  (h.dim_eq_of_antisymmRel hx hxr ((toAntisymmetrization_eq _ _ _).1
    (toAntisymmetrization_ofAntisymmetrization _ _).symm)).symm

variable [Finite S] {x : X} {t t' u : S}

/-- **The diamond property for a preorder.** In a stratification by a finite preorder, cell-like on
`U` for `dim`, let `x ∈ U`, let `u` lie above `σ x` with `dim u = dim (σ x) + 2`, and let `t`
and `t'` lie strictly between `σ x` and `u` with `¬ t ≤ t'`. Then every stratum strictly
between `σ x` and `u` is equivalent to `t` or to `t'`. -/
theorem antisymmRel_or_antisymmRel_of_mem_Ioo (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) (hx : x ∈ U) (ht : t ∈ Ioo (σ x) u) (ht' : t' ∈ Ioo (σ x) u)
    (htt' : ¬t ≤ t') (hdim : dim u = dim (σ x) + 2) {r : S} (hr : r ∈ Ioo (σ x) u) :
    AntisymmRel (· ≤ ·) r t ∨ AntisymmRel (· ≤ ·) r t' := by
  let q : S → Antisymmetrization S (· ≤ ·) := _root_.toAntisymmetrization (· ≤ ·)
  have h' : IsCellLikeOn (q ∘ σ) U (dim ∘ ofAntisymmetrization (· ≤ ·)) := h.toAntisymmetrization
  have : Finite (Antisymmetrization S (· ≤ ·)) :=
    Finite.of_surjective q fun a ↦ ⟨_, toAntisymmetrization_ofAntisymmetrization _ a⟩
  have hq {r : S} (hr : r ∈ Ioo (σ x) u) : q r ∈ Ioo ((q ∘ σ) x) (q u) :=
    ⟨toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.1,
      toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.2⟩
  have hdimq : (dim ∘ ofAntisymmetrization (· ≤ ·)) (q u) =
      (dim ∘ ofAntisymmetrization (· ≤ ·)) ((q ∘ σ) x) + 2 := by
    simp only [Function.comp_apply]
    rw [h.dim_ofAntisymmetrization_toAntisymmetrization hx (ht.1.trans ht.2).le,
      h.dim_ofAntisymmetrization_toAntisymmetrization hx le_rfl, hdim]
  have hne : q t ≠ q t' := fun he ↦ htt' ((toAntisymmetrization_eq _ _ _).1 he).le
  -- The two classes of `t` and `t'` fill the interval, which has two elements.
  have hIoo : ({q t, q t'} : Set _) = Ioo ((q ∘ σ) x) (q u) :=
    eq_of_subset_of_ncard_le (insert_subset (hq ht) (singleton_subset_iff.2 (hq ht')))
      (by rw [h'.ncard_Ioo_eq_two hσ.toAntisymmetrization hx ((hq ht).1.trans (hq ht).2) hdimq,
        ncard_pair hne])
  have hr' := hq hr
  rw [← hIoo, mem_insert_iff, mem_singleton_iff] at hr'
  exact hr'.imp (toAntisymmetrization_eq _ _ _).1 (toAntisymmetrization_eq _ _ _).1

omit [Finite S] in
/-- In a stratification by a preorder, cell-like on `U` for `dim`, let `x ∈ U`, let `u`
lie above `σ x` with `dim u = dim (σ x) + 2`, and let `t` and `t'` lie strictly between `σ x`
and `u` with `¬ t ≤ t'`. Then `¬ t' ≤ t` as well: both have dimension `dim (σ x) + 1`. -/
theorem not_le_of_mem_Ioo (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : t ∈ Ioo (σ x) u)
    (ht' : t' ∈ Ioo (σ x) u) (htt' : ¬t ≤ t') (hdim : dim u = dim (σ x) + 2) : ¬t' ≤ t := by
  intro hle
  let q : S → Antisymmetrization S (· ≤ ·) := _root_.toAntisymmetrization (· ≤ ·)
  have h' : IsCellLikeOn (q ∘ σ) U (dim ∘ ofAntisymmetrization (· ≤ ·)) := h.toAntisymmetrization
  -- The dimension of a stratum strictly between `σ x` and `u` is `dim (σ x) + 1`.
  have hdim₁ {r : S} (hr : r ∈ Ioo (σ x) u) : dim r = dim (σ x) + 1 := by
    have := h'.dim_eq_add_one_of_mem_Ioo hx (t := q r) (u := q u)
      ⟨toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.1,
        toAntisymmetrization_lt_toAntisymmetrization_iff.2 hr.2⟩ (by
        simp only [Function.comp_apply]
        rw [h.dim_ofAntisymmetrization_toAntisymmetrization hx (ht.1.trans ht.2).le,
          h.dim_ofAntisymmetrization_toAntisymmetrization hx le_rfl, hdim])
    simp only [Function.comp_apply] at this
    rwa [h.dim_ofAntisymmetrization_toAntisymmetrization hx hr.1.le,
      h.dim_ofAntisymmetrization_toAntisymmetrization hx le_rfl] at this
  -- A point `z` of `U` in the stratum of the class of `t'` would have `dim t' < dim t`.
  have hxt' : x ∈ (q ∘ σ) ⁻¹' Iic (q t') :=
    mem_preimage.2 (toAntisymmetrization_le_toAntisymmetrization_iff.2 ht'.1.le)
  obtain ⟨z, hzU, hz⟩ := h'.inter_preimage_singleton_nonempty_iff.2 ⟨x, hx, hxt'⟩
  have hzt' : AntisymmRel (· ≤ ·) (σ z) t' := (toAntisymmetrization_eq _ _ _).1 hz
  have hlt := h.dim_lt_of_lt hzU (lt_of_le_of_lt hzt'.le (lt_of_le_not_ge hle htt'))
  have := h.dim_eq_of_antisymmRel hzU le_rfl hzt'
  have := hdim₁ ht
  have := hdim₁ ht'
  omega

end IsCellLikeOn

end TauCeti

end
