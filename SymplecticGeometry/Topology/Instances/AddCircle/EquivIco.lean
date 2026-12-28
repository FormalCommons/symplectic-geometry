/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
import SymplecticGeometry.Algebra.BigOperators.Regroup

/-!
# Points of `AddCircle` read in a period interval

`AddCircle.equivIco p c` reads a point of `AddCircle p` as its representative in `[c, c + p)`.
This file says when that representative is a given point of the interval, and uses it to regroup
a product over objects that carry a level and a point of `γ × AddCircle p` by the levels and by
finitely many points of `γ × [c, c + p)`.

## Main results

* `AddCircle.val_equivIco_eq_iff_of_mem`: for `x ∈ [c, c + p)`, the representative of `t` in
  `[c, c + p)` is `x` exactly when `t` is the image of `x`.
* `AddCircle.mk_fst_equivIco_coe_snd_of_mem`, `AddCircle.mk_fst_equivIco_snd_mem_of_mem_image`: a
  point of `γ × [c, c + p)` is the representative of its image in `γ × AddCircle p`.
* `AddCircle.imageMkEquivOfMem`, `Finset.prod_image_mk_addCircle_equivIco`: a finite set of
  points of `γ × [c, c + p)` is equivalent to its image in `γ × AddCircle p`, and a product over
  the set is a product over that image.
* `Finset.prod_filter_eq_prod_prod_prod_filter_addCircle_of_eq_one`, and its additive form
  `Finset.sum_filter_eq_sum_sum_sum_filter_addCircle_of_eq_zero`: a product over the `a` with
  `q a`, regrouped by the level `i a` and the point `(s₀ a, t₀ a)`, read in `γ × [c, c + p)`
  (`Finset.prod_eq_prod_prod_prod_filter_of_eq_one`).
-/

public section

open Set

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜]
  {p : 𝕜} [Fact (0 < p)] {c x : 𝕜}

/-- For `x ∈ [c, c + p)`, the representative in `[c, c + p)` of a point `t` of `AddCircle p` is
`x` exactly when `t` is the image of `x`. -/
theorem val_equivIco_eq_iff_of_mem (hx : x ∈ Ico c (c + p)) {t : AddCircle p} :
    (equivIco p c t : 𝕜) = x ↔ t = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, coe_equivIco]
  · rw [h, equivIco_coe_of_mem hx]

/-- A point `z` of `γ × 𝕜` with `z.2 ∈ [c, c + p)` is the point `(z.1, t)`, where `t` is the
representative in `[c, c + p)` of the image of `z.2` in `AddCircle p`. -/
theorem mk_fst_equivIco_coe_snd_of_mem {γ : Type*} {z : γ × 𝕜} (hz : z.2 ∈ Ico c (c + p)) :
    (z.1, (equivIco p c z.2 : 𝕜)) = z := by
  refine Prod.ext rfl ?_
  rw [equivIco_coe_of_mem hz]

/-- Let `S` be a finite set of points of `γ × [c, c + p)`. If `y` is the image of a point of `S`
in `γ × AddCircle p`, then the point `(y.1, t)`, where `t` is the representative of `y.2` in
`[c, c + p)`, lies in `S`. -/
theorem mk_fst_equivIco_snd_mem_of_mem_image {γ : Type*} [DecidableEq (γ × AddCircle p)]
    {S : Finset (γ × 𝕜)} (hS : ∀ z ∈ S, z.2 ∈ Ico c (c + p)) {y : γ × AddCircle p}
    (hy : y ∈ S.image fun z ↦ (z.1, (z.2 : AddCircle p))) :
    (y.1, (equivIco p c y.2 : 𝕜)) ∈ S := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  rwa [mk_fst_equivIco_coe_snd_of_mem (hS z hz)]

/-- Let `S` be a finite set of points of `γ × [c, c + p)`. Its image in `γ × AddCircle p` under
`(s, t) ↦ (s, ↑t)` is equivalent to `S`, by the map that reads the second coordinate of a point
of the image as its representative in `[c, c + p)`. -/
noncomputable def imageMkEquivOfMem {γ : Type*} [DecidableEq (γ × AddCircle p)]
    {S : Finset (γ × 𝕜)} (hS : ∀ z ∈ S, z.2 ∈ Ico c (c + p)) :
    (S.image fun z ↦ (z.1, (z.2 : AddCircle p))) ≃ S where
  toFun y := ⟨(y.val.1, equivIco p c y.val.2), mk_fst_equivIco_snd_mem_of_mem_image hS y.property⟩
  invFun z := ⟨(z.val.1, z.val.2), Finset.mem_image_of_mem _ z.property⟩
  left_inv _ := Subtype.ext (Prod.ext rfl coe_equivIco)
  right_inv z := Subtype.ext (mk_fst_equivIco_coe_snd_of_mem (hS _ z.property))

theorem imageMkEquivOfMem_apply {γ : Type*} [DecidableEq (γ × AddCircle p)]
    {S : Finset (γ × 𝕜)} (hS : ∀ z ∈ S, z.2 ∈ Ico c (c + p))
    (y : S.image fun z ↦ (z.1, (z.2 : AddCircle p))) :
    imageMkEquivOfMem hS y =
      ⟨(y.val.1, equivIco p c y.val.2), mk_fst_equivIco_snd_mem_of_mem_image hS y.property⟩ :=
  (rfl)

@[simp]
theorem coe_imageMkEquivOfMem_apply {γ : Type*} [DecidableEq (γ × AddCircle p)]
    {S : Finset (γ × 𝕜)} (hS : ∀ z ∈ S, z.2 ∈ Ico c (c + p))
    (y : S.image fun z ↦ (z.1, (z.2 : AddCircle p))) :
    (imageMkEquivOfMem hS y : γ × 𝕜) = (y.val.1, (equivIco p c y.val.2 : 𝕜)) :=
  (rfl)

@[simp]
theorem coe_imageMkEquivOfMem_symm_apply {γ : Type*} [DecidableEq (γ × AddCircle p)]
    {S : Finset (γ × 𝕜)} (hS : ∀ z ∈ S, z.2 ∈ Ico c (c + p)) (z : S) :
    ((imageMkEquivOfMem hS).symm z : γ × AddCircle p) = (z.val.1, (z.val.2 : AddCircle p)) :=
  (rfl)

end AddCircle

namespace Finset

variable {𝕜 : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜]
  {p : 𝕜} [Fact (0 < p)]

/-- **A product regrouped by a level and a point of `γ × AddCircle p`.** Let the elements `a` of a
finite type with `q a` have levels `i a : ι`, in a finite type, and points `(s₀ a, t₀ a)` of
`γ × AddCircle p`, and let `Q j` be finite sets of points of `γ × [c, c + p)`. If `G a = 1` at
every `a` with `q a` whose point, read in `γ × [c, c + p)`, is not in `Q (i a)`, then the product
of `G` over the `a` with `q a` is the product over the levels `j` and the points `z ∈ Q j` of the
products of `G` over the `a` with `q a`, level `j` and point `z`. -/
@[to_additive /-- **A sum regrouped by a level and a point of `γ × AddCircle p`.** Let the
elements `a` of a finite type with `q a` have levels `i a : ι`, in a finite type, and points
`(s₀ a, t₀ a)` of `γ × AddCircle p`, and let `Q j` be finite sets of points of `γ × [c, c + p)`.
If `G a = 0` at every `a` with `q a` whose point, read in `γ × [c, c + p)`, is not in `Q (i a)`,
then the sum of `G` over the `a` with `q a` is the sum over the levels `j` and the points
`z ∈ Q j` of the sums of `G` over the `a` with `q a`, level `j` and point `z`. -/]
theorem prod_filter_eq_prod_prod_prod_filter_addCircle_of_eq_one {α β γ ι : Type*} [Fintype α]
    [CommMonoid β] [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    [DecidableEq (AddCircle p)] (q : α → Prop) [DecidablePred q] (i : α → ι) (s₀ : α → γ)
    (t₀ : α → AddCircle p) (c : 𝕜) (Q : ι → Finset (γ × 𝕜))
    (hQ : ∀ j, ∀ z ∈ Q j, z.2 ∈ Set.Ico c (c + p)) (G : α → β)
    (hG : ∀ a, q a → (s₀ a, (AddCircle.equivIco p c (t₀ a) : 𝕜)) ∉ Q (i a) → G a = 1) :
    ∏ a with q a, G a =
      ∏ j, ∏ z ∈ Q j, ∏ a with q a ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, G a := by
  rw [prod_eq_prod_prod_prod_filter_of_eq_one _ i
    (fun a ↦ (s₀ a, (AddCircle.equivIco p c (t₀ a) : 𝕜))) Q G
    fun a ha ↦ hG a (mem_filter.1 ha).2]
  refine prod_congr rfl fun j _ ↦ prod_congr rfl fun z hz ↦ ?_
  simp only [filter_filter, Prod.ext_iff, AddCircle.val_equivIco_eq_iff_of_mem (hQ j z hz)]

/-- Let `S` be a finite set of points of `γ × [c, c + p)`. The product of `f` over `S` is the
product, over the image of `S` in `γ × AddCircle p` under `(s, t) ↦ (s, ↑t)`, of `f` at the point
`(y.1, t)`, where `t` is the representative of `y.2` in `[c, c + p)`. -/
@[to_additive /-- Let `S` be a finite set of points of `γ × [c, c + p)`. The sum of `f` over `S`
is the sum, over the image of `S` in `γ × AddCircle p` under `(s, t) ↦ (s, ↑t)`, of `f` at the
point `(y.1, t)`, where `t` is the representative of `y.2` in `[c, c + p)`. -/]
theorem prod_image_mk_addCircle_equivIco {β γ : Type*} [CommMonoid β]
    [DecidableEq (γ × AddCircle p)] {c : 𝕜} {S : Finset (γ × 𝕜)}
    (hS : ∀ z ∈ S, z.2 ∈ Set.Ico c (c + p)) (f : γ × 𝕜 → β) :
    ∏ y ∈ S.image (fun z ↦ (z.1, (z.2 : AddCircle p))), f (y.1, AddCircle.equivIco p c y.2) =
      ∏ z ∈ S, f z := by
  rw [← prod_coe_sort, ← prod_coe_sort S]
  exact Fintype.prod_equiv (AddCircle.imageMkEquivOfMem hS) _ _ fun y ↦ by
    rw [AddCircle.coe_imageMkEquivOfMem_apply]

end Finset
