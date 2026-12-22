/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Partial equivalences: ranges, extensions, and transport of functions

A partial equivalence `e` defined on all of `α` has its target as range
(`PartialEquiv.range_eq_target_of_source_eq_univ`).

If `f` agrees with `g ∘ e` on the source of `e`, then `f ∘ e.symm` agrees with `g` on the target
of `e` (`PartialEquiv.eqOn_comp_symm_of_eqOn`). Along a chart, this turns a formula for a
function on the chart's source into one for its reading on the chart's target.

If `e'` agrees with `e` on the source of `e`, and that source lies in the source of `e'`, then
the target of `e` lies in that of `e'` (`PartialEquiv.target_subset_of_eqOn_of_source_subset`),
and the inverse of `e'` agrees with that of `e` on it
(`PartialEquiv.symm_eqOn_of_eqOn_of_source_subset`).

For a partial equivalence `e : PartialEquiv α β` and a function `χ` on `α`, the function
`χ ∘ e.symm` on `e '' W`, extended by `0` off `e '' W`, takes the value `χ z` at `e z` for each
`z ∈ W` in the source of `e` (`PartialEquiv.indicator_image_comp_symm_apply_self`), and likewise
on the whole target of `e` (`PartialEquiv.indicator_target_comp_symm_apply_self`). They give the
values of extensions by zero along a chart, such as the one of
`PartialDiffeomorph.contMDiff_indicator_image_comp_symm`, at the images of the points of `W`.
-/

public section

open Set

namespace PartialEquiv

variable {α β γ M : Type*} [Zero M] (e : PartialEquiv α β)

/-- A partial equivalence whose source is all of `α` has its target as range. -/
theorem range_eq_target_of_source_eq_univ (h : e.source = univ) : range e = e.target := by
  rw [← image_univ, ← h, e.image_source_eq_target]

/-- If `f` agrees with `g ∘ e` on the source of `e`, then `f ∘ e.symm` agrees with `g` on the
target of `e`. -/
theorem eqOn_comp_symm_of_eqOn {f : α → γ} {g : β → γ} (h : EqOn f (g ∘ e) e.source) :
    EqOn (f ∘ e.symm) g e.target := fun _ hy ↦ by
  rw [Function.comp_apply, h (e.map_target hy), Function.comp_apply, e.right_inv hy]

/-- If `e'` agrees with `e` on the source of `e`, and that source lies in the source of `e'`,
then the target of `e` lies in the target of `e'`. -/
theorem target_subset_of_eqOn_of_source_subset {e' : PartialEquiv α β} (h : EqOn e e' e.source)
    (hs : e.source ⊆ e'.source) : e.target ⊆ e'.target := by
  rw [← e.image_source_eq_target, ← e'.image_source_eq_target, h.image_eq]
  exact image_mono hs

/-- If `e'` agrees with `e` on the source of `e`, and that source lies in the source of `e'`,
then the inverse of `e'` agrees with that of `e` on the target of `e`. -/
theorem symm_eqOn_of_eqOn_of_source_subset {e' : PartialEquiv α β} (h : EqOn e e' e.source)
    (hs : e.source ⊆ e'.source) : EqOn e'.symm e.symm e.target := by
  simpa using (e.isImage_source_target.symm_eq_on_of_inter_eq_of_eqOn (e' := e')
    (by rw [inter_self, inter_eq_right.2 hs]) (by rwa [inter_self])).symm

/-- The function `χ ∘ e.symm` on `e '' W`, extended by `0` off `e '' W`, takes the value `χ z`
at `e z` for each `z ∈ W` in the source of `e`. -/
theorem indicator_image_comp_symm_apply_self (χ : α → M) {W : Set α} {z : α} (hz : z ∈ W)
    (hzs : z ∈ e.source) : (e '' W).indicator (fun y ↦ χ (e.symm y)) (e z) = χ z := by
  rw [indicator_of_mem (mem_image_of_mem _ hz), e.left_inv hzs]

/-- The function `χ ∘ e.symm` on the target of `e`, extended by `0` off it, takes the value `χ z`
at `e z` for each `z` in the source of `e`. -/
theorem indicator_target_comp_symm_apply_self (χ : α → M) {z : α} (hz : z ∈ e.source) :
    e.target.indicator (fun y ↦ χ (e.symm y)) (e z) = χ z := by
  rw [indicator_of_mem (e.map_source hz), e.left_inv hz]

end PartialEquiv

end
