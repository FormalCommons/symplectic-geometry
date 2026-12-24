/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Pushforwards of finitely supported functions

Supplements to `Mathlib/Data/Finsupp/Basic.lean`.

## Main results

* `Finsupp.filter_mapDomain`: filtering the pushforward `Finsupp.mapDomain f g` by a predicate `p`
  is the pushforward of `g` filtered by `p ∘ f`.
* `Finsupp.domCongr_finsetCongr`: renaming a function on finite sets along the equivalence
  `Equiv.finsetCongr e` is the pushforward along the image map `Finset.map e.toEmbedding`.
* `Finsupp.comapDomain_equiv`: the pullback along an equivalence is the pushforward along its
  inverse.
-/

public section

namespace Finsupp

variable {α β M : Type*} [AddCommMonoid M]

/-- Filtering the pushforward of `g` along `f` by `p` is the pushforward of `g` filtered by the
predicate `p ∘ f`. -/
theorem filter_mapDomain (f : α → β) (g : α →₀ M) (p : β → Prop) [DecidablePred p] :
    (mapDomain f g).filter p = mapDomain f (g.filter fun a ↦ p (f a)) := by
  induction g using Finsupp.induction_linear with
  | zero => rw [mapDomain_zero, filter_zero, filter_zero, mapDomain_zero]
  | add g g' hg hg' => rw [mapDomain_add, filter_add, hg, hg', filter_add, mapDomain_add]
  | single a b =>
    rw [mapDomain_single]
    by_cases h : p (f a)
    · rw [filter_single_of_pos _ h, filter_single_of_pos (fun a ↦ p (f a)) h, mapDomain_single]
    · rw [filter_single_of_neg _ h, filter_single_of_neg (fun a ↦ p (f a)) h, mapDomain_zero]

/-- Renaming a finitely supported function on the finite sets of `α` along the equivalence
`Equiv.finsetCongr e` that an equivalence `e : α ≃ β` induces is its pushforward along the image
map `Finset.map e.toEmbedding`. -/
theorem domCongr_finsetCongr (e : α ≃ β) (x : Finset α →₀ M) :
    Finsupp.domCongr (Equiv.finsetCongr e) x = mapDomain (Finset.map e.toEmbedding) x := by
  rw [Finsupp.domCongr_apply, equivMapDomain_eq_mapDomain]
  exact congrArg (mapDomain · x) (funext e.finsetCongr_apply)

/-- The pullback of a finitely supported function along an equivalence `e` is its pushforward
along `e.symm`. -/
@[simp]
theorem comapDomain_equiv (e : α ≃ β) (l : β →₀ M) :
    comapDomain e l e.injective.injOn = mapDomain e.symm l := by
  ext a
  rw [comapDomain_apply, ← equivMapDomain_eq_mapDomain, equivMapDomain_apply, Equiv.symm_symm]

end Finsupp

end
