/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Functions that agree on or off a set, and sequences of maps that agree with their successors

Supplements to `Mathlib/Data/Set/Function.lean`: about two functions that agree on or off a
set, about injective functions, functions that are injective off one point and functions that
take no value at three distinct points, and about a sequence of maps `f : ℕ → α → β` in which
each `f (j + 1)` agrees with `f j` on a set `S j`.

## Main definitions

* `Function.NoThreeCoincide f`: the map `f` takes no value at three distinct points.

## Main results

* `Set.val_comp_codRestrict`: the inclusion of `s` after the corestriction of a map to `s` is the
  map.
* `Set.eq_of_apply_eq_zero_of_forall_notMem_eq`: if `Y` agrees with `X` off `W`, `p` is the only
  zero of `Y` in `W` and the only zero of `X` in `U`, then it is the only zero of `Y` in `U`.
* `Set.EqOn.preimage_eq_of_subset`: if `g` agrees with `f` on `f ⁻¹' s`, and `g` takes no value
  in `T ⊆ s` where `f` takes none in `s`, then `g ⁻¹' T = f ⁻¹' T`.
* `Set.InjOn.ne_of_eq_of_compl_singleton`: if `f` is injective off `i` and `f i = f j` for
  `j ≠ i`, then `f m ≠ f n` for all distinct `m`, `n` other than the pair `i`, `j`.
* `Set.InjOn.noThreeCoincide`: a map that is injective off one point takes no value at three
  distinct points.
* `Set.InjOn.injective_of_compl_singleton`: a map that is injective off `k`, with a value at `k`
  that it takes nowhere else, is injective.
* `Function.Injective.mapsTo_compl_singleton`: an injective map sends the complement of `{a}`
  into the complement of `{f a}`.
* `Set.mapsTo_compl_of_preimage_subset`: if `S` contains the preimage of `T`, then `f` maps `Sᶜ`
  into `Tᶜ`.
* `Set.mapsTo_compl_union_of_preimage_eq`: if `S` and `B` are the preimages of `T` and `B'`, then
  `f` maps `Sᶜ ∪ B` into `Tᶜ ∪ B'`.
* `Set.notMem_compl_union`: a point of `s` outside `t` is outside `sᶜ ∪ t`.
* `Set.apply_notMem_compl_union_of_preimage_eq`: in the setting of
  `Set.mapsTo_compl_union_of_preimage_eq`, a point of `S` outside `B` is sent outside `Tᶜ ∪ B'`.

* `Set.eqOn_of_eqOn_succ`: if the sets `S j` increase, every later map agrees with `f j` on `S j`.
* `Set.mapsTo_Icc_compl_of_eqOn_succ`: if `f (j + 1)` agrees with `f j` on `(-∞, T j]` and maps
  `[T j, T (j + 1)]` outside `K j`, for increasing sets `K j`, then each later `f k` maps
  `[T j, T k]` outside `K j`.
-/

public section

namespace Function

/-- **No three values coincide.** The map `f` takes no value at three distinct points: if
`f a = f b` for distinct `a`, `b`, then `f b ≠ f c` for every `c` other than `a` and `b`. -/
def NoThreeCoincide {ι α : Type*} (f : ι → α) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a = f b → f b ≠ f c

/-- The definition of `Function.NoThreeCoincide`. -/
theorem noThreeCoincide_iff {ι α : Type*} {f : ι → α} :
    NoThreeCoincide f ↔ ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a = f b → f b ≠ f c :=
  Iff.rfl

/-- If `f` takes no value at three distinct points and `f a = f b` for distinct `a`, `b`, then
`f b ≠ f c` for every `c` other than `a` and `b`. -/
theorem NoThreeCoincide.apply_ne {ι α : Type*} {f : ι → α} (hf : NoThreeCoincide f) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : f a = f b) : f b ≠ f c :=
  hf a b c hab hac hbc h

end Function

namespace Set

/-- The inclusion of `s` after the corestriction of `f` to `s` is `f`. -/
theorem val_comp_codRestrict {α β : Type*} (f : α → β) (s : Set β) (h : ∀ x, f x ∈ s) :
    Subtype.val ∘ codRestrict f s h = f :=
  rfl

/-- If `Y` agrees with `X` off `W`, and `p` is the only zero of `Y` in `W` and the only zero of
`X` in `U`, then `p` is the only zero of `Y` in `U`. -/
theorem eq_of_apply_eq_zero_of_forall_notMem_eq {α : Type*} {V : α → Type*} [∀ x, Zero (V x)]
    {X Y : (x : α) → V x} {W U : Set α} {p : α} (hYX : ∀ x ∉ W, Y x = X x)
    (hY : ∀ x ∈ W, Y x = 0 → x = p) (hX : ∀ x ∈ U, X x = 0 → x = p) :
    ∀ x ∈ U, Y x = 0 → x = p := fun x hx hx0 ↦ by
  by_cases hxW : x ∈ W
  · exact hY x hxW hx0
  · exact hX x hx (hYX x hxW ▸ hx0)

/-- If `g` agrees with `f` on `f ⁻¹' s`, and `g` takes no value in `T ⊆ s` at the points where
`f` takes no value in `s`, then `g` and `f` have the same preimage of `T`. -/
theorem EqOn.preimage_eq_of_subset {α β : Type*} {f g : α → β} {s T : Set β}
    (heq : EqOn g f (f ⁻¹' s)) (hT : T ⊆ s) (hg : ∀ x, f x ∉ s → g x ∉ T) :
    g ⁻¹' T = f ⁻¹' T := by
  ext x
  by_cases h : f x ∈ s
  · rw [mem_preimage, mem_preimage, heq h]
  · exact iff_of_false (hg x h) fun hx ↦ h (hT hx)

/-- If `f` is injective off `i` and `f i = f j` for some `j ≠ i`, then `f` takes distinct values
at any two distinct points `m`, `n` that are not the pair `i`, `j` in either order. -/
theorem InjOn.ne_of_eq_of_compl_singleton {ι α : Type*} {f : ι → α} {i j m n : ι}
    (hinj : InjOn f {i}ᶜ) (hij : i ≠ j) (hp : f i = f j) (hmn : m ≠ n)
    (h₁ : m ≠ i ∨ n ≠ j) (h₂ : m ≠ j ∨ n ≠ i) : f m ≠ f n := by
  intro h
  by_cases hm : m = i
  · subst hm
    exact h₁.resolve_left (not_not.2 rfl) (hinj (Ne.symm hij) (Ne.symm hmn) (hp.symm.trans h)).symm
  by_cases hn : n = i
  · subst hn
    exact h₂.resolve_right (not_not.2 rfl) (hinj hm (Ne.symm hij) (h.trans hp))
  exact hmn (hinj hm hn h)

/-- A map `f` that is injective off `i` takes no value at three distinct points. -/
theorem InjOn.noThreeCoincide {ι α : Type*} {f : ι → α} {i : ι} (hinj : InjOn f {i}ᶜ) :
    Function.NoThreeCoincide f := by
  intro m n l hmn hml hnl h
  rw [← h]
  intro h'
  by_cases hm : m = i
  · subst hm
    exact hnl (hinj (Ne.symm hmn) (Ne.symm hml) (h.symm.trans h'))
  by_cases hn : n = i
  · exact hml (hinj hm (fun hl ↦ hnl (hn.trans hl.symm)) h')
  exact hmn (hinj hm hn h)

/-- A map `f` that is injective off `k`, and takes at `k` a value that it takes nowhere else, is
injective. -/
theorem InjOn.injective_of_compl_singleton {ι α : Type*} {f : ι → α} {k : ι}
    (hf : InjOn f {k}ᶜ) (hk : ∀ j, j ≠ k → f k ≠ f j) : Function.Injective f := by
  rw [← injOn_univ, ← union_compl_self {k}, singleton_union, injOn_insert (notMem_compl_iff.2 rfl)]
  exact ⟨hf, fun ⟨j, hj, h⟩ ↦ hk j hj h.symm⟩

/-- An injective map `f` sends every point other than `a` to a point other than `f a`. -/
theorem _root_.Function.Injective.mapsTo_compl_singleton {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (a : α) : MapsTo f {a}ᶜ {f a}ᶜ :=
  fun _ hx h ↦ hx (mem_singleton_iff.2 (hf (mem_singleton_iff.1 h)))

/-- If `S` contains the preimage under `f` of `T`, then `f` maps `Sᶜ` into `Tᶜ`. -/
theorem mapsTo_compl_of_preimage_subset {α β : Type*} {f : α → β} {S : Set α} {T : Set β}
    (hS : f ⁻¹' T ⊆ S) : MapsTo f Sᶜ Tᶜ :=
  fun _ hx hxT ↦ hx (hS hxT)

/-- If `S` and `B` are the preimages under `f` of `T` and `B'`, then `f` maps `Sᶜ ∪ B` into
`Tᶜ ∪ B'`. -/
theorem mapsTo_compl_union_of_preimage_eq {α β : Type*} {f : α → β} {S B : Set α}
    {T B' : Set β} (hS : f ⁻¹' T = S) (hB : f ⁻¹' B' = B) : MapsTo f (Sᶜ ∪ B) (Tᶜ ∪ B') := by
  rw [← hS, ← hB, ← preimage_compl, ← preimage_union]
  exact mapsTo_preimage _ _

/-- A point of `s` that is not in `t` is not in `sᶜ ∪ t`. -/
theorem notMem_compl_union {α : Type*} {s t : Set α} {x : α} (hs : x ∈ s) (ht : x ∉ t) :
    x ∉ sᶜ ∪ t :=
  fun h ↦ h.elim (· hs) ht

/-- If `S` and `B` are the preimages under `f` of `T` and `B'`, then `f` sends a point of `S`
outside `B` to a point outside `Tᶜ ∪ B'`. -/
theorem apply_notMem_compl_union_of_preimage_eq {α β : Type*} {f : α → β} {S B : Set α}
    {T B' : Set β} (hS : f ⁻¹' T = S) (hB : f ⁻¹' B' = B) {x : α} (hxS : x ∈ S) (hxB : x ∉ B) :
    f x ∉ Tᶜ ∪ B' := by
  rw [← mem_preimage, preimage_union, preimage_compl, hS, hB]
  exact notMem_compl_union hxS hxB

variable {α β : Type*} {f : ℕ → α → β}

/-- If each `f (j + 1)` agrees with `f j` on `S j`, and the sets `S j` increase, then every later
`f k` agrees with `f j` on `S j`. -/
theorem eqOn_of_eqOn_succ {S : ℕ → Set α} (hS : Monotone S)
    (hf : ∀ j, EqOn (f (j + 1)) (f j) (S j)) {j k : ℕ} (hjk : j ≤ k) :
    EqOn (f k) (f j) (S j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact eqOn_refl _ _
  | succ k hjk ih => exact fun t ht ↦ (hf k (hS hjk ht)).trans (ih ht)

/-- If each `f (j + 1)` agrees with `f j` on `(-∞, T j]` and maps `[T j, T (j + 1)]` outside
`K j`, for an increasing family of sets `K`, then every later `f k` maps `[T j, T k]` outside
`K j`. -/
theorem mapsTo_Icc_compl_of_eqOn_succ [LinearOrder α] {T : ℕ → α} {K : ℕ → Set β}
    (hK : Monotone K) (hf : ∀ j, EqOn (f (j + 1)) (f j) (Iic (T j)))
    (hfK : ∀ j, MapsTo (f (j + 1)) (Icc (T j) (T (j + 1))) (K j)ᶜ) {j k : ℕ} (hjk : j < k) :
    MapsTo (f k) (Icc (T j) (T k)) (K j)ᶜ := by
  induction k, hjk using Nat.le_induction with
  | base => exact hfK j
  | succ k hjk ih =>
    intro t ht
    rcases le_total t (T k) with htk | htk
    · rw [mem_compl_iff, hf k htk]
      exact ih ⟨ht.1, htk⟩
    · exact fun h ↦ hfK k ⟨htk, ht.2⟩ (hK (by omega) h)

end Set

end
