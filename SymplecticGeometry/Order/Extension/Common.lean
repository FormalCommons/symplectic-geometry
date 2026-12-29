/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Extension.Linear
import SymplecticGeometry.Order.Extension.Linear

/-!
# A common linear extension of two orders that agree on their overlap

Let `f : α → γ` and `g : β → γ` be injective maps from two partial orders into a type `γ`, such
that the two orders agree where the images of `f` and `g` meet: if `f a = g b` and `f a' = g b'`,
then `a ≤ a' ↔ b ≤ b'`. Then `γ` carries a linear order for which both `f` and `g` are strictly
monotone (`exists_linearOrder_strictMono_of_le_iff_le`). Gluing two ordered simplicial complexes
along a common subcomplex needs such an order on the vertices of the result. With `g = f`, this
gives a linear order on `γ` for which a single injective `f` is strictly monotone
(`exists_linearOrder_strictMono_of_injective`). `Function.Injective.extendLinearOrder` chooses
such an order, and `Function.Injective.strictMono_extendLinearOrder` says that `f` is strictly
monotone for it.

The proof writes down a partial order on `γ`: `c ≤ d` when one can go from `c` to `d` by a step
up in `α`, then a step up in `β`, then a step up in `α`, each step possibly trivial. A longer
alternation of steps can be shortened, since a step up in one order between two points of the
overlap is a step up in the other; this gives transitivity, and the same argument shows that a
cycle of steps is constant, which gives antisymmetry. Szpilrajn's extension theorem, as Mathlib's
`LinearExtension`, then extends this partial order to a linear order.

## Main definitions

* `Function.Injective.extendLinearOrder`: for an injective map `f : α → γ` from a partial order, a
  chosen linear order on `γ` for which `f` is strictly monotone.

## References

* [E. Szpilrajn, *Sur l'extension de l'ordre partiel*][Szpilrajn1930]
* [C. P. Rourke and B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1--2
-/

public section

open Function

variable {α β γ : Type*} [PartialOrder α] [PartialOrder β]

namespace CommonLinearExtension

/-- A possibly trivial step up along `f`: `c = d`, or `c = f a` and `d = f a'` with `a ≤ a'`. -/
private def Step (f : α → γ) (c d : γ) : Prop :=
  c = d ∨ ∃ a a', f a = c ∧ f a' = d ∧ a ≤ a'

private theorem Step.refl (f : α → γ) (c : γ) : Step f c c := .inl rfl

private theorem Step.trans {f : α → γ} (hf : Injective f) {c d e : γ} :
    Step f c d → Step f d e → Step f c e := by
  rintro (rfl | ⟨a, a', rfl, rfl, h⟩) hde
  · exact hde
  rcases hde with rfl | ⟨b, b', hb, rfl, h'⟩
  · exact .inr ⟨a, a', rfl, rfl, h⟩
  · exact .inr ⟨a, b', rfl, rfl, h.trans ((hf hb).symm ▸ h')⟩

private theorem Step.antisymm {f : α → γ} (hf : Injective f) {c d : γ} :
    Step f c d → Step f d c → c = d := by
  rintro (rfl | ⟨a, a', rfl, rfl, h⟩) (h' | ⟨b, b', hb, hb', h'⟩)
  any_goals rfl
  · exact h'.symm
  · rw [hf hb, hf hb'] at h'
    rw [le_antisymm h h']

/-- A step along `f` whose ends are in the range of `g` is a step along `g`, when the orders
agree on the overlap. -/
private theorem Step.transfer {f : α → γ} {g : β → γ}
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {c d : γ}
    (h : Step f c d) (hc : c ∈ Set.range g) (hd : d ∈ Set.range g) : Step g c d := by
  rcases h with rfl | ⟨a, a', rfl, rfl, h⟩
  · exact .refl g _
  obtain ⟨b, hb⟩ := hc
  obtain ⟨b', hb'⟩ := hd
  exact .inr ⟨b, b', hb, hb', (hfg a a' b b' hb.symm hb'.symm).1 h⟩

private theorem Step.mem_range {f : α → γ} {c d : γ} (h : Step f c d) (hcd : c ≠ d) :
    c ∈ Set.range f ∧ d ∈ Set.range f := by
  rcases h with rfl | ⟨a, a', rfl, rfl, -⟩
  · exact (hcd rfl).elim
  · exact ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩

variable {f : α → γ} {g : β → γ}

/-- A step along `g`, then along `f`, then along `g`, can be replaced by steps along `f`, `g`,
`f`. -/
private theorem step_step_step (hg : Injective g)
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {p q r s : γ}
    (hpq : Step g p q) (hqr : Step f q r) (hrs : Step g r s) :
    ∃ x y, Step f p x ∧ Step g x y ∧ Step f y s := by
  by_cases hqr' : q = r
  · subst hqr'
    exact ⟨p, s, .refl f p, hpq.trans hg hrs, .refl f s⟩
  by_cases hpq' : p = q
  · subst hpq'
    exact ⟨r, s, hqr, hrs, .refl f s⟩
  by_cases hrs' : r = s
  · subst hrs'
    exact ⟨p, q, .refl f p, hpq, hqr⟩
  have hqr'' := hqr.transfer hfg (hpq.mem_range hpq').2 (hrs.mem_range hrs').1
  exact ⟨p, s, .refl f p, (hpq.trans hg hqr'').trans hg hrs, .refl f s⟩

/-- A step along `g` followed by a step back along `f` is trivial. -/
private theorem eq_of_step_step (hg : Injective g)
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {x y : γ}
    (hxy : Step g x y) (hyx : Step f y x) : x = y := by
  by_contra hne
  exact hne <| hxy.antisymm hg <|
    hyx.transfer hfg (hxy.mem_range hne).2 (hxy.mem_range hne).1

/-- In a cycle of steps along `g`, `f` and `g`, the step along `f` is trivial. -/
private theorem eq_of_step_step_step (hf : Injective f) (hg : Injective g)
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {p q r : γ}
    (hpq : Step g p q) (hqr : Step f q r) (hrp : Step g r p) : q = r := by
  by_cases hpq' : p = q
  · subst hpq'
    exact eq_of_step_step hf (fun b b' a a' h h' ↦ (hfg a a' b b' h.symm h'.symm).symm)
      hqr hrp
  by_cases hrp' : r = p
  · subst hrp'
    exact (eq_of_step_step hg hfg hpq hqr).symm
  by_contra hqr'
  have h := hqr.transfer hfg (hpq.mem_range hpq').2 (hrp.mem_range hrp').1
  exact hqr' <| h.antisymm hg <| hrp.trans hg hpq

variable (f g) in
/-- The relation on `γ` generated by the orders of `α` and `β`: steps along `f`, `g`, `f`. -/
private def Rel (c d : γ) : Prop :=
  ∃ p q, Step f c p ∧ Step g p q ∧ Step f q d

private theorem Rel.refl (c : γ) : Rel f g c c :=
  ⟨c, c, .refl f c, .refl g c, .refl f c⟩

private theorem Rel.trans (hf : Injective f) (hg : Injective g)
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {c d e : γ}
    (hcd : Rel f g c d) (hde : Rel f g d e) : Rel f g c e := by
  obtain ⟨p, q, hcp, hpq, hqd⟩ := hcd
  obtain ⟨r, s, hdr, hrs, hse⟩ := hde
  obtain ⟨x, y, hpx, hxy, hys⟩ := step_step_step hg hfg hpq (hqd.trans hf hdr) hrs
  exact ⟨x, y, hcp.trans hf hpx, hxy, hys.trans hf hse⟩

private theorem Rel.antisymm (hf : Injective f) (hg : Injective g)
    (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) {c d : γ}
    (hcd : Rel f g c d) (hdc : Rel f g d c) : c = d := by
  obtain ⟨p, q, hcp, hpq, hqd⟩ := hcd
  obtain ⟨r, s, hdr, hrs, hsc⟩ := hdc
  obtain ⟨x, y, hpx, hxy, hys⟩ := step_step_step hg hfg hpq (hqd.trans hf hdr) hrs
  obtain rfl := eq_of_step_step hg hfg hxy (((hys.trans hf hsc).trans hf hcp).trans hf hpx)
  obtain rfl := hpx.antisymm hf ((hys.trans hf hsc).trans hf hcp)
  obtain rfl := hcp.antisymm hf (hys.trans hf hsc)
  obtain rfl := hys.antisymm hf hsc
  obtain rfl := eq_of_step_step_step hf hg hfg hpq (hqd.trans hf hdr) hrs
  obtain rfl := hqd.antisymm hf hdr
  exact hpq.antisymm hg hrs

end CommonLinearExtension

open CommonLinearExtension in
/-- **A common linear extension.** Let `f : α → γ` and `g : β → γ` be injective maps from two
partial orders, such that the orders agree on the overlap of their images: whenever `f a = g b`
and `f a' = g b'`, `a ≤ a' ↔ b ≤ b'`. Then `γ` has a linear order for which `f` and `g` are both
strictly monotone. -/
theorem exists_linearOrder_strictMono_of_le_iff_le {f : α → γ} {g : β → γ} (hf : Injective f)
    (hg : Injective g) (hfg : ∀ a a' b b', f a = g b → f a' = g b' → (a ≤ a' ↔ b ≤ b')) :
    ∃ _ : LinearOrder γ, StrictMono f ∧ StrictMono g := by
  let : PartialOrder γ :=
    { le := Rel f g
      le_refl := Rel.refl
      le_trans := fun _ _ _ ↦ Rel.trans hf hg hfg
      le_antisymm := fun _ _ ↦ Rel.antisymm hf hg hfg }
  have hφ : StrictMono (TauCeti.linearExtensionEquiv (S := γ)) := by
    rw [TauCeti.coe_linearExtensionEquiv]
    exact TauCeti.strictMono_toLinearExtension
  -- The order lifted along `linearExtensionEquiv` compares two points as their images do, by
  -- definition, so `hφ` gives the strict inequalities; and `≤` on `γ` is `Rel f g`, by the
  -- definition of the partial order above, so a triple of steps proves it.
  refine ⟨LinearOrder.lift' _ TauCeti.linearExtensionEquiv.injective, fun a a' h ↦ hφ ?_,
    fun b b' h ↦ hφ ?_⟩
  · refine lt_of_le_of_ne ⟨f a', f a', .inr ⟨a, a', rfl, rfl, h.le⟩, .refl g _, .refl f _⟩ ?_
    exact hf.ne h.ne
  · refine lt_of_le_of_ne ⟨g b, g b', .refl f _, .inr ⟨b, b', rfl, rfl, h.le⟩, .refl f _⟩ ?_
    exact hg.ne h.ne

/-- **A linear order along an injective map.** For an injective map `f : α → γ` from a partial
order, `γ` has a linear order for which `f` is strictly monotone. -/
theorem exists_linearOrder_strictMono_of_injective {f : α → γ} (hf : Injective f) :
    ∃ _ : LinearOrder γ, StrictMono f := by
  obtain ⟨o, hmono, -⟩ := exists_linearOrder_strictMono_of_le_iff_le hf hf
    fun _ _ _ _ hab hab' ↦ by rw [hf hab, hf hab']
  exact ⟨o, hmono⟩

namespace Function.Injective

/-- For an injective map `f : α → γ` from a partial order, a linear order on `γ` for which `f` is
strictly monotone (`Function.Injective.strictMono_extendLinearOrder`). It is chosen, and is not an
instance. -/
@[implicit_reducible]
noncomputable def extendLinearOrder {f : α → γ} (hf : Injective f) : LinearOrder γ :=
  (exists_linearOrder_strictMono_of_injective hf).choose

/-- An injective map `f : α → γ` from a partial order is strictly monotone for the linear order
`hf.extendLinearOrder` on `γ`. -/
theorem strictMono_extendLinearOrder {f : α → γ} (hf : Injective f) :
    letI := hf.extendLinearOrder
    StrictMono f :=
  (exists_linearOrder_strictMono_of_injective hf).choose_spec

end Function.Injective
