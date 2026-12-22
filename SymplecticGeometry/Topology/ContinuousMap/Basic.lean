/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.ContinuousMap.CodRestrict
import SymplecticGeometry.Data.Set.Function
import TauCeti.Data.Set.Image

/-!
# Corestriction and inclusion of bundled continuous maps

A complement to Tau Ceti's `TauCeti/Topology/ContinuousMap/CodRestrict.lean`, which defines
`ContinuousMap.codRestrict`: a continuous map `f : C(α, β)` whose values lie in a set
`s : Set β`, seen as a continuous map `C(α, s)`, and to Mathlib's
`Mathlib/Topology/ContinuousMap/Basic.lean`, which defines `ContinuousMap.inclusion`.

## Main results

* `ContinuousMap.coe_codRestrict` and `ContinuousMap.codRestrict_apply`: the corestriction of
  `f` is `Set.codRestrict` of `f`, as a function and at each point.
* `ContinuousMap.comp_codRestrict`: precomposing a corestriction with `g` gives the
  corestriction of `f.comp g`.
* `ContinuousMap.inclusion_comp_codRestrict`: the corestriction of `f` to `s`, followed by the
  inclusion of `s ⊆ t`, is the corestriction of `f` to `t`.
* `ContinuousMap.coe_inclusion`: the bundled inclusion `C(s, t)` of `s ⊆ t` is
  `Set.inclusion` as a function.
* `ContinuousMap.inclusion_apply` and `ContinuousMap.inclusion_apply_of_opens_le`: the bundled
  inclusion of `s ⊆ t`, or of open sets `V ≤ U`, at a point.
* `ContinuousMap.mk_val_eq_subtypeVal`: the continuous map built from `Subtype.val` is
  `ContinuousMap.subtypeVal`.
* `ContinuousMap.subtypeVal_apply_coe`: `ContinuousMap.subtypeVal s` sends `x` to `x.val`, also
  when `s` is the coercion of an open set.
* `ContinuousMap.preimage_subtypeVal_singleton` and
  `ContinuousMap.mapsTo_subtypeVal_compl_singleton`: for `y ∈ s`, the inclusion `s → α` sends `y`,
  and no other point, to `y`.
* `ContinuousMap.preimage_inclusion_singleton`: for `s ⊆ t` and `y ∈ s`, the inclusion
  `s → t` sends `y`, and no other point, to `y`.
* `ContinuousMap.preimage_prodMap_singleton_subset`: if `g` sends only `a` to `b` and `f` sends
  only `x` to `y`, then `g × f` sends only `(a, x)` to `(b, y)`.
* `ContinuousMap.preimage_id_prodMap_singleton_subset`: if `f` sends only `x` to `y`, then
  `id × f` sends only `(a, x)` to `(a, y)`.

## Implementation notes

`simp` does not apply `ContinuousMap.coe_inclusion` to the inclusion between the coercions of two
open sets `V U : Opens X`. It first rewrites the types `↥(↑V : Set X)` in the coercion to a
function into `↥V`, by `SetLike.coe_sort_coe`, and leaves the `FunLike` instance as it was; and an
inclusion given by `V ≤ U` does not match the hypothesis `↑V ⊆ ↑U` up to reducible unfolding.
`ContinuousMap.inclusion_apply` and `ContinuousMap.inclusion_apply_of_opens_le` therefore leave
the types of the coercion out of the simp index, and the latter takes `V ≤ U`. For the same
reason, `ContinuousMap.mk_val_eq_subtypeVal` leaves its source type `↥s` out of the simp index:
when `s` is the coercion of an open set `U`, `simp` rewrites that type to `↥U` first. Mathlib's
simps lemma `ContinuousMap.subtypeVal_apply` has the same problem, so it does not fire on what
`ContinuousMap.mk_val_eq_subtypeVal` gives at a point; `ContinuousMap.subtypeVal_apply_coe`
states it with the types of the coercion out of the simp index.
-/

public section

namespace ContinuousMap

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  (f : C(α, β)) (s : Set β) (h : ∀ x, f x ∈ s)

theorem codRestrict_apply (x : α) : f.codRestrict s h x = ⟨f x, h x⟩ :=
  Subtype.ext (coe_codRestrict_apply f s h x)

theorem coe_codRestrict : ⇑(f.codRestrict s h) = s.codRestrict f h :=
  funext (codRestrict_apply f s h)

/-- Precomposing the corestriction of `f` with `g` gives the corestriction of `f.comp g`. -/
@[simp]
theorem comp_codRestrict {γ : Type*} [TopologicalSpace γ] (g : C(γ, α)) :
    (f.codRestrict s h).comp g = (f.comp g).codRestrict s (fun x ↦ h (g x)) :=
  ext fun x ↦ Subtype.ext (by simp)

/-- For `s ⊆ t`, the corestriction of `f` to `s`, followed by the inclusion of `s` into `t`, is
the corestriction of `f` to `t`. -/
@[simp]
theorem inclusion_comp_codRestrict {t : Set β} (hst : s ⊆ t) :
    (inclusion hst).comp (f.codRestrict s h) = f.codRestrict t (fun x ↦ hst (h x)) :=
  ext fun x ↦ Subtype.ext (by simp)

/-- The bundled inclusion of `s ⊆ t` is `Set.inclusion` as a function. -/
@[simp]
theorem coe_inclusion {s t : Set α} (h : s ⊆ t) : ⇑(inclusion h) = Set.inclusion h :=
  (rfl)

/-- The bundled inclusion of `s ⊆ t` sends `x` to `x`, seen as a point of `t`. Unlike
`ContinuousMap.coe_inclusion`, `simp` also applies it when `s` or `t` is the coercion of an
open set. -/
@[simp]
theorem inclusion_apply {s t : Set α} (h : s ⊆ t) (x : s) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (inclusion h) x =
      ⟨x, h x.property⟩ :=
  (rfl)

/-- A continuous map built from `Subtype.val` and any proof of its continuity is
`ContinuousMap.subtypeVal`. Results such as Tau Ceti's
`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom` produce the former, from an open embedding. -/
@[simp]
theorem mk_val_eq_subtypeVal {s : Set α} (h : Continuous (Subtype.val : s → α)) :
    @ContinuousMap.mk (no_index _) α _ _ Subtype.val h = subtypeVal s :=
  (rfl)

/-- `ContinuousMap.subtypeVal s` sends `x` to `x.val`. Unlike Mathlib's
`ContinuousMap.subtypeVal_apply`, `simp` also applies it when `s` is the coercion of an open set. -/
@[simp]
theorem subtypeVal_apply_coe {s : Set α} (x : s) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (subtypeVal s) x = x.val :=
  (rfl)

/-- For `y : s`, the preimage of the point `y` of `α` under the inclusion `s → α` is the point `y`
of `s`. -/
theorem preimage_subtypeVal_singleton (s : Set α) (y : s) :
    ⇑(subtypeVal s) ⁻¹' {(y : α)} = {y} :=
  Subtype.val_injective.preimage_singleton y

/-- For `y : s`, the inclusion `s → α` sends every point of `s` other than `y` to a point of `α`
other than `y`. -/
theorem mapsTo_subtypeVal_compl_singleton (s : Set α) (y : s) :
    Set.MapsTo (subtypeVal s) {y}ᶜ {(y : α)}ᶜ :=
  Subtype.val_injective.mapsTo_compl_singleton y

/-- For `s ⊆ t` and `y : s`, the preimage of the point `y` of `t` under the inclusion `s → t` is
the point `y` of `s`. -/
theorem preimage_inclusion_singleton {s t : Set α} (h : s ⊆ t) (y : s) :
    ⇑(inclusion h) ⁻¹' {⟨y, h y.property⟩} = {y} :=
  (Set.inclusion_injective h).preimage_singleton y

/-- If `g : γ → δ` sends no point other than `a` to `b` and `f : α → β` sends no point other than
`x` to `y`, then `g × f : γ × α → δ × β` sends no point other than `(a, x)` to `(b, y)`. This is
`Set.preimage_prodMap_singleton_subset` for the bundled product map `g.prodMap f`. -/
theorem preimage_prodMap_singleton_subset {γ δ : Type*} [TopologicalSpace γ] [TopologicalSpace δ]
    (g : C(γ, δ)) (f : C(α, β)) {a : γ} {b : δ} {x : α} {y : β} (hg : g ⁻¹' {b} ⊆ {a})
    (hf : f ⁻¹' {y} ⊆ {x}) : ⇑(g.prodMap f) ⁻¹' {(b, y)} ⊆ {(a, x)} := fun p hp ↦ by
  simp only [Set.mem_preimage, prodMap_apply, Set.mem_singleton_iff, Prod.ext_iff] at hp
  exact Prod.ext (hg hp.1) (hf hp.2)

/-- If `f : α → β` sends no point other than `x` to `y`, then `id × f : γ × α → γ × β` sends no
point other than `(a, x)` to `(a, y)`. -/
theorem preimage_id_prodMap_singleton_subset {γ : Type*} [TopologicalSpace γ] (f : C(α, β))
    (a : γ) {x : α} {y : β} (hf : f ⁻¹' {y} ⊆ {x}) :
    ⇑((ContinuousMap.id γ).prodMap f) ⁻¹' {(a, y)} ⊆ {(a, x)} :=
  preimage_prodMap_singleton_subset _ f (by rw [coe_id, Set.preimage_id]) hf

section Opens

open TopologicalSpace

/-- The bundled inclusion of open sets `V ≤ U` sends `x` to `x`, seen as a point of `U`. -/
@[simp]
theorem inclusion_apply_of_opens_le {U V : Opens α} (h : V ≤ U) (x : V) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (inclusion h) x =
      ⟨x, h x.property⟩ :=
  (rfl)

end Opens

end ContinuousMap

end
