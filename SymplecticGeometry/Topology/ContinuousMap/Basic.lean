/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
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
* `ContinuousMap.preimage_codRestrict_singleton`: the corestriction of `f` sends the same points
  as `f` to the image of a given point.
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
* `ContinuousMap.restrictMapsTo`: a continuous map `f` that maps `s` into `t`, restricted to a
  continuous map `C(s, t)` whose value at `x` is `f x` by definition, with
  `ContinuousMap.mk_restrict_eq_restrictMapsTo`: it is the map built by hand from
  `Set.MapsTo.restrict`; `ContinuousMap.restrictMapsTo_id` and
  `ContinuousMap.restrictMapsTo_comp`: it takes the identity to the identity, and the restriction
  of a composite is the composite of the restrictions;
  `ContinuousMap.subtypeVal_comp_restrictMapsTo`: followed by the inclusion of `t`, it is the
  inclusion of `s` followed by `f`; and `ContinuousMap.isEmbedding_restrictMapsTo`: the restriction
  of an embedding is an embedding. For `f` a homeomorphism and `s` the whole preimage of
  `t`, it is the continuous map underlying `Homeomorph.subtype`
  (`IsHomeomorph.restrictMapsTo_eq_toContinuousMap_subtype`).
* `ContinuousMap.preimage_id_prodMap_singleton_subset`: if `f` sends only `x` to `y`, then
  `id × f` sends only `(a, x)` to `(a, y)`.
* `ContinuousMap.prodMap_smul_of_smul_eq_self`: the product of a map that commutes with an action
  of `G` and a map between spaces on which `G` acts trivially commutes with the action.
* `ContinuousMap.mapsTo_prodMap_univ_prod`: if `g` sends `s` into `t`, then `f × g` sends
  `univ ×ˢ s` into `univ ×ˢ t`.

## Implementation notes

`simp` does not apply `ContinuousMap.coe_inclusion` to the inclusion between the coercions of two
open sets `V U : Opens X`. It first rewrites the types `↥(↑V : Set X)` in the coercion to a
function into `↥V`, by `SetLike.coe_sort_coe`, and leaves the `FunLike` instance as it was; and an
inclusion given by `V ≤ U` does not match the hypothesis `↑V ⊆ ↑U` up to reducible unfolding.
`ContinuousMap.inclusion_apply` and `ContinuousMap.inclusion_apply_of_opens_le` therefore leave
the types of the coercion out of the simp index, and the latter takes `V ≤ U`. For the same
reason, `ContinuousMap.mk_val_eq_subtypeVal` leaves its source type `↥s` out of the simp index,
and `ContinuousMap.mk_restrict_eq_restrictMapsTo` its source and target types: when `s` is the
coercion of an open set `U`, `simp` rewrites that type to `↥U` first. Mathlib's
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

/-- The corestriction of `f` to `s` takes a point `y` to the image of `x` exactly when
`f y = f x`. -/
theorem preimage_codRestrict_singleton (x : α) :
    f.codRestrict s h ⁻¹' {f.codRestrict s h x} = f ⁻¹' {f x} :=
  Set.ext fun y ↦ by simp [codRestrict_apply, Subtype.ext_iff]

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

/-- If `f : α → β` sends no point other than `x` to `y`, then `id × f : γ × α → γ × β` sends no
point other than `(a, x)` to `(a, y)`. -/
theorem preimage_id_prodMap_singleton_subset {γ : Type*} [TopologicalSpace γ] (f : C(α, β))
    (a : γ) {x : α} {y : β} (hf : f ⁻¹' {y} ⊆ {x}) :
    ⇑((ContinuousMap.id γ).prodMap f) ⁻¹' {(a, y)} ⊆ {(a, x)} := fun p hp ↦ by
  simp only [Set.mem_preimage, prodMap_apply, coe_id,
    Set.mem_singleton_iff, Prod.ext_iff] at hp
  exact Prod.ext hp.1 (hf hp.2)

/-- The product `φ × ψ` of a map `φ` that commutes with the action of `G` and any map `ψ` between
spaces on which `G` acts trivially commutes with the action of `G`. -/
theorem prodMap_smul_of_smul_eq_self {G X X₁ X' X₁' : Type*}
    [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X'] [TopologicalSpace X₁']
    [SMul G X] [SMul G X₁] [SMul G X'] [SMul G X₁'] (φ : C(X, X₁))
    (hφ : ∀ (c : G) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁'))
    (hX' : ∀ (c : G) (x : X'), c • x = x) (hX₁' : ∀ (c : G) (x : X₁'), c • x = x) (c : G)
    (x : X × X') : φ.prodMap ψ (c • x) = c • φ.prodMap ψ x :=
  Prod.ext (hφ c x.1) ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm)

/-- If `g` sends `s` into `t`, then `f × g` sends `univ ×ˢ s` into `univ ×ˢ t`. -/
theorem mapsTo_prodMap_univ_prod {γ δ : Type*} [TopologicalSpace γ] [TopologicalSpace δ]
    (f : C(α, β)) {g : C(γ, δ)} {s : Set γ} {t : Set δ} (h : Set.MapsTo g s t) :
    Set.MapsTo (f.prodMap g) (Set.univ ×ˢ s) (Set.univ ×ˢ t) :=
  (Set.mapsTo_univ f Set.univ).prodMap h

/-- The restriction `C(s, t)` of a continuous map `f : C(α, β)` that maps `s` into `t`: the
continuous map underlying `Set.MapsTo.restrict`. Unlike Mathlib's `ContinuousMap.restrictPreimage`,
whose source is the preimage `f ⁻¹' t`, its source is any set `s` that `f` maps into `t`. Its body
is exposed so that the image of a point `x` is `f x` by definition, for statements that need it to
be well typed.

Tau Ceti's `ContinuousMap.mapsToRestrict` is the same map, but its body is not exposed, so the
library keeps this one: the definition of
`TauCeti.LocalCoefficientSystem.flatSectionsRestrictMap` composes morphisms whose types agree
only by unfolding the restriction, and the lemmas about `TopCat.restrictMapsTo` hold by
`rfl` through it. -/
@[expose] def restrictMapsTo (f : C(α, β)) {s : Set α} {t : Set β} (h : Set.MapsTo f s t) :
    C(s, t) :=
  ⟨h.restrict f s t, f.continuous.restrict h⟩

/-- The restriction of `f` from `s` to `t` is `Set.MapsTo.restrict` as a function. -/
theorem coe_restrictMapsTo (f : C(α, β)) {s : Set α} {t : Set β} (h : Set.MapsTo f s t) :
    ⇑(f.restrictMapsTo h) = h.restrict f s t :=
  (rfl)

/-- The restriction of `f` from `s` to `t` sends `x` to `f x`. -/
@[simp]
theorem coe_restrictMapsTo_apply (f : C(α, β)) {s : Set α} {t : Set β} (h : Set.MapsTo f s t)
    (x : s) : (f.restrictMapsTo h x : β) = f x :=
  (rfl)

/-- A continuous map built by hand from `Set.MapsTo.restrict` is the restriction `restrictMapsTo`.
This rewrites statements, such as Tau Ceti's, that use the first form into the second. -/
@[simp]
theorem mk_restrict_eq_restrictMapsTo (f : C(α, β)) {s : Set α} {t : Set β}
    (h : Set.MapsTo f s t) :
    (ContinuousMap.mk (X := no_index _) (Y := no_index _) (h.restrict f s t)
      (f.continuous.restrict h) : C(s, t)) = f.restrictMapsTo h :=
  (rfl)

/-- The restriction of the identity of `α` from `s` to `s` is the identity of `s`. -/
@[simp]
theorem restrictMapsTo_id {s : Set α} (h : Set.MapsTo (ContinuousMap.id α) s s) :
    (ContinuousMap.id α).restrictMapsTo h = ContinuousMap.id s :=
  (rfl)

/-- The restriction of `g ∘ f` from `s` to `u` is the restriction of `f` from `s` to `t`, followed
by the restriction of `g` from `t` to `u`. -/
theorem restrictMapsTo_comp {γ : Type*} [TopologicalSpace γ] {f : C(α, β)} {g : C(β, γ)}
    {s : Set α} {t : Set β} {u : Set γ} (hf : Set.MapsTo f s t) (hg : Set.MapsTo g t u) :
    (g.comp f).restrictMapsTo (hg.comp hf) = (g.restrictMapsTo hg).comp (f.restrictMapsTo hf) :=
  (rfl)

/-- The restriction of `f` from `s` to `t`, followed by the inclusion of `t`, is the inclusion
of `s` followed by `f`. -/
theorem subtypeVal_comp_restrictMapsTo (f : C(α, β)) {s : Set α} {t : Set β}
    (h : Set.MapsTo f s t) : (subtypeVal t).comp (f.restrictMapsTo h) = f.comp (subtypeVal s) :=
  ext fun x ↦ coe_restrictMapsTo_apply f h x

/-- The restriction from `s` to `t` of a continuous map `f` that is an embedding is an embedding. -/
theorem isEmbedding_restrictMapsTo {f : C(α, β)} (hf : Topology.IsEmbedding f) {s : Set α}
    {t : Set β} (h : Set.MapsTo f s t) : Topology.IsEmbedding (f.restrictMapsTo h) := by
  rw [coe_restrictMapsTo]
  exact hf.restrict h

/-- For a continuous map `f` that is a homeomorphism and maps `s` into `t`, with `s` the whole
preimage of `t`, the restriction of `f` from `s` to `t` is the continuous map underlying the
restriction `Homeomorph.subtype` of the homeomorphism `hf.homeomorph f`. The two maps are equal by
definition. -/
theorem _root_.IsHomeomorph.restrictMapsTo_eq_toContinuousMap_subtype {f : C(α, β)}
    (hf : IsHomeomorph f) {s : Set α} {t : Set β} (h : Set.MapsTo f s t) (ht : f ⁻¹' t ⊆ s) :
    f.restrictMapsTo h =
      ((hf.homeomorph f).subtype fun _ ↦ ⟨fun hx ↦ h hx, fun hx ↦ ht hx⟩).toContinuousMap :=
  (rfl)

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
