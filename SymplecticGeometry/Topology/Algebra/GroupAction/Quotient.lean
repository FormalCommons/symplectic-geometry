/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Continuous maps of orbit spaces

An equivariant map `φ : X →ₑ[σ] Y` descends to a map of orbit spaces, Tau Ceti's
`MulActionHom.orbitRelQuotientMap`, which is continuous for the quotient topologies when `φ` is
(`MulActionHom.continuous_orbitRelQuotientMap`). This file bundles the two into a continuous map,
`MulActionHom.orbitRelQuotientContinuousMap`, in the way that Tau Ceti's
`Subgroup.orbitRelQuotientContinuousMap` bundles the projection of orbit spaces for a subgroup,
and shows that it sends the identity to the identity and composites to composites. The additive
forms are `AddActionHom.orbitRelQuotientContinuousMap` and its lemmas.

The equivariant projections `MulActionHom.fst` and `MulActionHom.snd` of a product are continuous
(`MulActionHom.continuous_fst`, `MulActionHom.continuous_snd`). Passing these, rather than the
continuity of `Prod.fst` and `Prod.snd`, to `MulActionHom.orbitRelQuotientContinuousMap` gives
terms that `MulActionHom.orbitRelQuotientContinuousMap_mk` rewrites.

An equivariant homeomorphism `e : X ≃ₜ Y` likewise descends to a homeomorphism of orbit spaces,
`Homeomorph.orbitRelQuotientCongr`, the topological counterpart of Tau Ceti's
`TauCeti.MulAction.orbitRelQuotientCongr` for the identity of the group.
-/

public section

namespace MulActionHom

section FstSnd

variable {M α β : Type*} [SMul M α] [SMul M β] [TopologicalSpace α] [TopologicalSpace β]

/-- The first projection `α × β → α`, as an equivariant map `MulActionHom.fst`, is continuous. -/
@[to_additive (attr := fun_prop) /-- The first projection `α × β → α`, as an equivariant map
`AddActionHom.fst`, is continuous. -/]
theorem continuous_fst : Continuous (fst M α β) := by
  rw [fst_apply]
  exact _root_.continuous_fst

/-- The second projection `α × β → β`, as an equivariant map `MulActionHom.snd`, is continuous. -/
@[to_additive (attr := fun_prop) /-- The second projection `α × β → β`, as an equivariant map
`AddActionHom.snd`, is continuous. -/]
theorem continuous_snd : Continuous (snd M α β) := by
  rw [snd_apply]
  exact _root_.continuous_snd

end FstSnd

variable {G H K X Y Z : Type*} [Group G] [Group H] [Group K]
  [MulAction G X] [MulAction H Y] [MulAction K Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {σ : G → H}

/-- The continuous map of orbit spaces `X/G → Y/H` induced by a continuous map `φ : X → Y` that
is equivariant along `σ : G → H`: the map `MulActionHom.orbitRelQuotientMap φ`, `[x] ↦ [φ x]`. -/
@[to_additive /-- The continuous map of orbit spaces `X/G → Y/H` induced by a continuous map
`φ : X → Y` that is equivariant along `σ : G → H`: the map `AddActionHom.orbitRelQuotientMap φ`,
`[x] ↦ [φ x]`. -/]
def orbitRelQuotientContinuousMap (φ : X →ₑ[σ] Y) (hφ : Continuous φ) :
    C(MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient H Y) :=
  ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩

/-- The continuous map of orbit spaces induced by `φ` is the map
`MulActionHom.orbitRelQuotientMap φ` bundled with its continuity. -/
@[to_additive /-- The continuous map of orbit spaces induced by `φ` is the map
`AddActionHom.orbitRelQuotientMap φ` bundled with its continuity. -/]
theorem orbitRelQuotientContinuousMap_def (φ : X →ₑ[σ] Y) (hφ : Continuous φ) :
    φ.orbitRelQuotientContinuousMap hφ =
      ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩ :=
  (rfl)

/-- As a function, the continuous map of orbit spaces induced by `φ` is the map
`MulActionHom.orbitRelQuotientMap φ`. -/
@[to_additive /-- As a function, the continuous map of orbit spaces induced by `φ` is the map
`AddActionHom.orbitRelQuotientMap φ`. -/]
theorem coe_orbitRelQuotientContinuousMap (φ : X →ₑ[σ] Y) (hφ : Continuous φ) :
    ⇑(φ.orbitRelQuotientContinuousMap hφ) = φ.orbitRelQuotientMap := by
  rw [orbitRelQuotientContinuousMap_def, ContinuousMap.coe_mk]

/-- The continuous map of orbit spaces induced by `φ` takes the value of the map
`MulActionHom.orbitRelQuotientMap φ` at each orbit. -/
@[to_additive /-- The continuous map of orbit spaces induced by `φ` takes the value of the map
`AddActionHom.orbitRelQuotientMap φ` at each orbit. -/]
theorem orbitRelQuotientContinuousMap_apply (φ : X →ₑ[σ] Y) (hφ : Continuous φ)
    (q : MulAction.orbitRel.Quotient G X) :
    φ.orbitRelQuotientContinuousMap hφ q = φ.orbitRelQuotientMap q :=
  congrFun (φ.coe_orbitRelQuotientContinuousMap hφ) q

/-- The continuous map of orbit spaces induced by `φ` sends the orbit of `x` to the orbit of
`φ x`. -/
@[to_additive (attr := simp) /-- The continuous map of orbit spaces induced by `φ` sends the orbit
of `x` to the orbit of `φ x`. -/]
theorem orbitRelQuotientContinuousMap_mk (φ : X →ₑ[σ] Y) (hφ : Continuous φ) (x : X) :
    φ.orbitRelQuotientContinuousMap hφ (Quotient.mk _ x) = Quotient.mk _ (φ x) :=
  (φ.orbitRelQuotientContinuousMap_apply hφ _).trans (φ.orbitRelQuotientMap_mk x)

/-- The identity of `X` induces the identity of the orbit space. -/
@[to_additive (attr := simp) /-- The identity of `X` induces the identity of the orbit space. -/]
theorem orbitRelQuotientContinuousMap_id (h : Continuous (MulActionHom.id G (X := X))) :
    (MulActionHom.id G (X := X)).orbitRelQuotientContinuousMap h =
      ContinuousMap.id _ :=
  ContinuousMap.ext fun q ↦ by
    rw [orbitRelQuotientContinuousMap_apply, orbitRelQuotientMap_id, id_eq,
      ContinuousMap.id_apply]

/-- The continuous map of orbit spaces induced by a composite of continuous equivariant maps is
the composite of the maps that they induce. -/
@[to_additive /-- The continuous map of orbit spaces induced by a composite of continuous
equivariant maps is the composite of the maps that they induce. -/]
theorem orbitRelQuotientContinuousMap_comp {τ : H → K} {χ : G → K} [CompTriple σ τ χ]
    (ψ : Y →ₑ[τ] Z) (φ : X →ₑ[σ] Y) (hψ : Continuous ψ) (hφ : Continuous φ)
    (h : Continuous (ψ.comp φ)) :
    (ψ.comp φ).orbitRelQuotientContinuousMap h =
      (ψ.orbitRelQuotientContinuousMap hψ).comp (φ.orbitRelQuotientContinuousMap hφ) :=
  ContinuousMap.ext fun q ↦ by
    rw [orbitRelQuotientContinuousMap_apply, orbitRelQuotientMap_comp, ContinuousMap.comp_apply,
      orbitRelQuotientContinuousMap_apply, orbitRelQuotientContinuousMap_apply, Function.comp_apply]

end MulActionHom

namespace Homeomorph

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism of orbit spaces `X/G ≃ₜ Y/G`, `[x] ↦ [e x]`, induced by a homeomorphism
`e : X ≃ₜ Y` that commutes with the actions of `G`. -/
def orbitRelQuotientCongr (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    MulAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient G Y :=
  Homeomorph.Quotient.congr e fun _ _ ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← he, e.injective.eq_iff]

/-- The homeomorphism of orbit spaces induced by `e` sends the orbit of `x` to the orbit of
`e x`. -/
@[simp]
theorem orbitRelQuotientCongr_mk (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (x : X) : orbitRelQuotientCongr e he (Quotient.mk _ x) = Quotient.mk _ (e x) :=
  Homeomorph.Quotient.congr_mk _ _ x

/-- The inverse of the homeomorphism of orbit spaces induced by `e` sends the orbit of `y` to
the orbit of `e.symm y`. -/
@[simp]
theorem orbitRelQuotientCongr_symm_mk (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (y : Y) : (orbitRelQuotientCongr e he).symm (Quotient.mk _ y) = Quotient.mk _ (e.symm y) := by
  rw [symm_apply_eq, orbitRelQuotientCongr_mk, apply_symm_apply]

end Homeomorph

end
