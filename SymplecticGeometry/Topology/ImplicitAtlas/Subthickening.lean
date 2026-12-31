/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Subthickening
import SymplecticGeometry.Logic.Equiv.Basic

/-!
# The base of the restriction of an implicit atlas to a subthickening

Tau Ceti restricts an implicit atlas core `𝒜` to a subthickening `C_I ⊆ X_I`, on a subset `Y` of
the base with `C_∅ = ψ⁻¹(Y)` for the base homeomorphism `ψ : X_∅ ≃ X`
(`TauCeti.ImplicitAtlas.Core.restrictThickening`), and shows that the base homeomorphism of the
restriction is that of `𝒜` on points
(`TauCeti.ImplicitAtlas.Core.coe_baseHomeomorph_restrictThickening`). This file states the same
for its inverse, deduced from the forward statement by `Equiv.symm_apply_comm_of_apply_comm`.

## Main results

* `TauCeti.ImplicitAtlas.Core.coe_baseHomeomorph_symm_restrictThickening`: the inverse of the base
  homeomorphism of the restriction is that of `𝒜` on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2.
-/

public section

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {C : ∀ I : Finset A, Set (T I)}

/-- The inverse of the base homeomorphism of the restriction of `𝒜` to a subthickening, at a
point `y` of `Y`, is the inverse of the base homeomorphism of `𝒜` at `y`, as points of `T ∅`. -/
@[simp]
theorem coe_baseHomeomorph_symm_restrictThickening (hC : 𝒜.IsSubthickening C) {Y : Set X}
    (hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y) (y : Y) :
    ((𝒜.restrictThickening hC Y hY).baseHomeomorph.symm y : T ∅) = 𝒜.baseHomeomorph.symm y :=
  Equiv.symm_apply_comm_of_apply_comm _ _ (coe_baseHomeomorph_restrictThickening hC hY) y

end TauCeti.ImplicitAtlas.Core

end
