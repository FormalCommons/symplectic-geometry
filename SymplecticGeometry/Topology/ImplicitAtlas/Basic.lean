/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# Zero sets of Kuranishi maps and restricted actions

Facts about Tau Ceti's zero sets `TauCeti.kuranishiZeroSet` of a family of Kuranishi maps,
the domains of the footprint maps of an implicit atlas, and about the restriction
`TauCeti.ImplicitAtlas.restrictAct` of the action of `Γ_I` on `X_I` to an invariant subset.

## Main results

* `TauCeti.isClosed_kuranishiZeroSet`: the zero set of continuous Kuranishi maps with values in
  T1 spaces is closed.
* `TauCeti.ImplicitAtlas.restrictAct_eq_restrictHomeomorph`: `restrictAct act C hC I` is the
  restriction `MonoidHom.restrictHomeomorph` of the action `act I` to `C I`, so that the facts
  about the latter hold for it.
* `TauCeti.ImplicitAtlas.restrictAct_apply_eq_self_iff`: a point of an invariant subset is fixed
  by the restricted action of `g` if and only if it is fixed by the action of `g` on `X_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.1.1.
-/

public section

namespace TauCeti

/-- **The zero set of continuous Kuranishi maps is closed**: when each Kuranishi map
`s J α : T J → E α` is continuous and each `E α` is T1, the set of points of `T J` where the maps
of the indices of `J \ I` vanish is closed. -/
theorem isClosed_kuranishiZeroSet {A : Type*} {T : Finset A → Type*} {E : A → Type*}
    [∀ J, TopologicalSpace (T J)] [∀ α, TopologicalSpace (E α)] [∀ α, Zero (E α)]
    [∀ α, T1Space (E α)] {s : ∀ (J : Finset A) (α : J), T J → E α} {I J : Finset A}
    (hs : ∀ α, Continuous (s J α)) : IsClosed (kuranishiZeroSet s I J) := by
  have : kuranishiZeroSet s I J = ⋂ (α : J) (_ : α.val ∉ I), s J α ⁻¹' {0} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (hs α)

namespace ImplicitAtlas

/-- The restriction `TauCeti.ImplicitAtlas.restrictAct act C hC I` of the action of `Γ_I` to an
invariant subset `C_I ⊆ X_I` is the restriction `MonoidHom.restrictHomeomorph` of the action
`act I` to `C_I`. -/
theorem restrictAct_eq_restrictHomeomorph {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)]
    {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)]
    (act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)) (C : ∀ I : Finset A, Set (T I))
    (hC : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), x ∈ C I → act I g x ∈ C I)
    (I : Finset A) :
    restrictAct act C hC I = (act I).restrictHomeomorph (C I)
      (fun g ↦ show Set.MapsTo (act I g) (C I) (C I) from fun _ hx ↦ hC I g _ hx) := by
  ext g x
  rw [coe_restrictAct_apply, MonoidHom.restrictHomeomorph_apply_coe]

/-- A point `x` of an invariant subset `C_I ⊆ X_I` is fixed by `g ∈ Γ_I` acting on `C_I`
through `TauCeti.ImplicitAtlas.restrictAct` if and only if it is fixed by `g` acting on
`X_I`. -/
@[simp]
theorem restrictAct_apply_eq_self_iff {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)]
    {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)]
    {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)} {C : ∀ I : Finset A, Set (T I)}
    {hC : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), x ∈ C I → act I g x ∈ C I}
    {I : Finset A} {g : (α : I) → Γ α} {x : C I} :
    restrictAct act C hC I g x = x ↔ act I g x = x := by
  rw [restrictAct_eq_restrictHomeomorph, MonoidHom.restrictHomeomorph_apply_eq_self_iff]

end ImplicitAtlas

end TauCeti

end
