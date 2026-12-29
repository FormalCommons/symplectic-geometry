/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Finset
public import TauCeti.RepresentationTheory.Pi.External

/-!
# Determinants of external products along a relabelling

For an embedding `f : A' ↪ A` and a finite `I ⊆ A'`, `Representation.det_externalPi_piFinsetMap`
says that `g ∈ ∏_(α ∈ I) Γ_(f α)` acts on `∏_(α ∈ I) V_(f α)` with the same determinant as its
relabelling `MulEquiv.piFinsetMap Γ f I g ∈ Γ_(f I)` on `∏_(α ∈ f I) V_α`. Its proof is the step
on determinants in Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`, stated on its
own.
-/

public section

namespace Representation

variable {A : Type*} {Γ : A → Type*} [∀ α, Monoid (Γ α)]

/-- **Determinants of external products along a relabelling**: for an embedding `f : A' ↪ A` and
a finite `I ⊆ A'`, the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on `∏_(α ∈ I) V_(f α)` has the same
determinant as the action of its relabelling `MulEquiv.piFinsetMap Γ f I g` on
`∏_(α ∈ f I) V_α`. -/
theorem det_externalPi_piFinsetMap {A' : Type*} {k : Type*} [CommRing k] {V : A → Type*}
    [∀ α, AddCommGroup (V α)] [∀ α, Module k (V α)] [∀ α, Module.Free k (V α)]
    [∀ α, Module.Finite k (V α)] (ρ : ∀ α, Representation k (Γ α) (V α)) (f : A' ↪ A)
    (I : Finset A') (g : ∀ α : I, Γ (f α)) :
    LinearMap.det (externalPi (fun α : I ↦ ρ (f α)) g) =
      LinearMap.det (externalPi (fun α : I.map f ↦ ρ α) (MulEquiv.piFinsetMap Γ f I g)) := by
  rw [det_externalPi, det_externalPi]
  refine Fintype.prod_equiv (I.equivMap f) _ _ fun α ↦ ?_
  have hα : I.equivMap f α = ⟨f α, Finset.mem_map_of_mem f α.property⟩ := Subtype.ext (by simp)
  rw [hα, MulEquiv.piFinsetMap_apply_mk]

end Representation

end
