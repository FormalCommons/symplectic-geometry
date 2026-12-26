/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Finset
public import TauCeti.RepresentationTheory.Pi.External

/-!
# Determinants of external products along a subset and along a relabelling

For representations `ρ α` of monoids `Γ α` on finite free modules `V α`, finite sets `I ⊆ J` of
indices and `g ∈ Γ_J = ∏_(α ∈ J) Γ_α`, `Representation.det_externalPi_eq_mul` says that the
determinant of the action `Representation.externalPi` of `g` on `∏_(α ∈ J) V_α` is the product of
those of its restrictions to `Γ_I` on `∏_(α ∈ I) V_α` and to `Γ_(J∖I)` on `∏_(α ∈ J ∖ I) V_α`.

It is a consequence of Tau Ceti's `Representation.det_externalPi`. Its proof follows the step on
determinants in Tau Ceti's
`TauCeti.ImplicitAtlas.localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet`.

For an embedding `f : A' ↪ A` and a finite `I ⊆ A'`, `Representation.det_externalPi_piFinsetMap`
says that `g ∈ ∏_(α ∈ I) Γ_(f α)` acts on `∏_(α ∈ I) V_(f α)` with the same determinant as its
relabelling `MulEquiv.piFinsetMap Γ f I g ∈ Γ_(f I)` on `∏_(α ∈ f I) V_α`. Its proof is the step
on determinants in Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`, stated on its
own.
-/

public section

namespace Representation

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Monoid (Γ α)]

/-- **Determinants of external products split along `I ⊆ J`**: the determinant of the action of
`g ∈ Γ_J` on `∏_(α ∈ J) V_α` is the product of the determinants of the actions of its
restrictions to `Γ_I` on `∏_(α ∈ I) V_α` and to `Γ_(J∖I)` on `∏_(α ∈ J ∖ I) V_α`. -/
theorem det_externalPi_eq_mul {k : Type*} [CommRing k] {V : A → Type*}
    [∀ α, AddCommGroup (V α)] [∀ α, Module k (V α)] [∀ α, Module.Free k (V α)]
    [∀ α, Module.Finite k (V α)] (ρ : ∀ α, Representation k (Γ α) (V α)) {I J : Finset A}
    (h : I ⊆ J) (g : ∀ α : J, Γ α) :
    LinearMap.det (externalPi (fun α : J ↦ ρ α) g) =
      LinearMap.det (externalPi (fun α : I ↦ ρ α) (Finset.restrict₂ h g)) *
        LinearMap.det (externalPi (fun α : (J \ I : Finset A) ↦ ρ α)
          (Finset.restrict₂ Finset.sdiff_subset g)) := by
  let f : A → k := fun α ↦ if hα : α ∈ J then LinearMap.det (ρ α (g ⟨α, hα⟩)) else 1
  have hprod (K : Finset A) (hK : K ⊆ J) :
      LinearMap.det (externalPi (fun α : K ↦ ρ α) (Finset.restrict₂ hK g)) = ∏ α ∈ K, f α := by
    rw [det_externalPi, ← Finset.prod_coe_sort K f]
    exact Finset.prod_congr rfl fun α _ ↦ by simp [f, hK α.property, Finset.restrict₂]
  have hJ : LinearMap.det (externalPi (fun α : J ↦ ρ α) g) = ∏ α ∈ J, f α := by
    simpa [Finset.restrict₂] using hprod J subset_rfl
  rw [hprod _ Finset.sdiff_subset, hprod I h, hJ, ← Finset.prod_sdiff h, mul_comm]

omit [DecidableEq A] in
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
