/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Surjectivity of a linear map on the range of another

Let `H` be a submodule of `V` and `j : C →ₗ[R] V` a linear map whose range spans `V` together
with `H`, and let `φ : V →ₗ[R] W` be onto. If each vector `bH i` of a basis of `H` agrees modulo
the kernel of `φ` with a vector `j (γ i)` of the range of `j`, then `φ ∘ j` is onto
(`LinearMap.surjective_comp_of_codisjoint_range`): `φ` takes the same values on `H` as
`φ ∘ j ∘ bH.constr ℕ γ`.
-/

public section

namespace LinearMap

/-- Let `H ⊔ range j = ⊤` and let `φ` be a linear map onto `W`. If, for a basis `bH` of `H`, every
vector `bH i - j (γ i)` lies in the kernel of `φ`, then `φ ∘ j` is onto `W`. -/
theorem surjective_comp_of_codisjoint_range {R V W C ι : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup C] [Module R C] {H : Submodule R V}
    {j : C →ₗ[R] V} (hc : Codisjoint H (range j)) {φ : V →ₗ[R] W}
    (hφ : Function.Surjective φ) (bH : Module.Basis ι R H) (γ : ι → C)
    (h0 : ∀ i, φ (bH i - j (γ i)) = 0) : Function.Surjective (φ ∘ₗ j) := by
  have hH : φ ∘ₗ H.subtype = φ ∘ₗ j ∘ₗ bH.constr ℕ γ :=
    bH.ext fun i ↦ by simpa [sub_eq_zero] using h0 i
  intro x
  obtain ⟨v, rfl⟩ := hφ x
  obtain ⟨k, hk, c, ⟨c', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hc ▸ Submodule.mem_top (x := v))
  refine ⟨c' + bH.constr ℕ γ ⟨k, hk⟩, ?_⟩
  have hk' := LinearMap.congr_fun hH ⟨k, hk⟩
  simp only [comp_apply, Submodule.subtype_apply] at hk'
  simp [hk', add_comm]

end LinearMap

end
