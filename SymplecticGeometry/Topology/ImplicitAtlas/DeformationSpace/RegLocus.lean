/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic

/-!
# The map from a deformation space to the regular locus

For an implicit atlas `𝒜` and finite sets of indices `I` and `J ⊆ B`, the thickening coordinate
`x` of a point `(e, t, x)` of Pardon's deformation space `D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationSpace`) is a regular point of `X_J`
(`TauCeti.ImplicitAtlas.Core.mem_regLocus_of_mem_deformationSpace`). This file names the
resulting continuous map `D_(I,J,B) → X_J^reg`, `(e, t, x) ↦ x`:
`TauCeti.ImplicitAtlas.Core.deformationSpaceToRegLocus`, with its value
`TauCeti.ImplicitAtlas.Core.coe_deformationSpaceToRegLocus_apply`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1
  (the deformation spaces).
-/

public section

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- **The map from a deformation space to the regular locus.** For `J ⊆ B`, the continuous map
`D_(I,J,B) → X_J^reg` that sends a point `(e, t, x)` of the deformation space to its thickening
coordinate `x`, a regular point of `X_J` (`mem_regLocus_of_mem_deformationSpace`). -/
def deformationSpaceToRegLocus (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C(𝒜.deformationSpace I hJB, 𝒜.regLocus J) where
  toFun p := ⟨p.val.2.2, mem_regLocus_of_mem_deformationSpace p.property⟩
  continuous_toFun := by fun_prop

variable {𝒜}

/-- `deformationSpaceToRegLocus` sends `(e, t, x)` to `x`, read in `X_J`. -/
@[simp]
theorem coe_deformationSpaceToRegLocus_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜.deformationSpace I hJB) :
    (𝒜.deformationSpaceToRegLocus I hJB p : T J) = p.val.2.2 :=
  (rfl)

/-- `deformationSpaceToRegLocus` sends `(e, t, x)` to `x`, as a point of `X_J^reg`. -/
theorem deformationSpaceToRegLocus_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜.deformationSpace I hJB) :
    𝒜.deformationSpaceToRegLocus I hJB p =
      ⟨p.val.2.2, mem_regLocus_of_mem_deformationSpace p.property⟩ :=
  (rfl)

end TauCeti.ImplicitAtlas.Core

end
