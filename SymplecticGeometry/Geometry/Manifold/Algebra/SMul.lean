/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Algebra.SMul

/-!
# Smooth group actions as diffeomorphisms

Let a group `G` act on a manifold `M` by `Cⁿ` maps (`ContMDiffConstSMul I n G M`). Tau Ceti's
`Diffeomorph.constSmul I n g` is the diffeomorphism `x ↦ g • x`, and `Diffeomorph.constSmul_one`
and `Diffeomorph.constSmul_mul` say that `g ↦ Diffeomorph.constSmul I n g` respects the group law.
This file bundles it as a group homomorphism `Diffeomorph.constSmulHom I n` from `G` to the group
`TauCeti.Diff I M n` of `Cⁿ` self-diffeomorphisms of `M`.

## Main definitions

* `Diffeomorph.constSmulHom`: the homomorphism `g ↦ (x ↦ g • x)` from `G` to the group of `Cⁿ`
  diffeomorphisms of `M`.

## Main results

* `Diffeomorph.constSmulHom_injective`: for a faithful action, `Diffeomorph.constSmulHom` is
  injective.
* `ContMDiffSMul.restrictScalars`: an action that is jointly `Cⁿ` over `𝕜'` is jointly `Cⁿ`
  over a smaller field `𝕜`. It is the counterpart for joint smoothness of Tau Ceti's
  `ContMDiffConstSMul.restrictScalars`, and its proof follows that one.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

section constSmulHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
  {n : ℕ∞ω} [ContMDiffConstSMul I n G M]

variable (I n) in
/-- For a group `G` acting on `M` by `Cⁿ` maps, the group homomorphism from `G` to the group of
`Cⁿ` self-diffeomorphisms of `M` that sends `g` to the diffeomorphism `x ↦ g • x`. -/
def constSmulHom : G →* TauCeti.Diff I M n where
  toFun := constSmul I n
  map_one' := constSmul_one
  map_mul' := constSmul_mul

/-- The image of `g` under `Diffeomorph.constSmulHom I n` is `Diffeomorph.constSmul I n g`. -/
@[simp]
theorem constSmulHom_apply (g : G) : constSmulHom I n g = constSmul (M := M) I n g := (rfl)

/-- For a faithful action, distinct elements of `G` give distinct diffeomorphisms of `M`. -/
theorem constSmulHom_injective [FaithfulSMul G M] :
    Function.Injective (constSmulHom I n : G →* TauCeti.Diff I M n) :=
  fun _ _ h ↦ constSmul_injective (I := I) (n := n) (M := M) <| by
    simpa only [constSmulHom_apply] using h

end constSmulHom

end Diffeomorph

namespace ContMDiffSMul

variable (𝕜 : Type*) {𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {G M : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace F M] [SMul G M] {n : ℕ∞ω}

/-- An action that is jointly `Cⁿ` over `𝕜'` is jointly `Cⁿ` over the smaller field `𝕜`, for
the same charts. For instance, a jointly holomorphic action of a complex Lie group on a complex
manifold is jointly `Cⁿ` on the underlying real manifolds. -/
@[to_additive (dont_translate := 𝕜 𝕜') /-- An additive action that is jointly `Cⁿ` over `𝕜'` is
jointly `Cⁿ` over the smaller field `𝕜`, for the same charts. -/]
theorem restrictScalars (h : ContMDiffSMul 𝓘(𝕜', E) 𝓘(𝕜', F) n G M) :
    ContMDiffSMul 𝓘(𝕜, E) 𝓘(𝕜, F) n G M :=
  ⟨by simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
    using h.contMDiff_smul.restrictScalars 𝕜⟩

end ContMDiffSMul

end
