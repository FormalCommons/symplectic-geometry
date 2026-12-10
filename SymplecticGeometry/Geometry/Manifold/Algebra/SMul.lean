/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Smooth group actions as diffeomorphisms

Let a group `G` act on a manifold `M` by `Cⁿ` maps (`ContMDiffConstSMul I n G M`). Tau Ceti's
`Diffeomorph.constSmul I n g` is the diffeomorphism `x ↦ g • x`, and `Diffeomorph.constSmul_one`
and `Diffeomorph.constSmul_mul` say that `g ↦ Diffeomorph.constSmul I n g` respects the group law.
This file bundles it as a group homomorphism `Diffeomorph.constSmulHom I n` from `G` to the group
`TauCeti.Diff I M n` of `Cⁿ` self-diffeomorphisms of `M`.

It also shows that differentiability of an equivariant map spreads along orbits. Let `G` act on
manifolds `M` and `M'` by `C¹` maps. If `f : M → M'` commutes with `z ↦ g • z` and is
differentiable at `y`, then it is differentiable at `g • y`
(`MDifferentiableAt.at_smul_of_map_smul`). Indeed `f` composed with Tau Ceti's diffeomorphism
`Diffeomorph.constSmul g` on the right is `Diffeomorph.constSmul g` composed with `f` on the left,
and both compositions keep differentiability, by Tau Ceti's
`IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff` and
`Diffeomorph.mdifferentiableAt_diffeomorph_comp_iff`.

## Main definitions

* `Diffeomorph.constSmulHom`: the homomorphism `g ↦ (x ↦ g • x)` from `G` to the group of `Cⁿ`
  diffeomorphisms of `M`.

## Main results

* `Diffeomorph.constSmulHom_injective`: for a faithful action, `Diffeomorph.constSmulHom` is
  injective.
* `MDifferentiableAt.at_smul_of_map_smul`: differentiability of a `G`-equivariant map at `y`
  gives it at `g • y`.
* `ContMDiffSMul.restrictScalars`: an action that is jointly `Cⁿ` over `𝕜'` is jointly `Cⁿ`
  over a smaller field `𝕜`. It is the counterpart for joint smoothness of Tau Ceti's
  `ContMDiffConstSMul.restrictScalars`, and its proof follows that one.
* `ContMDiffSMul.prod_modelWithCornersSelf`: on a product `M × N` of normed spaces, the
  factorwise action of `G` is jointly `Cⁿ` for the model `𝓘(𝕜, M × N)` when the actions on `M`
  and on `N` are jointly `Cⁿ` for `𝓘(𝕜, M)` and `𝓘(𝕜, N)`. Mathlib's `Prod.contMDiffSMul` gives
  the same for the product model `𝓘(𝕜, M).prod 𝓘(𝕜, N)` and the product charted space on
  `M × N`, which agree with `𝓘(𝕜, M × N)` and the charted space of a normed space only up to
  an equality (`modelWithCornersSelf_prod`, `chartedSpaceSelf_prod`), not as instances. Like
  `Prod.contMDiffSMul`, it is an instance.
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

namespace ContMDiffSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {M N : Type*} [NormedAddCommGroup M]
  [NormedSpace 𝕜 M] [NormedAddCommGroup N] [NormedSpace 𝕜 N] [SMul G M] [SMul G N] {n : ℕ∞ω}

/-- On a product `M × N` of normed spaces, with the model `𝓘(𝕜, M × N)`, the factorwise action
`g • (x, y) = (g • x, g • y)` is jointly `Cⁿ` if the actions on `M` and on `N` are. -/
@[to_additive prod_modelWithCornersSelf
/-- On a product `M × N` of normed spaces, with the model `𝓘(𝕜, M × N)`, the
factorwise additive action `g +ᵥ (x, y) = (g +ᵥ x, g +ᵥ y)` is jointly `Cⁿ` if the additive
actions on `M` and on `N` are. -/]
instance prod_modelWithCornersSelf [ContMDiffSMul I 𝓘(𝕜, M) n G M]
    [ContMDiffSMul I 𝓘(𝕜, N) n G N] : ContMDiffSMul I 𝓘(𝕜, M × N) n G (M × N) :=
  ⟨(contMDiff_fst.smul (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk_space
    (contMDiff_fst.smul (contDiff_snd.contMDiff.comp contMDiff_snd))⟩

end ContMDiffSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M] [MulAction G M']
  [ContMDiffConstSMul I' 1 G M'] {f : M → M'}

/-- Let a group `G` act on `M` and on `M'` by `C¹` maps, and let `f : M → M'` commute with
`z ↦ g • z`. If `f` is differentiable at `y`, then it is differentiable at `g • y`. -/
theorem MDifferentiableAt.at_smul_of_map_smul (g : G) (hfg : ∀ z, f (g • z) = g • f z) {y : M}
    (hf : MDifferentiableAt I I' f y) : MDifferentiableAt I I' f (g • y) := by
  have heq : (Diffeomorph.constSmul I' 1 g ∘ f) ∘ Diffeomorph.constSmul I 1 g⁻¹ = f := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, Diffeomorph.constSmul_apply,
      Diffeomorph.constSmul_apply, ← hfg, smul_inv_smul]
  have hy : Diffeomorph.constSmul I 1 g⁻¹ (g • y) = y := by
    rw [Diffeomorph.constSmul_apply, inv_smul_smul]
  rw [← heq]
  exact MDifferentiableAt.comp_of_eq
    (hg := ((Diffeomorph.constSmul I' 1 g).mdifferentiable one_ne_zero (f y)).comp y hf)
    (hf := (Diffeomorph.constSmul I 1 g⁻¹).mdifferentiable one_ne_zero (g • y)) (hy := hy)

end
