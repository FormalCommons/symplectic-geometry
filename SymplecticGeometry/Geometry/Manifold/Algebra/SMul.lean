/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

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
* `MDifferentiableAt.smul_point_of_eventually_apply_smul`: if `f (g • y) = r • f y` for `y` near
  `x`, where `g` and `r` act by `Cⁿ` maps with `n ≠ 0`, and `f` is differentiable at `x`, then
  `f` is differentiable at `g • x`. It weakens the hypothesis of Tau Ceti's
  `MDifferentiableAt.smul_point_of_apply_smul`, which asks for the identity at every `y`, and its
  proof adapts that one.
* `ContMDiffSMul.prod_modelWithCornersSelf`: on a product `M × N` of normed spaces, the
  factorwise action of `G` is jointly `Cⁿ` for the model `𝓘(𝕜, M × N)` when the actions on `M`
  and on `N` are jointly `Cⁿ` for `𝓘(𝕜, M)` and `𝓘(𝕜, N)`. Mathlib's `Prod.contMDiffSMul` gives
  the same for the product model `𝓘(𝕜, M).prod 𝓘(𝕜, N)` and the product charted space on
  `M × N`, which agree with `𝓘(𝕜, M × N)` and the charted space of a normed space only up to
  an equality (`modelWithCornersSelf_prod`, `chartedSpaceSelf_prod`), not as instances. Like
  `Prod.contMDiffSMul`, it is an instance.
* `ContMDiffSMul.of_diffeomorph`: an action of `G` on a manifold `M` is jointly `Cⁿ` if a `Cⁿ`
  diffeomorphism `Φ : M ≃ₘ^n⟮J, J'⟯ N` carries it to a jointly `Cⁿ` map `f : G → N → N`, that
  is, if `Φ (g • x) = f g (Φ x)`.
* `ContMDiffConstSMul.of_diffeomorph`: the same for actions by `Cⁿ` maps: `G` acts on `M` by
  `Cⁿ` maps if `Φ (g • x) = f g (Φ x)` for maps `f g : N → N` that are each `Cⁿ`.
* `ContMDiffSMul.of_continuousLinearEquiv`: the same for a continuous linear equivalence
  `e : M ≃L[𝕜] N` between normed spaces, in place of `Φ`.
-/

public section

open scoped Manifold ContDiff Topology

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

/-- If `f (g • y) = r • f y` for every `y` near `x`, where `g` and `r` act by `Cⁿ` maps with
`n ≠ 0`, and `f` is differentiable at `x`, then `f` is differentiable at `g • x`: near `g • x`,
`f` agrees with `(r • ·) ∘ f ∘ (g⁻¹ • ·)`. -/
@[to_additive /-- If `f (g +ᵥ y) = r +ᵥ f y` for every `y` near `x`, where `g` and `r` act by
`Cⁿ` maps with `n ≠ 0`, and `f` is differentiable at `x`, then `f` is differentiable at
`g +ᵥ x`. -/]
theorem MDifferentiableAt.smul_point_of_eventually_apply_smul {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {Γ R : Type*} [Group Γ] [MulAction Γ M] [SMul R N] {n : ℕ∞ω} [ContMDiffConstSMul I n Γ M]
    [ContMDiffConstSMul J n R N] {f : M → N} {x : M} (hfx : MDifferentiableAt I J f x)
    (hn : n ≠ 0) {g : Γ} {r : R} (hf : ∀ᶠ y in 𝓝 x, f (g • y) = r • f y) :
    MDifferentiableAt I J f (g • x) := by
  have hcomp : MDifferentiableAt I J ((fun y : N ↦ r • y) ∘ f ∘ fun y : M ↦ g⁻¹ • y) (g • x) :=
    ((contMDiff_const_smul (I := J) (n := n) r).mdifferentiableAt hn).comp _
      (MDifferentiableAt.comp_of_eq (hg := hfx)
        (hf := (contMDiff_const_smul (I := I) (n := n) g⁻¹).mdifferentiableAt hn)
        (hy := inv_smul_smul g x))
  refine hcomp.congr_of_eventuallyEq ?_
  have htends : Filter.Tendsto (fun y : M ↦ g⁻¹ • y) (𝓝 (g • x)) (𝓝 x) := by
    simpa only [inv_smul_smul] using
      (contMDiff_const_smul (I := I) (n := n) g⁻¹).continuous.tendsto (g • x)
  filter_upwards [htends.eventually hf] with y hy
  rw [Function.comp_apply, Function.comp_apply, ← hy, smul_inv_smul]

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

namespace ContMDiffSMul

section Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J' : ModelWithCorners 𝕜 EN HN}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N] [SMul G M] {n : ℕ∞ω}

/-- An action of `G` on a manifold `M` is jointly `Cⁿ` if a `Cⁿ` diffeomorphism
`Φ : M ≃ₘ^n⟮J, J'⟯ N` carries it to a jointly `Cⁿ` map `f : G → N → N`, in the sense that
`Φ (g • x) = f g (Φ x)`: then `g • x = Φ.symm (f g (Φ x))`. With `f g y = g • y`, this says that
an action on `M` is jointly `Cⁿ` when `Φ` is equivariant for a jointly `Cⁿ` action on `N`. -/
@[to_additive
/-- An additive action of `G` on a manifold `M` is jointly `Cⁿ` if a `Cⁿ` diffeomorphism
`Φ : M ≃ₘ^n⟮J, J'⟯ N` carries it to a jointly `Cⁿ` map `f : G → N → N`, in the sense that
`Φ (g +ᵥ x) = f g (Φ x)`. -/]
theorem of_diffeomorph (Φ : M ≃ₘ^n⟮J, J'⟯ N) {f : G → N → N}
    (hf : ContMDiff (I.prod J') J' n fun p : G × N ↦ f p.1 p.2)
    (hΦ : ∀ (g : G) (x : M), Φ (g • x) = f g (Φ x)) : ContMDiffSMul I J n G M :=
  ⟨(Φ.symm.contMDiff.comp (hf.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)))).congr
    fun p ↦ (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hΦ p.1 p.2))⟩

end Diffeomorph

end ContMDiffSMul

namespace ContMDiffConstSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J' : ModelWithCorners 𝕜 EN HN}
  {G : Type*} {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N]
  [ChartedSpace HN N] [SMul G M] {n : ℕ∞ω}

/-- `G` acts on a manifold `M` by `Cⁿ` maps if a `Cⁿ` diffeomorphism `Φ : M ≃ₘ^n⟮J, J'⟯ N`
carries each `g • ·` to a `Cⁿ` map `f g : N → N`, in the sense that `Φ (g • x) = f g (Φ x)`:
then `g • x = Φ.symm (f g (Φ x))`. With `f g y = g • y`, this says that an action on `M` is by
`Cⁿ` maps when `Φ` is equivariant for an action on `N` by `Cⁿ` maps. -/
@[to_additive
/-- `G` acts additively on a manifold `M` by `Cⁿ` maps if a `Cⁿ` diffeomorphism
`Φ : M ≃ₘ^n⟮J, J'⟯ N` carries each `g +ᵥ ·` to a `Cⁿ` map `f g : N → N`, in the sense that
`Φ (g +ᵥ x) = f g (Φ x)`. -/]
theorem of_diffeomorph (Φ : M ≃ₘ^n⟮J, J'⟯ N) {f : G → N → N}
    (hf : ∀ g : G, ContMDiff J' J' n (f g)) (hΦ : ∀ (g : G) (x : M), Φ (g • x) = f g (Φ x)) :
    ContMDiffConstSMul J n G M :=
  ⟨fun g ↦ (Φ.symm.contMDiff.comp ((hf g).comp Φ.contMDiff)).congr
    fun x ↦ (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hΦ g x))⟩

end ContMDiffConstSMul

namespace ContMDiffSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {M N : Type*} [NormedAddCommGroup M]
  [NormedSpace 𝕜 M] [NormedAddCommGroup N] [NormedSpace 𝕜 N] [SMul G M] {n : ℕ∞ω}

/-- An action of `G` on a normed space `M` is jointly `Cⁿ` if a continuous linear equivalence
`e : M ≃L[𝕜] N` carries it to a jointly `Cⁿ` map `f : G → N → N`, in the sense that
`e (g • x) = f g (e x)`. This is `ContMDiffSMul.of_diffeomorph` for `e`, which is a `Cⁿ`
diffeomorphism for every `n`, `ω` included. -/
@[to_additive
/-- An additive action of `G` on a normed space `M` is jointly `Cⁿ` if a continuous linear
equivalence `e : M ≃L[𝕜] N` carries it to a jointly `Cⁿ` map `f : G → N → N`, in the sense that
`e (g +ᵥ x) = f g (e x)`. -/]
theorem of_continuousLinearEquiv (e : M ≃L[𝕜] N) {f : G → N → N}
    (hf : ContMDiff (I.prod 𝓘(𝕜, N)) 𝓘(𝕜, N) n fun p : G × N ↦ f p.1 p.2)
    (he : ∀ (g : G) (x : M), e (g • x) = f g (e x)) : ContMDiffSMul I 𝓘(𝕜, M) n G M :=
  of_diffeomorph (e.toContDiffDiffeomorph n) hf <| by
    simpa only [ContinuousLinearEquiv.coe_toContDiffDiffeomorph] using he

end ContMDiffSMul

end
