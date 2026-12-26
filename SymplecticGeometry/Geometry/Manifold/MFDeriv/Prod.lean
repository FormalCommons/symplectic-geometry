/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Partial derivatives of a map on a product manifold

For a map `Ψ : M × M' → M''` differentiable at `(x, y)`, the derivative of `Ψ` at `(x, y)` on a
vertical tangent vector `(0, v)` is the derivative at `y` of the slice `u ↦ Ψ (x, u)` on `v`
(`MDifferentiableAt.mfderiv_apply_zero_mk`). It is stated for a map on the product itself, rather
than for an uncurried family, so that its uses need not read `Ψ` as
`Function.uncurry (Function.curry Ψ)`. Its proof is that of Tau Ceti's
`MDifferentiableAt.mfderiv_uncurry_apply_zero_mk`. As an equality of maps, the derivative of the
slice is that of `Ψ` composed with `ContinuousLinearMap.inr`
(`MDifferentiableAt.mfderiv_comp_prodMk_right`). On a horizontal vector `(v, 0)`, the slice
`z ↦ Ψ (z, y)` is given by Tau Ceti's `MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq`
with `Filter.EventuallyEq.rfl`.

The differentiability hypothesis cannot be dropped: if `Ψ` is not differentiable at `(x, y)`, its
`mfderiv` is `0`, while a slice can still be differentiable with a nonzero derivative.

Read through Tau Ceti's identification `TauCeti.Manifold.tangentSpaceProdEquiv` of the tangent
space of a product with the product of the tangent spaces, the differential of the slice inclusion
`y ↦ (x, y)` sends `w` to `(0, w)` (`TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right`)
and that of `x ↦ (x, y)` sends `v` to `(v, 0)`
(`TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left`). These restate Mathlib's
`mfderiv_prod_right` and `mfderiv_prod_left` on vectors, so that proofs need not unfold the tangent
space of a product to the product of the model spaces. They sit next to Tau Ceti's
`TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMap_id`, which treats `Prod.map id φ`.

That identification is the identity map, so the same two facts also hold with the tangent vector of
`M × M'` written directly as a pair (`mfderiv_prodMk_right_apply`, `mfderiv_prodMk_left_apply`).
These are the forms that `rw` and `simp` can use on the differential of a slice inclusion applied
to a vector.

The differential of the graph `z ↦ (f z, z)` of a map `f`, with its factors exchanged, has
second coordinate `v` on each tangent vector `v` at a point where `f` is differentiable
(`TauCeti.Manifold.mfderiv_graph_swap_snd_apply`). This is the counterpart of Tau Ceti's
`TauCeti.Manifold.mfderiv_graph_fst_apply` for `z ↦ (z, f z)`, with the same proof.

For `Φ : M × M' → M''` differentiable at `(f x, g x)`, the derivative within a set of
`u ↦ Φ (f u, g u)` is the sum of the partial derivatives of `Φ` composed with those of `f` and
`g` (`MDifferentiableAt.hasMFDerivWithinAt_comp_prodMk`), and so is its derivative at a point
(`MDifferentiableAt.hasMFDerivAt_comp_prodMk`). For curves the velocity is the sum of the partial
derivatives applied to the two velocities
(`MDifferentiableAt.hasMFDerivWithinAt_comp_prodMk_smulRight`). These follow from Mathlib's
`mfderiv_prod_eq_add_apply` and `HasMFDerivWithinAt.prodMk`, or `HasMFDerivAt.prodMk`. For `Φ`
valued in a normed space, the second partial derivative cancels in the derivative of
`u ↦ Φ (f u, g u) - Φ (f x, g u)`, which is the first partial derivative composed with that of `f`
(`MDifferentiableAt.hasMFDerivAt_comp_prodMk_sub`). For a parameter in `𝕜` and a curve `γ` in the
second factor, the derivative of `s ↦ Φ (s, γ s) - Φ (t, γ s)` at `t` is thus that of the slice
`s ↦ Φ (s, γ t)` (`MDifferentiableAt.hasDerivAt_comp_prodMk_sub`).

For a map `g : N → M × F'` into the product of a manifold and a normed space, differentiable at
`x`, the derivative of its second component `Prod.snd ∘ g`, as a function into `F'`, is the
second component of the differential of `g` (`MDifferentiableAt.mvfderiv_snd_comp`). It is Tau
Ceti's `MDifferentiableAt.mfderiv_snd_apply`, stated as an equality of maps.

Both slice inclusions are immersions in the sense of differentials, Mathlib's
`IsDiffImmersionAt`, since their differentials are `ContinuousLinearMap.inr` and
`ContinuousLinearMap.inl` (`isDiffImmersionAt_prodMk_right`, `isDiffImmersionAt_prodMk_left`).
Composing with them, each slice of an immersion on `M × M'` is an immersion
(`IsDiffImmersionAt.comp_prodMk_right`, `IsDiffImmersionAt.comp_prodMk_left`). With Mathlib's
`IsLocalDiffeomorphAt.isDiffImmersionAt`, this applies to each slice of a local diffeomorphism, so
that its differential is injective (`IsDiffImmersionAt.mfderiv_injective`).

A tangent vector of `M × M'` is in the kernel of the differential of the first projection exactly
when its first component is zero (`mem_ker_mfderiv_fst_iff`).
The differentials of the two projections together form an isomorphism
(`isInvertible_mfderiv_fst_prod_mfderiv_snd`).

On a product `E₁ × E₂` of model vector spaces, Mathlib has two models: the product
`𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)` of the self-models and the self-model `𝓘(𝕜, E₁ × E₂)`, whose charted
space structures agree only up to `modelWithCornersSelf_prod` and `chartedSpaceSelf_prod`. The
differentials of a map for the two are equal, for a map from `E₁ × E₂`
(`mfderiv_prod_modelWithCornersSelf_source`) and for a map into it
(`mfderiv_prod_modelWithCornersSelf_target`). These are the `mfderiv` counterparts of Tau Ceti's
`contMDiffAt_prod_modelWithCornersSelf_iff`, with the same proof.

For a map `f : M → M'`, the differential of `z ↦ (f z, z)`, the graph of `f` with its factors
exchanged, has first coordinate `df v` on a tangent vector `v`
(`TauCeti.Manifold.mfderiv_graph_swap_fst_apply`), whether or not `f` is differentiable at the
point. This adapts the proof of Tau Ceti's `TauCeti.Manifold.mfderiv_graph_snd_apply`, which
treats `z ↦ (z, f z)`, with the two factors exchanged. Where `f` is differentiable, with the
second coordinate, the differential sends `v` to `(df v, v)`
(`TauCeti.Manifold.mfderiv_graph_swap_apply`).

For a map `Ψ : 𝕜 × M → M''` and a function `φ : 𝕜 → 𝕜` with derivative `φ'` at `s`, the chain
rule for the reparametrization `Ψ ∘ Prod.map φ id` of the first factor reads
`d(Ψ ∘ Prod.map φ id)_(s, y) (a, w) = dΨ_(φ s, y) (φ' * a, w)`
(`HasDerivAt.mfderiv_comp_prodMap_id_apply`).
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*}
  [TopologicalSpace M''] [ChartedSpace H'' M'']

namespace MDifferentiableAt

variable {x : M} {y : M'}

/-- The differential of a map `Ψ : M × M' → M''`, differentiable at `(x, y)`, on a vertical
tangent vector `(0, v)` is the differential of the slice `u ↦ Ψ (x, u)` at `y` on `v`. -/
theorem mfderiv_apply_zero_mk {Ψ : M × M' → M''}
    (hΨ : MDifferentiableAt (I.prod I') I'' Ψ (x, y)) (v : TangentSpace I' y) :
    mfderiv (I.prod I') I'' Ψ (x, y) (0, v) = mfderiv I' I'' (fun u ↦ Ψ (x, u)) y v :=
  (mfderiv_prod_eq_add_apply hΨ).trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))

/-- The differential at `y` of the slice `u ↦ Ψ (x, u)` of a map `Ψ : M × M' → M''`,
differentiable at `(x, y)`, is the differential of `Ψ` at `(x, y)` composed with the inclusion
`ContinuousLinearMap.inr` of the second factor. -/
theorem mfderiv_comp_prodMk_right {Ψ : M × M' → M''}
    (hΨ : MDifferentiableAt (I.prod I') I'' Ψ (x, y)) :
    mfderiv I' I'' (fun u ↦ Ψ (x, u)) y =
      mfderiv (I.prod I') I'' Ψ (x, y) ∘L ContinuousLinearMap.inr 𝕜 E E' :=
  ContinuousLinearMap.ext fun v ↦ (hΨ.mfderiv_apply_zero_mk v).symm

end MDifferentiableAt

namespace MDifferentiableAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Φ : M × M' → M''}

/-- **Chain rule for a map on a product.** If `Φ : M × M' → M''` is differentiable at
`(f x, g x)` and `f`, `g` have derivatives `f'`, `g'` within `s` at `x`, then
`u ↦ Φ (f u, g u)` has derivative within `s` at `x` the sum of the partial derivatives of `Φ`
composed with `f'` and `g'`. -/
theorem hasMFDerivWithinAt_comp_prodMk {s : Set N} {x : N} {f : N → M} {g : N → M'}
    {f' : TangentSpace J x →L[𝕜] TangentSpace I (f x)}
    {g' : TangentSpace J x →L[𝕜] TangentSpace I' (g x)}
    (hΦ : MDifferentiableAt (I.prod I') I'' Φ (f x, g x)) (hf : HasMFDerivWithinAt J I f s x f')
    (hg : HasMFDerivWithinAt J I' g s x g') :
    HasMFDerivWithinAt J I'' (fun u ↦ Φ (f u, g u)) s x
      ((mfderiv I I'' (fun a ↦ Φ (a, g x)) (f x)).comp f' +
        (mfderiv I' I'' (fun b ↦ Φ (f x, b)) (g x)).comp g') :=
  (hΦ.hasMFDerivAt.comp_hasMFDerivWithinAt x (hf.prodMk hg)).congr_mfderiv
    (ContinuousLinearMap.ext fun _ ↦ mfderiv_prod_eq_add_apply hΦ)

/-- **Chain rule for a map on a product.** If `Φ : M × M' → M''` is differentiable at
`(f x, g x)` and `f`, `g` have derivatives `f'`, `g'` at `x`, then `u ↦ Φ (f u, g u)` has
derivative at `x` the sum of the partial derivatives of `Φ` composed with `f'` and `g'`. -/
theorem hasMFDerivAt_comp_prodMk {x : N} {f : N → M} {g : N → M'}
    {f' : TangentSpace J x →L[𝕜] TangentSpace I (f x)}
    {g' : TangentSpace J x →L[𝕜] TangentSpace I' (g x)}
    (hΦ : MDifferentiableAt (I.prod I') I'' Φ (f x, g x)) (hf : HasMFDerivAt J I f x f')
    (hg : HasMFDerivAt J I' g x g') :
    HasMFDerivAt J I'' (fun u ↦ Φ (f u, g u)) x
      ((mfderiv I I'' (fun a ↦ Φ (a, g x)) (f x)).comp f' +
        (mfderiv I' I'' (fun b ↦ Φ (f x, b)) (g x)).comp g') :=
  (hΦ.hasMFDerivAt.comp x (hf.prodMk hg)).congr_mfderiv
    (ContinuousLinearMap.ext fun _ ↦ mfderiv_prod_eq_add_apply hΦ)

/-- **Derivative of a difference of slices.** If `Φ : M × M' → V`, valued in a normed space, is
differentiable at `(f x, g x)` and `f`, `g` have derivatives `f'`, `g'` at `x`, then
`u ↦ Φ (f u, g u) - Φ (f x, g u)` has derivative at `x` the partial derivative of `Φ` in the first
factor composed with `f'`: the partial derivatives in the second factor of the two terms cancel. -/
theorem hasMFDerivAt_comp_prodMk_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {Φ : M × M' → V} {x : N} {f : N → M} {g : N → M'}
    {f' : TangentSpace J x →L[𝕜] TangentSpace I (f x)}
    {g' : TangentSpace J x →L[𝕜] TangentSpace I' (g x)}
    (hΦ : MDifferentiableAt (I.prod I') 𝓘(𝕜, V) Φ (f x, g x)) (hf : HasMFDerivAt J I f x f')
    (hg : HasMFDerivAt J I' g x g') :
    HasMFDerivAt J 𝓘(𝕜, V) (fun u ↦ Φ (f u, g u) - Φ (f x, g u)) x
      ((mfderiv I 𝓘(𝕜, V) (fun a ↦ Φ (a, g x)) (f x)).comp f') :=
  have hΦ₂ : MDifferentiableAt I' 𝓘(𝕜, V) (fun b ↦ Φ (f x, b)) (g x) :=
    hΦ.comp (g x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  ((hΦ.hasMFDerivAt_comp_prodMk hf hg).sub (hΦ₂.hasMFDerivAt.comp x hg)).congr_mfderiv
    (add_sub_cancel_right _ _)

/-- **Derivative in the parameter of a difference of slices.** If `Φ : 𝕜 × M → V`, valued in a
normed space, is differentiable at `(t, γ t)`, the curve `γ` is differentiable at `t`, and the
slice `s ↦ Φ (s, γ t)` has derivative `d` at `t`, then so does `s ↦ Φ (s, γ s) - Φ (t, γ s)`. -/
theorem hasDerivAt_comp_prodMk_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {Φ : 𝕜 × M → V} {γ : 𝕜 → M} {t : 𝕜} {d : V}
    (hΦ : MDifferentiableAt (𝓘(𝕜).prod I) 𝓘(𝕜, V) Φ (t, γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) (hd : HasDerivAt (fun s ↦ Φ (s, γ t)) d t) :
    HasDerivAt (fun s ↦ Φ (s, γ s) - Φ (t, γ s)) d t := by
  refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1
    (hΦ.hasMFDerivAt_comp_prodMk_sub (f := id) mdifferentiableAt_id.hasMFDerivAt
      hγ.hasMFDerivAt)).congr_fderiv (ContinuousLinearMap.ext_ring ?_))
  refine (hd.hasFDerivAt.mfderiv_apply _).trans ?_
  rw [mfderiv_id]
  exact (one_smul 𝕜 d).trans (ContinuousLinearMap.toSpanSingleton_apply_one 𝕜 d).symm

/-- **Chain rule for a map on a product, along curves.** If `Φ : M × M' → M''` is differentiable
at `(f t, g t)` and the curves `f`, `g` have velocities `v`, `w` within `s` at `t`, then the
curve `u ↦ Φ (f u, g u)` has velocity within `s` at `t` the sum of the partial derivatives of
`Φ` at `(f t, g t)` applied to `v` and `w`. -/
theorem hasMFDerivWithinAt_comp_prodMk_smulRight {s : Set 𝕜} {t : 𝕜} {f : 𝕜 → M} {g : 𝕜 → M'}
    {v : TangentSpace I (f t)} {w : TangentSpace I' (g t)}
    (hΦ : MDifferentiableAt (I.prod I') I'' Φ (f t, g t))
    (hf : HasMFDerivWithinAt 𝓘(𝕜) I f s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v))
    (hg : HasMFDerivWithinAt 𝓘(𝕜) I' g s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasMFDerivWithinAt 𝓘(𝕜) I'' (fun u ↦ Φ (f u, g u)) s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
      (mfderiv I I'' (fun a ↦ Φ (a, g t)) (f t) v + mfderiv I' I'' (fun b ↦ Φ (f t, b)) (g t) w)) :=
  (hΦ.hasMFDerivWithinAt_comp_prodMk hf hg).congr_mfderiv <| by
    refine ContinuousLinearMap.ext_ring ?_
    -- Both sides at `1`, restated on the tangent spaces: the source of the curve is `𝕜` only up
    -- to `TangentSpace 𝓘(𝕜) t`, so the lemmas on `smulRight` and `comp` do not apply as such.
    change mfderiv I I'' (fun a ↦ Φ (a, g t)) (f t) ((1 : 𝕜) • v) +
        mfderiv I' I'' (fun b ↦ Φ (f t, b)) (g t) ((1 : 𝕜) • w) =
      (1 : 𝕜) • (mfderiv I I'' (fun a ↦ Φ (a, g t)) (f t) v +
        mfderiv I' I'' (fun b ↦ Φ (f t, b)) (g t) w)
    rw [one_smul, one_smul, one_smul]

/-- For a map `g : N → M × F'` into the product of a manifold and a normed space, differentiable
at `x`, the derivative at `x` of its second component, as a function into `F'`, is the second
component of the differential of `g` at `x`. -/
theorem mvfderiv_snd_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {g : N → M × F'} {x : N} (hg : MDifferentiableAt J (I.prod 𝓘(𝕜, F')) g x) :
    mvfderiv J (Prod.snd ∘ g) x =
      ContinuousLinearMap.snd 𝕜 E F' ∘L mfderiv J (I.prod 𝓘(𝕜, F')) g x :=
  ContinuousLinearMap.ext fun v ↦ (mvfderiv_eq_mfderiv_apply _ x v).trans (hg.mfderiv_snd_apply v)

end MDifferentiableAt

namespace TauCeti.Manifold

variable {x : M} {y : M'}

/-- Under the identification of the tangent space of `M × M'` with the product of the tangent
spaces, the differential at `y` of the slice inclusion `z ↦ (x, z)` sends `w` to `(0, w)`. -/
theorem tangentSpaceProdEquiv_mfderiv_prodMk_right (w : TangentSpace I' y) :
    tangentSpaceProdEquiv (x, y) (mfderiv I' (I.prod I') (fun z ↦ (x, z)) y w) = (0, w) := by
  rw [mfderiv_prod_right, tangentSpaceProdEquiv_apply]
  exact ContinuousLinearMap.inr_apply ..

/-- Under the identification of the tangent space of `M × M'` with the product of the tangent
spaces, the differential at `x` of the slice inclusion `z ↦ (z, y)` sends `v` to `(v, 0)`. -/
theorem tangentSpaceProdEquiv_mfderiv_prodMk_left (v : TangentSpace I x) :
    tangentSpaceProdEquiv (x, y) (mfderiv I (I.prod I') (fun z ↦ (z, y)) x v) = (v, 0) := by
  rw [mfderiv_prod_left, tangentSpaceProdEquiv_apply]
  exact ContinuousLinearMap.inl_apply ..

/-- The differential of the graph `z ↦ (f z, z)`, with its factors exchanged, of a map `f`
differentiable at `x` has second coordinate `v` on `v`. -/
@[simp]
theorem mfderiv_graph_swap_snd_apply {f : M → M'} (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) : (mfderiv I (I'.prod I) (fun z ↦ (f z, z)) x v).2 = v := by
  have hg : MDifferentiableAt I (I'.prod I) (fun z ↦ (f z, z)) x := hf.prodMk mdifferentiableAt_id
  rw [← hg.mfderiv_snd_apply]
  -- The second coordinate of `z ↦ (f z, z)` is the identity by definition.
  exact DFunLike.congr_fun (mfderiv_id (I := I) (x := x)) v

end TauCeti.Manifold

variable {x : M} {y : M'}

/-- The differential at `y` of the slice inclusion `z ↦ (x, z)` sends `w` to the tangent vector
`(0, w)` of `M × M'` at `(x, y)`. -/
theorem mfderiv_prodMk_right_apply (w : TangentSpace I' y) :
    mfderiv I' (I.prod I') (fun z ↦ (x, z)) y w = (0, w) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv_apply _ _).symm.trans
    (TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right w)

/-- The differential at `x` of the slice inclusion `z ↦ (z, y)` sends `v` to the tangent vector
`(v, 0)` of `M × M'` at `(x, y)`. -/
theorem mfderiv_prodMk_left_apply (v : TangentSpace I x) :
    mfderiv I (I.prod I') (fun z ↦ (z, y)) x v = (v, 0) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv_apply _ _).symm.trans
    (TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left v)

/-- The slice inclusion `z ↦ (x, z)` of `M'` into `M × M'` is an immersion at every point, in the
sense of differentials: its differential has a continuous left inverse. -/
theorem isDiffImmersionAt_prodMk_right :
    IsDiffImmersionAt I' (I.prod I') (fun z ↦ (x, z)) y := by
  rw [isDiffImmersionAt_iff, mfderiv_prod_right]
  exact .inr

/-- The slice inclusion `z ↦ (z, y)` of `M` into `M × M'` is an immersion at every point, in the
sense of differentials: its differential has a continuous left inverse. -/
theorem isDiffImmersionAt_prodMk_left :
    IsDiffImmersionAt I (I.prod I') (fun z ↦ (z, y)) x := by
  rw [isDiffImmersionAt_iff, mfderiv_prod_left]
  exact .inl

namespace IsDiffImmersionAt

variable {Ψ : M × M' → M''}

/-- If `Ψ : M × M' → M''` is an immersion at `(x, y)`, in the sense of differentials, then so is
its slice `u ↦ Ψ (x, u)` at `y`. -/
theorem comp_prodMk_right (hΨ : IsDiffImmersionAt (I.prod I') I'' Ψ (x, y)) :
    IsDiffImmersionAt I' I'' (fun u ↦ Ψ (x, u)) y :=
  hΨ.comp (f := fun u ↦ (x, u)) isDiffImmersionAt_prodMk_right

/-- If `Ψ : M × M' → M''` is an immersion at `(x, y)`, in the sense of differentials, then so is
its slice `z ↦ Ψ (z, y)` at `x`. -/
theorem comp_prodMk_left (hΨ : IsDiffImmersionAt (I.prod I') I'' Ψ (x, y)) :
    IsDiffImmersionAt I I'' (fun z ↦ Ψ (z, y)) x :=
  hΨ.comp (f := fun z ↦ (z, y)) isDiffImmersionAt_prodMk_left

end IsDiffImmersionAt

/-- A tangent vector of `M × M'` at `p` lies in the kernel of the differential of the first
projection exactly when its first component vanishes. -/
theorem mem_ker_mfderiv_fst_iff {p : M × M'} {v : TangentSpace (I.prod I') p} :
    v ∈ (mfderiv (I.prod I') I Prod.fst p).ker ↔ v.1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, TauCeti.mfderiv_fst_apply]
  -- The left side compares `v.1` with the zero of `TangentSpace I p.1`, the right side with the
  -- zero of `E`; the two spaces agree only by definition.
  exact Iff.rfl

/-- The differentials at `z` of the two projections of `M × M'` together form an isomorphism. -/
theorem isInvertible_mfderiv_fst_prod_mfderiv_snd (z : M × M') :
    ((mfderiv (I.prod I') I Prod.fst z).prod
      (mfderiv (I.prod I') I' Prod.snd z)).IsInvertible := by
  rw [mfderiv_fst, mfderiv_snd]
  exact ⟨.refl 𝕜 _, ContinuousLinearMap.fst_prod_snd.symm⟩

namespace TauCeti.Manifold

/-- The differential of the graph `z ↦ (f z, z)` of a map `f`, with its factors exchanged, has
first coordinate `df v` on each tangent vector `v`. -/
@[simp]
theorem mfderiv_graph_swap_fst_apply {f : M → M'} {x : M} (v : TangentSpace I x) :
    (mfderiv I (I'.prod I) (fun z ↦ (f z, z)) x v).1 = mfderiv I I' f x v := by
  by_cases hf : MDifferentiableAt I I' f x
  swap
  · -- Neither the graph nor `f` is differentiable at `x`, so both differentials are `0`.
    have hg : ¬ MDifferentiableAt I (I'.prod I) (fun z ↦ (f z, z)) x :=
      fun hg ↦ hf (mdifferentiableAt_fst.comp x hg)
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl
  have hg : MDifferentiableAt I (I'.prod I) (fun z ↦ (f z, z)) x := hf.prodMk mdifferentiableAt_id
  exact (hg.mfderiv_fst_apply v).symm

/-- The differential of the graph `z ↦ (f z, z)`, with its factors exchanged, of a map `f`
differentiable at `x` sends `v` to `(df v, v)`. -/
theorem mfderiv_graph_swap_apply {f : M → M'} {x : M} (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) :
    mfderiv I (I'.prod I) (fun z ↦ (f z, z)) x v =
      ((mfderiv I I' f x v, v) : TangentSpace (I'.prod I) (f x, x)) :=
  Prod.ext (mfderiv_graph_swap_fst_apply v) (mfderiv_graph_swap_snd_apply hf v)

end TauCeti.Manifold

section ModelWithCornersSelf

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₂]

/-- On a product of model vector spaces, the differential of a map for the product of the
self-models is its differential for the self-model of the product. -/
theorem mfderiv_prod_modelWithCornersSelf_source (f : E₁ × E₂ → M') (p : E₁ × E₂) :
    mfderiv (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) I' f p = mfderiv 𝓘(𝕜, E₁ × E₂) I' f p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- For a map into a product of model vector spaces, its differential for the product of the
self-models is its differential for the self-model of the product. -/
theorem mfderiv_prod_modelWithCornersSelf_target (f : M → E₁ × E₂) (x : M) :
    mfderiv I (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) f x = mfderiv I 𝓘(𝕜, E₁ × E₂) f x := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end ModelWithCornersSelf

/-- The chain rule for a reparametrization `Ψ ∘ Prod.map φ id` of the first factor of `𝕜 × M`:
if `φ : 𝕜 → 𝕜` has derivative `φ'` at `s`, with `φ s = t`, and `Ψ` is differentiable at
`(t, y)`, then the differential of `Ψ ∘ Prod.map φ id` at `(s, y)` sends `(a, w)` to the
differential of `Ψ` at `(t, y)` on `(φ' * a, w)`. -/
theorem HasDerivAt.mfderiv_comp_prodMap_id_apply {Ψ : 𝕜 × M → M''}
    {φ : 𝕜 → 𝕜} {φ' s t : 𝕜} {y : M} (hφ : HasDerivAt φ φ' s) (ht : φ s = t)
    (hΨ : MDifferentiableAt (𝓘(𝕜, 𝕜).prod I) I'' Ψ (t, y)) (a : 𝕜) (w : E) :
    mfderiv (𝓘(𝕜, 𝕜).prod I) I'' (Ψ ∘ Prod.map φ id) (s, y) (a, w) =
      mfderiv (𝓘(𝕜, 𝕜).prod I) I'' Ψ (t, y) (φ' * a, w) := by
  subst ht
  have hφm : MDifferentiableAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) φ s := hφ.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp (s, y) hΨ (hφm.prodMap mdifferentiableAt_id),
    mfderiv_prodMap hφm mdifferentiableAt_id]
  refine congrArg (mfderiv (𝓘(𝕜, 𝕜).prod I) I'' Ψ (φ s, y)) (Prod.ext ?_ ?_)
  -- The tangent space of `𝕜 × M` is a type synonym of the product of the tangent spaces of `𝕜`
  -- and `M`, so the evaluation lemmas of `ContinuousLinearMap.prodMap` do not rewrite here: each
  -- coordinate is the corresponding factor of the product map applied to its coordinate.
  · exact (mfderiv_eq_fderiv_apply φ s a).trans <| by
      rw [hφ.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  · exact DFunLike.congr_fun (mfderiv_id (I := I) (x := y)) w

end
