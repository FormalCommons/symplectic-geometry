/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Differentials of maps that agree near a point

Mathlib's `Filter.EventuallyEq.mfderiv_eq` says that two maps `f₁` and `f` that agree near `x`
have the same differential at `x`, up to the identification `tangentSpaceCast` of the tangent
spaces at the points `f x` and `f₁ x`, which are equal only propositionally. On a tangent vector
that identification is the identity, so the two differentials take the same value on each vector
(`Filter.EventuallyEq.mfderiv_apply_eq`). This is the form in which proofs use the equality,
without unfolding the cast.

Tau Ceti's `TauCeti.mfderiv_comp_mfderiv_of_comp_eq` says that if `f ∘ g = h ∘ f` and `g` fixes
`p`, then `df_p ∘ dg_p = dh_(f p) ∘ df_p`. A differential depends only on the germ of the map, so
the semiconjugacy is needed only near `p` (`mfderiv_comp_mfderiv_of_eventuallyEq`). The proof
adapts Tau Ceti's, using `Filter.EventuallyEq.mfderiv_apply_eq` where Tau Ceti rewrites by the
global equality.
-/

public section

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

namespace Filter.EventuallyEq

/-- Two maps that agree near `x` have differentials at `x` that take the same value on each
tangent vector at `x`. -/
theorem mfderiv_apply_eq {f₁ f : M → M'} {x : M} (h : f₁ =ᶠ[𝓝 x] f) (v : TangentSpace I x) :
    mfderiv I I' f₁ x v = mfderiv I I' f x v := by
  rw [h.mfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    tangentSpaceCast_apply]

end Filter.EventuallyEq

/-- **Maps semiconjugate near a fixed point intertwine the differentials.** If `f ∘ g = h ∘ f`
near `p` and `g` fixes `p`, then `df_p ∘ dg_p = dh_(f p) ∘ df_p`. Where `f` is not differentiable
at `p` both sides vanish. -/
theorem mfderiv_comp_mfderiv_of_eventuallyEq {f : M → M'} {g : M → M} {h : M' → M'} {p : M}
    (hfg : f ∘ g =ᶠ[𝓝 p] h ∘ f) (hp : g p = p) (hg : MDifferentiableAt I I g p)
    (hh : MDifferentiableAt I' I' h (f p)) :
    (mfderiv I I' f p).comp (mfderiv I I g p) =
      (mfderiv I' I' h (f p)).comp (mfderiv I I' f p) := by
  by_cases hfp : MDifferentiableAt I I' f p
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hfp]
    exact (ContinuousLinearMap.zero_comp _).trans (ContinuousLinearMap.comp_zero _).symm
  rw [← TauCeti.mfderiv_comp_of_apply_eq_self hfp hg hp, ← mfderiv_comp p hh hfp]
  ext v
  exact hfg.mfderiv_apply_eq v

end
