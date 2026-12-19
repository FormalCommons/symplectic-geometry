/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.CurveIso
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalIso

/-!
# The vertical linearization under an isomorphism of nodal curves

Let `e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'` be an isomorphism of nodal curves presented by
flag-pair data `d` on `C : ι → Type*` and `d'` on `C' : ι' → Type*`, with real derivative
`TauCeti.NodalGluing.Iso.realMFDeriv`. Let `η` and `η'` be perturbation terms on the two
normalizations that `e` relates: `η` at `v ∘ e` and `z` is `η'` at `v` and `e z`, followed by the
derivative of `e` at `z`. This file carries the first-order data of the thickened Cauchy–Riemann
operator across `e`:

* `SymplecticGeometry.StableMap.linearization_comp_iso`: along a smooth family
  `t ↦ (u' t, ε t)` out of the normalization of `d'`, the vertical linearization of the
  pulled-back family `t ↦ (u' t ∘ e, ε t)` at `z` is that of `t ↦ (u' t, ε t)` at `e z`,
  followed by the derivative of `e` at `z`;
* `SymplecticGeometry.StableMap.isComplexAntilinear_comp_iso`: a section along `v` with
  antilinear values, precomposed with `e` and its derivative, has antilinear values along any
  map `u₀` with `u₀ = v ∘ e`. Applied to `e.symm` it gives the reverse direction.

These are the steps, on the side of the linearization and of the sections it should reach, of
the invariance of regularity under isomorphisms of thickened maps (Pardon, Definitions 9.2.3
and 9.2.5).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

open TauCeti

variable {ι ι' Flag Flag' : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace ℂ (C i)] {C' : ι' → Type*} [∀ i, TopologicalSpace (C' i)]
  [∀ i, ChartedSpace ℂ (C' i)] {d : NodalGluing.FlagPairData ι Flag C}
  {d' : NodalGluing.FlagPairData ι' Flag' C'}

namespace SymplecticGeometry

namespace StableMap

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C' i)]
  {J : SmoothAlmostComplexStructure I M}

/-- **The vertical linearization under an isomorphism of nodal curves.** Let `e` be an
isomorphism of nodal curves, and let the perturbation terms `η` and `η'` be related by `e`: for
every map `v` out of the normalization of the target, `η` at `v ∘ e` and `z` is `η'` at `v` and
`e z` followed by the derivative of `e` at `z`. Along a smooth family `t ↦ (u' t, ε t)`, the
vertical linearization of `t ↦ (u' t ∘ e, ε t)` at `z` is that of `t ↦ (u' t, ε t)` at `e z`,
followed by the derivative of `e` at `z`. -/
theorem linearization_comp_iso [I.Boundaryless] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d') {η : Perturbation C E J}
    {η' : Perturbation C' E J}
    (hη : ∀ (v : (Σ j, C' j) → M) (z : Σ i, C i) (p : E),
      η.toFun (v ∘ e) z p = (η'.toFun v (e z) p).comp (e.realMFDeriv z))
    {u' : ℝ → (Σ j, C' j) → M} {ε : ℝ → E} (hu : IsSmoothFamily I u') (hε : ContDiff ℝ ∞ ε)
    (z : Σ i, C i) :
    linearization η (fun t ↦ u' t ∘ e) ε z =
      (linearization η' u' ε (e z)).comp (e.realMFDeriv z) := by
  have hS : (fun t w ↦ delbar J (u' t ∘ e) w + η.toFun (u' t ∘ e) w (ε t)) =
      fun t w ↦ (delbar J (u' t) (e w) + η'.toFun (u' t) (e w) (ε t)).comp (e.realMFDeriv w) := by
    funext t w
    rw [delbar_comp_iso, hη, ContinuousLinearMap.add_comp]
  rw [linearization_def, linearization_def, hS]
  refine sectionDeriv_comp (S := fun t w ↦ delbar J (u' t) w + η'.toFun (u' t) w (ε t))
    ((hu.continuous _).continuousAt) ?_
  rw [sectionInChart_add]
  exact (differentiableAt_sectionInChart_delbar J (hu.contMDiffAt (e z).1 (0, (e z).2))).add
    (η'.differentiableAt_sectionInChart u' ε _ hu hε)

/-- **Antilinear sections under an isomorphism of nodal curves.** Let `s` be a section along a
map `v` out of the normalization of the target of an isomorphism `e` of nodal curves, whose value
at each `w` is antilinear for the complex structure of the component of `w` and `J (v w)`. For a
map `u₀` with `u₀ z = v (e z)` for every `z`, the section `z ↦ s (e z) ∘ de_z` along `u₀` has
values antilinear for the complex structure of the component of `z` and `J (u₀ z)`.

Applied to `e.symm`, with `u' ∘ e` in place of `v` and `u'` in place of `u₀`, this carries
antilinear sections along `u' ∘ e` back to antilinear sections along `u'`. -/
theorem isComplexAntilinear_comp_iso (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d')
    {v : (Σ j, C' j) → M} {u₀ : (Σ i, C i) → M} (h : ∀ z, u₀ z = v (e z))
    {s : ∀ w : Σ j, C' j, TangentSpace 𝓘(ℝ, ℂ) w.2 →L[ℝ] TangentSpace I (v w)}
    (hs : ∀ w, IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' w.1)).almostComplexStructureAt
        w.2).toLinearMap
      (J.almostComplexStructureAt (v w)).toLinearMap (s w).toLinearMap)
    (z : Σ i, C i) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt (u₀ z)).toLinearMap
      ((s (e z)).comp (e.realMFDeriv z)).toLinearMap := by
  rw [h z]
  exact e.isComplexAntilinear_comp_realMFDeriv (hs (e z))

end StableMap

end SymplecticGeometry

end
