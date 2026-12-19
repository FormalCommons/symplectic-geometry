/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The Cauchy–Riemann operator under an isomorphism of nodal curves

Let `e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'` be an isomorphism of nodal curves presented by
flag-pair data `d` on `C : ι → Type*` and `d'` on `C' : ι' → Type*`: a biholomorphism
`Σ i, C i ≃ Σ j, C' j` of the normalizations that matches the nodes. This file shows that the
Cauchy–Riemann operator `SymplecticGeometry.StableMap.delbar` of
`SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization` is natural under `e`, with the
real derivative `TauCeti.NodalGluing.Iso.realMFDeriv` of `e`.

## Main results

* `SymplecticGeometry.StableMap.cauchyRiemannSection_sigma_eq_delbar`: `∂bar_J` is Tau Ceti's
  `TauCeti.cauchyRiemannSection` on the whole normalization, for the almost complex structure of
  `Σ i, C i` as a complex manifold;
* `SymplecticGeometry.StableMap.delbar_comp_iso`: `∂bar_J (u' ∘ e) (z) = ∂bar_J u' (e z) ∘ de_z`
  for every map `u'` from the normalization of the target curve, with no differentiability
  hypothesis, since both sides vanish where `u'` is not differentiable.

Reading `∂bar_J` on the whole normalization lets Tau Ceti's
`TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right` apply to `e` itself, so that no
component reading of `e` is needed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5: an isomorphism of
  thickened maps precomposes the map with an isomorphism of the domain curves.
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

/-- The Cauchy–Riemann operator on the normalization is Tau Ceti's Cauchy–Riemann section of the
whole map, for the almost complex structure of `Σ i, C i` as a complex manifold. -/
theorem cauchyRiemannSection_sigma_eq_delbar (u : (Σ i, C i) → M) (z : Σ i, C i) :
    cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Σ i, C i)) J u z =
      delbar J u z := by
  obtain ⟨i, x⟩ := z
  ext v
  simp only [cauchyRiemannSection_apply, TauCeti.mfderiv_sigma,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  exact (delbar_apply J u i x v).symm

/-- **Naturality of the Cauchy–Riemann operator under an isomorphism of nodal curves.** For an
isomorphism `e` of nodal curves and any map `u'` from the normalization of its target,
`∂bar_J (u' ∘ e) (z) = ∂bar_J u' (e z) ∘ de_z`. -/
theorem delbar_comp_iso (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d') (u' : (Σ j, C' j) → M)
    (z : Σ i, C i) :
    delbar J (u' ∘ e) z = (delbar J u' (e z)).comp (e.realMFDeriv z) := by
  -- Both sides are read on the whole normalizations; the tangent spaces there and on the
  -- components are both `ℂ` by definition, so the two closing steps below typecheck.
  rw [← cauchyRiemannSection_sigma_eq_delbar, ← cauchyRiemannSection_sigma_eq_delbar,
    e.realMFDeriv_def]
  by_cases hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u' (e z)
  · exact cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right hu (e.isPseudoholomorphicAt z)
  · have hu' : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (u' ∘ e) z := by
      have h :=
        ((e.toDiffeomorph.restrictScalars' ℝ).isLocalDiffeomorph z).mdifferentiableAt_comp_iff
          (g := u') (I' := I) (by simp)
      rw [Diffeomorph.coe_restrictScalars', NodalGluing.Iso.coe_toDiffeomorph] at h
      exact h.not.mpr hu
    rw [cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hu',
      cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hu]
    exact (ContinuousLinearMap.zero_comp _).symm

end StableMap

end SymplecticGeometry

end
