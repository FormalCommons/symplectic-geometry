/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# The Cauchy–Riemann operator under an isomorphism of nodal curves

Let `e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'` be an isomorphism of nodal curves presented by
flag-pair data `d` on `C : ι → Type*` and `d'` on `C' : ι' → Type*`: a biholomorphism
`Σ i, C i ≃ Σ j, C' j` of the normalizations that matches the nodes. This file shows that the
Cauchy–Riemann operator `SymplecticGeometry.StableMap.delbar` of
`SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization` is natural under `e`.

## Main definitions

* `TauCeti.NodalGluing.Iso.realMFDeriv e z`: the derivative of `e` at `z`, as a real-linear map
  from the tangent space of the component of `z` to that of the component of `e z`, both read as
  real surfaces modelled on `𝓘(ℝ, ℂ)`.

## Main results

* `TauCeti.NodalGluing.Iso.isComplexLinear_realMFDeriv`: this derivative is complex linear for the
  almost complex structures of the two components as complex curves;
* `TauCeti.NodalGluing.Iso.realMFDeriv_symm_apply_realMFDeriv` and
  `TauCeti.NodalGluing.Iso.realMFDeriv_realMFDeriv_symm_apply`: the derivative of `e.symm` at `e z`
  is its inverse;
* `SymplecticGeometry.StableMap.delbar_comp_iso`: `∂bar_J (u' ∘ e) (z) = ∂bar_J u' (e z) ∘ de_z`
  for every map `u'` from the normalization of the target curve, with no differentiability
  hypothesis, since both sides vanish where `u'` is not differentiable;
* `TauCeti.NodalGluing.Iso.isComplexAntilinear_comp_realMFDeriv`: precomposition with `de_z`
  carries maps antilinear for the structure of the component of `e z` to maps antilinear for that
  of the component of `z`.

The proof of the naturality reads `∂bar_J` on the whole normalization, as Tau Ceti's
`TauCeti.cauchyRiemannSection` for the almost complex structure of `Σ i, C i` as a complex
manifold (`SymplecticGeometry.StableMap.cauchyRiemannSection_sigma_eq_delbar`), so that Tau Ceti's
`TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right` applies to `e` itself and no
component reading of `e` is needed. The proofs of the two inverse lemmas follow that of Tau Ceti's
`Diffeomorph.mfderiv_apply_mfderiv_symm_apply`, for the real derivative of the complex
diffeomorphism underlying `e`.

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

namespace TauCeti.NodalGluing.Iso

variable (e : Iso 𝓘(ℂ) ∞ d d')

/-- The derivative of an isomorphism of nodal curves `e` at a point `z` of the normalization, as a
real-linear map from the tangent space of the component of `z` to that of the component of `e z`,
the components being read as real surfaces. It is the real manifold derivative of `e` on the
normalizations, whose tangent spaces at `z` and at `z.2` are both `ℂ`. -/
def realMFDeriv (z : Σ i, C i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (e z).2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z

/-- The definition of the real derivative of an isomorphism of nodal curves. -/
theorem realMFDeriv_def (z : Σ i, C i) :
    e.realMFDeriv z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z :=
  (rfl)

variable [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C' i)]

/-- An isomorphism of nodal curves is pseudoholomorphic for the almost complex structures of the
normalizations as complex manifolds. -/
theorem isPseudoholomorphicAt (z : Σ i, C i) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Σ i, C i))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Σ i, C' i)) e z :=
  isPseudoholomorphicAt_ofComplexManifold_iff.2 <|
    e.toDiffeomorph.mdifferentiable (by simp) z

/-- An isomorphism of nodal curves is real differentiable on the normalizations. -/
theorem mdifferentiableAt_real (z : Σ i, C i) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z :=
  (e.isPseudoholomorphicAt z).mdifferentiableAt

/-- The real derivative of an isomorphism of nodal curves commutes with multiplication by `i`. -/
theorem realMFDeriv_I_smul (z : Σ i, C i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    e.realMFDeriv z (Complex.I • (show ℂ from v)) =
      Complex.I • (show ℂ from e.realMFDeriv z v) := by
  have h := (e.isPseudoholomorphicAt z).mfderiv_apply_commute v
  -- The tangent spaces of the normalization at `z` and of its component at `z.2` are both `ℂ`,
  -- and the almost complex structure of either acts as multiplication by `i`.
  have hz := SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (M := Σ i, C i) z v
  exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z) hz.symm).trans
    (h.trans (SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace _ _))

/-- The real derivative of an isomorphism of nodal curves is complex linear for the almost complex
structures of the components of `z` and of `e z` as complex curves. -/
theorem isComplexLinear_realMFDeriv (z : Σ i, C i) :
    IsComplexLinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' (e z).1)).almostComplexStructureAt
        (e z).2).toLinearMap
      (e.realMFDeriv z).toLinearMap := by
  rw [← isComplexLinearMap_iff_isComplexLinear, isComplexLinearMap_iff_apply]
  intro v
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  exact e.realMFDeriv_I_smul z v

/-- The derivative of the inverse of an isomorphism of nodal curves at `e z` undoes the derivative
of the isomorphism at `z`. -/
@[simp]
theorem realMFDeriv_symm_apply_realMFDeriv (z : Σ i, C i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    e.symm.realMFDeriv (e z) (e.realMFDeriv z v) = v := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ e) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z) :=
    mfderiv_comp z (e.symm.mdifferentiableAt_real (e z)) (e.mdifferentiableAt_real z)
  have hid : (e.symm ∘ e : (Σ i, C i) → Σ i, C i) = id := funext e.symm_apply_apply
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun L ↦ L v) h).symm

/-- The derivative of an isomorphism of nodal curves at `e.symm w` undoes the derivative of its
inverse at `w`. -/
@[simp]
theorem realMFDeriv_realMFDeriv_symm_apply (w : Σ i, C' i) (v : TangentSpace 𝓘(ℝ, ℂ) w.2) :
    e.realMFDeriv (e.symm w) (e.symm.realMFDeriv w v) = v := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) w =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm w)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w) :=
    mfderiv_comp w (e.mdifferentiableAt_real (e.symm w)) (e.symm.mdifferentiableAt_real w)
  have hid : (e ∘ e.symm : (Σ i, C' i) → Σ i, C' i) = id := funext e.apply_symm_apply
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun L ↦ L v) h).symm

/-- Precomposition with the derivative of an isomorphism of nodal curves at `z` carries a map
antilinear for the structure of the component of `e z` as a complex curve to one antilinear for
that of the component of `z`. -/
theorem isComplexAntilinear_comp_realMFDeriv {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {J' : W →ₗ[ℝ] W} {z : Σ i, C i}
    {A : TangentSpace 𝓘(ℝ, ℂ) (e z).2 →L[ℝ] W}
    (hA : IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' (e z).1)).almostComplexStructureAt
        (e z).2).toLinearMap J' A.toLinearMap) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap J' (A.comp (e.realMFDeriv z)).toLinearMap :=
  hA.comp_isComplexLinear (e.isComplexLinear_realMFDeriv z)

end TauCeti.NodalGluing.Iso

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
  · have hu' : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (u' ∘ e) z := fun h ↦ hu <| by
      -- `u' = (u' ∘ e) ∘ e.symm`, and `e.symm` is differentiable at `e z`.
      have h' : MDifferentiableAt 𝓘(ℝ, ℂ) I (u' ∘ e) (e.symm (e z)) :=
        (e.symm_apply_apply z).symm ▸ h
      convert h'.comp (e z) (e.symm.mdifferentiableAt_real (e z)) using 1
      funext w
      simp
    rw [cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hu',
      cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hu]
    exact (ContinuousLinearMap.zero_comp _).symm

end StableMap

end SymplecticGeometry

end
