/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalIso
import SymplecticGeometry.Geometry.Symplectic.StableMap.SectionSmoothness
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The Cauchy–Riemann operator, its linearization and regularity under isomorphisms of curves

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
  hypothesis, since both sides vanish where `u'` is not differentiable;
* `SymplecticGeometry.StableMap.linearization_comp_iso`: if perturbation terms `η` and `η'` on
  the two normalizations are related by `e`, so that `η` at `v ∘ e` and `z` is `η'` at `v` and
  `e z` followed by `de_z`, then along a smooth family `t ↦ (u' t, ε t)` the vertical
  linearization of `t ↦ (u' t ∘ e, ε t)` at `z` is that of `t ↦ (u' t, ε t)` at `e z`, followed
  by `de_z`. It differentiates `delbar_comp_iso` with
  `SymplecticGeometry.StableMap.sectionDeriv_comp`;
* `SymplecticGeometry.StableMap.IsRegularAt.comp_iso` and
  `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`: for perturbation terms related by `e`,
  `(u' ∘ e, p)` is a regular point on the curve `d` exactly when `(u', p)` is one on the curve
  `d'`. Smooth antilinear sections are moved across `e` with
  `SymplecticGeometry.StableMap.contMDiff_totalSpace_comp_iso` and
  `TauCeti.NodalGluing.Iso.isComplexAntilinear_comp_realMFDeriv_of_eq`, and families of maps with
  `SymplecticGeometry.StableMap.IsSmoothFamily.comp_iso`.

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

/-- **Regularity under an isomorphism of nodal curves.** Let `e` be an isomorphism of nodal curves
from `d` to `d'`, and let the perturbation terms `η` and `η'` be related by `e` as in
`linearization_comp_iso`. If `(u', p)` is a regular point for `η'` on the curve `d'`, then
`(u' ∘ e, p)` is a regular point for `η` on the curve `d`. A smooth antilinear section along
`u' ∘ e` is carried along `e.symm` to one along `u'`, which is the vertical linearization along a
family `t ↦ (u t, ε t)`; precomposing that family with `e` gives the family for the section along
`u' ∘ e`. -/
theorem IsRegularAt.comp_iso [I.Boundaryless] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d') {η : Perturbation C E J}
    {η' : Perturbation C' E J}
    (hη : ∀ (v : (Σ j, C' j) → M) (z : Σ i, C i) (p : E),
      η.toFun (v ∘ e) z p = (η'.toFun v (e z) p).comp (e.realMFDeriv z))
    {u' : (Σ j, C' j) → M} {p : E} (h : IsRegularAt d' η' u' p) :
    IsRegularAt d η (u' ∘ e) p := by
  obtain ⟨hu', h0, hs⟩ := isRegularAt_iff.1 h
  refine isRegularAt_iff.2 ⟨contMDiff_comp_iso e hu', fun z ↦ ?_, fun s hsm hsa ↦ ?_⟩
  · rw [delbar_comp_iso, hη, ← ContinuousLinearMap.add_comp, h0, ContinuousLinearMap.zero_comp]
  have huv : ∀ w, u' w = (u' ∘ e) (e.symm w) := fun w ↦ by
    rw [Function.comp_apply, NodalGluing.Iso.apply_symm_apply]
  obtain ⟨u, ε, rfl, rfl, hu, hε, hn, hlin⟩ := hs _
    (contMDiff_totalSpace_comp_iso e.symm huv s hsm)
    (e.symm.isComplexAntilinear_comp_realMFDeriv_of_eq huv hsa)
  refine ⟨fun t ↦ u t ∘ e, ε, rfl, rfl, hu.comp_iso e, hε,
    fun t f ↦ e.comp_apply_fstPoint_eq_comp_apply_sndPoint (hn t) f, fun z ↦ ?_⟩
  rw [linearization_comp_iso e hη hu hε, hlin]
  ext v
  -- `s` is evaluated at `e.symm (e z)`, which is `z` only propositionally.
  have key : ∀ z', z' = z → ∀ v' : TangentSpace 𝓘(ℝ, ℂ) z'.2, s z' v' = s z v' := by
    rintro _ rfl v'
    rfl
  -- The goal is this equation read through `ContinuousLinearMap.comp_apply`, which `rw` cannot
  -- use here, since the codomains are tangent spaces at points equal only propositionally.
  exact (key _ (e.symm_apply_apply z) _).trans
    (congrArg (s z) (e.realMFDeriv_symm_apply_realMFDeriv z v))

/-- **Regularity is invariant under isomorphisms of nodal curves.** Let `e` be an isomorphism of
nodal curves from `d` to `d'`, and let the perturbation terms `η` and `η'` be related by `e` as in
`linearization_comp_iso`. Then `(u' ∘ e, p)` is a regular point for `η` on the curve `d` exactly
when `(u', p)` is a regular point for `η'` on the curve `d'`. -/
theorem isRegularAt_comp_iso_iff [I.Boundaryless] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d') {η : Perturbation C E J}
    {η' : Perturbation C' E J}
    (hη : ∀ (v : (Σ j, C' j) → M) (z : Σ i, C i) (p : E),
      η.toFun (v ∘ e) z p = (η'.toFun v (e z) p).comp (e.realMFDeriv z))
    {u' : (Σ j, C' j) → M} {p : E} :
    IsRegularAt d η (u' ∘ e) p ↔ IsRegularAt d' η' u' p := by
  refine ⟨fun h ↦ ?_, IsRegularAt.comp_iso e hη⟩
  obtain ⟨hu, h0, hs⟩ := isRegularAt_iff.1 h
  have hu' : (u' ∘ e) ∘ e.symm = u' := funext fun w ↦ by
    rw [Function.comp_apply, Function.comp_apply, NodalGluing.Iso.apply_symm_apply]
  refine isRegularAt_iff.2 ⟨fun j ↦ ?_, fun w ↦ ?_, fun s hsm hsa ↦ ?_⟩
  · rw [← hu']
    exact contMDiff_comp_iso e.symm hu j
  · obtain ⟨z, rfl⟩ := EquivLike.surjective e w
    refine e.comp_realMFDeriv_injective z ?_
    dsimp only
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.add_comp, ← delbar_comp_iso, ← hη]
    exact h0 z
  obtain ⟨u, ε, hu0, rfl, hu, hε, hn, hlin⟩ := hs _
    (contMDiff_totalSpace_comp_iso e (u₀ := u' ∘ e) (fun _ ↦ Function.comp_apply) s hsm)
    (e.isComplexAntilinear_comp_realMFDeriv_of_eq (u₀ := u' ∘ e) (fun _ ↦ Function.comp_apply)
      hsa)
  refine ⟨fun t ↦ u t ∘ e.symm, ε, (congrArg (· ∘ e.symm) hu0).trans hu', rfl,
    hu.comp_iso e.symm, hε,
    fun t f ↦ e.symm.comp_apply_fstPoint_eq_comp_apply_sndPoint (hn t) f, fun w ↦ ?_⟩
  obtain ⟨z, rfl⟩ := EquivLike.surjective e w
  refine e.comp_realMFDeriv_injective z ?_
  have hue : (fun t ↦ (u t ∘ e.symm) ∘ e) = u := funext fun t ↦ funext fun z ↦ by
    rw [Function.comp_apply, Function.comp_apply, NodalGluing.Iso.symm_apply_apply]
  dsimp only
  refine (linearization_comp_iso e hη (hu.comp_iso e.symm) hε z).symm.trans ?_
  rw [hue]
  exact hlin z

end StableMap

end SymplecticGeometry

end
