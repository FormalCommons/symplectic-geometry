/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Linearization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
import SymplecticGeometry.Geometry.Symplectic.StableMap.LinearizedOperator
import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv

/-!
# The vertical linearization of the inhomogeneous equation is its linearized operator

Let `u` be a smooth family of maps from the normalization `Σ i, C i` of a nodal curve to `M`
(`SymplecticGeometry.StableMap.IsSmoothFamily`), `f : C i → M` a smooth map that agrees with
`u 0` on the component `C i`, and `ν` an inhomogeneous term on `C i × M`
(`SymplecticGeometry.StableMap.ComponentInhomogeneousTerm`), at least `C¹`. At every point `x` of
`C i`, the derivative at `t = 0` of `∂bar_J (u t) + ν(·, u t)` at `⟨i, x⟩`
(`SymplecticGeometry.StableMap.sectionDeriv`) is the linearized operator of the inhomogeneous
equation at `f` (`SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator`), applied to
the variation `∂_t u t` at `t = 0` along `C i`, read as a section `ξ` of the pullback of `TM`
along `f`. No zero of `∂bar_J (u 0) + ν(·, u 0)` is needed: the derivative is read in the chart
of `M` at `u 0 ⟨i, x⟩`, and so is the chart formula of the operator.

* `sectionDeriv_eq_fderiv_inhomogeneousTermInChart`: the derivative of the term `ν(x, u t ⟨i, x⟩)`
  alone is the derivative of `ν(x, ·)` read in the charts at `x` and at `u 0 ⟨i, x⟩`
  (`SymplecticGeometry.inhomogeneousTermInChart`), in the direction of the reading of the
  variation;
* `sectionDeriv_delbar_add_eq_inhomogeneousManifoldCauchyRiemannLinearization`: with `ξ` a section
  of `f *ᵖ TM`, the derivative of the sum is
  `SymplecticGeometry.inhomogeneousManifoldCauchyRiemannLinearization` of `f` in the direction of
  `ξ`;
* `sectionDeriv_delbar_add_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator`: with `ξ` a
  section of the complex bundle `f^*(TM, J)`, it is the operator applied to `ξ`, read in
  `f *ᵖ TM` through `fiberEquiv`;
* `linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add`: for a
  perturbation term `η` whose value at the parameter `e 0` and at `⟨i, x⟩` is `ν(x, v ⟨i, x⟩)`
  for every map `v`, the vertical linearization along `t ↦ (u t, e t)` is that operator applied to
  `ξ` plus `η (u 0) ⟨i, x⟩ (∂_t e t)`. The term in `∂_t e t` comes from the linearity of `η` in
  the parameter (`SymplecticGeometry.StableMap.linearization_eq_smul_add_smul`).

The term `∂bar_J` is handled as in `SymplecticGeometry.StableMap.LinearizedOperator`, whose
proof of `sectionDeriv_delbar_eq_normalizedManifoldCauchyRiemannLinearization` this file adapts,
with `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv` in place
of its version at a zero. For the term of `ν`, its reading in the chart of `M` at `u 0 ⟨i, x⟩` is
`inhomogeneousTermInChart` along the chart reading of `t ↦ u t ⟨i, x⟩`
(`SymplecticGeometry.inhomogeneousTermInChart_extChartAt`), so the chain rule gives its
derivative.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1.
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [I.Boundaryless]
  {u : ℝ → (Σ i, C i) → M} {n : ℕ∞}
  {s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)}

/-- **The term `ν(x, u t ⟨i, x⟩)` in a chart.** Let `s` be a family of sections whose value at
`⟨i, x⟩` is `ν(x, u t ⟨i, x⟩)` for `t` near `0`. Near `t = 0`, its reading in the extended chart of
`M` at `u 0 ⟨i, x⟩` is the reading `inhomogeneousTermInChart` of `ν(x, ·)` in the charts at `x`
and at `u 0 ⟨i, x⟩`, at the chart reading of `u t ⟨i, x⟩`. -/
theorem sectionInChart_eventuallyEq_inhomogeneousTermInChart (J : SmoothAlmostComplexStructure I M)
    {i : ι} (ν : ComponentInhomogeneousTerm C J n i) {x : C i}
    (hu : ContinuousAt (fun t ↦ u t ⟨i, x⟩) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t ⟨i, x⟩ = ν.val.tangentHom (x, u t ⟨i, x⟩)) :
    sectionInChart (u 0 ⟨i, x⟩) u s ⟨i, x⟩ =ᶠ[𝓝 0] fun t ↦
      inhomogeneousTermInChart J ν x (u 0 ⟨i, x⟩) (extChartAt 𝓘(ℝ, ℂ) x x)
        (extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩)) := by
  filter_upwards [hu.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (u 0 ⟨i, x⟩)), hs]
    with t ht hst
  have ht' : u t ⟨i, x⟩ ∈ (chartAt H' (u 0 ⟨i, x⟩)).source := by
    rwa [← extChartAt_source I]
  rw [inhomogeneousTermInChart_extChartAt J ν (mem_extChartAt_source x) ht, sectionInChart_def,
    hst, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt ht']
  ext v
  exact congrArg (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u t ⟨i, x⟩))
    (congrArg (ν.val.tangentHom (x, u t ⟨i, x⟩))
      (Manifold.symmL_trivializationAt_self (𝕜 := ℝ) (I := 𝓘(ℝ, ℂ)) x v).symm)

/-- **The derivative of the term `ν(x, u t ⟨i, x⟩)` in a chart.** Let `ν` be at least `C¹`, let
`t ↦ u t ⟨i, x⟩` be differentiable at `0`, and let `s` be a family of sections whose value at
`⟨i, x⟩` is `ν(x, u t ⟨i, x⟩)` for `t` near `0`. Then its reading in the extended chart `φ` of
`M` at `u 0 ⟨i, x⟩` has, at `t = 0`, the derivative of `inhomogeneousTermInChart` of `ν(x, ·)` at
the chart centre, in the direction of `∂_t φ (u t ⟨i, x⟩)` at `t = 0`. -/
theorem hasDerivAt_sectionInChart_inhomogeneousTermInChart (hn : 1 ≤ n)
    (J : SmoothAlmostComplexStructure I M) {i : ι} (ν : ComponentInhomogeneousTerm C J n i)
    {x : C i} (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t ⟨i, x⟩) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t ⟨i, x⟩ = ν.val.tangentHom (x, u t ⟨i, x⟩)) :
    HasDerivAt (sectionInChart (u 0 ⟨i, x⟩) u s ⟨i, x⟩)
      (fderiv ℝ (inhomogeneousTermInChart J ν x (u 0 ⟨i, x⟩) (extChartAt 𝓘(ℝ, ℂ) x x))
        (extChartAt I (u 0 ⟨i, x⟩) (u 0 ⟨i, x⟩))
        (deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩)) 0)) 0 := by
  have hg : DifferentiableAt ℝ (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩)) 0 :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (mem_chart_source H' (u 0 ⟨i, x⟩))).comp 0 hu)
  have hB : DifferentiableAt ℝ
      (inhomogeneousTermInChart J ν x (u 0 ⟨i, x⟩) (extChartAt 𝓘(ℝ, ℂ) x x))
      (extChartAt I (u 0 ⟨i, x⟩) (u 0 ⟨i, x⟩)) :=
    (contDiffAt_inhomogeneousTermInChart J ν (u 0 ⟨i, x⟩) (mem_extChartAt_target x)
      (mem_extChartAt_target _)).differentiableAt
      (by have := (zero_lt_one.trans_le hn).ne'; exact_mod_cast this)
  exact (hB.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg.hasDerivAt).congr_of_eventuallyEq
    (sectionInChart_eventuallyEq_inhomogeneousTermInChart J ν hu.continuousAt hs)

/-- **The derivative of the term `ν(x, u t ⟨i, x⟩)`.** Let `ν` be at least `C¹`, let
`t ↦ u t ⟨i, x⟩` be differentiable at `0`, and let `s` be a family of sections whose value at
`⟨i, x⟩` is `ν(x, u t ⟨i, x⟩)` for `t` near `0`. Then the derivative of `s` at `⟨i, x⟩` is the
derivative of `inhomogeneousTermInChart` of `ν(x, ·)`, in the charts at `x` and at `u 0 ⟨i, x⟩`,
at the chart centre and in the direction of `∂_t φ (u t ⟨i, x⟩)` at `t = 0`, for the extended
chart `φ` of `M` at `u 0 ⟨i, x⟩`. -/
theorem sectionDeriv_eq_fderiv_inhomogeneousTermInChart (hn : 1 ≤ n)
    (J : SmoothAlmostComplexStructure I M) {i : ι} (ν : ComponentInhomogeneousTerm C J n i)
    {x : C i} (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t ⟨i, x⟩) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t ⟨i, x⟩ = ν.val.tangentHom (x, u t ⟨i, x⟩)) :
    sectionDeriv u s ⟨i, x⟩ =
      (fderiv ℝ (inhomogeneousTermInChart J ν x (u 0 ⟨i, x⟩) (extChartAt 𝓘(ℝ, ℂ) x x))
        (extChartAt I (u 0 ⟨i, x⟩) (u 0 ⟨i, x⟩))
        (deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩)) 0) : ℂ →L[ℝ] E') := by
  rw [sectionDeriv_eq_deriv_self hu.continuousAt,
    (hasDerivAt_sectionInChart_inhomogeneousTermInChart hn J ν hu hs).deriv]

/-- **The derivative of `∂bar_J + ν` is the linearization of the inhomogeneous equation.** Let `u`
be a smooth family, `f` a smooth map that agrees with `u 0` on the component `C i`, `ξ` the
section of `f *ᵖ TM` given by the variation `∂_t u t` at `t = 0` along `C i`, and `ν` an
inhomogeneous term on `C i × M`, at least `C¹`. If a family of sections `s` takes the value
`ν(x, u t ⟨i, x⟩)` at `⟨i, x⟩` for `t` near `0`, then the derivative at `t = 0` of
`∂bar_J (u t) + s t` at `⟨i, x⟩` is `inhomogeneousManifoldCauchyRiemannLinearization` of `f` for
`ν`, in the direction of `ξ`, at `x`. No zero of `∂bar_J (u 0) + ν(·, u 0)` is needed. -/
theorem sectionDeriv_delbar_add_eq_inhomogeneousManifoldCauchyRiemannLinearization (hn : 1 ≤ n)
    (J : SmoothAlmostComplexStructure I M) {i : ι} (ν : ComponentInhomogeneousTerm C J n i)
    (hu : IsSmoothFamily I u) {x : C i} {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯}
    (hf : ∀ y, f y = u 0 ⟨i, y⟩) {ξ : ∀ y, ((f : C i → M) *ᵖ (TangentSpace I)) y}
    (hξ : ∀ y, ξ y = variation I u ⟨i, y⟩)
    (hs : ∀ᶠ t in 𝓝 0, s t ⟨i, x⟩ = ν.val.tangentHom (x, u t ⟨i, x⟩)) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z + s t z) ⟨i, x⟩ =
      inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x := by
  have hux : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t ⟨i, x⟩) 0 :=
    (hu.contMDiff_apply_left ⟨i, x⟩).mdifferentiableAt (by simp)
  have hdir := deriv_extChartAt_eventuallyEq_sectionCoord_comp_extChartAt_symm hu x hf hξ
  -- At the chart centre, the reading of the variation is the coordinate reading of `ξ` at `x`.
  have hd0 : deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩)) 0 =
      Manifold.sectionCoord ℝ (F := E') (V := TangentSpace I) f ξ (u 0 ⟨i, x⟩) x := by
    simpa only [Function.comp_apply, extChartAt_to_inv] using hdir.self_of_nhds
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f =
      writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩ := by
    rw [funext hf]
  rw [sectionDeriv_add (s := fun t w ↦ delbar J (u t) w) (hu.continuous _).continuousAt
      (differentiableAt_sectionInChart_delbar J (hu.contMDiffAt i (0, x)))
      (hasDerivAt_sectionInChart_inhomogeneousTermInChart hn J ν hux hs).differentiableAt,
    sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J (hu.contMDiffAt i (0, x)),
    sectionDeriv_eq_fderiv_inhomogeneousTermInChart hn J ν hux hs,
    hdir.normalizedCauchyRiemannDeriv_eq, hd0]
  ext v
  refine Eq.trans ?_ (inhomogeneousManifoldCauchyRiemannLinearization_apply f J ν ξ x v).symm
  rw [hf x, hw]
  rfl

/-- **The vertical linearization of `∂bar_J + ν` is the linearized operator.** Let `u` be a smooth
family, `f` a smooth map that agrees with `u 0` on the component `C i`, `ξ` the section of the
complex bundle `f^*(TM, J)` given by the variation `∂_t u t` at `t = 0` along `C i`, and `ν` an
inhomogeneous term on `C i × M`, at least `C¹`. If a family of sections `s` takes the value
`ν(x, u t ⟨i, x⟩)` at `⟨i, x⟩` for `t` near `0`, then the derivative at `t = 0` of
`∂bar_J (u t) + s t` at `⟨i, x⟩` is the linearized operator `D ξ` of the inhomogeneous equation
at `f` (`inhomogeneousLinearizedCauchyRiemannOperator`), read in `f *ᵖ TM` through `fiberEquiv`.

This is the operator `D_u` of McDuff–Salamon, Proposition 3.1.1, with an inhomogeneous term, at
one point; McDuff and Salamon state it at a solution of the equation, where it does not depend
on the charts. -/
theorem sectionDeriv_delbar_add_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator
    (hn : 1 ≤ n) (J : SmoothAlmostComplexStructure I M) {i : ι}
    (ν : ComponentInhomogeneousTerm C J n i) (hu : IsSmoothFamily I u) {x : C i}
    {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯} (hf : ∀ y, f y = u 0 ⟨i, y⟩)
    {ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, (J.pullbackComplexStructure f).fiberEquiv y (ξ y) = variation I u ⟨i, y⟩)
    (hs : ∀ᶠ t in 𝓝 0, s t ⟨i, x⟩ = ν.val.tangentHom (x, u t ⟨i, x⟩))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z + s t z) ⟨i, x⟩ v =
      (J.pullbackComplexStructure f).fiberEquiv x
        (inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x v) := by
  rw [fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply]
  exact DFunLike.congr_fun
    (sectionDeriv_delbar_add_eq_inhomogeneousManifoldCauchyRiemannLinearization hn J ν hu hf hξ hs)
    v

/-- **The vertical linearization for a perturbation term given by an inhomogeneous term.** Let
`t ↦ (u t, e t)` be a smooth family, `f` a smooth map that agrees with `u 0` on the component
`C i`, `ξ` the section of the complex bundle `f^*(TM, J)` given by the variation `∂_t u t` at
`t = 0` along `C i`, and `ν` an inhomogeneous term on `C i × M`, at least `C¹`. If, at the
parameter `e 0`, the perturbation term `η` at a point `⟨i, x⟩` is `ν(x, v ⟨i, x⟩)` for every map
`v`, then the vertical linearization of `η` along `t ↦ (u t, e t)` at `⟨i, x⟩` is the linearized
operator of the inhomogeneous equation at `f`, applied to `ξ` and read in `f *ᵖ TM` through
`fiberEquiv`, plus `η (u 0) ⟨i, x⟩ (∂_t e t)`. -/
theorem linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add
    (hn : 1 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SmoothAlmostComplexStructure I M} {i : ι} (ν : ComponentInhomogeneousTerm C J n i)
    (η : Perturbation C E J) (hu : IsSmoothFamily I u) {e : ℝ → E} (he : ContDiff ℝ ∞ e)
    {x : C i} (hη : ∀ w : (Σ i, C i) → M, η.toFun w ⟨i, x⟩ (e 0) = ν.val.tangentHom (x, w ⟨i, x⟩))
    {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯} (hf : ∀ y, f y = u 0 ⟨i, y⟩)
    {ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, (J.pullbackComplexStructure f).fiberEquiv y (ξ y) = variation I u ⟨i, y⟩)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearization η u e ⟨i, x⟩ v =
      HAdd.hAdd (α := TangentSpace I (u 0 ⟨i, x⟩)) (β := TangentSpace I (u 0 ⟨i, x⟩))
        ((J.pullbackComplexStructure f).fiberEquiv x
          (inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x v))
        (η.toFun (u 0) ⟨i, x⟩ (deriv e 0) v) := by
  have hc : IsSmoothFamily I fun _ : ℝ ↦ u 0 := isSmoothFamily_const (hu.contMDiff_apply 0)
  -- Split the variation into that of `t ↦ (u t, e 0)` and that of `t ↦ (u 0, e t)`.
  rw [linearization_eq_smul_add_smul η 1 1 hu hu hc he contDiff_const he rfl rfl rfl rfl
    (fun z ↦ by simp [variation_apply]) (by simp)]
  -- Along `t ↦ (u t, e 0)`, the perturbation term at `⟨i, x⟩` is `ν(x, u t ⟨i, x⟩)`.
  have h₁ : linearization η u (fun _ ↦ e 0) ⟨i, x⟩ v =
      (J.pullbackComplexStructure f).fiberEquiv x
        (inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x v) := by
    rw [linearization_def]
    exact sectionDeriv_delbar_add_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator hn J
      ν hu hf hξ (.of_forall fun t ↦ hη (u t)) v
  -- Along `t ↦ (u 0, e t)`, `∂bar_J` is constant and the perturbation term is linear in `e t`.
  have h₂ : linearization η (fun _ ↦ u 0) e ⟨i, x⟩ = η.toFun (u 0) ⟨i, x⟩ (deriv e 0) := by
    rw [linearization_eq_add η hc he, η.sectionDeriv_const_eq_toFun_deriv (u 0)
      ((he.differentiable (by simp)) 0), sectionDeriv_const]
    -- The derivative of the constant `∂bar_J (u 0)` is taken in `ℂ →L[ℝ] E'`.
    exact (congrArg (· + η.toFun (u 0) ⟨i, x⟩ (deriv e 0))
      (deriv_const (𝕜 := ℝ) (F := ℂ →L[ℝ] E') (0 : ℝ) _)).trans (zero_add _)
  rw [one_smul, one_smul, IsAddApply.add_apply, h₁, h₂]

end StableMap

end SymplecticGeometry

end
