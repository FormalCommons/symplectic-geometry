/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
public import SymplecticGeometry.Geometry.Manifold.ChartDisc
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Manifold.Flat
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import SymplecticGeometry.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Symplectic.Flux.Family
import SymplecticGeometry.Geometry.Symplectic.Flux.Hamiltonian
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.SymplecticIsotopy
import SymplecticGeometry.Geometry.Manifold.DeRham.PeriodicLoop
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Hamiltonian holonomy and Hamiltonian curvature

Let `D` be a smooth Ehresmann connection on a proper smooth map `proj : M → B`, whose horizontal
spaces are the `τ`-orthogonals of the vertical spaces for a two-form `τ` on `M`. For a smooth
family of curves `Δ : ℝ × ℝ → B`, a trivialization `e` of `proj` and a loop `c` in its fibre `F`,
let `C = hD.transportedCylinder e Δ c`, so that `C (s, t, θ)` is the transport along
`t ↦ Δ (s, t)` of the point with coordinates `(Δ (s, 0), c θ)`. For the velocity `X_s` of the
holonomy diffeotopy of a disc `Δ`, the period of `ι(X_s)σ` along `c` is minus the integral of
`dτ(∂ₛC, ∂ₜC, ∂_θC)` over `[0, 1]²`
(`TauCeti.IsEhresmannConnection.period_interior_velocity_holonomyDiffeotopy`). This file rewrites
that integrand through the curvature of `D`.

Fix `p = (s, t, θ)` and smooth vector fields `v₁ v₂` on `B` with values `∂ₛΔ (s, t)` and
`∂ₜΔ (s, t)` at `Δ (s, t)`; write `v♯` for the horizontal lift of `v` and `Ω` for the curvature
`[v₁♯, v₂♯] - [v₁, v₂]♯` of `D` at `C p`. Since `proj ∘ C` is `(s, t, θ) ↦ Δ (s, t)`, the
derivative `∂ₜC` is horizontal over `∂ₜΔ`, hence equal to `v₂♯`; `∂_θC` is vertical; and `∂ₛC`
differs from `v₁♯` by a vertical vector. When `τ` is vertically closed, `dτ` vanishes on two
vertical vectors, so `dτ(∂ₛC, ∂ₜC, ∂_θC) = dτ(v₁♯, v₂♯, ∂_θC)`. The curvature identity
`TauCeti.IsEhresmannConnection.apply_curvature_eq_mvfderiv_sub_mextDeriv` then gives

`dτ(∂ₛC, ∂ₜC, ∂_θC) = ∂_θ (τ(v₁♯, v₂♯) ∘ C) - τ(Ω, ∂_θC)`

at `p`, the derivative of `τ(v₁♯, v₂♯)` along `∂_θC` being the `θ`-derivative along the
cylinder by the chain rule. The function `θ ↦ τ(v₁♯, v₂♯)(C (s, t, θ))` is smooth, and
`1`-periodic for a `1`-periodic `c`, so its derivative integrates to zero over a period.

Since the curvature at `C (s, t, θ)` of smooth fields depends only on their values at `Δ (s, t)`,
it is the curvature tensor `Ω` of `D` there on `∂ₛΔ` and `∂ₜΔ`. Integrating over `θ ∈ [0, 1]`
and then over `t ∈ [0, 1]`, the period of `ι(X_s)σ` along `c` becomes

`∫₀¹ ∫₀¹ τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC) dθ dt`,

with a plus sign: the minus sign of the curvature term cancels that of
`period_interior_velocity_holonomyDiffeotopy`. The integrand of the inner integral is continuous
in `θ` because `C` is smooth near each `(s, t, θ)` with `Δ (s, 0)` in the base set of `e`
(Tau Ceti's `TauCeti.SmoothForm.contDiffOn_mpullback`).

When `D` has Hamiltonian curvature for an atlas `A` on whose fibres `τ` restricts to `σ`, the
inner integral vanishes. Fix `s, t`, a chart `e'` of `A` at `Δ (s, t)` and a Hamiltonian `f` of
the curvature read in `e'`. Since `∂_θC` is vertical,
`TauCeti.IsEhresmannConnection.apply_curvature_eq_mvfderiv_of_isHamiltonianVectorField` turns
`τ(Ω, ∂_θC)` into the `θ`-derivative of `f ((e' (C (s, t, θ))).2)`, a `1`-periodic function, whose
derivative integrates to zero over a period (`Function.Periodic.intervalIntegral_deriv_eq_zero`).
No relation between `τ` and `D` is needed for this step.

This is the computation behind the equivalence of Hamiltonian holonomy around discs and
Hamiltonian curvature for symplectic connections of McDuff–Salamon [McDuffSalamon2017],
Lemma 6.4.8 and Exercise 6.4.9 (see also [McDuffSalamon2019Errata]), and of
Guillemin–Lerman–Sternberg [GuilleminLermanSternberg1996], §1.4. The bracket, and so the
curvature, is Mathlib's `VectorField.mlieBracket`, as in [GuilleminLermanSternberg1996]; the
curvature of [McDuffSalamon2017] is its negative.

## Main results

* `TauCeti.IsEhresmannConnection.mextDeriv_mfderiv_transportedCylinder_eq`: for a vertically
  closed `τ`, `dτ(∂ₛC, ∂ₜC, ∂_θC) = dτ(v₁♯, v₂♯, ∂_θC)`.
* `TauCeti.IsEhresmannConnection.mpullback_mextDeriv_transportedCylinder_eq_deriv_sub`: the
  integrand of the variation of holonomy through the curvature.
* `TauCeti.IsEhresmannConnection.contDiff_val_horizontalLiftField_transportedCylinder`: the
  function `θ ↦ τ(v₁♯, v₂♯)(C (s, t, θ))` is smooth; for a `1`-periodic `c` it is `1`-periodic
  by `TauCeti.IsEhresmannConnection.transportedCylinder_add_one`.
* `TauCeti.IsEhresmannConnection.integral_mpullback_mextDeriv_transportedCylinder_eq_neg`: at
  fixed `s` and `t`, the integral over `θ ∈ [0, 1]` of `dτ(∂ₛC, ∂ₜC, ∂_θC)` is minus that of
  `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)`.
* `period_interior_velocity_holonomyDiffeotopy_eq_integral_curvatureTensor`, in the namespace
  `TauCeti.IsEhresmannConnection`:
  the variation of holonomy through the curvature, the period of `ι(X_s)σ` along `c` as the
  integral of `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)` over `[0, 1]²`.
* `TauCeti.IsEhresmannConnection.integral_val_curvatureTensor_transportedCylinder_eq_zero`: for
  Hamiltonian curvature, the integral over `θ ∈ [0, 1]` of `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)` is zero.
* `TauCeti.IsEhresmannConnection.chartDiscCurvatureIntegrand`: for the small discs
  `D_r = SymplecticGeometry.chartDisc IB b w₁ w₂ r` and their transported cylinders `C_r`, the
  function `(r, s, t, θ) ↦ τ(Ω(W₁, W₂), ∂_θC_r)` at `C_r (s, t, θ)`, the integrand of the results
  below on small discs.
* `exists_pos_continuousOn_val_curvatureTensor_transportedCylinder_chartDisc`, in the namespace
  `TauCeti.IsEhresmannConnection`: for the small discs
  `D_r = SymplecticGeometry.chartDisc IB b w₁ w₂ r` and their transported cylinders `C_r`, the
  integrand `τ(Ω(W₁, W₂), ∂_θC_r)` at `(s₀, t, θ)` is continuous in `(r, t, θ)` for `|r|` small.
  Near `b`, the images `W₁ W₂` of `w₁ w₂` under the derivative of the inverse chart are the values
  of Tau Ceti's smooth fields `TauCeti.bumpChartField`, so the integrand is the pull-back along
  `(r, s, t, θ) ↦ C_r (s, t, θ)` (smooth by `contMDiffOn_transportedCylinder_param`) of the
  smooth one-form `ι_K τ`, with `K` the curvature of those fields (smooth by
  `contMDiff_curvature`).
* `TauCeti.IsEhresmannConnection.curvatureTensor_mfderiv_chartDisc`: on the derivatives of the
  small disc `SymplecticGeometry.chartDisc` through a point of a chart, the curvature tensor is
  `2π r² φ(s) φ'(s) (1 - cos (2πt))` times its value on the images of the two vectors spanning
  the disc, as for any alternating bilinear map
  (`LinearMap.IsAlt.apply_mfderiv_chartDisc_fst_snd`, from Tau Ceti's
  `LinearMap.IsAlt.apply_smul_add_smul`).
* `TauCeti.IsEhresmannConnection.val_curvatureTensor_transportedCylinder_chartDisc_zero`: at radius
  `r = 0` the disc is constant at `b`, its transported cylinder is `(s, t, θ) ↦ e⁻¹ (b, c θ)`, and
  `τ(Ω(W₁, W₂), ∂_θC)` there is `σ(X (c θ), c' θ)`, for `X` the curvature read in `e` of fields
  through `w₁` and `w₂`; it does not depend on `s` or `t`. Its integral over `θ ∈ [0, 1]` is the
  line integral of `ι_X σ` along `c`
  (`TauCeti.IsEhresmannConnection.integral_val_curvatureTensor_transportedCylinder_chartDisc_zero`).
* `HasHamiltonianDiscHolonomy.isHamiltonian_holonomyDiffeotopy`, in the namespace
  `TauCeti.IsEhresmannConnection`: when the holonomy around discs on a proper map is Hamiltonian
  for a closed `σ`, the holonomy diffeotopy is Hamiltonian, since each of its slices is the
  holonomy of a loop that bounds a disc; so each `ι(X_s)σ` is exact and its periods vanish
  (`HasHamiltonianDiscHolonomy.pathIntegral_interiorₗ_velocity_holonomyDiffeotopy_eq_zero`).
* `TauCeti.IsEhresmannConnection.hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature`: a
  symplectic connection with Hamiltonian curvature, on a proper map with a symplectic atlas and a
  preconnected fibre, has Hamiltonian holonomy around discs. For a vertically closed connection
  two-form, the period formula above and the vanishing of its inner integral kill every period of
  `ι(X_s)σ` on a smooth periodic loop. Since `ι(X_s)σ` is closed, it is exact
  (`TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero`), so the holonomy
  diffeotopy is Hamiltonian and its end, the holonomy of the boundary loop, lies in the
  Hamiltonian group.
* `HasHamiltonianDiscHolonomy.pathIntegral_interior_curvatureIn_eq_zero`, in the namespace
  `TauCeti.IsEhresmannConnection`: conversely, for a symplectic connection on a proper map with a
  symplectic atlas whose holonomy around discs is Hamiltonian, every period of `ι_X σ` on a
  smooth `1`-periodic loop vanishes, for `X` the curvature at `b` of two smooth fields read in a
  chart. Fix `s₀ = 1/2`. For the small discs `D_r`, the period of the holonomy velocity at `s₀`
  vanishes, and by the curvature formula on the derivatives of `D_r` it is `κ r² G(r)`, for a
  constant `κ ≠ 0` and `G(r) = ∫₀¹ (1 - cos 2πt) ∫₀¹ τ(Ω(W₁, W₂), ∂_θC_r) dθ dt`. So `G`
  vanishes for small `r ≠ 0`; it is continuous at `0` by the continuity of its integrand (Tau
  Ceti's `TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn`), so `G(0) = 0`, and
  `G(0)` is the period of `ι_X σ`, since `1 - cos 2πt` has integral `1`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4, Lemma 6.4.8 and Exercise 6.4.9, and Proposition 10.2.12.
* [D. McDuff and D. Salamon, *Errata*][McDuffSalamon2019Errata]
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.3–1.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {e : Trivialization F proj} {Δ : ℝ × ℝ → B}
  {c : ℝ → F}

/-- **The vertical part of `∂ₛC` drops out.** Let `τ` be a vertically closed two-form on `M`,
in the setting of `mfderiv_proj_transportedCylinder`. For fields `v₁ v₂` on `B` whose values at
`Δ (s, t)` are the derivatives of `Δ` in `s` and in `t`, the exterior derivative of `τ` at
`C (s, t, θ)` takes the same value on the derivatives `(∂ₛC, ∂ₜC, ∂_θC)` of the transported
cylinder `C` as on `(v₁♯, v₂♯, ∂_θC)`. The connection need not be that of `τ`. -/
theorem mextDeriv_mfderiv_transportedCylinder_eq {τ : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {s t θ : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (h₁ : v₁ (Δ (s, t)) = mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0))
    (h₂ : v₂ (Δ (s, t)) = mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)) :
    mextDeriv τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (1, 0, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] =
      mextDeriv τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.horizontalLiftField v₁ (hD.transportedCylinder e Δ c (s, t, θ)),
          hD.horizontalLiftField v₂ (hD.transportedCylinder e Δ c (s, t, θ)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] := by
  set C := hD.transportedCylinder e Δ c
  set x := C (s, t, θ)
  set S := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (1, 0, 0)
  set T := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 1, 0)
  set Θ := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 0, 1)
  have hΘ : Θ ∈ (mfderiv IM IB proj x).ker :=
    hD.mfderiv_transportedCylinder_apply_mem_ker (by simp) (hf.of_le (by simp)) hfp
      (hΔ.of_le (by simp)) hs
  -- `S - v₁♯` is vertical: both project to the derivative of `Δ` in `s`.
  have hS : S - hD.horizontalLiftField v₁ x ∈ (mfderiv IM IB proj x).ker := by
    have hx : proj x = Δ (s, t) :=
      hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hs _ _
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ContinuousLinearMap.coe_coe,
      mfderiv_horizontalLiftField,
      hD.mfderiv_proj_transportedCylinder hf hfp he_symm hΔ hc hs (1, 0, 0)]
    exact h₁.symm.trans (congrArg (fun b ↦ (v₁ b : EB)) hx).symm
  -- `dτ` vanishes on two vertical vectors, here in the first and the last slot.
  have hV : mextDeriv τ.val x ![S - hD.horizontalLiftField v₁ x, T, Θ] = 0 := by
    have h0 := SmoothTwoForm.isVerticallyClosed_iff.1 hτ x _ hS _ hΘ T
    have hsw := (mextDeriv τ.val x).toAlternatingMap.map_swap
      ![S - hD.horizontalLiftField v₁ x, Θ, T] (i := 1) (j := 2) (by decide)
    have hv : ![S - hD.horizontalLiftField v₁ x, Θ, T] ∘ Equiv.swap 1 2 =
        ![S - hD.horizontalLiftField v₁ x, T, Θ] := by
      ext i
      fin_cases i <;> rfl
    rw [hv] at hsw
    exact hsw.trans (neg_eq_zero.2 h0)
  rw [← add_sub_cancel (hD.horizontalLiftField v₁ x) S, ContinuousAlternatingMap.vecCons_add, hV,
    add_zero, show T = _ from
      hD.mfderiv_transportedCylinder_eq_horizontalLiftField hf hfp he_symm hΔ hc hs h₂]

/-- **Derivatives along the loops of the transported cylinder.** In the setting of
`mfderiv_proj_transportedCylinder`, let `Δ (s, 0)` be in the base set of `e` and `Φ : M → ℝ` be
differentiable at `C (s, t, θ)`, for the transported cylinder `C`. Then the derivative of
`θ' ↦ Φ (C (s, t, θ'))` at `θ` is the derivative of `Φ` along `∂_θC (s, t, θ)`. -/
theorem deriv_comp_transportedCylinder (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {s t θ : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) {Φ : M → ℝ}
    (hΦ : MDifferentiableAt IM 𝓘(ℝ) Φ (hD.transportedCylinder e Δ c (s, t, θ))) :
    deriv (fun θ' ↦ Φ (hD.transportedCylinder e Δ c (s, t, θ'))) θ =
      mvfderiv IM Φ (hD.transportedCylinder e Δ c (s, t, θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)) := by
  set C := hD.transportedCylinder e Δ c
  have hC : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) :=
    (hD.contMDiffAt_transportedCylinder hf hfp he_symm hΔ hc hs).mdifferentiableAt (by simp)
  have hℓ : HasDerivAt (fun θ' : ℝ ↦ (s, t, θ')) ((0, 0, 1) : ℝ × ℝ × ℝ) θ :=
    (hasDerivAt_const θ s).prodMk ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  -- The velocity of the loop `θ' ↦ C (s, t, θ')` at `θ` is `∂_θC (s, t, θ)`.
  have hv := Manifold.hasMFDerivAt_curveVelocity (I := IM)
    (hC.comp θ hℓ.differentiableAt.mdifferentiableAt)
  rw [hC.curveVelocity_comp_mfderiv hℓ] at hv
  exact (Manifold.hasDerivAt_comp_curve hΦ hv).deriv

/-- **The integrand of the variation of holonomy, through the curvature.** Let `D` be the
connection of a vertically closed two-form `τ` on a proper smooth map `proj`, `Δ` a smooth
family of curves, `e` a trivialization with a smooth inverse, `c` smooth, and `C` the
transported cylinder. Let `(s, t, θ)` be a parameter with `Δ (s, 0)` in the base set of `e`, and
`v₁ v₂` fields on `B`, `C^1` at `Δ (s, t)`, whose values there are the derivatives of `Δ` in `s`
and in `t`. Then the integrand `dτ(∂ₛC, ∂ₜC, ∂_θC)` of
`period_interior_velocity_holonomyDiffeotopy` at `(s, t, θ)` is the derivative in `θ` of
`τ(v₁♯, v₂♯)` along the cylinder minus `τ(Ω, ∂_θC)`, with `Ω = [v₁♯, v₂♯] - [v₁, v₂]♯` the
curvature of `D` at `C (s, t, θ)`. -/
theorem mpullback_mextDeriv_transportedCylinder_eq_deriv_sub {τ : SmoothTwoForm IM M}
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D)
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {s t θ : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (hv₁ : ContMDiffAt IB IB.tangent 1 (T% v₁) (Δ (s, t)))
    (hv₂ : ContMDiffAt IB IB.tangent 1 (T% v₂) (Δ (s, t)))
    (h₁ : v₁ (Δ (s, t)) = mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0))
    (h₂ : v₂ (Δ (s, t)) = mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)) :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (mextDeriv τ.val) (s, t, θ)
        ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] =
      deriv (fun θ' ↦ τ.val (hD.transportedCylinder e Δ c (s, t, θ'))
        ![hD.horizontalLiftField v₁ (hD.transportedCylinder e Δ c (s, t, θ')),
          hD.horizontalLiftField v₂ (hD.transportedCylinder e Δ c (s, t, θ'))]) θ -
      τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.curvature v₁ v₂ (hD.transportedCylinder e Δ c (s, t, θ)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] := by
  have hsplit := mextDeriv_mfderiv_transportedCylinder_eq (hD := hD) hτ hf hfp he_symm hΔ hc
    hs h₁ h₂ (θ := θ)
  subst hτD
  set C := hD.transportedCylinder e Δ c
  have hx : proj (C (s, t, θ)) = Δ (s, t) :=
    hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hs _ _
  rw [← hx] at hv₁ hv₂
  -- The curvature identity at `C (s, t, θ)`, along the vertical vector `∂_θC`.
  have hid := apply_curvature_eq_mvfderiv_sub_mextDeriv hD (by simp) (hf.of_le (by simp)) hv₁
    hv₂ (hD.mfderiv_transportedCylinder_apply_mem_ker (by simp) (hf.of_le (by simp)) hfp
      (hΔ.of_le (by simp)) (p := (s, t, θ)) hs)
  have hg : MDifferentiableAt IM 𝓘(ℝ)
      (fun y ↦ τ.val y ![hD.horizontalLiftField v₁ y, hD.horizontalLiftField v₂ y])
      (C (s, t, θ)) :=
    SmoothForm.mdifferentiableAt_apply_two τ
      (hD.mdifferentiableAt_horizontalLiftField (by simp) ((hf _).of_le (by simp)) hv₁)
      (hD.mdifferentiableAt_horizontalLiftField (by simp) ((hf _).of_le (by simp)) hv₂)
  have hpb : mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (mextDeriv τ.val) (s, t, θ)
      ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] =
        mextDeriv τ.val (C (s, t, θ)) ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (1, 0, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 0, 1)] :=
    mpullback_apply_triple _ _ _ _ _ _
  -- The derivative of `τ(v₁♯, v₂♯)` along `∂_θC` is its derivative in `θ` along the cylinder.
  have hderiv := hD.deriv_comp_transportedCylinder hf hfp he_symm hΔ hc hs hg
  rw [hpb, hsplit, hderiv]
  linear_combination hid

/-- **The function `τ(v₁♯, v₂♯)` along the transported cylinder is smooth.** For a smooth
connection on a proper smooth map, a two-form `τ`, smooth fields `v₁ v₂` on `B`, a smooth family
`Δ`, a trivialization `e` with a smooth inverse and a smooth `c`, the function
`θ ↦ τ(v₁♯, v₂♯)(C (s, t, θ))` is smooth when `Δ (s, 0)` is in the base set of `e`. -/
theorem contDiff_val_horizontalLiftField_transportedCylinder (τ : SmoothTwoForm IM M)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c)
    {v₁ v₂ : Π b : B, TangentSpace IB b} (hv₁ : CMDiff ∞ (T% v₁)) (hv₂ : CMDiff ∞ (T% v₂))
    {s t : ℝ} (hs : Δ (s, 0) ∈ e.baseSet) :
    ContDiff ℝ ∞ fun θ ↦ τ.val (hD.transportedCylinder e Δ c (s, t, θ))
      ![hD.horizontalLiftField v₁ (hD.transportedCylinder e Δ c (s, t, θ)),
        hD.horizontalLiftField v₂ (hD.transportedCylinder e Δ c (s, t, θ))] := by
  have hL {v : Π b : B, TangentSpace IB b} (hv : CMDiff ∞ (T% v)) :
      ContMDiff IM IM.tangent ∞ (T% (hD.horizontalLiftField v)) :=
    hD.contMDiff_horizontalLiftField (hf.of_le (by simp)) hv
  have hg : ContMDiff IM 𝓘(ℝ) ∞
      (fun y ↦ τ.val y ![hD.horizontalLiftField v₁ y, hD.horizontalLiftField v₂ y]) := by
    simpa using SmoothForm.contMDiff_apply τ (b := id) (hL hv₁) (hL hv₂)
  have hℓ : ContMDiff 𝓘(ℝ) IM ∞ fun θ ↦ hD.transportedCylinder e Δ c (s, t, θ) :=
    (hD.contMDiffOn_transportedCylinder hf hfp he_symm hΔ hc).comp_contMDiff
      (by fun_prop : ContDiff ℝ ∞ fun θ : ℝ ↦ (s, t, θ)).contMDiff fun _ ↦ hs
  exact contMDiff_iff_contDiff.1 (hg.comp hℓ)

/-- **The variation of holonomy through the curvature, at fixed `t`.** Let `D` be the connection
of a vertically closed two-form `τ` on a proper smooth map `proj`, `Δ` a smooth family of curves,
`e` a trivialization with a smooth inverse, `c` a smooth `1`-periodic map and `C` the transported
cylinder. If `Δ (s, 0)` is in the base set of `e`, the integral over `θ ∈ [0, 1]` of
`dτ(∂ₛC, ∂ₜC, ∂_θC)` at `(s, t, θ)` is minus that of `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)`, with `Ω` the
curvature tensor of `D` at `C (s, t, θ)`. -/
theorem integral_mpullback_mextDeriv_transportedCylinder_eq_neg {τ : SmoothTwoForm IM M}
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D)
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (hcp : Periodic c 1)
    {s t : ℝ} (hs : Δ (s, 0) ∈ e.baseSet) :
    ∫ θ in 0..1, mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (mextDeriv τ.val)
        (s, t, θ) ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] =
      -∫ θ in 0..1, τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] := by
  set C := hD.transportedCylinder e Δ c
  set u₁ := mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0)
  set u₂ := mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)
  -- Smooth fields on `B` through `∂ₛΔ` and `∂ₜΔ`.
  set v₁ := FiberBundle.contMDiffExtend IB EB u₁
  set v₂ := FiberBundle.contMDiffExtend IB EB u₂
  have hv₁ : CMDiff ∞ (T% v₁) := FiberBundle.contMDiff_contMDiffExtend IB EB u₁
  have hv₂ : CMDiff ∞ (T% v₂) := FiberBundle.contMDiff_contMDiffExtend IB EB u₂
  set g := fun θ ↦ τ.val (C (s, t, θ))
    ![hD.horizontalLiftField v₁ (C (s, t, θ)), hD.horizontalLiftField v₂ (C (s, t, θ))]
  have hg : ContDiff ℝ ∞ g :=
    contDiff_val_horizontalLiftField_transportedCylinder τ hf hfp he_symm hΔ hc hv₁ hv₂ hs
  -- The pointwise identity, with the curvature tensor.
  have hpt (θ : ℝ) : τ.val (C (s, t, θ))
      ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) u₁ u₂,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 0, 1)] =
      deriv g θ - mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (mextDeriv τ.val) (s, t, θ)
        ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
    rw [← hD.curvature_contMDiffExtend (by simp) ((hf _).of_le (by simp))
        (hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hs
          t θ) u₁ u₂,
      mpullback_mextDeriv_transportedCylinder_eq_deriv_sub (hD := hD) hτD hτ hf hfp
      he_symm hΔ hc hs ((hv₁ _).of_le (by simp)) ((hv₂ _).of_le (by simp))
      (FiberBundle.contMDiffExtend_apply_self IB EB u₁)
      (FiberBundle.contMDiffExtend_apply_self IB EB u₂)]
    ring
  -- The integrand of the left side is continuous in `θ`, since `C` is smooth near `(s, t, θ)`.
  have hint : IntervalIntegrable (fun θ ↦ mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (mextDeriv τ.val)
      (s, t, θ) ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]) MeasureTheory.volume 0 1 := by
    have hU : IsOpen {p : ℝ × ℝ × ℝ | Δ (p.1, 0) ∈ e.baseSet} :=
      e.open_baseSet.preimage (hΔ.continuous.comp (by fun_prop))
    have hl : Continuous fun θ : ℝ ↦ (s, t, θ) := by fun_prop
    -- The pullback of the smooth form `dτ` along `C` is smooth on the open set `U`.
    have hd := (mextDerivₗ IM 2 τ).contDiffOn_mpullback hU
      (hD.contMDiffOn_transportedCylinder hf hfp he_symm hΔ hc)
    rw [mextDerivₗ_apply] at hd
    exact (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ) ℝ
      ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]).continuous.comp_continuousOn
      hd.continuousOn).comp_continuous hl fun _ ↦ hs).intervalIntegrable _ _
  -- The derivative of the `1`-periodic function `g` integrates to zero over a period.
  have hgp : Periodic g 1 := fun θ ↦
    congrArg (fun y ↦ τ.val y ![hD.horizontalLiftField v₁ y, hD.horizontalLiftField v₂ y])
      (hD.transportedCylinder_add_one hcp s t θ)
  have hderiv : ∫ θ in 0..1, deriv g θ = 0 := by
    simpa using hgp.intervalIntegral_deriv_eq_zero (a := 0)
      (fun θ _ ↦ hg.differentiable (by simp) θ)
      ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_sub ((hg.continuous_deriv (by simp)).intervalIntegrable _ _) hint,
    hderiv, zero_sub, neg_neg]

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {b x : B}
  {γ : Path x x} {Δ : ℝ × ℝ → B} {c : ℝ → F}

/-- **The variation of holonomy through the curvature.** Let `τ` be a vertically closed two-form
on `M` that restricts to a closed form `σ` on the fibres of a smooth atlas `A` of a proper map,
and whose horizontal spaces form the smooth connection `D`. Let `Δ` be a smooth disc with centre
`x` in the base set of a chart `e = A.trivAt b`, `Φ` its holonomy diffeotopy read in `e`, all of
whose slices preserve `σ`, and `X_s` the velocity of `Φ` at time `s`. For a smooth `1`-periodic
loop `c` in `F` with transported cylinder `C`, the line integral of `ι_{X_s} σ` along `c` from `0`
to `1` is the integral over `(t, θ) ∈ [0, 1] × [0, 1]` of `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)`, with `Ω` the
curvature tensor of `D` at `C (s, t, θ)`. -/
theorem period_interior_velocity_holonomyDiffeotopy_eq_integral_curvatureTensor
    {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M}
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) (hτ : A.RestrictsTo σ τ)
    (hσ : σ.IsClosed) (hτv : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ (A.trivAt b).baseSet)
    (hΦ : ∀ s, (hD.holonomyDiffeotopy hA.contMDiff_proj hfp (hA.contMDiffOn_trivAt b)
        (hA.contMDiffOn_trivAt_symm b) hΔ hx).timeSlice s ∈ SmoothForm.diffeomorphStabilizer σ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (hcp : Periodic c 1) (s : unitInterval) :
    pathIntegral (σ.interiorₗ ((hD.holonomyDiffeotopy hA.contMDiff_proj hfp
        (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) hΔ hx).smoothVelocity s)).val
        c 0 1 =
      ∫ t in 0..1, ∫ θ in 0..1, τ.val (hD.transportedCylinder (A.trivAt b) Δ c ((s : ℝ), t, θ))
        ![hD.curvatureTensor (by simp) ((hA.contMDiff_proj _).of_le (by simp))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ ((s : ℝ), t) (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ ((s : ℝ), t) (0, 1)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder (A.trivAt b) Δ c) ((s : ℝ), t, θ)
            (0, 0, 1)] := by
  rw [period_interior_velocity_holonomyDiffeotopy hτD hτ hσ hfp hA hΔ hx hΦ hc hcp s,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [integral_mpullback_mextDeriv_transportedCylinder_eq_neg hτD hτv hA.contMDiff_proj hfp
    (hA.contMDiffOn_trivAt_symm b) hΔ.contMDiff hc hcp
    ((congrArg (· ∈ (A.trivAt b).baseSet) (hΔ.apply_seam s)).mpr hx), neg_neg]

omit [FiniteDimensional ℝ EF] [IF.Boundaryless] [T2Space F] in
/-- **Hamiltonian curvature kills the curvature term.** Let `τ` restrict to `σ` on the fibres
of a smooth atlas `A` of a proper map `proj`, and let the smooth connection `D` have
Hamiltonian curvature for `A` and `σ`. Let `Δ` be a smooth family of curves, `e` a
trivialization with a smooth inverse, `c` a smooth `1`-periodic loop in `F` and `C` the
transported cylinder. If `Δ (s, 0)` is in the base set of `e`, the integral over
`θ ∈ [0, 1]` of `τ(Ω(∂ₛΔ, ∂ₜΔ), ∂_θC)` at `(s, t, θ)` vanishes, with `Ω` the curvature tensor
of `D` at `C (s, t, θ)`: in a chart `e'` at `Δ (s, t)`, the integrand is the derivative in `θ`
of `f ((e' (C (s, t, θ))).2)`, for a Hamiltonian `f` of the curvature read in `e'`. No relation
between `τ` and `D` is needed. -/
theorem integral_val_curvatureTensor_transportedCylinder_eq_zero {σ : SmoothTwoForm IF F}
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ) (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : hD.HasHamiltonianCurvature A σ) (hfp : IsProperMap proj) {e : Trivialization F proj}
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (hcp : Periodic c 1)
    {s t : ℝ} (hs : Δ (s, 0) ∈ e.baseSet) :
    ∫ θ in 0..1, τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hA.contMDiff_proj _).of_le (by simp))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] =
      0 := by
  have hf : ContMDiff IM IB ∞ proj := hA.contMDiff_proj
  set C := hD.transportedCylinder e Δ c
  set u₁ := mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (1, 0)
  set u₂ := mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)
  -- Smooth fields on `B` through `∂ₛΔ` and `∂ₜΔ`, and a Hamiltonian of their curvature read in
  -- the chart `e'` at `Δ (s, t)`.
  set v₁ := FiberBundle.contMDiffExtend IB EB u₁
  set v₂ := FiberBundle.contMDiffExtend IB EB u₂
  have hv₁ : CMDiff ∞ (T% v₁) := FiberBundle.contMDiff_contMDiffExtend IB EB u₁
  have hv₂ : CMDiff ∞ (T% v₂) := FiberBundle.contMDiff_contMDiffExtend IB EB u₂
  set e' := A.trivAt (Δ (s, t))
  have hy : Δ (s, t) ∈ e'.baseSet := A.mem_baseSet_trivAt _
  obtain ⟨f, hfs, hX⟩ := (hD.hasHamiltonianCurvature_def A σ).1 hH _ _ hy v₁ v₂ hv₁ hv₂
  have hp (θ : ℝ) : proj (C (s, t, θ)) = Δ (s, t) :=
    hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hs _ _
  have hsrc (θ : ℝ) : C (s, t, θ) ∈ e'.source := e'.mem_source.2 ((hp θ).symm ▸ hy)
  -- The function `f` read along the loops of the cylinder through the fibre coordinate of `e'`.
  have hΦ : ContMDiffOn IM 𝓘(ℝ) ∞ (fun y ↦ f (e' y).2) e'.source :=
    hfs.comp_contMDiffOn (hA.contMDiffOn_snd_trivAt _)
  have hℓ : ContMDiff 𝓘(ℝ) IM ∞ fun θ ↦ C (s, t, θ) :=
    (hD.contMDiffOn_transportedCylinder hf hfp he_symm hΔ hc).comp_contMDiff
      (by fun_prop : ContDiff ℝ ∞ fun θ : ℝ ↦ (s, t, θ)).contMDiff fun _ ↦ hs
  have hg : ContDiff ℝ ∞ fun θ ↦ f (e' (C (s, t, θ))).2 :=
    contMDiff_iff_contDiff.1 (hΦ.comp_contMDiff hℓ hsrc)
  -- The integrand is the derivative in `θ` of `f ((e' (C (s, t, θ))).2)`.
  have hpt (θ : ℝ) : τ.val (C (s, t, θ))
      ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) u₁ u₂,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) (0, 0, 1)] =
      deriv (fun θ' ↦ f (e' (C (s, t, θ'))).2) θ := by
    have hsnd : MDifferentiableAt IM IF (fun y ↦ (e' y).2) (C (s, t, θ)) :=
      ((hA.contMDiffOn_snd_trivAt _).contMDiffAt
        (e'.open_source.mem_nhds (hsrc θ))).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt IM 𝓘(ℝ) (fun y ↦ f (e' y).2) (C (s, t, θ)) :=
      ((hfs _).mdifferentiableAt (by simp)).comp _ hsnd
    rw [← hD.curvature_contMDiffExtend (by simp) ((hf _).of_le (by simp)) (hp θ) u₁ u₂,
      hD.apply_curvature_eq_mvfderiv_of_isHamiltonianVectorField (by simp) hA hτ hy
        ((hv₁ _).of_le (by simp)) ((hv₂ _).of_le (by simp)) hX (hp θ)
        (hD.mfderiv_transportedCylinder_apply_mem_ker (by simp) (hf.of_le (by simp)) hfp
          (hΔ.of_le (by simp)) hs),
      hD.deriv_comp_transportedCylinder hf hfp he_symm hΔ hc hs hfd]
    exact (mvfderiv_comp_apply _ ((hfs _).mdifferentiableAt (by simp)) hsnd _).symm
  have hgp : Periodic (fun θ ↦ f (e' (C (s, t, θ))).2) 1 := fun θ ↦ by
    simp only [C, hD.transportedCylinder_add_one hcp]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ]
  simpa using hgp.intervalIntegral_deriv_eq_zero (a := 0)
    (fun θ _ ↦ hg.differentiable (by simp) θ)
    ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)

/-- **Hamiltonian disc holonomy makes the holonomy diffeotopy Hamiltonian.** Let `D` be a smooth
Ehresmann connection on a proper map with a smooth atlas `A`, whose holonomy around discs is
Hamiltonian for a closed two-form `σ` on the model fibre `F`. Then the holonomy diffeotopy of a
smooth disc `Δ` with centre `x` in the base set of a chart `A.trivAt b`, read in that chart, is a
Hamiltonian diffeotopy of `σ`. -/
theorem HasHamiltonianDiscHolonomy.isHamiltonian_holonomyDiffeotopy {σ : SmoothTwoForm IF F}
    (hH : hD.HasHamiltonianDiscHolonomy A σ) (hσ : σ.IsClosed)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (hΔ : IsSmoothDisc IB γ Δ)
    (hx : x ∈ (A.trivAt b).baseSet) :
    (hD.holonomyDiffeotopy hA.contMDiff_proj hfp (hA.contMDiffOn_trivAt b)
      (hA.contMDiffOn_trivAt_symm b) hΔ hx).IsHamiltonian σ := by
  -- `F` is compact, being homeomorphic to the fibre of the proper map `proj` over `x`.
  have := (A.trivAt b).compactSpace_of_isProperMap hx hfp
  refine Diffeotopy.isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup
    (σ := ⟨σ, hσ.mem_closedForms⟩) fun s ↦ ?_
  -- Each slice is the holonomy of the loop `t ↦ Δ (s, t)`, which bounds a smooth disc.
  rw [timeSlice_holonomyDiffeotopy]
  exact (hasHamiltonianDiscHolonomy_iff hfp hA).1 hH _
    (SymplecticGeometry.BoundsSmoothDisc.of_isSmoothDisc_slice hΔ s) b
    ((hΔ.apply_seam s).symm ▸ hx)

/-- **Hamiltonian disc holonomy kills the periods of the holonomy velocity.** In the setting of
`HasHamiltonianDiscHolonomy.isHamiltonian_holonomyDiffeotopy`, for every time `s` and every `C¹`
curve `c` in `F` with `c 0 = c 1`, the line integral from `0` to `1` along `c` of the contraction
`ι_{X_s} σ` of `σ` with the velocity `X_s` of the holonomy diffeotopy vanishes. -/
theorem HasHamiltonianDiscHolonomy.pathIntegral_interiorₗ_velocity_holonomyDiffeotopy_eq_zero
    {σ : SmoothTwoForm IF F} (hH : hD.HasHamiltonianDiscHolonomy A σ)
    (hσ : σ.IsClosed) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ (A.trivAt b).baseSet) (s : unitInterval)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF 1 c) (hc₀₁ : c 0 = c 1) :
    pathIntegral (σ.interiorₗ ((hD.holonomyDiffeotopy hA.contMDiff_proj hfp
        (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) hΔ hx).smoothVelocity s)).val
        c 0 1 = 0 :=
  (hH.isHamiltonian_holonomyDiffeotopy hσ hfp hA hΔ hx).pathIntegral_interiorₗ_velocity_eq_zero s
    hc hc₀₁

/-- **Hamiltonian curvature gives Hamiltonian holonomy around discs.** Let `D` be a smooth
Ehresmann connection on a proper map `proj` with a smooth atlas `A` whose coordinate changes
preserve a symplectic form `σ` on the preconnected model fibre `F`. If `D` is symplectic for `A`
and `σ` and has Hamiltonian curvature, then its holonomy around every loop that bounds a smooth
disc, read in any chart of `A` at the base point of the loop, is a Hamiltonian diffeomorphism of
`σ`. -/
theorem hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature [PreconnectedSpace F]
    {σ : SmoothTwoForm IF F} (hσ : σ.IsSymplectic) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hS : hD.IsSymplectic A σ)
    (hH : hD.HasHamiltonianCurvature A σ) : hD.HasHamiltonianDiscHolonomy A σ := by
  refine (hasHamiltonianDiscHolonomy_iff hfp hA).2 fun γ hγ b hb ↦ ?_
  have := (A.trivAt b).compactSpace_of_isProperMap hb hfp
  obtain ⟨τ, hτ, hτv, hτD⟩ := hS.exists_restrictsTo_isVerticallyClosed hA hG hσ
  obtain ⟨Δ, hΔ⟩ := hγ.exists_isSmoothDisc
  have hΦ := hS.timeSlice_holonomyDiffeotopy_mem_diffeomorphStabilizer hfp hA hΔ hb
  -- Every period of `ι(X_s)σ` on a smooth periodic loop vanishes, so the diffeotopy is
  -- Hamiltonian.
  have hHam := (Diffeotopy.isHamiltonian_iff_forall_interiorₗ_velocity_mem_exactForms hΦ).2
    fun s ↦ (mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero
      (Diffeotopy.interiorₗ_smoothVelocity_mem_closedForms _ hσ.isClosed hΦ s)).2 fun c hc hcp ↦ by
        have hs : Δ ((s : ℝ), 0) ∈ (A.trivAt b).baseSet := (hΔ.apply_seam s).symm ▸ hb
        rw [period_interior_velocity_holonomyDiffeotopy_eq_integral_curvatureTensor hτD hτ
          hσ.isClosed hτv hfp hA hΔ hb hΦ hc hcp s]
        simp only [integral_val_curvatureTensor_transportedCylinder_eq_zero hτ hA hH hfp
          (hA.contMDiffOn_trivAt_symm b) hΔ.contMDiff hc hcp hs, intervalIntegral.integral_zero]
  -- Its end is the holonomy of `t ↦ Δ (1, t)`, which agrees with `γ` on `[0, 1]`.
  have hend := SmoothForm.final_mem_hamiltonianGroup hHam
  rw [final_holonomyDiffeotopy] at hend
  have hγΔ : EqOn (fun t ↦ Δ (1, t)) γ (uIcc 0 1) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    simpa using hΔ.apply_one ⟨t, ht⟩
  convert hend using 1
  refine DFunLike.coe_injective ?_
  rw [coe_parallelTransportInDiffeomorph, coe_parallelTransportInDiffeomorph,
    hD.parallelTransportIn_congr hγΔ]

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscIntegrand

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [TopologicalSpace F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

/-- **The curvature integrand of the small chart discs.** Let `D` be an Ehresmann connection on a
smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization of `proj`, `c : ℝ → F`, `b : B` and
`w₁ w₂` vectors of the model space of `B`. For the small disc `D_r = chartDisc IB b w₁ w₂ r` and
its transported cylinder `C_r` in `e`, let `W₁ W₂` be the images of `w₁ w₂` under the derivative of
the inverse of the chart at `b`, taken at the point `chartDiscCoord IB b w₁ w₂ r (s, t)` that
`D_r (s, t)` has in that chart. This is the value of `τ` at `C_r (s, t, θ)` on the curvature
tensor `Ω(W₁, W₂)` of `D` there and on the derivative `∂_θC_r` of `C_r` in `θ` at `(s, t, θ)`. -/
def chartDiscCurvatureIntegrand (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (c : ℝ → F) (b : B) (w₁ w₂ : EB) (r s t θ : ℝ) : ℝ :=
  τ.val (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c (s, t, θ))
    ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp))
        (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
        (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₂),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c)
        (s, t, θ) (0, 0, 1)]

theorem chartDiscCurvatureIntegrand_def (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (c : ℝ → F) (b : B) (w₁ w₂ : EB) (r s t θ : ℝ) :
    hD.chartDiscCurvatureIntegrand τ hf e c b w₁ w₂ r s t θ =
      τ.val (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp))
            (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
            (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t))
              w₂),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c)
            (s, t, θ) (0, 0, 1)] :=
  (rfl)

end ChartDiscIntegrand

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscContinuity

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {e : Trivialization F proj} {c : ℝ → F}

/-- **The curvature integrand over small discs is continuous in the radius.** Let `D` be a smooth
Ehresmann connection on a proper smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization
with a smooth inverse whose base set contains `b`, `c : ℝ → F` smooth, and `s₀ : ℝ`. For the
small disc `D_r = chartDisc IB b w₁ w₂ r` and its transported cylinder `C_r`, let `W₁ W₂` be the
images of `w₁ w₂` under the derivative of the inverse chart at `D_r (s₀, t)`, and `Ω` the
curvature tensor of `D` at `C_r (s₀, t, θ)`. Then there is `ε > 0` such that
`(r, t, θ) ↦ τ(Ω(W₁, W₂), ∂_θC_r (s₀, t, θ))` is continuous on `{|r| < ε} × ℝ × ℝ`. -/
theorem exists_pos_continuousOn_val_curvatureTensor_transportedCylinder_chartDisc
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {b : B} (hb : b ∈ e.baseSet) (w₁ w₂ : EB) (s₀ : ℝ) :
    ∃ ε > 0, ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ hD.chartDiscCurvatureIntegrand τ hf e c b w₁ w₂ p.1 s₀ p.2.1 p.2.2)
      (Metric.ball 0 ε ×ˢ univ) := by
  -- Smooth fields `V₁ V₂` on `B` whose values near `b` are the images of `w₁ w₂` under the
  -- derivative of the inverse chart at `b`.
  obtain ⟨ρ, hρ, -⟩ := exists_contDiffBump_extChartAt_subset (I := IB) isOpen_univ (mem_univ b)
  set V₁ := bumpChartField b ρ w₁
  set V₂ := bumpChartField b ρ w₂
  have hV₁ : CMDiff ∞ (T% V₁) := contMDiff_bumpChartField (n := ∞) (m := ⊤) w₁ (by simp) hρ
  have hV₂ : CMDiff ∞ (T% V₂) := contMDiff_bumpChartField (n := ∞) (m := ⊤) w₂ (by simp) hρ
  -- Small discs stay where the fields are the images of `w₁ w₂`.
  have hU : (extChartAt IB b).source ∩ extChartAt IB b ⁻¹' Metric.ball (extChartAt IB b b) ρ.rIn
      ∈ 𝓝 b :=
    Filter.inter_mem (extChartAt_source_mem_nhds b)
      ((continuousAt_extChartAt b).preimage_mem_nhds (Metric.ball_mem_nhds _ ρ.rIn_pos))
  obtain ⟨ε, hε, hdisc⟩ := exists_pos_forall_chartDiscCoord_mem (I := IB) b w₁ w₂ hU
  refine ⟨ε, hε, ?_⟩
  have hr {r : ℝ} (hr : r ∈ Metric.ball (0 : ℝ) ε) : |r| < ε := by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hseam (r s : ℝ) : chartDisc IB b w₁ w₂ r (s, 0) ∈ e.baseSet := by
    rw [chartDisc_zero_right]
    exact hb
  -- The family of discs is smooth for `|r| < ε`, and so is `(r, s, t, θ) ↦ C_r (s, t, θ)`.
  have hΔ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) IB ∞
      (fun p : ℝ × ℝ × ℝ ↦ chartDisc IB b w₁ w₂ p.1 p.2) (Metric.ball 0 ε ×ˢ univ) :=
    contMDiffOn_chartDisc_uncurry fun r hr' z ↦ (hdisc r (hr hr') z).1
  set G : ℝ × ℝ × ℝ × ℝ → M := fun q ↦ hD.transportedCylinder e (chartDisc IB b w₁ w₂ q.1) c q.2
  have hS : IsOpen (Metric.ball (0 : ℝ) ε ×ˢ (univ : Set (ℝ × ℝ × ℝ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM ∞ G (Metric.ball 0 ε ×ˢ univ) := by
    have h := hD.contMDiffOn_transportedCylinder_param (IN := 𝓘(ℝ, ℝ)) hf hfp he_symm
      Metric.isOpen_ball hΔ hc
    exact (contMDiffOn_prod_modelWithCornersSelf_iff.1 h).mono fun q hq ↦ ⟨hq.1, hseam _ _⟩
  -- The smooth one-form `ι_K τ`, for the curvature `K` of `V₁ V₂`.
  have hK : CMDiff ∞ (T% (hD.curvature V₁ V₂)) :=
    hD.contMDiff_curvature (k := ⊤) (m := ⊤) le_rfl (by simp) (hf.of_le (by simp)) hV₁ hV₂
  set β := τ.interiorₗ ⟨hD.curvature V₁ V₂, hK⟩
  have hβ := β.contDiffOn_mpullback hS hG
  have hl : Continuous fun p : ℝ × ℝ × ℝ ↦ ((p.1, s₀, p.2.1, p.2.2) : ℝ × ℝ × ℝ × ℝ) := by
    fun_prop
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ mpullback 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G β.val
      (p.1, s₀, p.2.1, p.2.2) ![(0, 0, 0, 1)]) (Metric.ball 0 ε ×ˢ univ) :=
    (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ × ℝ) ℝ ![(0, 0, 0, 1)]).continuous
    |>.comp_continuousOn hβ.continuousOn).comp hl.continuousOn
    fun p (hp : p ∈ Metric.ball (0 : ℝ) ε ×ˢ univ) ↦ ⟨hp.1, mem_univ _⟩)
  refine hcont.congr fun p hp ↦ ?_
  obtain ⟨r, t, θ⟩ := p
  have hrε : |r| < ε := hr hp.1
  -- The images of `w₁ w₂` under the derivative of the inverse chart are the values of `V₁ V₂`.
  have hW (w : EB) : mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm
      (chartDiscCoord IB b w₁ w₂ r (s₀, t)) w =
        bumpChartField b ρ w (chartDisc IB b w₁ w₂ r (s₀, t)) := by
    obtain ⟨hz, hzU⟩ := hdisc r hrε (s₀, t)
    rw [chartDisc_def, bumpChartField_extChartAt_symm_of_mem_ball w hρ
      (by rw [← extChartAt_chartDisc hz]; exact hzU.2), IB.range_eq_univ, mfderivWithin_univ]
  have hproj : proj (G (r, s₀, t, θ)) = chartDisc IB b w₁ w₂ r (s₀, t) :=
    hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp
      ((contMDiff_chartDisc fun z ↦ (hdisc r hrε z).1).of_le (by simp)) (hseam r s₀) _ _
  -- The curvature tensor on the values of `V₁ V₂` is the curvature of `V₁ V₂`.
  have key : ∀ x y, proj x = y → ∀ hfx : ContMDiffAt IM IB 2 proj x,
      hD.curvatureTensor (by simp) hfx (V₁ y) (V₂ y) = hD.curvature V₁ V₂ x := by
    rintro x _ rfl hfx
    exact hD.curvatureTensor_apply _ hfx hV₁ hV₂
  -- The derivative of `C_r` in `θ` is that of `G` in the direction of `θ`.
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c)
      (s₀, t, θ) (0, 0, 1) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G (r, s₀, t, θ) (0, 0, 0, 1) := by
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G (r, s₀, t, θ) :=
      (hG.contMDiffAt (hS.mem_nhds ⟨hp.1, mem_univ _⟩)).mdifferentiableAt (by simp)
    have h := (hGd.hasMFDerivAt.comp (s₀, t, θ)
      (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right r (s₀, t, θ)))).mfderiv
    exact congrArg (· (0, 0, 1)) h
  rw [chartDiscCurvatureIntegrand_def]
  dsimp only
  rw [mpullback_apply, SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, hW, hW,
    key _ _ hproj, hmf, ContMDiffSection.coeFn_mk]
  -- The two lists of vectors agree entry by entry.
  congr 1
  ext i
  fin_cases i <;> rfl

end ChartDiscContinuity

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDisc

open Real SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 2 P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I IB n f D)

/-- **The curvature on the derivatives of a small disc in a chart.** Let `Ω` be the curvature
tensor of `D` at a point `x` of `P`, and let `D_r = chartDisc IB b w₁ w₂ r` be the disc through
`b` of radius `r` in the plane of `w₁` and `w₂` in the chart at `b`, with `D_r (s, t)` read in the
target of that chart. With `W₁` and `W₂` the images of `w₁` and `w₂` under the derivative of the
inverse chart there, `Ω(∂ₛD_r, ∂ₜD_r) = 2π r² φ(s) φ'(s) (1 - cos (2πt)) • Ω(W₁, W₂)`, for the
profile `φ s = sin (πs/2)`. In the use, `f x = D_r (s, t)`. -/
theorem curvatureTensor_mfderiv_chartDisc (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I IB 2 f x)
    {b : B} {w₁ w₂ : EB} {r s t : ℝ}
    (hz : chartDiscCoord IB b w₁ w₂ r (s, t) ∈ (extChartAt IB b).target) :
    hD.curvatureTensor hn hf (mfderiv 𝓘(ℝ, ℝ × ℝ) IB (chartDisc IB b w₁ w₂ r) (s, t) (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) IB (chartDisc IB b w₁ w₂ r) (s, t) (0, 1)) =
      (2 * π * r ^ 2 * (sin (π * s / 2) * (π / 2 * cos (π * s / 2))) *
          (1 - cos (2 * π * t))) •
        hD.curvatureTensor hn hf
          (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
          (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t))
            w₂) :=
  (hD.curvatureTensor_isAlt hn hf).apply_mfderiv_chartDisc_fst_snd hz

end ChartDisc

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscZero

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [IB.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {b : B} {c : ℝ → F}

/-- **The curvature integrand at radius `0`.** Let `τ` restrict to `σ` on the fibres of a smooth
atlas `A`, and let `C` be the transported cylinder, in the chart `e = A.trivAt b`, of the small
disc `chartDisc IB b w₁ w₂ 0` of radius `0`, which is constant at `b`. For smooth fields `V₁ V₂`
on `B` with values `w₁ w₂` at `b`, and `c` differentiable at `θ`, the value of `τ` at
`C (s, t, θ) = e⁻¹ (b, c θ)` on the curvature tensor `Ω(W₁, W₂)` of `D` and on `∂_θC`, with
`W₁ W₂` the images of `w₁ w₂` under the derivative of the inverse chart at the disc (as in
`curvatureTensor_mfderiv_chartDisc`), is the value of `σ` at `c θ` on the curvature read in `e`,
`hD.curvatureIn IF e b V₁ V₂ (c θ)`, and on the velocity of `c` at `θ`. It does not depend on
`s` or `t`. -/
theorem val_curvatureTensor_transportedCylinder_chartDisc_zero {σ : SmoothTwoForm IF F}
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ) (hA : A.IsContMDiff ∞ IB IF IM)
    {w₁ w₂ : EB} {V₁ V₂ : Π b : B, TangentSpace IB b} (hV₁ : CMDiff ∞ (T% V₁))
    (hV₂ : CMDiff ∞ (T% V₂)) (h₁ : V₁ b = w₁) (h₂ : V₂ b = w₂) {s t θ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) IF c θ) :
    hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b w₁ w₂ 0 s t θ =
      σ.val (c θ) ![hD.curvatureIn IF (A.trivAt b) b V₁ V₂ (c θ),
        Manifold.curveVelocity IF c θ] := by
  have hf : ContMDiff IM IB ∞ proj := hA.contMDiff_proj
  have hb : b ∈ (A.trivAt b).baseSet := A.mem_baseSet_trivAt b
  set γ : ℝ → M := fun θ' ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (b, c θ') with hγ_def
  -- The disc of radius `0` is constant at `b`, so the cylinder is `(s, t, θ) ↦ e⁻¹ (b, c θ)`.
  have hC : hD.transportedCylinder (A.trivAt b) (chartDisc IB b w₁ w₂ 0) c =
      fun p ↦ γ p.2.2 := by
    rw [show chartDisc IB b w₁ w₂ 0 = fun _ ↦ b from funext chartDisc_zero_radius]
    exact funext (hD.transportedCylinder_const (by simp) (hf.of_le (by simp)) b)
  -- At radius `0` the inverse chart is read at the chart point of `b`, where its derivative is
  -- the identity.
  have hW (w : EB) : mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm
      (chartDiscCoord IB b w₁ w₂ 0 (s, t)) w = w := by
    rw [chartDiscCoord_zero_radius, (hasMFDerivAt_extChartAt_symm_self b).mfderiv]
    -- `ContinuousLinearMap.id_apply` does not match: the identity is of `EB`, and the map is
    -- applied through the tangent spaces, which are `EB` by definition.
    rfl
  -- The curvature tensor on `w₁ = V₁ b` and `w₂ = V₂ b` is the curvature of `V₁ V₂`.
  have key : ∀ x, proj x = b → ∀ hfx : ContMDiffAt IM IB 2 proj x,
      hD.curvatureTensor (by simp) hfx w₁ w₂ = hD.curvature V₁ V₂ x := by
    rintro x rfl hfx
    rw [← h₁, ← h₂]
    exact hD.curvatureTensor_apply _ hfx hV₁ hV₂
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) IM γ θ := by
    rw [show γ = (A.trivAt b).fiberInclusionMap hb ∘ c by
      rw [(A.trivAt b).coe_fiberInclusionMap hb, hγ_def, comp_def]]
    exact ((A.trivAt b).mdifferentiable_fiberInclusionMap (hA.mdifferentiable_trivAt (by simp) b)
      hb (c θ)).comp θ hc
  -- The derivative of the cylinder in `θ` is the velocity of `γ`.
  have hΘ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (fun p : ℝ × ℝ × ℝ ↦ γ p.2.2) (s, t, θ) (0, 0, 1) =
      Manifold.curveVelocity IM γ θ := by
    have hℓ : HasDerivAt (fun θ' : ℝ ↦ (s, t, θ')) ((0, 0, 1) : ℝ × ℝ × ℝ) θ :=
      (hasDerivAt_const θ s).prodMk ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
    exact ((hγ.comp (s, t, θ)
      ((by fun_prop : Differentiable ℝ fun p : ℝ × ℝ × ℝ ↦ p.2.2) (s, t, θ)).mdifferentiableAt
      ).curveVelocity_comp_mfderiv hℓ).symm
  have hp : proj (γ θ) = b := (A.trivAt b).proj_symm_apply' hb
  -- `∂_θC` is vertical: `proj ∘ γ` is constant.
  have hv : Manifold.curveVelocity IM γ θ ∈ (mfderiv IM IB proj (γ θ)).ker := by
    simpa [Manifold.curveVelocityWithin_univ] using
      Manifold.mfderiv_curveVelocityWithin_eq_zero_of_eqOn (I := IM) (J := IB) (f := proj)
        (s := univ) (y := b) (fun θ' _ ↦ (A.trivAt b).proj_symm_apply' hb) (mem_univ θ)
  -- The fibre coordinate of `e` sends `∂_θC` to the velocity of `c`.
  have hsnd : mfderiv IM IF (fun z ↦ (A.trivAt b z).2) (γ θ) (Manifold.curveVelocity IM γ θ) =
      Manifold.curveVelocity IF c θ := by
    have h := Manifold.curveVelocityWithin_map
      ((hA.contMDiffAt_snd_trivAt (b := b) (x := γ θ) (by rw [hp]; exact hb)).mdifferentiableAt
        (by simp))
      uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
    rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ,
      show (fun z ↦ (A.trivAt b z).2) ∘ γ = c from
        funext fun θ' ↦ by rw [comp_apply, hγ_def, (A.trivAt b).apply_symm_apply' hb]] at h
    exact h.symm
  rw [chartDiscCurvatureIntegrand_def, hW, hW, key _ (by rw [hC]; exact hp), hC, hΘ,
    hD.apply_curvature_eq_apply_curvatureIn (by simp) hA hτ hb ((hV₁ b).of_le (by simp))
      ((hV₂ b).of_le (by simp)) (c θ) hv, hsnd]

/-- **The integral of the curvature integrand at radius `0`.** In the setting of
`val_curvatureTensor_transportedCylinder_chartDisc_zero`, for `c` differentiable, the integral
over `θ ∈ [0, 1]` of the value of `τ` at `C (s, t, θ)` on `Ω(W₁, W₂)` and `∂_θC` is the line
integral along `c` from `0` to `1` of the contraction `ι_X σ` of `σ` with the curvature read in
the chart `e = A.trivAt b`, `X = hD.curvatureIn IF e b V₁ V₂`. -/
theorem integral_val_curvatureTensor_transportedCylinder_chartDisc_zero
    {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ)
    (hA : A.IsContMDiff ∞ IB IF IM) {w₁ w₂ : EB} {V₁ V₂ : Π b : B, TangentSpace IB b}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (h₁ : V₁ b = w₁) (h₂ : V₂ b = w₂)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) IF c) (s t : ℝ) :
    ∫ θ in 0..1,
        hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b w₁ w₂ 0 s t θ =
      pathIntegral (RoughForm.interior (hD.curvatureIn IF (A.trivAt b) b V₁ V₂) σ.val) c 0 1 := by
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [val_curvatureTensor_transportedCylinder_chartDisc_zero hτ hA hV₁ hV₂ h₁ h₂ (hc θ),
    RoughForm.interior_apply, ← Matrix.vec_single_eq_const]

end ChartDiscZero

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscLimit

open Real SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {c : ℝ → F}

/-- The step of `HasHamiltonianDiscHolonomy.pathIntegral_interior_curvatureIn_eq_zero` at a
small radius `r ≠ 0`: with `W₁ W₂` the images of `w₁ w₂` under the derivative of the inverse
chart at the disc, the integral over `t` of `1 - cos (2πt)` times the period of
`τ(Ω(W₁, W₂), ∂_θC_r)` at `(s, t, θ)` vanishes, being a nonzero multiple of the period of the
holonomy velocity of the disc of radius `r`. -/
private theorem HasHamiltonianDiscHolonomy.exists_pos_integral_curvatureTensor_chartDisc_eq_zero
    {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M}
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) (hτ : A.RestrictsTo σ τ)
    (hσ : σ.IsClosed) (hτv : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hS : hD.IsSymplectic A σ)
    (hH : hD.HasHamiltonianDiscHolonomy A σ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c)
    (hcp : Periodic c 1) (b : B) (w₁ w₂ : EB) (s : unitInterval)
    (hs : sin (π * s / 2) * cos (π * s / 2) ≠ 0) :
    ∃ ε > 0, ∀ r : ℝ, |r| < ε → r ≠ 0 →
      ∫ t in 0..1, (1 - cos (2 * π * t)) * ∫ θ in 0..1,
        hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b w₁ w₂ r s t θ = 0 := by
  have hb : b ∈ (A.trivAt b).baseSet := A.mem_baseSet_trivAt b
  obtain ⟨ε₂, hε₂, hdisc⟩ :=
    exists_pos_forall_isSmoothDisc_chartDisc (I := IB) b w₁ w₂ Filter.univ_mem
  obtain ⟨ε₃, hε₃, hcoord⟩ :=
    exists_pos_forall_chartDiscCoord_mem (I := IB) b w₁ w₂ Filter.univ_mem
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun r hr hr0 ↦ ?_⟩
  rw [lt_min_iff] at hr
  obtain ⟨-, γ, -, hΔ⟩ := hdisc r hr.1
  -- The period of the holonomy velocity of the disc of radius `r` vanishes.
  have h0 := hH.pathIntegral_interiorₗ_velocity_holonomyDiffeotopy_eq_zero hσ hfp hA
    hΔ hb s (hc.of_le (by simp)) (by simpa using (hcp 0).symm)
  rw [period_interior_velocity_holonomyDiffeotopy_eq_integral_curvatureTensor hτD hτ hσ hτv hfp
    hA hΔ hb (hS.timeSlice_holonomyDiffeotopy_mem_diffeomorphStabilizer hfp hA hΔ hb) hc hcp
    s] at h0
  -- It is `κ` times the integral of the claim, with `κ ≠ 0`.
  set κ : ℝ := 2 * π * r ^ 2 * (sin (π * (s : ℝ) / 2) * (π / 2 * cos (π * (s : ℝ) / 2)))
  have hκ : κ ≠ 0 := by
    have hκ' : κ = π ^ 2 * r ^ 2 * (sin (π * (s : ℝ) / 2) * cos (π * (s : ℝ) / 2)) := by ring
    rw [hκ']
    exact mul_ne_zero (by positivity) hs
  refine (mul_eq_zero.1 (Eq.trans ?_ h0)).resolve_left hκ
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [chartDiscCurvatureIntegrand_def,
    curvatureTensor_mfderiv_chartDisc hD (by simp) _ (hcoord r hr.2 _).1,
    ContinuousAlternatingMap.vecCons_smul, smul_eq_mul]

/-- **Hamiltonian disc holonomy kills the periods of the curvature.** Let `D` be a smooth
Ehresmann connection on a proper map `proj` with a smooth atlas `A` whose coordinate changes
preserve a symplectic form `σ` on the model fibre `F`. If `D` is symplectic for `A` and `σ` and
its holonomy around discs is Hamiltonian, then for every `b : B`, all smooth vector fields
`V₁ V₂` on `B` and every smooth `1`-periodic loop `c` in `F`, the line integral along `c` from
`0` to `1` of `ι_X σ` vanishes, for the curvature `X = hD.curvatureIn IF (A.trivAt b) b V₁ V₂`
read in the chart `A.trivAt b`. -/
theorem HasHamiltonianDiscHolonomy.pathIntegral_interior_curvatureIn_eq_zero
    {σ : SmoothTwoForm IF F} (hσ : σ.IsSymplectic) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hS : hD.IsSymplectic A σ)
    (hH : hD.HasHamiltonianDiscHolonomy A σ) (b : B) {V₁ V₂ : Π b : B, TangentSpace IB b}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c)
    (hcp : Periodic c 1) :
    pathIntegral (RoughForm.interior (hD.curvatureIn IF (A.trivAt b) b V₁ V₂) σ.val) c 0 1 =
      0 := by
  have hb : b ∈ (A.trivAt b).baseSet := A.mem_baseSet_trivAt b
  have := (A.trivAt b).compactSpace_of_isProperMap hb hfp
  obtain ⟨τ, hτ, hτv, hτD⟩ := hS.exists_restrictsTo_isVerticallyClosed hA hG hσ
  -- The slice `s₀ = 1/2` of the small discs, where the profile and its derivative are positive.
  obtain ⟨s₀, hs₀⟩ : ∃ s : unitInterval, (s : ℝ) = 1 / 2 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have hsc : sin (π * (s₀ : ℝ) / 2) * cos (π * (s₀ : ℝ) / 2) ≠ 0 := by
    rw [hs₀, show π * (1 / 2 : ℝ) / 2 = π / 4 by ring,
      sin_pi_div_four, cos_pi_div_four]
    positivity
  -- The curvature integrand of the small discs through `V₁ b` and `V₂ b`.
  set g := hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b (V₁ b) (V₂ b)
  obtain ⟨ε₁, hε₁, hg⟩ :=
    exists_pos_continuousOn_val_curvatureTensor_transportedCylinder_chartDisc (hD := hD) τ
      hA.contMDiff_proj hfp (hA.contMDiffOn_trivAt_symm b) hc hb (V₁ b) (V₂ b) s₀
  obtain ⟨ε, hε, hGr⟩ := hH.exists_pos_integral_curvatureTensor_chartDisc_eq_zero hτD hτ
    hσ.isClosed hτv hfp hA hS hc hcp b (V₁ b) (V₂ b) s₀ hsc
  set G : ℝ → ℝ := fun r ↦ ∫ t in 0..1, (1 - cos (2 * π * t)) * ∫ θ in 0..1, g r s₀ t θ
    with hG_def
  -- `G` is continuous at `0`, since the integrand is continuous for `|r| < ε₁`, and it vanishes
  -- for small `r ≠ 0`, so it vanishes at `0`.
  have hin : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ θ in 0..1, g q.1 s₀ q.2 θ)
      (Metric.ball 0 ε₁ ×ˢ univ) :=
    continuousOn_parametric_intervalIntegral_of_continuousOn
      (f := fun (q : ℝ × ℝ) θ ↦ g q.1 s₀ q.2 θ)
      (hg.comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.1.2, x.2)).continuousOn
        fun x hx ↦ ⟨hx.1.1, mem_univ _⟩)
  have hGc : ContinuousAt G 0 :=
    (continuousOn_parametric_intervalIntegral_of_continuousOn
      (f := fun r t ↦ (1 - cos (2 * π * t)) * ∫ θ in 0..1, g r s₀ t θ)
      ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ 1 - cos (2 * π * x.2)).continuousOn.mul
        (hin.mono fun x hx ↦ ⟨hx.1, mem_univ _⟩))).continuousAt
      (Metric.ball_mem_nhds 0 hε₁)
  have hev : G =ᶠ[𝓝[≠] 0] fun _ ↦ 0 :=
    eventually_nhdsWithin_iff.2 <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun r hr hr0 ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
        exact hGr r hr hr0
  have hG0 : G 0 = 0 :=
    (hGc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1 hev |>.eq_of_nhds
  -- At radius `0`, the inner integral is the period of the curvature read in the chart, and the
  -- weight `1 - cos (2πt)` has integral `1`.
  have hint0 (t : ℝ) : ∫ θ in 0..1, g 0 s₀ t θ =
      pathIntegral (RoughForm.interior (hD.curvatureIn IF (A.trivAt b) b V₁ V₂) σ.val) c 0 1 :=
    integral_val_curvatureTensor_transportedCylinder_chartDisc_zero hτ hA hV₁ hV₂ rfl rfl
      (hc.mdifferentiable (by simp)) s₀ t
  have hcos : ∫ t in (0 : ℝ)..1, (1 - cos (2 * π * t)) = 1 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ cos (2 * π * t)).intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) (by positivity)]
    simp
  rw [hG_def] at hG0
  simpa only [hint0, intervalIntegral.integral_mul_const, hcos, one_mul] using hG0

end ChartDiscLimit

end IsEhresmannConnection

end TauCeti

end
