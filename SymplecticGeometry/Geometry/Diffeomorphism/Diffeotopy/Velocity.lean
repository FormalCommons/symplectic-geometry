/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Velocity
import SymplecticGeometry.Geometry.Manifold.ContMDiff.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The velocity of a diffeotopy

Let `φ_t`, `t ∈ [0, 1]`, be a smooth diffeotopy of a manifold `M`, with motion
`Φ.cylinderMap : (x, t) ↦ φ_t x` on the cylinder `M × [0, 1]`. Its velocity at time `t` is Tau
Ceti's vector field `X_t = (∂ₜ φ_t) ∘ φ_t⁻¹` (`TauCeti.Diffeotopy.velocity`), where `∂ₜ` is the
unit tangent vector of the interval, so that `X_t (φ_t x)` is the time derivative of the motion at
`(x, t)` (Tau Ceti's `TauCeti.Diffeotopy.velocity_apply`). This file shows that it is smooth,
jointly in time and space, and gives it as a smooth vector field. It is defined for every
`t ∈ [0, 1]`; at the two ends the time derivative is one-sided. This is the field that generates
the diffeotopy, in the sense of McDuff–Salamon, §3.1, and the time derivative that Tau Ceti's
`TauCeti.Diffeotopy.HasHamiltonian` and `TauCeti.Diffeotopy.fluxForm` use.

## Main definitions

* `TauCeti.Diffeotopy.smoothVelocity Φ t`: the velocity `X_t` of `Φ`, as a smooth vector field
  on `M`.

## Main results

* `TauCeti.Diffeotopy.mfderiv_cylinderMap_time`: the motion sends `∂ₜ` at `(x, t)` to the
  velocity of the trajectory `s ↦ φ_s x`. Its action `(v, 0) ↦ dφ_t v` on spatial vectors is Tau
  Ceti's `TauCeti.Diffeotopy.mfderiv_cylinderMap_inl`.
* `TauCeti.Diffeotopy.velocity_apply_eq_mfderiv`: the velocity `X_t (φ_t y)` is the ordinary
  derivative at `t` of any curve on `ℝ`, differentiable at `t`, that extends the trajectory of `y`,
  ends of `[0, 1]` included.
* `TauCeti.Diffeotopy.velocity_reparam`: if `ρ` has derivative `r` at `t`, the reparametrization
  of `φ` along `ρ` has velocity `r X_{ρ t}` at time `t`.
* `TauCeti.Diffeotopy.eventually_velocity_reparam_eq_zero`: if `ρ` is constant near `t₀`, the
  reparametrization of `φ` along `ρ` has velocity zero near `t₀`.
* `TauCeti.Diffeotopy.forall_velocity_mem_iff`: the velocity lies in a family of subspaces `D_t`
  everywhere if and only if the time derivative of the motion at `(x, t)` lies in `D_t (φ_t x)`.
* `TauCeti.Diffeotopy.contMDiff_velocity`, `TauCeti.Diffeotopy.contMDiff_smoothVelocity`: `X_t` is
  jointly smooth in `(t, y)`, up to both ends.
* `TauCeti.Diffeotopy.mfderiv_cylinderMap_curve`: the chain rule for the motion along a curve,
  `d/ds φ_s (c s) = dφ_s (c' s) + X_s (φ_s (c s))`.
* `TauCeti.Diffeotopy.apply_eq_of_mfderiv_eq_velocity`: a differentiable curve `γ` on `[0, 1]` with
  `γ' t = X_t (γ t)` is the trajectory `t ↦ φ_t (γ 0)`.
* `TauCeti.Diffeotopy.apply_eq_self_of_velocity_eq_zero`: a point at which the velocity vanishes
  at all times is fixed by every `φ_t`.
* `TauCeti.Diffeotopy.smoothVelocity_refl`: the constant diffeotopy has velocity zero.

## Implementation notes

The velocity is read along the motion, through the derivative of `Φ.cylinderMap` on `∂ₜ`, and not
through Tau Ceti's `TauCeti.eulerianField` of a family over `ℝ`, which would need an extension of
the diffeotopy past both ends. The joint smoothness comes from the smoothness of the tangent map
of the motion and of the unit vector field of the interval (Tau Ceti's
`TauCeti.contMDiff_one_tangentSpace_Icc`).
Its proof follows that of Tau Ceti's `TauCeti.contMDiff_vectorBundleEulerField`: a unit vector,
built from the zero section and a smooth vector of the other factor, is pushed forward by the
tangent map of a smooth map.

`mfderiv_cylinderMap_time` reads the derivative of the motion on `(0, ∂ₜ)` as a partial
derivative, by `MDifferentiableAt.mfderiv_apply_zero_mk`, as Tau Ceti's
`TauCeti.Diffeotopy.mfderiv_cylinderMap_globalFlowDiffeotopy_time` does for a flow.

`velocity_apply_eq_mfderiv` follows the proof of Tau Ceti's
`TauCeti.Diffeotopy.velocity_eq_eulerianField`, for a curve that extends one trajectory rather than
a family of bijections that extends the diffeotopy: the trajectory on `[0, 1]` is the curve
composed with the inclusion of the interval, whose derivative fixes the unit vector.

`mfderiv_cylinderMap_curve` is the chain rule along the pair `(c, id)`, in the form
`MDifferentiableAt.hasMFDerivAt_comp_prodMk`; its two partial derivatives are the differential of
the time slice and, by `mfderiv_cylinderMap_time`, the velocity.

For `apply_eq_of_mfderiv_eq_velocity`, no uniqueness theorem for differential equations is
needed: the derivative `c' s` of the curve `c s = φ_s⁻¹ (γ s)` satisfies
`dφ_s (c' s) = γ' s - X_s (γ s) = 0`, by the chain rule `mfderiv_cylinderMap_curve`,
so `c` is constant by Tau Ceti's `MDifferentiable.apply_eq_of_mfderiv_eq_zero`, the interval
being connected. This needs neither a finite-dimensional model nor a boundaryless or Hausdorff
`M`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.1.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace TauCeti.Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Derivative

variable {n : ℕ∞ω} (Φ : Diffeotopy J n M)

/-- The motion of a `C^n` diffeotopy, `1 ≤ n`, sends the unit time vector `∂ₜ` at `(x, t)` to
the velocity of the trajectory `s ↦ Φ (s, x)` at time `t`. -/
theorem mfderiv_cylinderMap_time (hn : 1 ≤ n) (p : M × unitInterval) :
    mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap p ((0 : E), (1 : TangentSpace (𝓡∂ 1) p.2)) =
      mfderiv (𝓡∂ 1) J (fun s ↦ Φ (s, p.1)) p.2 1 := by
  have h : (fun s ↦ Φ.cylinderMap (p.1, s)) = fun s ↦ Φ (s, p.1) :=
    funext fun s ↦ Φ.cylinderMap_apply (p.1, s)
  have hd := Φ.contMDiff_cylinderMap.mdifferentiableAt (x := p) (zero_lt_one.trans_le hn).ne'
  exact (MDifferentiableAt.mfderiv_apply_zero_mk (x := p.1) (y := p.2) hd _).trans
    (congrArg (fun f ↦ mfderiv (𝓡∂ 1) J f p.2 (1 : TangentSpace (𝓡∂ 1) p.2)) h)

/-- **The velocity through an extension past the ends.** Let `g : ℝ → M` be a curve that agrees
on `[0, 1]` with the trajectory `s ↦ φ_s y` of a `C^n` diffeotopy, `1 ≤ n`. At a time `t` of
`[0, 1]` where `g` is differentiable, the velocity `X_t (φ_t y)` is the derivative of `g` at `t`,
an ordinary two-sided derivative even at the ends of `[0, 1]`. -/
theorem velocity_apply_eq_mfderiv (hn : 1 ≤ n) {g : ℝ → M} {y : M}
    (hg : ∀ s : unitInterval, g s = Φ (s, y)) {t : unitInterval}
    (hgt : MDifferentiableAt 𝓘(ℝ, ℝ) J g t) :
    Φ.velocity t (Φ (t, y)) = mfderiv 𝓘(ℝ, ℝ) J g t 1 := by
  have h : (fun s : unitInterval ↦ Φ (s, y)) = g ∘ Subtype.val := funext fun s ↦ (hg s).symm
  rw [velocity_apply, Φ.mfderiv_cylinderMap_time hn (y, t), h]
  exact (mfderiv_comp_apply t hgt (mdifferentiableAt_subtypeVal_Icc t) 1).trans
    (congrArg _ (mfderiv_subtypeVal_Icc_one t))

/-- **The velocity of a reparametrization.** If the derivative of `ρ` at `t` sends the unit
vector to `r` times the unit vector, then the reparametrization of a `C^n` diffeotopy `φ`, `1 ≤ n`,
along `ρ` has velocity `r X_{ρ t}` at time `t`, where `X` is the velocity of `φ`. -/
theorem velocity_reparam (hn : 1 ≤ n) {ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯}
    (t : unitInterval) {r : ℝ}
    (hr : mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ t 1 = r • (1 : TangentSpace (𝓡∂ 1) (ρ t))) :
    (Φ.reparam ρ).velocity t = r • Φ.velocity (ρ t) := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x, Φ.reparam ρ (t, x) = y := ⟨_, (Φ.reparam ρ).apply_mk_symm_apply t y⟩
  -- The trajectory of `x` under the reparametrization is that of `z = φ_{ρ 0}⁻¹ x`, through `ρ`.
  set z := Φ.symm (ρ 0, x)
  have hcomp : (fun s ↦ Φ.reparam ρ (s, x)) = (fun u ↦ Φ (u, z)) ∘ ρ :=
    funext fun s ↦ Φ.reparam_apply ρ (s, x)
  have hd : MDifferentiableAt (𝓡∂ 1) J (fun u ↦ Φ (u, z)) (ρ t) :=
    (Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
      (zero_lt_one.trans_le hn).ne'
  have hρ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) ρ t :=
    ρ.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hn).ne'
  rw [velocity_apply, mfderiv_cylinderMap_time _ hn, Pi.smul_apply, reparam_apply,
    velocity_apply, mfderiv_cylinderMap_time _ hn, hcomp, mfderiv_comp_apply t hd hρ, hr,
    map_smul]

/-- If `ρ` is constant near `t`, the reparametrization of a `C^n` diffeotopy, `1 ≤ n`, along `ρ`
has velocity zero at time `t`. -/
theorem velocity_reparam_eq_zero (hn : 1 ≤ n) {ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯}
    {t c : unitInterval} (hρ : ∀ᶠ s in 𝓝 t, ρ s = c) : (Φ.reparam ρ).velocity t = 0 := by
  have h : mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ t 1 = (0 : ℝ) • (1 : TangentSpace (𝓡∂ 1) (ρ t)) := by
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ ↦ c) hρ, mfderiv_const]
    simp
  rw [Φ.velocity_reparam hn t h, zero_smul]

/-- **Flat reparametrizations.** If `ρ` is constant near `t₀`, the reparametrization of a `C^n`
diffeotopy, `1 ≤ n`, along `ρ` has velocity zero at all times near `t₀`. With Tau Ceti's
`TauCeti.collaredFirstHalf`, constant near both ends of the unit interval
(`TauCeti.eventually_collaredFirstHalf_eq_zero`, `TauCeti.eventually_collaredFirstHalf_eq_one`),
this gives a reparametrization whose velocity vanishes near both ends. -/
theorem eventually_velocity_reparam_eq_zero (hn : 1 ≤ n)
    {ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯} {t₀ c : unitInterval}
    (hρ : ∀ᶠ s in 𝓝 t₀, ρ s = c) : ∀ᶠ t in 𝓝 t₀, (Φ.reparam ρ).velocity t = 0 :=
  hρ.eventually_nhds.mono fun _ ↦ Φ.velocity_reparam_eq_zero hn

end Derivative

variable [IsManifold J ∞ M] (Φ : Diffeotopy J ∞ M)

/-- The time derivative of the motion, read at the point that has reached `y` at time `t`, as a
smooth map on `unitInterval × M` into the tangent bundle. -/
private theorem contMDiff_velocityAux :
    ContMDiff ((𝓡∂ 1).prod J) J.tangent ∞
      (fun p : unitInterval × M ↦ (⟨p.2, Φ.velocity p.1 p.2⟩ : TangentBundle J M)) := by
  -- The unit time vector at `(φ_t⁻¹ y, t)`, as a smooth map into the tangent bundle of `M × I`.
  have hs : ContMDiff ((𝓡∂ 1).prod J) (J.prod (𝓡∂ 1)).tangent ∞ (fun p : unitInterval × M ↦
      (equivTangentBundleProd J M (𝓡∂ 1) unitInterval).symm
        (Bundle.zeroSection E (TangentSpace J) (Φ.symm p),
          (⟨p.1, 1⟩ : TangentBundle (𝓡∂ 1) unitInterval))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).comp Φ.symm.contMDiff).prodMk
        (TauCeti.contMDiff_one_tangentSpace_Icc.comp contMDiff_fst))
  -- The velocity is the image of `(0, ∂ₜ)` at `(φ_t⁻¹ y, t)` under the derivative of the motion.
  simp_rw [velocity_def]
  exact fun p ↦ Φ.contMDiff_cylinderMap.contMDiffAt.contMDiffAt_mk_mfderiv le_rfl (hs p)
    (.of_forall fun p ↦ by rw [cylinderMap_apply]; exact Φ.apply_mk_symm_apply p.1 p.2)

/-- The velocity `X_t` of a diffeotopy `φ` at time `t ∈ [0, 1]`, Tau Ceti's
`TauCeti.Diffeotopy.velocity`, as a smooth vector field on `M`. -/
def smoothVelocity (t : unitInterval) : Cₛ^∞⟮J; E, TangentSpace J (M := M)⟯ where
  toFun := Φ.velocity t
  contMDiff_toFun := (Φ.contMDiff_velocityAux).comp (contMDiff_const.prodMk contMDiff_id)

@[simp]
theorem coe_smoothVelocity (t : unitInterval) : ⇑(Φ.smoothVelocity t) = Φ.velocity t :=
  (rfl)

omit [IsManifold J ∞ M] in
/-- The velocity of a diffeotopy lies in a family of subspaces `D_t` everywhere if and only if,
for every `x` and `t`, the time derivative of the motion at `(x, t)` lies in `D_t` at `φ_t x`. -/
theorem forall_velocity_mem_iff (D : unitInterval → (y : M) → Submodule ℝ (TangentSpace J y)) :
    (∀ t y, Φ.velocity t y ∈ D t y) ↔ ∀ (t : unitInterval) (x : M),
      mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (x, t)
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) ∈ D t (Φ (t, x)) := by
  refine ⟨fun h t x ↦ Φ.velocity_apply t x ▸ h t (Φ (t, x)), fun h t y ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, Φ (t, x) = y := ⟨_, Φ.apply_mk_symm_apply t y⟩
  exact Φ.velocity_apply t x ▸ h t x

/-- The velocity of a diffeotopy is jointly smooth in time and space, up to both ends of the
time interval. -/
theorem contMDiff_velocity :
    ContMDiff ((𝓡∂ 1).prod J) J.tangent ∞
      (fun p : unitInterval × M ↦ (⟨p.2, Φ.velocity p.1 p.2⟩ : TangentBundle J M)) :=
  Φ.contMDiff_velocityAux

/-- `TauCeti.Diffeotopy.contMDiff_velocity`, for the smooth vector fields `smoothVelocity`. -/
theorem contMDiff_smoothVelocity :
    ContMDiff ((𝓡∂ 1).prod J) J.tangent ∞
      (fun p : unitInterval × M ↦ (⟨p.2, Φ.smoothVelocity p.1 p.2⟩ : TangentBundle J M)) :=
  Φ.contMDiff_velocityAux

omit [IsManifold J ∞ M] in
/-- **The chain rule for the motion along a curve.** For a curve `c` on `[0, 1]`, differentiable
at `s`, the derivative at `s` of `s ↦ φ_s (c s)` on the unit vector is
`dφ_s (c' s) + X_s (φ_s (c s))`. -/
theorem mfderiv_cylinderMap_curve {c : unitInterval → M} {s : unitInterval}
    (hc : MDifferentiableAt (𝓡∂ 1) J c s) :
    mfderiv (𝓡∂ 1) J (fun s ↦ Φ.cylinderMap (c s, s)) s 1 =
      @HAdd.hAdd E E E _ (mfderiv J J (Φ.timeSlice s) (c s) (mfderiv (𝓡∂ 1) J c s 1))
        (Φ.velocity s (Φ.cylinderMap (c s, s))) := by
  have hd := Φ.contMDiff_cylinderMap.mdifferentiableAt (x := (c s, s)) (by simp)
  have h : HasMFDerivAt (𝓡∂ 1) J (fun s ↦ Φ.cylinderMap (c s, s)) s _ :=
    hd.hasMFDerivAt_comp_prodMk (g := fun s ↦ s) hc.hasMFDerivAt (hasMFDerivAt_id s)
  have hslice : (fun x ↦ Φ.cylinderMap (x, s)) = Φ.timeSlice s :=
    funext fun x ↦ by rw [cylinderMap_apply, timeSlice_apply]
  rw [h.mfderiv, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, hslice, cylinderMap_apply, velocity_apply,
    Φ.mfderiv_cylinderMap_time (by simp)]
  exact congrArg (mfderiv J J (Φ.timeSlice s) (c s) (mfderiv (𝓡∂ 1) J c s 1) + ·)
    (congrArg (fun F ↦ mfderiv (𝓡∂ 1) J F s 1) (funext fun t ↦ Φ.cylinderMap_apply (c s, t)))

/-- **The trajectories of a diffeotopy are the solutions of its equation.** A differentiable
curve `γ` on `[0, 1]` whose velocity at every time `t`, one-sided at the ends, is the velocity
`X_t (γ t)` of the diffeotopy is the trajectory `t ↦ φ_t (γ 0)` of its initial point. -/
theorem apply_eq_of_mfderiv_eq_velocity {γ : unitInterval → M}
    (hγ : MDifferentiable (𝓡∂ 1) J γ)
    (hγX : ∀ t, mfderiv (𝓡∂ 1) J γ t 1 = Φ.velocity t (γ t)) (t : unitInterval) :
    Φ (t, γ 0) = γ t := by
  -- The curve `c s = φ_s⁻¹ (γ s)` has zero derivative, so it is constant.
  obtain ⟨c, hc⟩ : ∃ c : unitInterval → M, c = fun s ↦ Φ.symm (s, γ s) := ⟨_, rfl⟩
  have hcd : MDifferentiable (𝓡∂ 1) J c := hc ▸
    (Φ.symm.contMDiff.mdifferentiable (by simp)).comp (mdifferentiable_id.prodMk hγ)
  have hγc (s : unitInterval) : Φ.cylinderMap (c s, s) = γ s := by
    rw [cylinderMap_apply, hc, Φ.apply_mk_symm_apply]
  have hzero (s : unitInterval) : mfderiv (𝓡∂ 1) J c s = 0 := by
    -- Differentiating `φ_s (c s) = γ s` gives `dφ_s (c' s) + X_s (γ s) = γ' s = X_s (γ s)`.
    have key := Φ.mfderiv_cylinderMap_curve (hcd s)
    rw [funext hγc, hγc, hγX] at key
    have hslice : mfderiv J J (Φ.timeSlice s) (c s) (mfderiv (𝓡∂ 1) J c s 1) = 0 :=
      add_eq_right.1 key.symm
    rw [← (Φ.timeSlice s).mfderivToContinuousLinearEquiv_coe (by simp),
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.map_eq_zero_iff] at hslice
    exact ContinuousLinearMap.ext_tangentSpace_Icc (hslice.trans (zero_apply _).symm)
  have h0 : c 0 = γ 0 := by rw [hc, Φ.symm.apply_zero]
  rw [← h0, MDifferentiable.apply_eq_of_mfderiv_eq_zero hcd hzero 0 t, ← hγc t,
    cylinderMap_apply]

/-- A diffeotopy fixes each point at which its velocity vanishes at all times. -/
theorem apply_eq_self_of_velocity_eq_zero {x : M} (hx : ∀ s, Φ.velocity s x = 0)
    (t : unitInterval) : Φ (t, x) = x :=
  Φ.apply_eq_of_mfderiv_eq_velocity (γ := fun _ ↦ x) mdifferentiable_const
    (fun s ↦ by rw [mfderiv_const, hx s, zero_apply]) t

/-- The constant diffeotopy has velocity zero, as a smooth vector field. -/
@[simp]
theorem smoothVelocity_refl (t : unitInterval) : (refl J ∞ M).smoothVelocity t = 0 := by
  ext y
  rw [coe_smoothVelocity, velocity_refl, ContMDiffSection.coe_zero]

end TauCeti.Diffeotopy

end
