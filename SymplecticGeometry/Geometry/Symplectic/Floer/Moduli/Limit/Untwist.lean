/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.TimeDependentFlow
import Mathlib.Analysis.Normed.Ring.Units
import SymplecticGeometry.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Untwisting a Floer half-cylinder by the Hamiltonian flow

Let `σ` be a two-form on `M`, `H : ℝ → M → ℝ` a time-dependent Hamiltonian whose Hamiltonian
vector fields `X_{H t}` (Tau Ceti's sign `ι(X_{H t}) σ = d(H t)`) are jointly `C¹` with a complete
suspension, and `φ_{r, t} = timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t` their
time-dependent flow. For `u : ℝ × ℝ → M` this file defines the untwisted map

`Floer.untwist σ H u (s, t) = φ_{t, 0} (u (s, t))`,

so that `u (s, t) = φ_{0, t} (v (s, t))` for `v = Floer.untwist σ H u`, and the structures
`Floer.untwistStructure hc hX J t = (dφ_{0, t})⁻¹ J_t dφ_{0, t}` carried back along the linearized
flow. It shows, pointwise, that a Floer solution `u` becomes a pseudoholomorphic map `v` for these
structures, with a seam:

* `Floer.contMDiff_untwist_iff`: `v` is `C^n` exactly when `u` is, if `X_H` is jointly `C^n`;
  `Floer.timeDependentFlowOf_untwist` recovers `u` from `v`, and
  `Floer.untwist_timeDependentFlowOf` recovers a map `v` from its image under the flow.
* `Floer.untwist_add_one`: if `H` and `u` are `1`-periodic in `t`, then `v` has the seam
  `v (s, t + 1) = ψ (v (s, t))` for the return map `ψ = φ_{1, 0}`. This map fixes the point `x 0` of
  every `1`-periodic orbit `x`
  (`TauCeti.timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions`), is a
  diffeomorphism (Tau Ceti's `TauCeti.timeDependentFlowDiffeomorph`), and preserves `σ` when `σ` is
  symplectic
  (`TauCeti.SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField`).
* `Floer.isComplexLinearMap_mfderiv_untwist_iff`: `u` solves Floer's equation
  `∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` at `z` exactly when `dv z` is complex linear for
  `Floer.untwistStructure hc hX J`; `Floer.tames_untwistStructure`: a symplectic `σ` tames
  `Floer.untwistStructure hc hX J t` at `y` when it tames `J t` at `φ_{0, t} y`.
* `Floer.eventually_forall_untwist_mem`: if the loops of `u` converge to the loop of a
  contractible `1`-periodic orbit `x`, then `v (s, t) → x 0` uniformly in `t ∈ [0, 1]`.
* `Floer.floerEnergyDensity_eq_eval₂_untwist`: for symplectic `σ`, the Floer energy density of `u`
  is the area density `σ(∂ₛ v, ∂ₜ v)` of `v`.

Each statement is Tau Ceti's dictionary of `Floer/Untwisting/Basic.lean` and
`Floer/Untwisting/Asymptotic.lean`, read from the side of `u`: Tau Ceti moves a given `v` by the
flow, while here `v` is defined from `u`. These are the hypotheses on a seamed pseudoholomorphic
half-cylinder that the energy estimate at the end of a Floer trajectory starts from.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1
-/

public section

noncomputable section

open Bundle Filter Function Set Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

open TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}
  {H : ℝ → M → ℝ}

/-- The **untwisting** of a map `u : ℝ × ℝ → M` by the Hamiltonian flow
`φ_{r, t} = timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t`: the map
`(s, t) ↦ φ_{t, 0} (u (s, t))`, which flows each point `u (s, t)` back from time `t` to time `0`. -/
def untwist (σ : SmoothTwoForm I M) (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) : ℝ × ℝ → M :=
  fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) z.2 0 (u z)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem untwist_apply (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    untwist σ H u z = timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) z.2 0 (u z) :=
  (rfl)

variable (hc : IsCompleteVectorField
    (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))

/-- The almost complex structures `J'_t = (dφ_{0, t})⁻¹ J_t dφ_{0, t}` **carried back along the
linearized Hamiltonian flow**: at `y`, the structure `J_t` at `φ_{0, t} y` transported to `y` by the
inverse of the differential of `φ_{0, t}` at `y`. -/
def untwistStructure (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) :
    ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y) :=
  fun t y ↦ (J t (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t y)).transport
    (timeDependentFlowMFDerivEquiv hc le_rfl hX 0 t y).toLinearEquiv.symm

theorem untwistStructure_apply (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (t : ℝ) (y : M) :
    untwistStructure hc hX J t y =
      (J t (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t y)).transport
        (timeDependentFlowMFDerivEquiv hc le_rfl hX 0 t y).toLinearEquiv.symm :=
  (rfl)

include hc hX

omit [FiniteDimensional ℝ E] in
/-- Flowing the untwisted map forward from time `0` to time `t` gives back `u`:
`φ_{0, t} (v (s, t)) = u (s, t)`. -/
theorem timeDependentFlowOf_untwist (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (untwist σ H u z) = u z :=
  timeDependentFlowOf_symm hc hX z.2 0 (u z)

/-- The untwisted map of a continuous map is continuous. -/
theorem continuous_untwist {u : ℝ × ℝ → M} (hu : Continuous u) : Continuous (untwist σ H u) :=
  ((contMDiff_timeDependentFlowOf hc le_rfl hX).continuous.comp
    ((continuous_snd.prodMk continuous_const).prodMk hu)).congr fun z ↦ (untwist_apply u z).symm

omit [FiniteDimensional ℝ E] in
/-- A map `u` is the untwisted map moved forward by the flow, in the form of Tau Ceti's
`Floer/Untwisting/`. -/
theorem comp_untwist_eq (u : ℝ × ℝ → M) :
    (fun z : ℝ × ℝ ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2
      (untwist σ H u z)) = u :=
  funext (timeDependentFlowOf_untwist hc hX u)

omit [FiniteDimensional ℝ E] in
/-- Untwisting the image of a map `v` under the flow, `(s, t) ↦ φ_{0, t} (v (s, t))`, gives back
`v`; this takes Tau Ceti's statements of `Floer/Untwisting/`, which start from `v`, to `untwist`. -/
theorem untwist_timeDependentFlowOf (v : ℝ × ℝ → M) :
    untwist σ H (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (v z)) =
      v :=
  funext fun z ↦ timeDependentFlowOf_symm hc hX 0 z.2 (v z)

omit hX in
/-- **Smoothness of the untwisted map.** If the Hamiltonian vector fields are jointly `C^n`,
`1 ≤ n`, the untwisted map `v` is `C^n` exactly when `u` is. -/
theorem contMDiff_untwist_iff {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    {u : ℝ × ℝ → M} : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (untwist σ H u) ↔ ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u := by
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  rw [← contMDiff_timeDependentFlowOf_comp_iff hc hn hX 0 (contDiff_snd.contMDiff),
    comp_untwist_eq hc hX₁]

omit [FiniteDimensional ℝ E] in
/-- **The seam.** If `H` and `u` are `1`-periodic in `t`, the untwisted map satisfies
`v (s, t + 1) = ψ (v (s, t))` for the return map `ψ = φ_{1, 0}`. -/
theorem untwist_add_one (hP : Periodic H 1) {u : ℝ × ℝ → M}
    (hu : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (z : ℝ × ℝ) :
    untwist σ H u (z.1, z.2 + 1) =
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0 (untwist σ H u z) := by
  have h := (SmoothTwoForm.forall_timeDependentFlowOf_add_one_eq_iff hX hc hP 0
    (untwist σ H u)).1 fun w ↦ by
      rw [timeDependentFlowOf_untwist hc hX u (w.1, w.2 + 1), timeDependentFlowOf_untwist hc hX,
        hu w]
  simpa only [zero_add] using h z

/-- **Untwisting Floer's equation.** Let `v = untwist σ H u` be differentiable at `z`. Then `u`
solves Floer's equation `∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` at `z = (s, t)` exactly when
`dv z` is complex linear for the structure `untwistStructure hc hX J t` at `v z`. -/
theorem isComplexLinearMap_mfderiv_untwist_iff
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (untwist σ H u) z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (untwistStructure hc hX J z.2 (untwist σ H u z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (untwist σ H u) z : ℝ × ℝ →L[ℝ] TangentSpace I _).toLinearMap := by
  have h := SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_timeDependentFlowOf_iff hX hc 0 hv
    (J z.2 (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2
      (untwist σ H u z)))
  rw [comp_untwist_eq hc hX] at h
  -- Write the structure on the left as Tau Ceti's statement has it, at `φ_{0, t} (v z) = u z`.
  rw [← timeDependentFlowOf_untwist hc hX u z]
  exact h

/-- **The carried-back structures stay tame.** For a symplectic `σ` and `C²` Hamiltonians, if `σ`
tames `J t` at the point `φ_{0, t} y`, it tames `untwistStructure hc hX J t` at `y`. -/
theorem tames_untwistStructure [I.Boundaryless] (hσ : σ.IsSymplectic)
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {t : ℝ}
    {y : M}
    (hJ : (hσ.isNondegenerate.symplecticFormAt
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t y)).Tames
        (J t (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t y))) :
    (hσ.isNondegenerate.symplecticFormAt y).Tames (untwistStructure hc hX J t y) :=
  hσ.tames_transport_timeDependentFlowMFDerivEquiv_symm hH hc hX 0 t y hJ

/-- **The limit at the fixed point.** If the loops `t ↦ u (s, t)` of a continuous `u` converge along
a filter `l` to the loop of a contractible `1`-periodic solution `x`, then the untwisted map
converges to `x 0` along `l`, uniformly in `t ∈ [0, 1]`: every neighbourhood of `x 0` eventually
contains `v (s, t)` for all `t ∈ [0, 1]`. -/
theorem eventually_forall_untwist_mem {u : ℝ × ℝ → M} (hu : Continuous u) {l : Filter ℝ}
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
    (hlim : Tendsto (cylinderLoops u hu) l (𝓝 (orbitLoop x).toContinuousMap)) :
    ∀ W ∈ 𝓝 (x.val 0), ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, untwist σ H u (s, t) ∈ W := by
  have hv := continuous_untwist hc hX hu
  have hw : Continuous fun z : ℝ × ℝ ↦
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (untwist σ H u z) := by
    rw [comp_untwist_eq hc hX]
    exact hu
  have hloops : cylinderLoops _ hw = cylinderLoops u hu :=
    ContinuousMap.ext fun s ↦ ContinuousMap.ext fun t ↦ by
      simp only [cylinderLoops_apply, timeDependentFlowOf_untwist hc hX]
  rw [← hloops, tendsto_cylinderLoops_timeDependentFlowOf_orbitLoop_iff hc hX 0 hv hw] at hlim
  intro W hW
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.1 hW
  have hmem : ∀ᶠ s in l, MapsTo (cylinderLoops (untwist σ H u) hv s) univ V :=
    hlim.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hV fun _ _ ↦ hxV)
  refine hmem.mono fun s hs t ht ↦ hVW ?_
  simpa only [cylinderLoops_apply] using hs (mem_univ (⟨t, ht⟩ : unitInterval))

/-- **Energy of the untwisted map.** For a symplectic `σ` and `C²` Hamiltonians, if the untwisted
map `v` is differentiable at `z`, the Floer energy density of `u` at `z` for the perturbation
`H_t dt` is the symplectic area density `σ(∂ₛ v, ∂ₜ v)` of `v` at `z`. -/
theorem floerEnergyDensity_eq_eval₂_untwist [I.Boundaryless] (hσ : σ.IsSymplectic)
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t)) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (untwist σ H u) z) :
    σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      SmoothBundleForm.eval₂ σ (untwist σ H u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (untwist σ H u) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (untwist σ H u) z stdComplexLineImag) := by
  rw [← hσ.floerEnergyDensity_timeDependentFlowOf hH hc hX 0 hv, comp_untwist_eq hc hX]

/-- The differential of the flow map `φ_{0, t}` at `x`, read in the tangent coordinates at `p` and
at `q`, is invertible where these coordinates are defined. -/
theorem isUnit_inCoordinates_mfderiv_timeDependentFlowOf {p q x : M} {t : ℝ}
    (hx : x ∈ (chartAt H' p).source)
    (hq : timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t x ∈
      (chartAt H' q).source) :
    IsUnit (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p x q
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t x)
      (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t) x)) := by
  set F := timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t x
  set D := timeDependentFlowMFDerivEquiv hc le_rfl hX 0 t x
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := hx
  have hF : F ∈ (trivializationAt E (TangentSpace I) q).baseSet := hq
  rw [← coe_timeDependentFlowMFDerivEquiv hc le_rfl hX 0 t x]
  set A := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p x q F
    (D : TangentSpace I x →L[ℝ] TangentSpace I F)
  -- the inverse is the inverse of the differential, read in the same tangent coordinates
  set B := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) q F p x
    (D.symm : TangentSpace I F →L[ℝ] TangentSpace I x)
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩ <;> ext v <;>
    simp only [A, B, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Trivialization.symmL_continuousLinearMapAt _ hx',
      Trivialization.symmL_continuousLinearMapAt _ hF,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
      Trivialization.continuousLinearMapAt_symmL _ hx',
      Trivialization.continuousLinearMapAt_symmL _ hF]

/-- **The carried-back structures in a chart.** Let `y` be a coordinate of the chart at `p`, and
`x = (extChartAt I p).symm y`. If `φ_{0, t} x` lies in the chart at `q`, the structure
`untwistStructure hc hX J t` read in the chart at `p` at `y` is the structure `J t` read in the
chart at `q` at the coordinate of `φ_{0, t} x`, conjugated by the differential `A` of `φ_{0, t}`
at `x` read in the tangent coordinates at `p` and at `q`: it is `A⁻¹ J_q A`, with `A⁻¹` the
inverse `Ring.inverse A` of the invertible operator `A`. -/
theorem almostComplexInChartAt_untwistStructure
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) {p q : M} {t : ℝ} {y : E}
    (hy : y ∈ (extChartAt I p).target)
    (hq : timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t
      ((extChartAt I p).symm y) ∈ (chartAt H' q).source) :
    Floer.almostComplexInChartAt I p (untwistStructure hc hX J) (t, y) =
      Ring.inverse (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p
          ((extChartAt I p).symm y) q
          (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t
            ((extChartAt I p).symm y))
          (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t)
            ((extChartAt I p).symm y))) *
        (Floer.almostComplexInChartAt I q J (t, extChartAt I q
            (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t
              ((extChartAt I p).symm y))) *
          ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p
            ((extChartAt I p).symm y) q
            (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t
              ((extChartAt I p).symm y))
            (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t)
              ((extChartAt I p).symm y))) := by
  set x := (extChartAt I p).symm y
  set F := timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t x
  have hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  have hF : F ∈ (trivializationAt E (TangentSpace I) q).baseSet := hq
  have hFs : (extChartAt I q).symm (extChartAt I q F) = F :=
    (extChartAt I q).left_inv (by rwa [extChartAt_source])
  -- it is enough that `J_q A = A J'_p`, since `A` is invertible
  rw [eq_comm, Ring.inverse_mul_eq_iff_eq_mul _ _ _
    (isUnit_inCoordinates_mfderiv_timeDependentFlowOf hc hX hx hq)]
  ext v
  simp only [← coe_timeDependentFlowMFDerivEquiv hc le_rfl hX 0 t x,
    Floer.almostComplexInChartAt_apply, untwistStructure_apply,
    AlmostComplexStructure.transport_symm_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  -- `rw` replaces the base point in the structure and in the trivializations at once
  rw [hFs]
  simp only [x, F, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.coe_toLinearEquiv, Trivialization.symmL_continuousLinearMapAt _ hx,
    Trivialization.symmL_continuousLinearMapAt _ hF, ContinuousLinearEquiv.apply_symm_apply]

/-- **Continuity of the carried-back structures in a chart.** If the structures `J t` read in the
chart at every point `q` are continuous on `S ×ˢ (extChartAt I q).target`, then the structures
`untwistStructure hc hX J t = (dφ_{0, t})⁻¹ J_t dφ_{0, t}` read in the chart at every point `p`
are continuous on `S ×ˢ (extChartAt I p).target`. For `S = [0, 1]` and a compact `K` inside
`(extChartAt I p).target` this gives, by `ContinuousOn.mono`, the continuity on `[0, 1] ×ˢ K` that
`exists_forall_abs_pathIntegral_le_mul_sqrt_integral_eval₂` asks of the structures. -/
theorem continuousOn_almostComplexInChartAt_untwistStructure
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {S : Set ℝ}
    (hJ : ∀ q : M,
      ContinuousOn (Floer.almostComplexInChartAt I q J) (S ×ˢ (extChartAt I q).target))
    (p : M) :
    ContinuousOn (Floer.almostComplexInChartAt I p (untwistStructure hc hX J))
      (S ×ˢ (extChartAt I p).target) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
  set s := S ×ˢ (extChartAt I p).target
  set T : Set (ℝ × E) := univ ×ˢ (extChartAt I p).target
  let x : ℝ × E → M := fun z ↦ (extChartAt I p).symm z.2
  let f : ℝ × E → M → M := fun z ↦
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.1
  let F : ℝ × E → M := fun z ↦ f z (x z)
  set q := F (t₀, y₀)
  have hz₀T : ((t₀, y₀) : ℝ × E) ∈ T := ⟨mem_univ _, hy₀⟩
  have hsT : s ⊆ T := prod_mono (subset_univ _) subset_rfl
  have hx₀ : x (t₀, y₀) ∈ (chartAt H' p).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I p).map_target hy₀
  have hflow := contMDiff_timeDependentFlowOf hc le_rfl hX
  have hxc : ContinuousOn x T :=
    (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn fun z hz ↦ hz.2
  have hFc : ContinuousOn F T :=
    hflow.continuous.comp_continuousOn (f := fun z : ℝ × E ↦ (((0 : ℝ), z.1), x z))
      ((continuous_const.prodMk continuous_fst).continuousOn.prodMk hxc)
  -- the differential `A` of the flow, read in the tangent coordinates at `p` and at `q`
  have hk : ContMDiff (𝓘(ℝ, ℝ × E).prod I) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 1
      (fun w : (ℝ × E) × M ↦ (((0 : ℝ), w.1.1), w.2)) :=
    (contMDiff_const.prodMk (contDiff_fst.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd
  let A : ℝ × E → E →L[ℝ] E := fun z ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p (x z) q (F z)
      (mfderiv I I (f z) (x z))
  have hAc : ContinuousWithinAt A s (t₀, y₀) :=
    (ContMDiffWithinAt.continuousWithinAt_inCoordinates_mfderiv (f := f) (g := x)
      (hflow.comp hk _).contMDiffWithinAt
      (((contMDiffOn_extChartAt_symm p).comp (s := T) contDiff_snd.contMDiff.contMDiffOn
        fun z (hz : z ∈ T) ↦ hz.2) _ hz₀T) hz₀T hx₀).mono hsT
  -- `A` is invertible at `(t₀, y₀)`, so its inverse is continuous there
  have hAu : IsUnit (A (t₀, y₀)) :=
    isUnit_inCoordinates_mfderiv_timeDependentFlowOf hc hX hx₀ (mem_chart_source H' q)
  have hinv := NormedRing.inverse_continuousAt hAu.unit
  rw [hAu.unit_spec] at hinv
  -- the structures `J t` read in the chart at `q`, along the flow
  let g : ℝ × E → ℝ × E := fun z ↦ (z.1, extChartAt I q (F z))
  have hV : {z | F z ∈ (chartAt H' q).source} ∈ 𝓝[s] (t₀, y₀) :=
    ((hFc _ hz₀T).mono hsT).preimage_mem_nhdsWithin
      ((chartAt H' q).open_source.mem_nhds (mem_chart_source H' q))
  have hgc : ContinuousWithinAt g s (t₀, y₀) :=
    continuousWithinAt_fst.prodMk ((continuousAt_extChartAt (I := I) q).comp_continuousWithinAt
      (f := F) ((hFc _ hz₀T).mono hsT))
  have hJq : ContinuousWithinAt (fun z ↦ Floer.almostComplexInChartAt I q J (g z)) s (t₀, y₀) :=
    ((hJ q (t₀, extChartAt I q q) ⟨ht₀, mem_extChartAt_target q⟩).comp_inter (f := g)
      hgc).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin hV)
        (show s ∩ {z | F z ∈ (chartAt H' q).source} ⊆
            s ∩ g ⁻¹' (S ×ˢ (extChartAt I q).target) from
          fun z ⟨hzs, hzF⟩ ↦
            ⟨hzs, hzs.1, (extChartAt I q).map_source (by rwa [extChartAt_source])⟩))
  have heq : ∀ z ∈ s ∩ {z | F z ∈ (chartAt H' q).source},
      Floer.almostComplexInChartAt I p (untwistStructure hc hX J) z =
        Ring.inverse (A z) * (Floer.almostComplexInChartAt I q J (g z) * A z) :=
    fun z ⟨hzs, hzF⟩ ↦ almostComplexInChartAt_untwistStructure hc hX J hzs.2 hzF
  exact ((hinv.comp_continuousWithinAt (f := A) hAc).mul (hJq.mul hAc)).congr_of_eventuallyEq
    (mem_of_superset (inter_mem self_mem_nhdsWithin hV) heq)
    (heq _ ⟨⟨ht₀, hy₀⟩, mem_chart_source H' q⟩)

end SymplecticGeometry.Floer
