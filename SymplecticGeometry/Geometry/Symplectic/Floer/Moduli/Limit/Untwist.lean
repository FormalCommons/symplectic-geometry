/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global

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
  `Floer.timeDependentFlowOf_untwist` recovers `u` from `v`.
* `Floer.untwist_add_one`: if `H` and `u` are `1`-periodic in `t`, then `v` has the seam
  `v (s, t + 1) = ψ (v (s, t))` for the return map `ψ = φ_{1, 0}`. This map fixes the point `x 0` of
  every `1`-periodic orbit `x`
  (`TauCeti.timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions`, with `s = 0`), is a
  diffeomorphism (Tau Ceti's `TauCeti.timeDependentFlowDiffeomorph`), and preserves `σ` when `σ` is
  symplectic
  (`TauCeti.SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField`).
* `Floer.isComplexLinearMap_mfderiv_untwist_iff`: `u` solves Floer's equation
  `∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` at `z` exactly when `dv z` is complex linear for
  `Floer.untwistStructure hc hX J`; `Floer.tames_untwistStructure`: these structures are tamed by
  a symplectic `σ` wherever `J` is.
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

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]

/-- **Flowing back over a period fixes a periodic orbit.** For a `C¹` time-dependent vector
field `X` and a `T`-periodic solution `γ`, flowing back over one period, from time `s + T` to time
`s`, fixes `γ s`. -/
theorem timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) (s : ℝ) :
    timeDependentFlowOf X (s + T) s (γ s) = γ s := by
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX (mem_periodicSolutions.1 hγ).1
    (s + T) s
  rwa [periodic_of_mem_periodicSolutions hγ s] at h

/-- **Hamiltonian flows are symplectic.** For a symplectic `σ` and `C²` Hamiltonians `H t` whose
Hamiltonian vector fields are jointly `C¹` with a complete suspension, every time map `φ_{s, t}` of
the time-dependent flow pulls `σ` back to itself. -/
theorem SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (s t : ℝ) :
    mpullback I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t) σ.val =
      σ.val :=
  SmoothTwoForm.mpullback_timeDependentFlowOf_of_isHamiltonianVectorField
    (fun t ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H t))
    hσ.isClosed hH hc hX s t

end TauCeti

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

omit hX in
/-- **Smoothness of the untwisted map.** If the Hamiltonian vector fields are jointly `C^n`,
`1 ≤ n`, the untwisted map `v` is `C^n` exactly when `u` is. -/
theorem contMDiff_untwist_iff {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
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
tames `J t` at every point, it tames `untwistStructure hc hX J t` at every point. -/
theorem tames_untwistStructure [I.Boundaryless] (hσ : σ.IsSymplectic)
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {t : ℝ}
    (hJ : ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x)) (y : M) :
    (hσ.isNondegenerate.symplecticFormAt y).Tames (untwistStructure hc hX J t y) :=
  hσ.tames_transport_timeDependentFlowMFDerivEquiv_symm hH hc hX 0 t y (hJ _)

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
    hlim.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).mem_nhds
      fun t _ ↦ hxV)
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

end SymplecticGeometry.Floer
