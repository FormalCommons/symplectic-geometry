/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderSmooth
import SymplecticGeometry.Topology.Algebra.Order.Floor
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit cylinder of a level, made smooth, is still the limit of the level

Let `x_k` be Floer trajectories, `i_k` a cylinder of `x_k` and `c_k` a shift, and suppose that the
shifted cylinder maps converge, off the translates `Z + (0, n)` of a finite set `Z` of the strip
`ℝ × [0, 1)`, to a limit `v` with masses `m`, as
`SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit` records. The limit `v` is only known
off these translates. If it has a limit at every point of `Z`, then changing `v` at the translates
of the points of `Z` to these limits gives a smooth map `v'` of period one in `t` that solves the
Floer equation everywhere (`Limit/CylinderSmooth.lean`), and this file shows that the level still
converges to `v'`, with the same set `Z` and the same masses.

## Main results

* `SymplecticGeometry.Floer.IsStripLevelLimit.congr_of_eqOn`: the limit of a level on the strip
  only depends on the limit map off the translates of `Z`, as long as the new map still has period
  one in `t`.
* `SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit.congr_of_eqOn`: the same for the
  limit of a level of cylinders of trajectories.
* `IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero`, in the namespace
  `SymplecticGeometry.Floer.Trajectory`: the limit of a level, with a limit at every point of
  `Z`, can be replaced by a smooth solution of the Floer equation of period one in `t`, equal to
  it off the translates of `Z` and equal to its limit at every point, which is again the limit of
  the level.

## Proof

Write `G` for the set of points off the translates of `Z`; it is open
(`TauCeti.isOpen_setOf_fract_snd_notMem`). On `G` the two maps have the same germs, so their
derivatives, their Floer equations and their energy densities agree there
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq`,
`TauCeti.SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn`), and the `C¹` convergence on `G` carries
over (`SymplecticGeometry.TendstoLocallyC1On.congr_right`). The complement of `G` is countable
(`SymplecticGeometry.countable_setOf_fract_snd_mem`), so it has measure zero, and the two energy
densities agree almost everywhere: the integrability and the integrals over the strip and over
punctured discs, which enter the masses, do not change.
The smooth map itself is given by `exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto`, in
the same namespace.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 4.6 (bubbling off finitely many points).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [UniformSpace F]

/-- The limit of a level on the strip only depends on the limit map off the translates of the
bubbling points: if `v'` agrees with `v` at every `y` with `(y.1, Int.fract y.2) ∉ Z` and has
period one in `t`, then the sequence that converges to `v` with bubbling points `Z` and masses `m`
also converges to `v'`, with the same bubbling points and masses. -/
theorem IsStripLevelLimit.congr_of_eqOn {ω : SmoothTwoForm I M} {e : M → F} {δ E₀ : ℝ}
    {u : ℕ → ℝ × ℝ → M} {K : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K₀ : ℝ × ℝ → M → ℝ}
    {Z : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (h : IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v m)
    (hv : EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v' (s, t + 1) = v' (s, t)) :
    IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v' m := by
  have hG := isOpen_setOf_fract_snd_notMem Z
  have hfG :=
    SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn (ω := ω) (Ks := fun _ _ ↦ 0) (Kt := K₀) hG hv
  -- The complement of `G` is countable, so the energy densities agree almost everywhere.
  have hae : ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v' =ᵐ[volume]
      ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v := by
    have h0 := (countable_setOf_fract_snd_mem Z.countable_toSet).measure_zero
      (volume : Measure (ℝ × ℝ))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    exact hfG hy
  have hint (S : Set (ℝ × ℝ)) : ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v' y =
      ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v y :=
    integral_congr_ae (ae_restrict_of_ae hae)
  refine
    { h with
      contMDiffOn := h.contMDiffOn.congr fun y hy ↦ hv hy
      periodic := hper
      tendstoLocallyC1On := h.tendstoLocallyC1On.congr_right hG hv.symm
      isComplexLinearMap := fun y hy ↦ ?_
      tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.congr_right hfG.symm
      integrableOn := h.integrableOn.congr_fun_ae (ae_restrict_of_ae hae.symm)
      tendsto_setIntegral_ball := fun z hz ↦
        (h.tendsto_setIntegral_ball z hz).mono fun ε hε ↦ by rwa [hint]
      setIntegral_add_sum_le := by rw [hint]; exact h.setIntegral_add_sum_le }
  exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq (u := v') _ _
    (eventually_of_mem (hG.mem_nhds hy) fun z hz ↦ hv hz) (h.isComplexLinearMap y hy)

namespace Trajectory

variable [FiniteDimensional ℝ E] [I.Boundaryless] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F' : Type*}
  [NormedAddCommGroup F'] {e : M → F'} {δ E₀ : ℝ}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
  {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)} {i : (k : ℕ) → Fin ((x k).domain.length + 1)}
  {c : ℕ → ℝ} {ℓ : SimplexFlowLine n} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}

omit [I.Boundaryless] in
/-- The limit of a level of cylinders only depends on the limit map off the translates of the
bubbling points: if `v'` agrees with `v` at every `y` with `(y.1, Int.fract y.2) ∉ Z` and has
period one in `t`, then the level also converges to `v'`, with the same flow line, bubbling points
and masses. -/
theorem IsCylinderLevelLimit.congr_of_eqOn (h : IsCylinderLevelLimit e δ E₀ x i c ℓ Z v m)
    {v' : ℝ × ℝ → M} (hv : EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v' (s, t + 1) = v' (s, t)) :
    IsCylinderLevelLimit e δ E₀ x i c ℓ Z v' m :=
  { h.toIsStripLevelLimit.congr_of_eqOn hv hper with tendsto_flowLine := h.tendsto_flowLine }

/-- **The limit cylinder of a level, made smooth.** Let a level of cylinders of trajectories
converge to `v`, with flow line `ℓ`, bubbling points `Z` and masses `m`
(`IsCylinderLevelLimit`), and let `v` have a limit at every point of `Z`. Then there is a map
`v'` that

* agrees with `v` at every `y` with `(y.1, Int.fract y.2) ∉ Z`;
* has period one in `t`, is smooth, and solves the Floer equation for the structures
  `σ.J (ℓ.curve s)` and the Hamiltonian `σ.flowLineHamiltonian ℓ` everywhere, in the form
  `floerOperator … = 0`;
* is, at every point of the plane, the limit of `v` in the punctured neighbourhoods of that point;
* is again the limit of the level, with the same flow line, bubbling points and masses. -/
theorem IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero
    (h : IsCylinderLevelLimit e δ E₀ x i c ℓ Z v m)
    (hlim : ∀ z ∈ Z, ∃ q, Tendsto v (𝓝[≠] z) (𝓝 q)) :
    ∃ v' : ℝ × ℝ → M,
      EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v' ∧
      (∀ z, ω.floerOperator (fun z x ↦ (σ.J (ℓ.curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian ℓ) v' z = 0) ∧
      (∀ z, Tendsto v (𝓝[≠] z) (𝓝 (v' z))) ∧
      IsCylinderLevelLimit e δ E₀ x i c ℓ Z v' m := by
  obtain ⟨v', hv'v, hper, hsm, hfl⟩ := exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto σ ℓ
    h.contMDiffOn h.periodic (fun y hy ↦ h.isComplexLinearMap y hy) h.integrableOn hlim
  refine ⟨v', hv'v, hper, hsm, hfl, fun z ↦ ?_, h.congr_of_eqOn hv'v hper⟩
  refine (hsm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsNE_fract_snd_notMem Z z] with y hy using hv'v hy

end Trajectory

end SymplecticGeometry.Floer

end
