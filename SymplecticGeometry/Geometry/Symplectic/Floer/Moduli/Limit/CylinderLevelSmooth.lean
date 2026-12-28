/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderSmooth
import SymplecticGeometry.Topology.Algebra.Order.Floor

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

* `IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero`, in the namespace
  `SymplecticGeometry.Floer.Trajectory`: the limit of a level, with a limit at every point of
  `Z`, can be replaced by a smooth solution of the Floer equation of period one in `t`, equal to
  it off the translates of `Z` and equal to its limit at every point, which is again the limit of
  the level.

## Proof

The smooth map is given by `exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto`, in the same
namespace, applied to the fields of the limit. Since it agrees with `v` off the translates of `Z`
and has period one in `t`, the level still converges to it
(`SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit.congr_of_eqOn`). Being continuous, it
is at every point the limit of `v`, since the punctured neighbourhoods of a point eventually avoid
the translates of `Z` (`SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`).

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

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F' : Type*}
  [NormedAddCommGroup F'] {e : M → F'} {δ E₀ : ℝ}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
  {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)} {i : (k : ℕ) → Fin ((x k).domain.length + 1)}
  {c : ℕ → ℝ} {ℓ : SimplexFlowLine n} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}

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

end SymplecticGeometry.Floer.Trajectory

end
