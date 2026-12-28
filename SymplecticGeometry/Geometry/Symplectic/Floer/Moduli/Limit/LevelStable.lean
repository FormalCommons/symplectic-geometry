/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation

/-!
# A level whose limit does not depend on `s` has a bubbling point

Let a level of a sequence of maps converge, off the translates `Z + (0, k)` of a finite set `Z`
of bubbling points, to a limit map `v`, with the energy densities converging locally uniformly
there (`SymplecticGeometry.Floer.IsStripLevelLimit`). If the maps carry, eventually, energy at
least `ħ > 0` over a fixed compact set, and `v` does not depend on `s`, then `Z` is not empty.

This is what makes the levels of a bubbling limit stable: a level whose flow line is constant
and whose map does not depend on `s` must carry a tree of spheres (the field
`SymplecticGeometry.Floer.BubblingLimit.nonempty_of_cylinderMap_eq`). The lower bound on the
energy is to come from the construction of the levels, which places each level where energy
concentrates.

## Main results

* `SymplecticGeometry.Floer.IsStripLevelLimit.nonempty_of_forall_apply_eq`: the statement above,
  for the limit of a level of maps.
* `SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit.nonempty_of_forall_apply_eq`: the
  same for a level of shifted cylinders of trajectories, with the energy bound on the shifted
  cylinders.

## Proof

A map that does not depend on `s` has zero energy density for a perturbation `Kt dt`
(`TauCeti.SmoothTwoForm.floerEnergyDensity_eq_zero_of_forall_apply_eq`), since `∂ₛ v = 0`. If `Z`
were empty, the energy densities of the maps would converge to `0` locally uniformly on the whole
plane, so uniformly on the compact set, and their integrals over it would tend to `0`, below `ħ`.
The hypothesis that the flow line of the level is constant is not needed.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the stability of limits of Floer
  trajectories.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

section StripLevel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]

/-- **A level whose limit does not depend on `s` has a bubbling point.** Let the maps `u k`
converge off the translates of `Z` to `v`, as in `IsStripLevelLimit`, and let them carry
eventually energy at least `ħ > 0` over a compact set `S`. If `v (s, t) = v (s', t)` for all
`s, s', t`, then `Z` is nonempty. -/
theorem IsStripLevelLimit.nonempty_of_forall_apply_eq {ω : SmoothTwoForm I M} {e : M → F}
    {δ E₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {K : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K₀ : ℝ × ℝ → M → ℝ}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (h : IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v m) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {ħ : ℝ} (hħ : 0 < ħ)
    (hE : ∀ᶠ k in atTop, ħ ≤ ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k) y)
    (hv : ∀ s s' t, v (s, t) = v (s', t)) : Z.Nonempty := by
  by_contra hZ
  rw [Finset.not_nonempty_iff_eq_empty] at hZ
  subst hZ
  -- Without bubbling points the densities converge to that of `v`, which is `0`, uniformly on `S`.
  have h0 : ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v = 0 :=
    funext (ω.floerEnergyDensity_eq_zero_of_forall_apply_eq K₀ hv)
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1
    (h.tendstoLocallyUniformlyOn.mono fun y _ ↦ Finset.notMem_empty _)
  rw [h0] at hunif
  set μS := volume.real S
  have hε : 0 < ħ / (μS + 1) := div_pos hħ (by positivity)
  obtain ⟨k, hk, hkE⟩ :=
    ((Metric.tendstoUniformlyOn_iff.1 hunif _ hε).and hE).exists
  -- The integral over `S` is then at most `ħ μS / (μS + 1) < ħ`.
  have hle := norm_setIntegral_le_of_norm_le_const hS.measure_lt_top (μ := volume)
    (f := ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k)) (C := ħ / (μS + 1)) fun y hy ↦ by
      simpa [dist_comm, Real.norm_eq_abs] using (hk y hy).le
  have hlt : ħ / (μS + 1) * μS < ħ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (hkE.trans ((le_abs_self _).trans hle)).not_gt hlt

end StripLevel

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] {e : M → F}

/-- **A level of trajectories whose limit cylinder does not depend on `s` has a bubbling point.**
Let the shifted cylinders `u k (s, t) = (x k).cylinderMap (i k) (c k + s, t)` of a level converge
to `v` off the translates of `Z`, as in `IsCylinderLevelLimit`, and let them carry eventually
energy at least `ħ > 0` over a compact set `S`, such as `[-R, R] × [0, 1]`; this bound is to come
from the construction of the levels. If `v (s, t) = v (s', t)` for all `s, s', t`, then `Z` is
nonempty. This needs no hypothesis on the flow line `ℓ` of the limit. -/
theorem IsCylinderLevelLimit.nonempty_of_forall_apply_eq {δ E₀ : ℝ}
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)} {i : (k : ℕ) → Fin ((x k).domain.length + 1)}
    {c : ℕ → ℝ} {ℓ : SimplexFlowLine n} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    {m : ℝ × ℝ → ℝ} (h : IsCylinderLevelLimit e δ E₀ x i c ℓ Z v m) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) {ħ : ℝ} (hħ : 0 < ħ)
    (hE : ∀ᶠ k in atTop, ħ ≤ ∫ w in S, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) w)
    (hv : ∀ s s' t, v (s, t) = v (s', t)) : Z.Nonempty :=
  h.toIsStripLevelLimit.nonempty_of_forall_apply_eq hS hħ hE hv

end Trajectory

end SymplecticGeometry.Floer

end
