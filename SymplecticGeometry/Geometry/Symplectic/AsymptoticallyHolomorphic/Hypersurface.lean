/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure

/-!
# Symplectic hypersurfaces as zero sets of sections

Let `σ` be a nondegenerate two-form on a closed manifold `M` of positive dimension, and `P → M` a
principal `Circle`-bundle with a connection form `α` whose curvature is `-2π σ`. This file shows
that for every nonzero integer `k`, every smooth section of the complex line bundle
`PowerBundle P k` has a zero (`SymplecticGeometry.zeroSet_nonempty`). The zero sets of such
sections are the candidate hypersurfaces of Donaldson's theorem, and this guarantees that they
are not empty.

The argument avoids cup products. A smooth section with no zero makes `k F_α` exact
(`SymplecticGeometry.smul_curvature_mem_exactForms_of_ne_zero`, through the unit section
`s / ‖s‖` and the one-form of `powerConnection α k` in it). Here `k F_α = -2πk σ`, so `σ` would be
exact, which a nondegenerate two-form on a closed manifold of positive dimension is not
(`TauCeti.SmoothTwoForm.IsNondegenerate.notMem_exactForms`).

## Main results

* `SymplecticGeometry.zeroSet_nonempty`: every smooth section of `PowerBundle P k`, `k ≠ 0`,
  vanishes somewhere.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.PrincipalBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]

/-- **Sections of the powers of a prequantum bundle have zeros.** Let `M` be a nonempty compact
Hausdorff boundaryless manifold modelled on a space of dimension `2 * n` with `n ≠ 0`, `σ` a
fiberwise nondegenerate two-form on `M`, and `α` a connection form on a principal `Circle`-bundle
`P → M` with curvature `-2π σ`. Then for every nonzero integer `k`, every smooth section of
`PowerBundle P k` has a zero.

Both `n ≠ 0` and `k ≠ 0` are needed: on a manifold of dimension `0`, and for `k = 0`, the line
bundle `PowerBundle P k` is trivial and has a nowhere zero section. -/
theorem zeroSet_nonempty [CompactSpace M] [Nonempty M] [T2Space M] {n : ℕ}
    (hn : finrank ℝ E = 2 * n) (hn₀ : n ≠ 0)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ)
    {k : ℤ} (hk : k ≠ 0) {s : Π x, PowerBundle P k x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))) :
    {x | s x = 0}.Nonempty := by
  by_contra h
  have h0 : ∀ x, s x ≠ 0 := fun x hx ↦ h ⟨x, hx⟩
  have hex := smul_curvature_mem_exactForms_of_ne_zero α k hα hs h0
  rw [hασ, smul_smul, Submodule.smul_mem_iff _ (by simp [hk, Real.pi_ne_zero])] at hex
  exact hσ.notMem_exactForms hn hn₀ hex

end SymplecticGeometry

end
