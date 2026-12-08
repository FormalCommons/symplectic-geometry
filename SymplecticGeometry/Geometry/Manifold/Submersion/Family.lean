/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Stability of surjective differentials in `C¹` families

For a target manifold modelled on a finite-dimensional space over a complete field, surjectivity
of the differential in the source direction persists near a point where a family of maps is
jointly `C¹` (`ContMDiffAt.eventually_surjective_mfderiv`). The source model space may be
infinite-dimensional, and the parameter ranges over a manifold.

In tangent coordinates the differentials form a map into a space of continuous linear maps that
is continuous at the point (Tau Ceti's `ContMDiffAt.mfderiv_right`), they differ from the
differentials by linear equivalences, and surjectivity onto a finite-dimensional space is an
open condition (Tau Ceti's `TauCeti.isOpen_setOf_surjective`). The proof adapts Tau Ceti's
`ContMDiffAt.eventually_injective_mfderiv` from injective to surjective differentials.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {F : P → M → N} {t₀ : P} {x : M} {n : ℕ∞ω}

/-- For a target with finite-dimensional model space, surjectivity of the differential in the
source direction persists near a point where the family is jointly `Cⁿ`, with `1 ≤ n`. -/
theorem ContMDiffAt.eventually_surjective_mfderiv
    (hF : ContMDiffAt (IP.prod I) J n (uncurry F) (t₀, x)) (hn : 1 ≤ n)
    (hsurj : Surjective (mfderiv I J (F t₀) x)) :
    ∀ᶠ p : P × M in 𝓝 (t₀, x), Surjective (mfderiv I J (F p.1) p.2) := by
  let A := inTangentCoordinates I J (fun p : P × M ↦ p.2) (uncurry F)
    (fun p ↦ mfderiv I J (F p.1) p.2) (t₀, x)
  have hA : ContinuousAt A (t₀, x) :=
    (hF.mfderiv_right (m := 0) (by simpa using hn)).continuousAt
  have hcoord (p : P × M)
      (hx : p.2 ∈ (trivializationAt E (TangentSpace I) x).baseSet)
      (hy : F p.1 p.2 ∈ (trivializationAt E' (TangentSpace J) (F t₀ x)).baseSet) :
      Surjective (A p) ↔ Surjective (mfderiv I J (F p.1) p.2) := by
    dsimp only [A, inTangentCoordinates, uncurry]
    rw [ContinuousLinearMap.inCoordinates_eq hx hy]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_surjective, EquivLike.surjective_comp]
  have hA0 : Surjective (A (t₀, x)) :=
    (hcoord (t₀, x) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
      (FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace J) (F t₀ x))).mpr hsurj
  have hAn := hA.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hA0)
  have hxn := (continuousAt_snd (p := (t₀, x))).preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))
  have hyn := hF.continuousAt.preimage_mem_nhds
    ((trivializationAt E' (TangentSpace J) (F t₀ x)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace J) (F t₀ x)))
  filter_upwards [hAn, hxn, hyn] with p hp hx hy
  exact (hcoord p hx hy).mp hp

end
