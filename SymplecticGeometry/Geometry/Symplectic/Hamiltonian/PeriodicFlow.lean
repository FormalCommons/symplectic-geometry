/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# Periodic time-dependent Hamiltonian flows on a vector space

Two facts about a `1`-periodic, time-dependent Hamiltonian `H` on a finite-dimensional real
symplectic vector space, used to apply Tau Ceti's results on its evolution
`TauCeti.SymplecticForm.timeDependentHamiltonianFlow`.

* If `H` is jointly `C²` and every `H t` vanishes outside one compact set, its suspended vector
  field is globally Lipschitz, so the evolution is defined. As for the private
  `exists_lipschitzWith_bump_smul` of Tau Ceti's
  `TauCeti/Geometry/Symplectic/Annulus/PlaneIsotopy.lean`, the proof applies
  `Function.Periodic.exists_lipschitzWith_of_isCompact` to one period of the support.
* Along a `1`-periodic orbit `x`, the return map of the linearized equation fixes no nonzero
  vector if and only if `x 0` is a nondegenerate fixed point of the time-one map. One direction
  is Tau Ceti's `TauCeti.SymplecticForm.eq_zero_of_dysonSeriesLeft_apply_eq_self`; the proof of
  the other follows that of Tau Ceti's
  `TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse`.

## Main results

* `TauCeti.SymplecticForm.exists_lipschitzWith_timeDependentHamiltonianSuspension`: a jointly
  `C²`, `1`-periodic Hamiltonian that vanishes outside a compact set has a globally Lipschitz
  suspension.
* `TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff`: a
  `1`-periodic orbit starts at a nondegenerate fixed point of the time-one map if and only if the
  return map of its linearized equation fixes no nonzero vector.
-/

public section

open Function Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A compactly supported periodic Hamiltonian has a Lipschitz suspension.** If `H` is jointly
`C²`, `1`-periodic in time, and each `H t` vanishes outside a fixed compact set `K`, then the
suspended Hamiltonian vector field `(t, x) ↦ (1, X_{H_t}(x))` is globally Lipschitz. -/
theorem exists_lipschitzWith_timeDependentHamiltonianSuspension (omega : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hper : Periodic H 1) {K : Set V}
    (hK : IsCompact K) (hsupp : ∀ t, support (H t) ⊆ K) :
    ∃ L, LipschitzWith L (omega.timeDependentHamiltonianSuspension H) := by
  set f : ℝ × V → V := fun p ↦ omega.hamiltonianVectorField (H p.1) p.2
  have hf : ContDiff ℝ 1 f := omega.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hfper : Periodic f (1, 0) := fun p ↦ by
    simp only [f, Prod.fst_add, Prod.snd_add, add_zero, hper p.1]
  have hfK : tsupport f ⊆ univ ×ˢ K :=
    (omega.tsupport_hamiltonianVectorField_uncurry_subset H).trans <|
      closure_minimal (fun p hp ↦ ⟨mem_univ _, hsupp p.1 hp⟩) (isClosed_univ.prod hK.isClosed)
  obtain ⟨L, hL⟩ := hfper.exists_lipschitzWith_of_isCompact hf (isCompact_Icc.prod hK)
    fun p hp ↦ ⟨-⌊p.1⌋, by convert fst_add_neg_floor_mem p using 1; simp,
      by simpa using (hfK hp).2⟩
  rw [timeDependentHamiltonianSuspension_eq]
  exact ⟨L, lipschitzWith_timeDependentSuspension hL⟩

/-- **Nondegenerate periodic orbits.** Let `x` be a `1`-periodic orbit of a jointly `C²`
time-dependent Hamiltonian `H` whose suspended vector field is globally Lipschitz. Then `x 0` is a
nondegenerate fixed point of the time-one map if and only if the return map `Ψ(1)` of the
linearized equation `ζ' = dX_{H_t}(x t) ζ` fixes no nonzero vector: `Ψ(1)` is the derivative of
the time-one map at `x 0` (`fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft`). -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff (omega : SymplecticForm V)
    {H : ℝ → V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (omega.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V} (hxp : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (omega.hamiltonianVectorField (H t) (x t)) t) :
    IsNondegenerateFixedPt 𝓘(ℝ, V) (omega.timeDependentHamiltonianFlow H hX 0 1) (x 0) ↔
      ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (omega.hamiltonianVectorField (H t)) (x t)) 1 v =
        v → v = 0 := by
  refine ⟨fun hnd v hv ↦ omega.eq_zero_of_dysonSeriesLeft_apply_eq_self hX hH hx hnd hv,
    fun hnd ↦ ?_⟩
  have hd := omega.differentiable_timeDependentHamiltonianFlow hX hH 0 1 (x 0)
  refine isNondegenerateFixedPt_iff.2 ⟨?_, hd.mdifferentiableAt, fun v hv ↦ hnd v ?_⟩
  · -- The orbit returns to `x 0` at time one.
    rw [IsFixedPt, ← omega.eq_timeDependentHamiltonianFlow _ hX hx 0 1, ← zero_add (1 : ℝ),
      hxp 0]
  · rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv,
      omega.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hX hH hx 0 1] at hv
    simp only [zero_add, sub_zero] at hv
    exact hv

end TauCeti.SymplecticForm

end
