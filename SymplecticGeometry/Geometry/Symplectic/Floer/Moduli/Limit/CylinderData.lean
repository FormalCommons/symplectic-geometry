/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import Mathlib.Algebra.Ring.Periodic
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation

/-!
# The Floer data along the shifted cylinders of a trajectory

Let `σ` be a family of Floer data over the `n`-simplex and `φ : P → orderPolytope (Fin n)` a map
from a type of parameters to the simplex. For a parameter `p` and a domain point `z = (s, t)`,
this file names the Floer data read along the flow line of `simplexFlowField n` through `φ p`:

* the almost complex structure `σ.cylinderJ φ p z`, which is `σ.J` at `simplexFlow n s (φ p)`;
* the Hamiltonian `σ.cylinderKt φ p z = -σ.H (simplexFlow n s (φ p)) t`, which is the
  Hamiltonian `σ.flowLineHamiltonian` along that flow line; the `ds` component of the
  perturbation is `0`.

They have the shape of the families `J`, `Ks`, `Kt` of the parametric compactness theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`), with `Ks = 0`. Over
a parametrization `φ` of the simplex that is smooth on an open set, such as the one of
`SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope` made into a map to the subtype,
one family of parameters then carries the data of every cylinder of every trajectory, shifted in
`s` in any way. This file proves the identities that link the family with the trajectories.

## Main definitions

* `Floer.JHSimplex.cylinderJ σ φ` and `Floer.JHSimplex.cylinderKt σ φ`: the data above.

## Main results

* `Floer.JHSimplex.cylinderJ_eq_of_eq`, `Floer.JHSimplex.cylinderKt_eq_of_eq`: if `φ p` is the
  point `ℓ c` of a flow line `ℓ`, the data at `p` read at `(s, t)` are those along `ℓ` at
  `(c + s, t)`.
* `Floer.Trajectory.isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt`: if `φ r` is the
  point at time `c` of the flow line of the cylinder `i` of a trajectory, then the shifted map
  `(s, t) ↦ x.cylinderMap i (c + s, t)` solves the Floer equation for the data at `r`, written as
  complex linearity of its perturbed derivative, as the parametric compactness theorem takes it.
  It follows from `Floer.Trajectory.floerOperator_cylinderMap` and Tau Ceti's
  `TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`; the proof adapts that of Tau Ceti's
  `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`, with the data
  translated together with the map instead of being invariant under the translation.
* `Floer.JHSimplex.cylinderJ_add`, `Floer.JHSimplex.cylinderKt_add`: the translation rule. For a
  real `a` and an integer `k`, the data at `p` read at `z + (a, k)` are the data at any `p'` with
  `φ p' = simplexFlow n a (φ p)` read at `z`, by `simplexFlow_simplexFlow` and the periodicity of
  `σ.H` in time.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Function Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {P : Type*}

namespace JHSimplex

/-- **The almost complex structures along the shifted cylinders.** For a family `σ` of Floer data
over the simplex and a map `φ` from parameters to the simplex, the structure at the parameter `p`
and the domain point `z = (s, t)` is `σ.J` at the point at time `s` of the flow line through `φ p`
(`cylinderJ_apply`), as a family over `M` of structures on its tangent spaces. -/
noncomputable def cylinderJ (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) :
    P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
  fun p z ↦
    (σ.J ((SimplexFlowLine.through (φ p) (φ p).property).curve z.1)).almostComplexStructureAt

/-- **The Hamiltonians along the shifted cylinders.** For a family `σ` of Floer data over the
simplex and a map `φ` from parameters to the simplex, the `dt` component of the perturbation at the
parameter `p` is the Hamiltonian along the flow line through `φ p`: its value at `z = (s, t)` is
`-σ.H` at the point at time `s` of that flow line and the time `t` (`cylinderKt_apply`). -/
noncomputable def cylinderKt (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) :
    P → ℝ × ℝ → M → ℝ :=
  fun p ↦ σ.flowLineHamiltonian (SimplexFlowLine.through (φ p) (φ p).property)

theorem cylinderJ_def (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) :
    σ.cylinderJ (I := I) φ = fun p z ↦
      (σ.J ((SimplexFlowLine.through (φ p) (φ p).property).curve z.1)).almostComplexStructureAt :=
  (rfl)

theorem cylinderKt_def (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) :
    σ.cylinderKt φ = fun p ↦ σ.flowLineHamiltonian (SimplexFlowLine.through (φ p) (φ p).property) :=
  (rfl)

theorem cylinderJ_apply (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) (p : P)
    (z : ℝ × ℝ) : σ.cylinderJ (I := I) φ p z =
      (σ.J ⟨simplexFlow n z.1 (φ p), simplexFlow_mem_orderPolytope z.1 (φ p).property⟩
        ).almostComplexStructureAt := by
  simp only [cylinderJ_def, SimplexFlowLine.curve_apply, SimplexFlowLine.through_apply]

theorem cylinderKt_apply (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) (p : P)
    (z : ℝ × ℝ) (y : M) : σ.cylinderKt φ p z y =
      -σ.H ⟨simplexFlow n z.1 (φ p), simplexFlow_mem_orderPolytope z.1 (φ p).property⟩ z.2 y := by
  simp only [cylinderKt_def, flowLineHamiltonian_apply, SimplexFlowLine.curve_apply,
    SimplexFlowLine.through_apply]

/-! ### The link with flow lines -/

/-- If `φ p` is the point at time `c` of a flow line `ℓ`, the structure at `p` read at `(s, t)` is
`σ.J` at the point at time `c + s` of `ℓ`. -/
theorem cylinderJ_eq_of_eq (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p : P}
    {ℓ : SimplexFlowLine n} {c : ℝ} (h : (φ p : Fin n → ℝ) = ℓ c) (z : ℝ × ℝ) :
    σ.cylinderJ (I := I) φ p z = (σ.J (ℓ.curve (c + z.1))).almostComplexStructureAt := by
  rw [cylinderJ_def]
  simp only [SimplexFlowLine.through_eq_vadd _ h, SimplexFlowLine.curve_vadd, add_comm z.1 c]

/-- If `φ p` is the point at time `c` of a flow line `ℓ`, the Hamiltonian at `p` read at `(s, t)`
is the Hamiltonian along `ℓ` at `(c + s, t)`. -/
theorem cylinderKt_eq_of_eq (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p : P}
    {ℓ : SimplexFlowLine n} {c : ℝ} (h : (φ p : Fin n → ℝ) = ℓ c) (z : ℝ × ℝ) :
    σ.cylinderKt φ p z = σ.flowLineHamiltonian ℓ (c + z.1, z.2) := by
  rw [cylinderKt_def]
  simp only [SimplexFlowLine.through_eq_vadd _ h, flowLineHamiltonian_vadd, add_comm z.1 c]

/-! ### The translation rule -/

/-- **Translation rule for the structures.** For a real `a` and an integer `k`, the structure at
`p` read at `z + (a, k)` is the structure at any `p'` with `φ p' = simplexFlow n a (φ p)` read at
`z`. -/
theorem cylinderJ_add (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p p' : P} {a : ℝ}
    (h : (φ p' : Fin n → ℝ) = simplexFlow n a (φ p)) (k : ℤ) (z : ℝ × ℝ) :
    σ.cylinderJ (I := I) φ p (z + (a, (k : ℝ))) = σ.cylinderJ φ p' z := by
  have hx : (⟨simplexFlow n (z + (a, (k : ℝ))).1 (φ p),
      simplexFlow_mem_orderPolytope _ (φ p).property⟩ : orderPolytope (Fin n)) =
        ⟨simplexFlow n z.1 (φ p'), simplexFlow_mem_orderPolytope _ (φ p').property⟩ :=
    Subtype.ext <| by
      dsimp only
      rw [h, simplexFlow_simplexFlow _ _ (φ p).property, Prod.fst_add]
  rw [cylinderJ_apply, cylinderJ_apply, hx]

/-- **Translation rule for the Hamiltonians.** For a real `a` and an integer `k`, the Hamiltonian
at `p` read at `z + (a, k)` is the Hamiltonian at any `p'` with `φ p' = simplexFlow n a (φ p)` read
at `z`, since `σ.H` has period `1` in time. -/
theorem cylinderKt_add (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p p' : P} {a : ℝ}
    (h : (φ p' : Fin n → ℝ) = simplexFlow n a (φ p)) (k : ℤ) (z : ℝ × ℝ) :
    σ.cylinderKt φ p (z + (a, (k : ℝ))) = σ.cylinderKt φ p' z := by
  funext y
  have hx : (⟨simplexFlow n (z + (a, (k : ℝ))).1 (φ p),
      simplexFlow_mem_orderPolytope _ (φ p).property⟩ : orderPolytope (Fin n)) =
        ⟨simplexFlow n z.1 (φ p'), simplexFlow_mem_orderPolytope _ (φ p').property⟩ :=
    Subtype.ext <| by
      dsimp only
      rw [h, simplexFlow_simplexFlow _ _ (φ p).property, Prod.fst_add]
  have ht : (z + (a, (k : ℝ))).2 = z.2 + k * 1 := by rw [Prod.snd_add, mul_one]
  rw [cylinderKt_apply, cylinderKt_apply, hx, ht, Function.Periodic.int_mul (σ.periodic _) k z.2]

end JHSimplex

namespace Trajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-- **The shifted cylinders of a trajectory solve the Floer equation for the data of the
family.** If `φ r` is the point at time `c` of the flow line of the cylinder `i` of a trajectory
`x`, then the shifted map `(s, t) ↦ x.cylinderMap i (c + s, t)` solves at every point the Floer
equation for the structures `σ.cylinderJ φ r` and the perturbation `σ.cylinderKt φ r dt`, written
as complex linearity of its perturbed derivative. -/
theorem isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt (φ : P → orderPolytope (Fin n))
    {r : P} (i : Fin (x.domain.length + 1)) {c : ℝ} (h : (φ r : Fin n → ℝ) = x.flowLine i c)
    (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (σ.cylinderJ φ r z (x.cylinderMap i (c + z.1, z.2)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ r)
        (fun w ↦ x.cylinderMap i (c + w.1, w.2)) z).toLinearMap := by
  have hshift (w : ℝ × ℝ) : (c + w.1, w.2) = w + (c, 0) := by
    rw [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, add_comm]
    exact ⟨rfl, rfl⟩
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) (z + (c, 0)) :=
    ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt
  have hF := (ω.floerOperator_toEndomorphism_eq_zero_iff
    (fun w ↦ σ.J ((x.flowLine i).curve w.1)) _ _ hu).1
    (x.floerOperator_cylinderMap i (z + (c, 0)))
  have hK : σ.cylinderKt φ r = fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (w + (c, 0)) :=
    funext fun w ↦ by rw [JHSimplex.cylinderKt_eq_of_eq σ φ h, hshift]
  have hu' : (fun w ↦ x.cylinderMap i (c + w.1, w.2)) = fun w ↦ x.cylinderMap i (w + (c, 0)) :=
    funext fun w ↦ by rw [hshift]
  have e := ω.perturbedMFDeriv_comp_add_right (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
    (x.cylinderMap i) (c, 0) z
  beta_reduce at e
  rw [JHSimplex.cylinderJ_eq_of_eq σ φ h, hK, hu', e, hshift z]
  have hc : (z + (c, 0)).1 = c + z.1 := by rw [Prod.fst_add, add_comm]
  rwa [hc] at hF

end Trajectory

end SymplecticGeometry.Floer

end
