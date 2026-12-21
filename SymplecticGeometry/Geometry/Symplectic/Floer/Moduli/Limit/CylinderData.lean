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
  real `a`, the structures at `p` read at `z + (a, b)`, for any real `b`, and the Hamiltonians
  at `p` read at `z + (a, k)`, for any integer `k`, are those at any `p'` with
  `φ p' = simplexFlow n a (φ p)` read at `z`. Both follow from the link with flow lines, applied
  to the flow line through `φ p`, and the second also from the periodicity of `σ.H` in time.
* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ`,
  `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt`: if the parameter
  space is a normed space and `φ` is `Cᵏ` (`Cᵏ⁺¹` for the Hamiltonians, on an open set `U`), the
  structures and the Hamiltonian vector fields, read in the charts of `M`, are `Cᵏ` jointly in
  `(p, z) ∈ U × ℝ²` and the point of the chart. For `k = 2` these, with Tau Ceti's
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero` for the `ds` part, are
  the regularity hypotheses of the parametric compactness theorem on `U × ℝ²`. The flow is smooth
  on `ℝ` times the simplex (`Floer.contDiffOn_simplexFlow`), so the data are the smooth extensions
  of `σ.J` and `σ.H` composed with a smooth map into the simplex, as in
  `Floer.JHSimplex.exists_pos_forall_le_energy`; the vector fields then follow from Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`.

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

/-- **Translation rule for the structures.** For reals `a` and `b`, the structure at `p` read at
`z + (a, b)` is the structure at any `p'` with `φ p' = simplexFlow n a (φ p)` read at `z`. -/
theorem cylinderJ_add (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p p' : P} {a : ℝ}
    (h : (φ p' : Fin n → ℝ) = simplexFlow n a (φ p)) (b : ℝ) (z : ℝ × ℝ) :
    σ.cylinderJ (I := I) φ p (z + (a, b)) = σ.cylinderJ φ p' z := by
  rw [cylinderJ_eq_of_eq σ φ (h.trans (SimplexFlowLine.through_apply _ (φ p).property a).symm),
    cylinderJ_def]
  simp only [Prod.fst_add, add_comm]

/-- **Translation rule for the Hamiltonians.** For a real `a` and an integer `k`, the Hamiltonian
at `p` read at `z + (a, k)` is the Hamiltonian at any `p'` with `φ p' = simplexFlow n a (φ p)` read
at `z`, since `σ.H` has period `1` in time. -/
theorem cylinderKt_add (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p p' : P} {a : ℝ}
    (h : (φ p' : Fin n → ℝ) = simplexFlow n a (φ p)) (k : ℤ) (z : ℝ × ℝ) :
    σ.cylinderKt φ p (z + (a, (k : ℝ))) = σ.cylinderKt φ p' z := by
  rw [cylinderKt_eq_of_eq σ φ (h.trans (SimplexFlowLine.through_apply _ (φ p).property a).symm),
    cylinderKt_def]
  funext y
  simp only [flowLineHamiltonian_apply, Prod.fst_add, Prod.snd_add, add_comm a]
  rw [← mul_one (k : ℝ), Function.Periodic.int_mul (σ.periodic _) k z.2]

/-! ### Joint regularity over open sets of parameters -/

section Regularity

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If `φ` is `Cᵏ` on `U`, so is `(p, (s, t)) ↦ simplexFlow n s (φ p)` on `U × ℝ²`. -/
private theorem contDiffOn_simplexFlow_snd_fst {φ : P → orderPolytope (Fin n)} {U : Set P}
    {k : ℕ∞} (hφ : ContDiffOn ℝ k (fun p ↦ (φ p : Fin n → ℝ)) U) :
    ContDiffOn ℝ k (fun q : P × (ℝ × ℝ) ↦ simplexFlow n q.2.1 (φ q.1)) (U ×ˢ univ) :=
  contDiffOn_simplexFlow_comp contDiff_snd.fst.contDiffOn
    (hφ.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1)
    fun q _ ↦ (φ q.1).property

/-- **Joint regularity of the structures along the shifted cylinders.** If `φ` is `Cᵏ` on a set
`U` of parameters, then the structures `σ.cylinderJ φ`, as one family over the parameters
`(p, z) ∈ U × ℝ²` and read in the chart at any `α`, are `Cᵏ` on
`(U × ℝ²) × (extChartAt I α).target`. With `k = 2` this is the regularity of the structures that
the parametric compactness theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric` asks for. -/
theorem contDiffOn_almostComplexInChartAt_uncurry_cylinderJ (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U : Set P} {k : ℕ∞}
    (hφ : ContDiffOn ℝ k (fun p ↦ (φ p : Fin n → ℝ)) U) (α : M) :
    ContDiffOn ℝ k (Floer.almostComplexInChartAt I α (uncurry (σ.cylinderJ φ)))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  have hJ : uncurry (σ.cylinderJ (I := I) φ) =
      fun q ↦ (J' (simplexFlow n q.2.1 (φ q.1))).almostComplexStructureAt :=
    funext fun q ↦ by rw [uncurry_apply_pair, cylinderJ_apply, ← hJ'σ]
  rw [hJ]
  exact (((hJ' α).of_le (by exact_mod_cast le_top)).comp
    ((contDiffOn_simplexFlow_snd_fst hφ).prodMap contDiffOn_id)
    fun q hq ↦ ⟨simplexFlow_mem_orderPolytope _ (φ q.1.1).property, hq.2⟩).congr
    fun q _ ↦ Floer.almostComplexInChartAt_comp (J := fun y ↦ (J' y).almostComplexStructureAt)
      (fun q : P × (ℝ × ℝ) ↦ simplexFlow n q.2.1 (φ q.1)) q

/-- **Joint regularity of the Hamiltonian vector fields along the shifted cylinders.** Let `ω` be
nondegenerate. If `φ` is `Cᵏ⁺¹` on an open set `U` of parameters, then the Hamiltonian vector
fields of the Hamiltonians `σ.cylinderKt φ`, as one family over the parameters `(p, z) ∈ U × ℝ²`
and read in the chart at any `α`, are `Cᵏ` on `(U × ℝ²) × (extChartAt I α).target`. With `k = 2`
this is the regularity of the `dt` part of the perturbation that the parametric compactness
theorem of `SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric` asks for; for its
`ds` part, which is `0`, that regularity is Tau Ceti's
`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt (hω : ω.IsNondegenerate)
    (σ : JHSimplex ω n) {φ : P → orderPolytope (Fin n)} {U : Set P} (hU : IsOpen U) {k : ℕ∞}
    (hφ : ContDiffOn ℝ (k + 1) (fun p ↦ (φ p : Fin n → ℝ)) U) (α : M) :
    ContDiffOn ℝ k (ω.hamiltonianVectorFieldInChartAt α (uncurry (σ.cylinderKt φ)))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) := by
  obtain ⟨H', hH'σ, hH'⟩ := σ.exists_contMDiffOn_H
  refine hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun q hq x ↦ ?_) α
  have hK : uncurry (uncurry (σ.cylinderKt φ)) =
      fun r : (P × (ℝ × ℝ)) × M ↦ -H' (simplexFlow n r.1.2.1 (φ r.1.1)) r.1.2.2 r.2 :=
    funext fun r ↦ by rw [uncurry_apply_pair, uncurry_apply_pair, cylinderKt_apply, ← hH'σ]
  have hF : ContMDiffOn (𝓘(ℝ, P × (ℝ × ℝ)).prod I) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) (k + 1)
      (fun r : (P × (ℝ × ℝ)) × M ↦ ((simplexFlow n r.1.2.1 (φ r.1.1), r.1.2.2), r.2))
      ((U ×ˢ univ) ×ˢ univ) :=
    ((((contDiffOn_simplexFlow_snd_fst (k := k + 1) (by exact_mod_cast hφ)).prodMk
      contDiff_snd.snd.contDiffOn).contMDiffOn.comp contMDiff_fst.contMDiffOn
      fun _ (hr : _ ∈ (U ×ˢ univ) ×ˢ univ) ↦ hr.1).prodMk contMDiff_snd.contMDiffOn)
  rw [hK]
  exact (((hH'.of_le (by exact_mod_cast le_top)).comp hF fun r _ ↦
    ⟨⟨simplexFlow_mem_orderPolytope _ (φ r.1.1).property, mem_univ _⟩, mem_univ _⟩).neg
    ).contMDiffAt (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)

end Regularity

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
