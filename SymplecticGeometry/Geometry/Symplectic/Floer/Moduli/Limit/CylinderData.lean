/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import Mathlib.Algebra.Ring.Periodic
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds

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
`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`,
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
  It follows from `Floer.Trajectory.isComplexLinearMap_perturbedMFDeriv_cylinderMap` and Tau Ceti's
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
  space is a normed space and `φ` is `Cᵏ` on a set `U`, the structures and the Hamiltonian vector
  fields, read in the charts of `M`, are `Cᵏ` jointly in `(p, z) ∈ U × ℝ²` and the point of the
  chart. For `k = 2` these, with Tau Ceti's
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero` for the `ds` part, are
  the regularity hypotheses of the parametric compactness theorem on `U × ℝ²`. The flow is smooth
  on `ℝ` times the simplex (`Floer.contDiffOn_simplexFlow`), so the data are the smooth extensions
  of `σ.J` and `σ.H` composed with a `Cᵏ` map into the simplex, as in
  `Floer.JHSimplex.exists_pos_forall_le_energy`. The structures then follow from
  `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`, and the vector fields
  from `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn`,
  applied to the extended Hamiltonians (`Floer.JHSimplex.contMDiffOn_extend_H`) through
  `contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate` (`SymplecticGeometry.Geometry.Symplectic.Floer.Chart`).
  The extended Hamiltonians are smooth, and only the map into the simplex is `Cᵏ`, so `φ` need
  not be `Cᵏ⁺¹`.
* `Floer.JHSimplex.tames_symplecticFormAt_cylinderJ`,
  `Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ`,
  `Floer.JHSimplex.exists_forall_norm_mvfderiv_hamiltonianVectorField_cylinderKt_le`: on a compact
  `M`, the structures are tamed by `ω`, and for a `C¹` map `e : M → F` there are constants `c > 0`
  and `B ≥ 0`, the same for every parameter and every domain point, with
  `c ‖d e v‖² ≤ ω(v, J v)` and `‖d e (X_K)‖ ≤ B`: the tameness and bounds that the parametric
  compactness theorem asks for. They hold because every structure and Hamiltonian is one of `σ`
  over the compact simplex (`Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le`,
  `Floer.JHSimplex.exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le`, in
  `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds`).
* `Floer.JHSimplex.exists_isUniformFloerData_cylinderJ_cylinderKt`: the last two items together,
  as the structure `TauCeti.SmoothTwoForm.IsNondegenerate.IsUniformFloerData` for the data `0`,
  `σ.cylinderKt φ` and `σ.cylinderJ φ` on `U × ℝ²`, over every window of parameters in `U` and
  of domain points, with one pair of constants for all windows.
* `Floer.JHSimplex.exists_isUniformFloerData_cylinderJ_cylinderKt_closedBall` and
  `Floer.JHSimplex.exists_pos_subset_ball_isUniformFloerData_cylinderJ_cylinderKt_closedBall`:
  for a set `C ⊆ U`, the same data over the window `C × closedBall 0 S`, for a given radius `S`,
  or for a radius `S > 0` whose open ball holds a given finite set `Z`.
* `Floer.Trajectory.continuous_floerEnergyDensity_cylinderKt_cylinderMap`: the energy densities of
  the shifted cylinders are continuous.
* `Floer.Trajectory.exists_mem_cylinderKt_eq`: if `φ` sends a set `C` onto the simplex, every
  shifted cylinder of a trajectory has a parameter `r ∈ C`, with `φ r` the starting point of its
  shifted flow line and its Hamiltonian the one at `r`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Function Metric Set TauCeti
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

/-- The Hamiltonians along the shifted cylinders have period `1` in `t`. -/
theorem cylinderKt_add_one (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) (p : P)
    (s t : ℝ) : σ.cylinderKt φ p (s, t + 1) = σ.cylinderKt φ p (s, t) := by
  rw [cylinderKt_def]
  exact σ.flowLineHamiltonian_add_one _ s t

/-! ### Joint regularity over sets of parameters -/

section Regularity

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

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
  convert σ.contDiffOn_almostComplexInChartAt_J_comp
    (g := fun q : P × (ℝ × ℝ) ↦
      ⟨simplexFlow n q.2.1 (φ q.1), simplexFlow_mem_orderPolytope _ (φ q.1).property⟩)
    (contDiffOn_simplexFlow_comp contDiff_snd.fst.contDiffOn
      (hφ.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1)
      fun q _ ↦ (φ q.1).property) α using 3 with q
  rw [uncurry_apply_pair, cylinderJ_apply]

/-- **Joint regularity of the Hamiltonian vector fields along the shifted cylinders.** If `φ` is
`Cᵏ` on a set `U` of parameters, then the Hamiltonian vector fields of the Hamiltonians
`σ.cylinderKt φ`, as one family over the parameters `(p, z) ∈ U × ℝ²` and read in the chart at
any `α`, are `Cᵏ` on `(U × ℝ²) × (extChartAt I α).target`. With `k = 2` this is the regularity of
the `dt` part of the perturbation that the parametric compactness theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric` asks for; for its `ds` part,
which is `0`, that regularity is Tau Ceti's
`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U : Set P} {k : ℕ∞}
    (hφ : ContDiffOn ℝ k (fun p ↦ (φ p : Fin n → ℝ)) U) (α : M) :
    ContDiffOn ℝ k (ω.hamiltonianVectorFieldInChartAt α (uncurry (σ.cylinderKt φ)))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) := by
  have hg : ContDiffOn ℝ k (fun q : P × (ℝ × ℝ) ↦ simplexFlow n q.2.1 (φ q.1)) (U ×ˢ univ) :=
    contDiffOn_simplexFlow_comp contDiff_snd.fst.contDiffOn
      (hφ.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1)
      fun q _ ↦ (φ q.1).property
  -- The Hamiltonians, extended by `0` off the simplex, as one family over the simplex and time.
  set K : (Fin n → ℝ) × ℝ → M → ℝ := fun b y ↦ -Function.extend Subtype.val σ.H 0 b.1 b.2 y
    with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) (uncurry K)
      ((orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (k := (⊤ : ℕ∞) + 1) (by exact_mod_cast le_top)
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
      fun _ (hr : _ ∈ (orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) ↦ hr.1.1).neg
  have hKt : uncurry (σ.cylinderKt φ) = fun q ↦ K (simplexFlow n q.2.1 (φ q.1), q.2.2) :=
    funext fun q ↦ funext fun y ↦ by
      rw [uncurry_apply_pair, cylinderKt_apply, hK_def]
      dsimp only
      rw [Subtype.val_injective.extend_apply σ.H 0
        ⟨_, simplexFlow_mem_orderPolytope q.2.1 (φ q.1).property⟩]
  rw [hKt]
  exact SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn
    ((σ.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn hK α).of_le
      (by exact_mod_cast le_top)) (hg.prodMk contDiff_snd.snd.contDiffOn)
    (fun _ hq ↦ hq.1) fun q hq ↦
      ⟨⟨simplexFlow_mem_orderPolytope _ (φ q.1.1).property, mem_univ _⟩, hq.2⟩

end Regularity

/-! ### Tameness and uniform constants -/

/-- The structures along the shifted cylinders are tamed, at every point `x` of `M`, by the linear
symplectic form of `ω` at `x`, for every parameter `p` and domain point `z`; here `ω` is
nondegenerate by `JHSimplex.isNondegenerate`. -/
theorem tames_symplecticFormAt_cylinderJ (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) (p : P) (z : ℝ × ℝ) (x : M) :
    (σ.isNondegenerate.symplecticFormAt x).Tames (σ.cylinderJ φ p z x) := by
  rw [cylinderJ_apply]
  exact σ.tames_symplecticFormAt_J _ x

/-- The energy density of a map `u` that solves the Floer equation at `z` for the structure
`σ.cylinderJ φ p z`, with any perturbation, is nonnegative at `z`. -/
theorem floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) {p : P} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (σ.cylinderJ φ p z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z :=
  SmoothTwoForm.floerEnergyDensity_nonneg σ.isNondegenerate
    (σ.tames_symplecticFormAt_cylinderJ φ p z (u z)) h

/-- For a `C¹` map `u`, the energy density of `u` with the perturbation `σ.cylinderKt φ p dt` is
continuous. -/
theorem continuous_floerEnergyDensity_cylinderKt (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) (p : P) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p) u) := by
  rw [cylinderKt_def]
  exact σ.isNondegenerate.continuous_floerEnergyDensity_zero_left
    ((σ.contMDiff_flowLineHamiltonian _).of_le (by simp)) hu

/-- **Uniform tameness along the shifted cylinders.** On a compact manifold `M`, for a `C¹` map
`e : M → F` into a normed space, there is `c > 0` with `c ‖d e v‖² ≤ ω(v, J v)` for the structure
`J = σ.cylinderJ φ p z x` at every parameter `p`, every domain point `z` and every tangent vector
`v` at every point `x` of `M`. This is the hypothesis on the structures of the parametric
compactness theorem of `SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ [CompactSpace M]
    (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ (p : P) (z : ℝ × ℝ) (x : M) (v : TangentSpace I x),
      c * ‖mvfderiv I e x v‖ ^ 2 ≤
        σ.isNondegenerate.symplecticFormAt x v (σ.cylinderJ φ p z x v) := by
  obtain ⟨c, hc, h⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le he
  exact ⟨c, hc, fun p z x v ↦ by rw [cylinderJ_apply]; exact h _ x v⟩

/-- **Uniform bound on the Hamiltonian vector fields along the shifted cylinders.** On a compact
manifold `M` and a `C¹` map `e : M → F` into a normed space, there is `B ≥ 0` such that the
pushforward by `e` of the Hamiltonian vector field of `σ.cylinderKt φ p z` has norm at most `B` at
every point of `M`, for every parameter `p` and domain point `z`. With
Tau Ceti's `TauCeti.SmoothTwoForm.norm_mvfderiv_hamiltonianVectorField_zero_le_zero` for the `ds`
part `0`, these are the bounds on the perturbation of the parametric compactness theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_cylinderKt_le [CompactSpace M]
    (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ B, 0 ≤ B ∧ ∀ (p : P) (z : ℝ × ℝ) (x : M),
      ‖mvfderiv I e x (ω.hamiltonianVectorField (σ.cylinderKt φ p z) x)‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := σ.exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le he
  refine ⟨B, hB, fun p z x ↦ ?_⟩
  have hK : σ.cylinderKt φ p z = -σ.H _ z.2 := funext (σ.cylinderKt_apply φ p z)
  rw [hK]
  exact h _ z.2 x

/-- **The data along the shifted cylinders are uniformly tame and bounded.** On a compact manifold
`M`, for a `C¹` map `e : M → F` into a normed space and a map `φ` that is `C²` on an open set
`U` of parameters, there are constants `c` and `B` such that the data `σ.cylinderJ φ`, `0`,
`σ.cylinderKt φ` satisfy `IsUniformFloerData` on `U × ℝ²` over the window `U × ℝ²`, and so,
by `IsUniformFloerData.mono`, over every smaller window. -/
theorem exists_isUniformFloerData_cylinderJ_cylinderKt [CompactSpace M] [NormedAddCommGroup P]
    [NormedSpace ℝ P] (σ : JHSimplex ω n) {φ : P → orderPolytope (Fin n)} {U : Set P}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c B, σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0)
      (σ.cylinderKt φ) (U ×ˢ univ) U univ c B := by
  obtain ⟨c, hc, hJc⟩ :=
    σ.exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ φ he
  obtain ⟨B, hB₀, hB⟩ := σ.exists_forall_norm_mvfderiv_hamiltonianVectorField_cylinderKt_le φ he
  exact ⟨c, B,
    { isOpen := hU.prod isOpen_univ
      prod_subset := subset_rfl
      contDiffOn_almostComplex := σ.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ hφ
      contDiffOn_hamiltonianVectorField_s α :=
        ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α
      contDiffOn_hamiltonianVectorField_t :=
        σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt hφ
      tames p _ z _ := σ.tames_symplecticFormAt_cylinderJ φ p z
      pos := hc
      mul_norm_sq_le p _ z _ := hJc p z
      norm_le_s _ _ _ _ x :=
        (ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x).trans hB₀
      norm_le_t p _ z _ := hB p z }⟩

/-- **The data along the shifted cylinders over a set of parameters and a closed ball.** On a
compact manifold `M`, for a `C¹` map `e : M → F` into a normed space, a map `φ` that is `C²` on
an open set `U` of parameters, a set `C ⊆ U` and a radius `S`, there are constants `c` and `B`
such that the data `σ.cylinderJ φ`, `0`, `σ.cylinderKt φ` satisfy `IsUniformFloerData` on
`U × ℝ²` over the window `C × closedBall 0 S`. -/
theorem exists_isUniformFloerData_cylinderJ_cylinderKt_closedBall [CompactSpace M]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (σ : JHSimplex ω n) {φ : P → orderPolytope (Fin n)}
    {U C : Set P} (hU : IsOpen U) (hCU : C ⊆ U)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (S : ℝ) :
    ∃ c B, σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0)
      (σ.cylinderKt φ) (U ×ˢ univ) C (closedBall 0 S) c B := by
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt hU hφ he
  exact ⟨c, B, hF.mono hCU (subset_univ _)⟩

/-- **The data along the shifted cylinders over a set of parameters and a ball about a finite
set.** On a compact manifold `M`, for a `C¹` map `e : M → F` into a normed space, a map `φ` that
is `C²` on an open set `U` of parameters, a set `C ⊆ U` and a finite set `Z` of `ℝ²`, there are a
radius `S > 0` with `Z ⊆ ball 0 S` and constants `c` and `B` such that the data `σ.cylinderJ φ`,
`0`, `σ.cylinderKt φ` satisfy `IsUniformFloerData` on `U × ℝ²` over the window
`C × closedBall 0 S`. The radius is positive even for `Z = ∅`, so the window is not empty when
`C` is not. -/
theorem exists_pos_subset_ball_isUniformFloerData_cylinderJ_cylinderKt_closedBall
    [CompactSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P] (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U C : Set P} (hU : IsOpen U) (hCU : C ⊆ U)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (Z : Finset (ℝ × ℝ)) :
    ∃ S c B, 0 < S ∧ (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧ σ.isNondegenerate.IsUniformFloerData e
      (σ.cylinderJ φ) (fun _ _ _ ↦ 0) (σ.cylinderKt φ) (U ×ˢ univ) C (closedBall 0 S) c B := by
  obtain ⟨S, hS, hZS⟩ := Z.finite_toSet.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt_closedBall hU hCU hφ he S
  exact ⟨S, c, B, hS, hZS, hF⟩

end JHSimplex

namespace Trajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)

/-- **The energy densities of the shifted cylinders are continuous.** For a cylinder `i` of a
trajectory `x`, a real `c` and any parameter `r`, the energy density of the shifted map
`(s, t) ↦ x.cylinderMap i (c + s, t)` with the perturbation `σ.cylinderKt φ r dt` is
continuous. -/
theorem continuous_floerEnergyDensity_cylinderKt_cylinderMap (φ : P → orderPolytope (Fin n))
    (r : P) (i : Fin (x.domain.length + 1)) (c : ℝ) :
    Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ r)
      (fun w ↦ x.cylinderMap i (c + w.1, w.2))) :=
  σ.continuous_floerEnergyDensity_cylinderKt φ r
    ((x.contMDiff_cylinderMap_comp_add i c).of_le (by simp))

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
  have hF := x.isComplexLinearMap_perturbedMFDeriv_cylinderMap i (z + (c, 0))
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

/-- **The parameter of a shifted cylinder.** If `φ` sends a set `C` of parameters onto the
simplex, then for a cylinder `i` of a trajectory `x` and a real `c` some `r ∈ C` has `φ r` equal
to the point at time `c` of the flow line of the cylinder, and the Hamiltonian at `r` read at
`(s, t)` is then that along this flow line at `(c + s, t)`. -/
theorem exists_mem_cylinderKt_eq {φ : P → orderPolytope (Fin n)} {C : Set P}
    (hφC : ∀ b : orderPolytope (Fin n), ∃ r ∈ C, φ r = b) (i : Fin (x.domain.length + 1))
    (c : ℝ) :
    ∃ r ∈ C, (φ r : Fin n → ℝ) = x.flowLine i c ∧
      σ.cylinderKt φ r = fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2) := by
  obtain ⟨r, hrC, hr⟩ := hφC ⟨x.flowLine i c, (x.flowLine i).apply_mem_orderPolytope c⟩
  have hr' : (φ r : Fin n → ℝ) = x.flowLine i c := congrArg Subtype.val hr
  exact ⟨r, hrC, hr', funext (JHSimplex.cylinderKt_eq_of_eq σ φ hr')⟩

end Trajectory

end SymplecticGeometry.Floer

end
