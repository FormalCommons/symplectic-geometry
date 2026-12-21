/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
* `Floer.JHSimplex.rescaledKt σ`: the Hamiltonians `(w, y) ↦ κ · (-σ.H (simplexFlow n (κ s) b)
  (τ + κ t) y)`, for `w = (s, t)`, as one family over the parameters `(κ, b, τ)` with `b` in the
  simplex. Unlike `σ.cylinderKt φ`, it does not depend on `φ`.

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
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn`, and the vector fields
  from `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn`,
  applied to the extended Hamiltonians (`Floer.JHSimplex.contMDiffOn_extend_H`) through
  `contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate` (`SymplecticGeometry.Geometry.Symplectic.Floer.Chart`).
  The extended Hamiltonians are smooth, and only the map into the simplex is `Cᵏ`, so `φ` need
  not be `Cᵏ⁺¹`.
* `Floer.JHSimplex.rescaledKt_eq_mul_cylinderKt`, `Floer.JHSimplex.rescaledKt_eq_zero`,
  `Floer.JHSimplex.continuousOn_hamiltonianVectorFieldInChartAt_uncurry_rescaledKt`: the rescaled
  Hamiltonians `w ↦ κ · σ.cylinderKt φ p (c + κ w)` of a shifted cylinder about a centre
  `c = (c₁, c₂)` are those of `σ.rescaledKt` at `(κ, simplexFlow n c₁ (φ p), Int.fract c₂)`, by
  the flow property of `simplexFlow` and the period `1` of `σ.H` in time; the family vanishes at
  the scale `0`; and its Hamiltonian vector fields, read in the chart at any point, are continuous
  jointly in the parameter, the domain point and the point of the chart. These are the
  hypotheses on the rescaled data of Tau Ceti's
  `TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`, over
  parameters that, for bounded scales, lie in a compact set even where the centres do not
  converge. The continuity is proved as
  `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt` is, with the
  scale as one more smooth factor of the extended Hamiltonians.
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
* `Floer.Trajectory.exists_mem_cylinderKt_eq`: if `φ` sends a set `C` onto the simplex, every
  shifted cylinder of a trajectory has a parameter `r ∈ C`, with `φ r` the starting point of its
  shifted flow line and its Hamiltonian the one at `r`.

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
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  have hg : ContDiffOn ℝ k (fun q : P × (ℝ × ℝ) ↦ simplexFlow n q.2.1 (φ q.1)) (U ×ˢ univ) :=
    contDiffOn_simplexFlow_comp contDiff_snd.fst.contDiffOn
      (hφ.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1)
      fun q _ ↦ (φ q.1).property
  have hJ : uncurry (σ.cylinderJ (I := I) φ) =
      fun q ↦ (J' (simplexFlow n q.2.1 (φ q.1))).almostComplexStructureAt :=
    funext fun q ↦ by rw [uncurry_apply_pair, cylinderJ_apply, ← hJ'σ]
  rw [hJ]
  exact Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn
    (J := fun y ↦ (J' y).almostComplexStructureAt) ((hJ' α).of_le (by exact_mod_cast le_top)) hg
    (fun _ hq ↦ hq.1) fun q hq ↦ ⟨simplexFlow_mem_orderPolytope _ (φ q.1.1).property, hq.2⟩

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

/-! ### The rescaled Hamiltonians as one family -/

/-- **The rescaled Hamiltonians along the shifted cylinders, as one family.** For a family `σ` of
Floer data over the simplex, the Hamiltonian at the parameter `q = (κ, b, τ)`, made of a scale `κ`,
a point `b` of the simplex and a time `τ`, is `κ` times `-σ.H` at the point at time `κ s` of the
flow line through `b` and the time `τ + κ t`, as a function of `w = (s, t)` and of the point of `M`
(`rescaledKt_apply`). The rescaled Hamiltonians `w ↦ κ · σ.cylinderKt φ p (c + κ w)` of every
parameter `p` and centre `c` are members of this family (`rescaledKt_eq_mul_cylinderKt`), which
itself depends neither on `φ` nor on the centres. -/
noncomputable def rescaledKt (σ : JHSimplex ω n) :
    ℝ × orderPolytope (Fin n) × ℝ → ℝ × ℝ → M → ℝ :=
  fun q w y ↦ q.1 * -σ.H ⟨simplexFlow n (q.1 * w.1) q.2.1,
    simplexFlow_mem_orderPolytope _ q.2.1.property⟩ (q.2.2 + q.1 * w.2) y

theorem rescaledKt_def (σ : JHSimplex ω n) :
    σ.rescaledKt = fun q w y ↦ q.1 * -σ.H ⟨simplexFlow n (q.1 * w.1) q.2.1,
      simplexFlow_mem_orderPolytope _ q.2.1.property⟩ (q.2.2 + q.1 * w.2) y :=
  (rfl)

theorem rescaledKt_apply (σ : JHSimplex ω n) (q : ℝ × orderPolytope (Fin n) × ℝ) (w : ℝ × ℝ)
    (y : M) : σ.rescaledKt q w y = q.1 * -σ.H ⟨simplexFlow n (q.1 * w.1) q.2.1,
      simplexFlow_mem_orderPolytope _ q.2.1.property⟩ (q.2.2 + q.1 * w.2) y := by
  rw [rescaledKt_def]

/-- At the scale `0`, the rescaled Hamiltonians vanish. -/
theorem rescaledKt_eq_zero (σ : JHSimplex ω n) {q : ℝ × orderPolytope (Fin n) × ℝ}
    (hq : q.1 = 0) : σ.rescaledKt q = fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ) := by
  funext w y
  rw [rescaledKt_apply, hq, zero_mul]

/-- **The rescaled Hamiltonians along a shifted cylinder are members of the family.** For a
parameter `p`, a centre `c = (c₁, c₂)` and a scale `κ`, the Hamiltonians
`w ↦ κ · σ.cylinderKt φ p (c + κ w)` are those of `σ.rescaledKt` at the scale `κ`, the point
`simplexFlow n c₁ (φ p)` of the simplex and the time `Int.fract c₂`. This follows from the flow
property of `simplexFlow` and the period `1` of `σ.H` in time. -/
theorem rescaledKt_eq_mul_cylinderKt (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) (p : P)
    (c : ℝ × ℝ) (κ : ℝ) :
    σ.rescaledKt (κ, ⟨simplexFlow n c.1 (φ p), simplexFlow_mem_orderPolytope c.1 (φ p).property⟩,
        Int.fract c.2) = fun w y ↦ κ * σ.cylinderKt φ p (c + κ • w) y := by
  funext w y
  rw [rescaledKt_apply, cylinderKt_apply]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb : (⟨simplexFlow n (κ * w.1) (simplexFlow n c.1 (φ p)),
      simplexFlow_mem_orderPolytope _ (simplexFlow_mem_orderPolytope c.1 (φ p).property)⟩ :
        orderPolytope (Fin n)) =
      ⟨simplexFlow n (c.1 + κ * w.1) (φ p), simplexFlow_mem_orderPolytope _ (φ p).property⟩ :=
    Subtype.ext ((simplexFlow_simplexFlow _ _ (φ p).property).trans (by rw [add_comm]))
  have ht := Function.Periodic.sub_int_mul_eq (σ.periodic ⟨simplexFlow n (c.1 + κ * w.1) (φ p),
    simplexFlow_mem_orderPolytope _ (φ p).property⟩) (x := c.2 + κ * w.2) ⌊c.2⌋
  rw [mul_one, add_sub_right_comm, Int.self_sub_floor] at ht
  rw [hb, ht]

/-- **Continuity of the Hamiltonian vector fields of the rescaled family.** The Hamiltonian vector
fields of the Hamiltonians `σ.rescaledKt`, as one family over the parameters `(q, w)`, with
`q = (κ, b, τ)` and `w ∈ ℝ²`, and read in the chart at any `α`, are continuous on
`univ ×ˢ (extChartAt I α).target`. This is the form of the hypotheses on the perturbations of
Tau Ceti's `TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`
with `W = univ`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt_uncurry_rescaledKt (σ : JHSimplex ω n)
    (α : M) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry σ.rescaledKt))
      (univ ×ˢ (extChartAt I α).target) := by
  -- The Hamiltonians, extended by `0` off the simplex and multiplied by the scale, as one family
  -- over the scale, the simplex and time.
  set A : Set (ℝ × (Fin n → ℝ) × ℝ) := univ ×ˢ orderPolytope (Fin n) ×ˢ univ
  set K : ℝ × (Fin n → ℝ) × ℝ → M → ℝ :=
    fun r y ↦ r.1 * -Function.extend Subtype.val σ.H 0 r.2.1 r.2.2 y with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, ℝ × (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) ((0 : ℕ∞) + 1) (uncurry K)
      (A ×ˢ univ) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn.mul
      (σ.contMDiffOn_extend_H (by exact_mod_cast le_top)
        (contDiff_snd.fst.contMDiff.comp contMDiff_fst).contMDiffOn
        (contDiff_snd.snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
        fun _ (hr : _ ∈ A ×ˢ univ) ↦ hr.1.2.1).neg
  -- The map from the parameters and the domain point to the scale, the simplex and time.
  set g : (ℝ × (Fin n → ℝ) × ℝ) × (ℝ × ℝ) → ℝ × (Fin n → ℝ) × ℝ :=
    fun r ↦ (r.1.1, simplexFlow n (r.1.1 * r.2.1) r.1.2.1, r.1.2.2 + r.1.1 * r.2.2) with hg_def
  have hg : ContDiffOn ℝ (0 : ℕ∞) g (A ×ˢ univ) :=
    contDiff_fst.fst.contDiffOn.prodMk ((contDiffOn_simplexFlow_comp
      (contDiff_fst.fst.mul contDiff_snd.fst).contDiffOn contDiff_fst.snd.fst.contDiffOn
      fun _ (hr : _ ∈ A ×ˢ univ) ↦ hr.1.2.1).prodMk
        (contDiff_fst.snd.snd.add (contDiff_fst.fst.mul contDiff_snd.snd)).contDiffOn)
  have hX := SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn
    (σ.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn hK α) hg
    (S := (A ×ˢ univ) ×ˢ (extChartAt I α).target) (fun _ hq ↦ hq.1)
    fun q hq ↦ ⟨⟨mem_univ _, simplexFlow_mem_orderPolytope _ hq.1.1.2.1, mem_univ _⟩, hq.2⟩
  -- The rescaled family is this one, read through the inclusion of the simplex.
  set ι : (ℝ × orderPolytope (Fin n) × ℝ) × (ℝ × ℝ) → (ℝ × (Fin n → ℝ) × ℝ) × (ℝ × ℝ) :=
    fun q ↦ ((q.1.1, q.1.2.1, q.1.2.2), q.2) with hι_def
  have hι : Continuous ι :=
    (continuous_fst.fst.prodMk ((continuous_subtypeVal.comp continuous_fst.snd.fst).prodMk
      continuous_fst.snd.snd)).prodMk continuous_snd
  have hKι : uncurry σ.rescaledKt = fun q ↦ K (g (ι q)) := by
    funext q y
    rw [uncurry_apply_pair, rescaledKt_apply, hK_def, hg_def, hι_def]
    dsimp only
    rw [Subtype.val_injective.extend_apply σ.H 0
      ⟨_, simplexFlow_mem_orderPolytope _ q.1.2.1.property⟩]
  have hc := hX.continuousOn.comp ((hι.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun q (hq : q ∈ univ ×ˢ (extChartAt I α).target) ↦
      ⟨⟨⟨mem_univ _, q.1.1.2.1.property, mem_univ _⟩, mem_univ _⟩, hq.2⟩
  rw [hKι]
  exact hc.congr fun q _ ↦ ω.hamiltonianVectorFieldInChartAt_comp α (fun r ↦ K (g r)) ι q

/-! ### Tameness and uniform constants -/

/-- The structures along the shifted cylinders are tamed, at every point `x` of `M`, by the linear
symplectic form of a nondegenerate `ω` at `x`, for every parameter `p` and domain point `z`. -/
theorem tames_symplecticFormAt_cylinderJ (hω : ω.IsNondegenerate) (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) (p : P) (z : ℝ × ℝ) (x : M) :
    (hω.symplecticFormAt x).Tames (σ.cylinderJ φ p z x) := by
  rw [cylinderJ_apply]
  exact σ.tames_symplecticFormAt_J hω _ x

/-- The energy density of a map `u` that solves the Floer equation at `z` for the structure
`σ.cylinderJ φ p z`, with any perturbation, is nonnegative at `z`. -/
theorem floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) {p : P} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (σ.cylinderJ φ p z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z :=
  SmoothTwoForm.floerEnergyDensity_nonneg σ.isNondegenerate
    (σ.tames_symplecticFormAt_cylinderJ σ.isNondegenerate φ p z (u z)) h

/-- For a `C¹` map `u`, the energy density of `u` with the perturbation `σ.cylinderKt φ p dt` is
continuous. -/
theorem continuous_floerEnergyDensity_cylinderKt (σ : JHSimplex ω n)
    (φ : P → orderPolytope (Fin n)) (p : P) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p) u) := by
  rw [cylinderKt_def]
  exact σ.isNondegenerate.continuous_floerEnergyDensity_zero_left
    ((σ.contMDiff_flowLineHamiltonian _).of_le (by simp)) hu

/-- **Uniform tameness along the shifted cylinders.** On a compact manifold `M`, for a
nondegenerate `ω` and a `C¹` map `e : M → F` into a normed space, there is `c > 0` with
`c ‖d e v‖² ≤ ω(v, J v)` for the structure `J = σ.cylinderJ φ p z x` at every parameter `p`, every
domain point `z` and every tangent vector `v` at every point `x` of `M`. This is the hypothesis on
the structures of the parametric compactness theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ [CompactSpace M]
    (hω : ω.IsNondegenerate) (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ (p : P) (z : ℝ × ℝ) (x : M) (v : TangentSpace I x),
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (σ.cylinderJ φ p z x v) := by
  obtain ⟨c, hc, h⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le hω he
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
