/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The Hamiltonian vector field along the flow lines of a simplex, in the starting point

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex
`orderPolytope (Fin n)`. For a domain point `(s₀, t)` and a point `q` of `M`, follow the flow line
`Floer.SimplexFlowLine.through c _` of a point `c` of the simplex, and take at `q` the Hamiltonian
vector field of the Hamiltonian `σ.flowLineHamiltonian` along that line at `(s₀, t)`, that is of
`-σ.H (simplexFlow n s₀ c) t`. This file shows that the resulting vector of `T_q M` depends
smoothly on `c`, and names its derivative. It is the counterpart for the Hamiltonian term of the
Floer equation of `Floer.JHSimplex.flowStructure`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv`), and its proofs
follow those of that file.

## Main definitions

* `Floer.JHSimplex.flowHamiltonianVectorField σ s₀ t q`: the map
  `c ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (SimplexFlowLine.through c _) (s₀, t)) q`
  on the simplex, set to `0` off it;
* `Floer.JHSimplex.flowHamiltonianVectorFieldDeriv σ s₀ t q c₀`: its derivative within the
  simplex at `c₀`.

## Main results

* `Floer.JHSimplex.contDiffOn_flowHamiltonianVectorField`: the map is smooth on the simplex. It
  reads the Hamiltonian vector fields of the smooth extension of `σ.H`
  (`Floer.JHSimplex.contMDiffOn_extend_H`) in the chart at `q`
  (`contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`),
  along the flow of the simplex, which is smooth (`Floer.contDiffOn_simplexFlow_comp`); at the
  centre of the chart, the reading is the vector field itself
  (`TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self`). The steps are those of
  `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt`.
* `Floer.JHSimplex.hasFDerivWithinAt_flowHamiltonianVectorField`: at a point `c₀` of the simplex,
  the map has derivative `σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀` within the simplex. The
  simplex is convex with nonempty interior, so this derivative is unique (`uniqueDiffOn_convex`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
-/

public section

open Function Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

open Classical in
/-- The **Hamiltonian vector field along the flow lines of the simplex**, as a function of the
starting point: for `c` in the simplex, the Hamiltonian vector field at `q` of the Hamiltonian
along the flow line through `c` at the domain point `(s₀, t)`; it is `0` for `c` off the
simplex. -/
noncomputable def flowHamiltonianVectorField (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    (c : Fin n → ℝ) : E :=
  if hc : c ∈ orderPolytope (Fin n) then
    ω.hamiltonianVectorField (σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s₀, t)) q
  else 0

open Classical in
theorem flowHamiltonianVectorField_def (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M) (c : Fin n → ℝ) :
    σ.flowHamiltonianVectorField s₀ t q c = if hc : c ∈ orderPolytope (Fin n) then
      ω.hamiltonianVectorField (σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s₀, t)) q
    else 0 :=
  (rfl)

theorem flowHamiltonianVectorField_of_mem (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    {c : Fin n → ℝ} (hc : c ∈ orderPolytope (Fin n)) :
    σ.flowHamiltonianVectorField s₀ t q c =
      ω.hamiltonianVectorField
        (σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s₀, t)) q := by
  rw [flowHamiltonianVectorField_def, dite_eq_left_of_eq_true (eq_true hc)]

theorem flowHamiltonianVectorField_of_notMem (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    {c : Fin n → ℝ} (hc : c ∉ orderPolytope (Fin n)) :
    σ.flowHamiltonianVectorField s₀ t q c = 0 := by
  rw [flowHamiltonianVectorField_def, dite_eq_right_of_eq_false (eq_false hc)]
  -- The zero of the definition is that of `TangentSpace I q`, a synonym of `E`.
  rfl

/-- The Hamiltonian vector field along the flow lines of the simplex is smooth in the starting
point, on the simplex. -/
theorem contDiffOn_flowHamiltonianVectorField (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (σ.flowHamiltonianVectorField s₀ t q) (orderPolytope (Fin n)) := by
  -- The Hamiltonians, extended by `0` off the simplex, as one family over the simplex and time.
  set K : (Fin n → ℝ) × ℝ → M → ℝ := fun b y ↦ -Function.extend Subtype.val σ.H 0 b.1 b.2 y
    with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) (uncurry K)
      ((orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (k := (⊤ : ℕ∞) + 1) (by exact_mod_cast le_top)
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
      fun _ (hr : _ ∈ (orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) ↦ hr.1.1).neg
  -- Their vector fields along the flow, read in the chart at `q`, are smooth on the simplex
  -- times the centre of the chart.
  have h := SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn
    (σ.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn (n := ⊤) hK q)
    ((contDiffOn_simplexFlow_comp (τ := fun _ ↦ s₀) contDiffOn_const contDiffOn_id
      (mapsTo_id _)).prodMk (contDiffOn_const (c := t)))
    (S := orderPolytope (Fin n) ×ˢ {extChartAt I q q}) (fun _ hp ↦ hp.1)
    fun p hp ↦ ⟨⟨simplexFlow_mem_orderPolytope s₀ hp.1, mem_univ _⟩, by
      rw [show p.2 = extChartAt I q q from hp.2]; exact mem_extChartAt_target q⟩
  refine (h.comp (contDiffOn_id.prodMk contDiffOn_const) fun c hc ↦ ⟨hc, rfl⟩).congr
    fun c hc ↦ ?_
  have hKc : K (simplexFlow n s₀ c, t) =
      σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s₀, t) := by
    funext y
    have hcurve : (SimplexFlowLine.through c hc).curve s₀ =
        ⟨_, simplexFlow_mem_orderPolytope s₀ hc⟩ :=
      Subtype.ext (by rw [SimplexFlowLine.coe_curve_apply, SimplexFlowLine.through_apply])
    rw [hK_def, flowLineHamiltonian_apply, hcurve]
    dsimp only
    rw [Subtype.val_injective.extend_apply σ.H 0 ⟨_, simplexFlow_mem_orderPolytope s₀ hc⟩]
  rw [flowHamiltonianVectorField_of_mem σ s₀ t q hc, comp_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, extChartAt_to_inv, id_eq, id_eq, hKc]
  exact (Manifold.continuousLinearMapAt_trivializationAt_self q _).symm

/-- The **derivative of the Hamiltonian vector field along the flow lines** in the starting
point: the derivative within the simplex, at `c₀`, of `σ.flowHamiltonianVectorField s₀ t q`. -/
noncomputable def flowHamiltonianVectorFieldDeriv (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    (c₀ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] E :=
  fderivWithin ℝ (σ.flowHamiltonianVectorField s₀ t q) (orderPolytope (Fin n)) c₀

theorem flowHamiltonianVectorFieldDeriv_def (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    (c₀ : Fin n → ℝ) :
    σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀ =
      fderivWithin ℝ (σ.flowHamiltonianVectorField s₀ t q) (orderPolytope (Fin n)) c₀ :=
  (rfl)

/-- At a point `c₀` of the simplex, the Hamiltonian vector field along the flow lines has
derivative `σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀` within the simplex. -/
theorem hasFDerivWithinAt_flowHamiltonianVectorField (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    {c₀ : Fin n → ℝ} (hc₀ : c₀ ∈ orderPolytope (Fin n)) :
    HasFDerivWithinAt (σ.flowHamiltonianVectorField s₀ t q)
      (σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀) (orderPolytope (Fin n)) c₀ :=
  ((σ.contDiffOn_flowHamiltonianVectorField s₀ t q).differentiableOn (by simp) c₀
    hc₀).hasFDerivWithinAt

end SymplecticGeometry.Floer.JHSimplex

end
