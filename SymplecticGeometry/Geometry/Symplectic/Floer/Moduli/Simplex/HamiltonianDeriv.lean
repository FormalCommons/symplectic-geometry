/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The Hamiltonian vector field along the flow lines of a simplex, in the starting point

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex
`orderPolytope (Fin n)`. For a domain point `(s₀, t)` and a point `q` of `M`, follow the flow line
`Floer.SimplexFlowLine.through c _` of a point `c` of the simplex, and take at `q` the Hamiltonian
vector field of the Hamiltonian `σ.flowLineHamiltonian` along that line at `(s₀, t)`, that is of
`-σ.H (simplexFlow n s₀ c) t`. This file shows that the resulting vector of `T_q M` depends
smoothly on `c`, jointly with `q`, and names its derivative in `c`. It is the counterpart for the
Hamiltonian term of the Floer equation of `Floer.JHSimplex.flowStructure`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv`), and its proofs
follow those of that file.

## Main definitions

* `Floer.JHSimplex.flowHamiltonianVectorField σ s₀ t q`: the map
  `c ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (SimplexFlowLine.through c _) (s₀, t)) q`
  on the simplex, set to `0` off it;
* `Floer.JHSimplex.flowHamiltonianVectorFieldDeriv σ s₀ t q c₀`: its derivative within the
  simplex at `c₀`.

## Main results

* `Floer.JHSimplex.contDiffOn_flowHamiltonianVectorField`: the map is smooth on the simplex. The
  flow of the simplex is smooth (`Floer.SimplexFlowLine.contDiffOn_coe_curveThrough`), so the
  Hamiltonian vector fields along it, read in the chart at `q`, are smooth
  (`Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp`); at the centre of the
  chart, the reading is the vector field itself
  (`TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self`).
* `Floer.JHSimplex.contMDiffOn_flowHamiltonianVectorField`: the vectors at all points `q` together,
  as a section of the tangent bundle of `M`, are smooth jointly in `c` and `q` on the simplex
  times `M`. The Hamiltonians along the flow lines form a family that is smooth jointly in `c` and
  the point of `M` (`Floer.JHSimplex.contMDiffOn_extend_H`), and the Hamiltonian vector fields of
  such a family are a smooth section
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffWithinAt_hamiltonianVectorField_uncurry`).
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
  -- The Hamiltonian vector fields at the points that the flow lines reach at time `s₀`, read in
  -- the chart at `q`, are smooth on the simplex times the chart; take them at the centre of the
  -- chart.
  refine ((σ.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp
    (SimplexFlowLine.contDiffOn_coe_curveThrough s₀)
    (contDiffOn_const (c := t)) q).comp (contDiffOn_id.prodMk contDiffOn_const)
    fun c hc ↦ ⟨hc, mem_extChartAt_target q⟩).congr fun c hc ↦ ?_
  have hHc : -σ.H (SimplexFlowLine.curveThrough s₀ c) t =
      σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s₀, t) := by
    funext y
    rw [Pi.neg_apply, flowLineHamiltonian_apply,
      SimplexFlowLine.curveThrough_of_mem s₀ hc]
  rw [flowHamiltonianVectorField_of_mem σ s₀ t q hc, comp_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, extChartAt_to_inv, id_eq]
  rw [hHc]
  exact (Manifold.continuousLinearMapAt_trivializationAt_self q _).symm

/-- **Joint smoothness of the Hamiltonian vector field along the flow lines.** As a section of
the tangent bundle of `M` over the simplex times `M`, the vector
`σ.flowHamiltonianVectorField s₀ t y c` at `y` is smooth jointly in the starting point `c` and the
point `y`, on the simplex times `M`. -/
theorem contMDiffOn_flowHamiltonianVectorField (σ : JHSimplex ω n) (s₀ t : ℝ) :
    ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × M ↦
        (⟨p.2, σ.flowHamiltonianVectorField s₀ t p.2 p.1⟩ : TangentBundle I M))
      (orderPolytope (Fin n) ×ˢ univ) := by
  -- The Hamiltonians along the flow lines, extended by `0` off the simplex, as one family over the
  -- starting point.
  set K : (Fin n → ℝ) → M → ℝ := fun c y ↦
    -Function.extend Subtype.val σ.H 0 (SimplexFlowLine.curveThrough s₀ c : Fin n → ℝ) t y
    with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) (uncurry K)
      (orderPolytope (Fin n) ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (by exact_mod_cast le_top)
      (((SimplexFlowLine.contDiffOn_coe_curveThrough s₀ (k := ⊤)).contMDiffOn.comp
        contMDiff_fst.contMDiffOn fun _ (hp : _ ∈ orderPolytope (Fin n) ×ˢ univ) ↦ hp.1).of_le
        (by exact_mod_cast le_top))
      contMDiffOn_const contMDiff_snd.contMDiffOn
      fun p _ ↦ (SimplexFlowLine.curveThrough s₀ p.1).property).neg
  have hXK {c : Fin n → ℝ} (hc : c ∈ orderPolytope (Fin n)) (y : M) :
      σ.flowHamiltonianVectorField s₀ t y c = ω.hamiltonianVectorField (K c) y := by
    rw [flowHamiltonianVectorField_of_mem σ s₀ t y hc]
    congr 1
    funext z
    rw [hK_def, flowLineHamiltonian_apply]
    dsimp only
    rw [SimplexFlowLine.curveThrough_of_mem s₀ hc, Subtype.val_injective.extend_apply σ.H 0]
  exact fun p hp ↦ (σ.isNondegenerate.contMDiffWithinAt_hamiltonianVectorField_uncurry
    (by exact_mod_cast le_top) (hK p hp) hp.1).congr (fun p' hp' ↦ by rw [hXK hp'.1])
    (by rw [hXK hp.1])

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
