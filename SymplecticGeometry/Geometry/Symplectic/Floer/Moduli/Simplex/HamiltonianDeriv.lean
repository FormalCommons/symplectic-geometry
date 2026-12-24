/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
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
* `Floer.JHSimplex.contMDiffOn_hamiltonianVectorField_neg_H_comp`: for `g` into the simplex and
  `τ`, smooth on a set `S` of a manifold `N`, the Hamiltonian vector fields of `-σ.H (g p) (τ p)`,
  as a section of the tangent bundle of `M` over `N × M`, are smooth on `S × M`. It is the section
  form of `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp`. These
  Hamiltonians, extended by `0` off the simplex, form a family that is smooth jointly in `p` and
  the point of `M` (`Floer.JHSimplex.contMDiffOn_extend_H`), and the Hamiltonian vector fields of
  such a family are a smooth section
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffWithinAt_hamiltonianVectorField_uncurry`).
* `Floer.JHSimplex.contMDiffOn_flowHamiltonianVectorField`: the vectors at all points `q` together,
  as a section of the tangent bundle of `M`, are smooth jointly in `c` and `q` on the simplex
  times `M`: the case `g = Floer.SimplexFlowLine.curveThrough s₀`, `τ = t` of the above.
* `Floer.JHSimplex.hasFDerivWithinAt_flowHamiltonianVectorField`: at a point `c₀` of the simplex,
  the map has derivative `σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀` within the simplex. The
  simplex is convex with nonempty interior, so this derivative is unique (`uniqueDiffOn_convex`).
* `Floer.JHSimplex.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop`,
  `Floer.JHSimplex.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot`: at the starting
  point of a flow line `ℓ`, the derivative is `0` for `s₀` (respectively `-s₀`) large, in every
  direction and for every `t` and `q`, as for `Floer.JHSimplex.flowStructureDeriv`: the
  Hamiltonian of `σ` is constant near each vertex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
-/

public section

open Function Set TauCeti
open scoped Manifold Topology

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
  rw [flowHamiltonianVectorField_of_mem σ s₀ t q hc, flowLineHamiltonian_through, comp_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, extChartAt_to_inv, id_eq]
  exact (Manifold.continuousLinearMapAt_trivializationAt_self q _).symm

/-- **Joint smoothness of the Hamiltonian vector fields of a family over the simplex along a
map, as a section.** If `g : N → orderPolytope (Fin n)` and `τ : N → ℝ` are smooth on a set `S`
of a manifold `N`, then `(p, y) ↦ ⟨y, ω.hamiltonianVectorField (-σ.H (g p) (τ p)) y⟩`, a section
of the tangent bundle of `M` over `N × M`, is smooth on `S × M`. -/
theorem contMDiffOn_hamiltonianVectorField_neg_H_comp (σ : JHSimplex ω n) {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N] {g : N → orderPolytope (Fin n)}
    {τ : N → ℝ} {S : Set N}
    (hg : ContMDiffOn I' 𝓘(ℝ, Fin n → ℝ) (⊤ : ℕ∞) (fun p ↦ (g p : Fin n → ℝ)) S)
    (hτ : ContMDiffOn I' 𝓘(ℝ) (⊤ : ℕ∞) τ S) :
    ContMDiffOn (I'.prod I) I.tangent (⊤ : ℕ∞)
      (fun p : N × M ↦
        (⟨p.2, ω.hamiltonianVectorField (-σ.H (g p.1) (τ p.1)) p.2⟩ : TangentBundle I M))
      (S ×ˢ univ) := by
  -- The Hamiltonians, extended by `0` off the simplex, as one family over `N`.
  have hK : ContMDiffOn (I'.prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1)
      (uncurry fun p y ↦ -Function.extend Subtype.val σ.H 0 (g p : Fin n → ℝ) (τ p) y)
      (S ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (by exact_mod_cast le_top)
      ((hg.comp contMDiff_fst.contMDiffOn fun _ (hp : _ ∈ S ×ˢ univ) ↦ hp.1).of_le
        (by exact_mod_cast le_top))
      ((hτ.comp contMDiff_fst.contMDiffOn fun _ (hp : _ ∈ S ×ˢ univ) ↦ hp.1).of_le
        (by exact_mod_cast le_top))
      contMDiff_snd.contMDiffOn fun p _ ↦ (g p.1).property).neg
  have hKg (p : N) :
      (fun y ↦ -Function.extend Subtype.val σ.H 0 (g p : Fin n → ℝ) (τ p) y) = -σ.H (g p) (τ p) :=
    funext fun y ↦ by rw [Subtype.val_injective.extend_apply σ.H 0 (g p), Pi.neg_apply]
  exact fun p hp ↦ (σ.isNondegenerate.contMDiffWithinAt_hamiltonianVectorField_uncurry
    (by exact_mod_cast le_top) (hK p hp) hp.1).congr (fun p' _ ↦ by rw [hKg]) (by rw [hKg])

/-- **Joint smoothness of the Hamiltonian vector field along the flow lines.** As a section of
the tangent bundle of `M` over the simplex times `M`, the vector
`σ.flowHamiltonianVectorField s₀ t y c` at `y` is smooth jointly in the starting point `c` and the
point `y`, on the simplex times `M`. -/
theorem contMDiffOn_flowHamiltonianVectorField (σ : JHSimplex ω n) (s₀ t : ℝ) :
    ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × M ↦
        (⟨p.2, σ.flowHamiltonianVectorField s₀ t p.2 p.1⟩ : TangentBundle I M))
      (orderPolytope (Fin n) ×ˢ univ) :=
  (σ.contMDiffOn_hamiltonianVectorField_neg_H_comp
    (SimplexFlowLine.contDiffOn_coe_curveThrough s₀).contMDiffOn
    (contMDiffOn_const (c := t))).congr fun p hp ↦ by
    rw [flowHamiltonianVectorField_of_mem σ s₀ t p.2 hp.1, flowLineHamiltonian_through]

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

/-- **The derivative of the Hamiltonian vector field along the flow lines vanishes near `+∞`.**
For a flow line `ℓ` and `s₀` large, the derivative `σ.flowHamiltonianVectorFieldDeriv s₀ t q (ℓ 0)`
is `0` in every direction, for every `t` and `q`: the lines through the points of the simplex near
`ℓ 0` are at time `s₀` where the Hamiltonian of `σ` is that of the end vertex of `ℓ`. -/
theorem eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) :
    ∀ᶠ s₀ in Filter.atTop, ∀ (t : ℝ) (q : M),
      σ.flowHamiltonianVectorFieldDeriv s₀ t q (ℓ 0) = 0 := by
  filter_upwards [ℓ.eventually_eventually_curveThrough_atTop (σ.eventually_H_eq ℓ.endVertex)]
    with s₀ hs t q
  -- The vector field is valued in the tangent space at `q`, which is `E` only by definition;
  -- the type of the constant is given so that `fderivWithin_const_apply` applies.
  have h : σ.flowHamiltonianVectorField s₀ t q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ show E from ω.hamiltonianVectorField (-σ.vertexH ℓ.endVertex t) q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowHamiltonianVectorField_of_mem σ s₀ t q hcP, flowLineHamiltonian_through, hc,
      vertexH_def]
  rw [flowHamiltonianVectorFieldDeriv_def,
    h.fderivWithin_eq_of_mem (ℓ.apply_mem_orderPolytope 0), fderivWithin_const_apply]

/-- **The derivative of the Hamiltonian vector field along the flow lines vanishes near `-∞`.**
For a flow line `ℓ` and `-s₀` large, the derivative
`σ.flowHamiltonianVectorFieldDeriv s₀ t q (ℓ 0)` is `0` in every direction, for every `t` and `q`.
-/
theorem eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) :
    ∀ᶠ s₀ in Filter.atBot, ∀ (t : ℝ) (q : M),
      σ.flowHamiltonianVectorFieldDeriv s₀ t q (ℓ 0) = 0 := by
  filter_upwards [ℓ.eventually_eventually_curveThrough_atBot (σ.eventually_H_eq ℓ.startVertex)]
    with s₀ hs t q
  -- The vector field is valued in the tangent space at `q`, which is `E` only by definition;
  -- the type of the constant is given so that `fderivWithin_const_apply` applies.
  have h : σ.flowHamiltonianVectorField s₀ t q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ show E from ω.hamiltonianVectorField (-σ.vertexH ℓ.startVertex t) q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowHamiltonianVectorField_of_mem σ s₀ t q hcP, flowLineHamiltonian_through, hc,
      vertexH_def]
  rw [flowHamiltonianVectorFieldDeriv_def,
    h.fderivWithin_eq_of_mem (ℓ.apply_mem_orderPolytope 0), fderivWithin_const_apply]

end SymplecticGeometry.Floer.JHSimplex

end
