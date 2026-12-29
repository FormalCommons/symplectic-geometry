/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import SymplecticGeometry.Analysis.Calculus.FDeriv.Congr
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.PartialFDerivWithin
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
smoothly on `c`, jointly with `q`, names its derivative in `c`, and shows that this derivative is
smooth jointly in `(s₀, t)` and `q`. It is the counterpart for the Hamiltonian term of the Floer
equation of `Floer.JHSimplex.flowStructure`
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
* `Floer.JHSimplex.contMDiff_flowHamiltonianVectorFieldDeriv`: for fixed `c₀` and `ċ`, the
  derivatives `σ.flowHamiltonianVectorFieldDeriv s t q c₀ ċ` are smooth jointly in the domain point
  `(s, t)` and the point `q`, as a map of `(ℝ × ℝ) × M` to the tangent bundle of `M`. As for
  `Floer.JHSimplex.contMDiff_flowStructureDeriv_prod`: in the trivialization at a point of `M`,
  the derivative is the derivative within the simplex, in the starting point, of the Hamiltonian
  vector fields read in the chart, which are jointly smooth in the domain point, the starting point
  and the point of the chart (`Floer.contDiffOn_simplexFlow`), and such a derivative is smooth in
  the other variables (`ContDiffOn.contMDiffOn_fderivWithin_extChartAt`).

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

/-- The Hamiltonian vector field along the flow lines of the simplex has period one in `t`, since
the Hamiltonians of the family do. -/
@[simp]
theorem flowHamiltonianVectorField_add_one (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M) :
    σ.flowHamiltonianVectorField s₀ (t + 1) q = σ.flowHamiltonianVectorField s₀ t q := by
  funext c
  by_cases hc : c ∈ orderPolytope (Fin n)
  · rw [flowHamiltonianVectorField_of_mem σ _ _ _ hc, flowHamiltonianVectorField_of_mem σ _ _ _ hc,
      flowLineHamiltonian_add_one]
  · rw [flowHamiltonianVectorField_of_notMem σ _ _ _ hc,
      flowHamiltonianVectorField_of_notMem σ _ _ _ hc]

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

/-- The derivative in the starting point of the Hamiltonian vector field along the flow lines has
period one in `t`. -/
@[simp]
theorem flowHamiltonianVectorFieldDeriv_add_one (σ : JHSimplex ω n) (s₀ t : ℝ) (q : M)
    (c₀ : Fin n → ℝ) :
    σ.flowHamiltonianVectorFieldDeriv s₀ (t + 1) q c₀ =
      σ.flowHamiltonianVectorFieldDeriv s₀ t q c₀ := by
  rw [flowHamiltonianVectorFieldDeriv_def, flowHamiltonianVectorFieldDeriv_def,
    flowHamiltonianVectorField_add_one]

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
  have h : σ.flowHamiltonianVectorField s₀ t q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ ω.hamiltonianVectorField (-σ.vertexH ℓ.endVertex t) q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowHamiltonianVectorField_of_mem σ s₀ t q hcP, flowLineHamiltonian_through, hc,
      vertexH_def]
  rw [flowHamiltonianVectorFieldDeriv_def,
    h.fderivWithin_eq_zero_of_mem (ℓ.apply_mem_orderPolytope 0)]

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
  have h : σ.flowHamiltonianVectorField s₀ t q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ ω.hamiltonianVectorField (-σ.vertexH ℓ.startVertex t) q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowHamiltonianVectorField_of_mem σ s₀ t q hcP, flowLineHamiltonian_through, hc,
      vertexH_def]
  rw [flowHamiltonianVectorFieldDeriv_def,
    h.fderivWithin_eq_zero_of_mem (ℓ.apply_mem_orderPolytope 0)]

/-- In the trivialization at `α` of the tangent bundle, at a point `q` of the source of the chart
at `α`, the derivative of the Hamiltonian vector field along the flow lines is the derivative
within the simplex, in the starting point, of the Hamiltonian vector fields along the flow lines
read in the chart at `α`, as one family over the domain point and the starting point. -/
private theorem trivializationAt_flowHamiltonianVectorFieldDeriv (σ : JHSimplex ω n) (z : ℝ × ℝ)
    {α q : M} (hq : q ∈ (extChartAt I α).source) {c₀ : Fin n → ℝ}
    (hc₀ : c₀ ∈ orderPolytope (Fin n)) (ċ : Fin n → ℝ) :
    (trivializationAt E (TangentSpace I) α
        ⟨q, σ.flowHamiltonianVectorFieldDeriv z.1 z.2 q c₀ ċ⟩).2 =
      fderivWithin ℝ (fun c ↦ ω.hamiltonianVectorFieldInChartAt α
        (fun p : (ℝ × ℝ) × (Fin n → ℝ) ↦ -σ.H (SimplexFlowLine.curveThrough p.1.1 p.2) p.1.2)
        ((z, c), extChartAt I α q)) (orderPolytope (Fin n)) c₀ ċ := by
  -- Reading a vector of `T_q M` in the trivialization at `α` is linear.
  -- The tangent space at `q` is `E`, the type of the Hamiltonian vector fields along the flow
  -- lines.
  set Φ : E →L[ℝ] E := (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ q
  have hqb : q ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  -- On the simplex, the reading in the chart at `α` is `Φ` of the Hamiltonian vector field along
  -- the flow lines.
  have hEq : EqOn (fun c ↦ ω.hamiltonianVectorFieldInChartAt α
      (fun p : (ℝ × ℝ) × (Fin n → ℝ) ↦ -σ.H (SimplexFlowLine.curveThrough p.1.1 p.2) p.1.2)
      ((z, c), extChartAt I α q)) (Φ ∘ σ.flowHamiltonianVectorField z.1 z.2 q)
      (orderPolytope (Fin n)) := fun c hc ↦ by
    dsimp only [Φ]
    rw [comp_apply, flowHamiltonianVectorField_of_mem σ z.1 z.2 q hc, flowLineHamiltonian_through,
      SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, (extChartAt I α).left_inv hq]
    -- The two sides differ only in the type of `Φ`: maps of `E` on the right, and of its synonym
    -- `TangentSpace I q` on the left.
    rfl
  rw [((Φ.hasFDerivAt.comp_hasFDerivWithinAt c₀
    (σ.hasFDerivWithinAt_flowHamiltonianVectorField z.1 z.2 q hc₀)).congr' hEq hc₀).fderivWithin
      (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty c₀ hc₀),
    ContinuousLinearMap.comp_apply]
  exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hqb _).symm

/-- **The derivative of the Hamiltonian vector field along the flow lines is smooth jointly in the
domain point and the point of `M`.** For a starting point `c₀` and a direction `ċ`, the vectors
`σ.flowHamiltonianVectorFieldDeriv s t q c₀ ċ` of `T_q M` form a smooth map from `(ℝ × ℝ) × M`
to the tangent bundle of `M`, lying over the projection to `M`. -/
theorem contMDiff_flowHamiltonianVectorFieldDeriv (σ : JHSimplex ω n) (c₀ ċ : Fin n → ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (⊤ : ℕ∞) fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, σ.flowHamiltonianVectorFieldDeriv p.1.1 p.1.2 p.2 c₀ ċ⟩ : TangentBundle I M) := by
  by_cases hc₀ : c₀ ∈ orderPolytope (Fin n)
  swap
  · -- Off the simplex, which is closed, the derivative within it is `0`.
    refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp
      contMDiff_snd).congr fun p ↦ ?_
    rw [flowHamiltonianVectorFieldDeriv_def, fderivWithin_zero_of_notMem_closure
      (by rwa [isCompact_orderPolytope.isClosed.closure_eq])]
    -- The zero section at `p.2` is the zero of `TangentSpace I p.2`, a synonym of `E`.
    rfl
  rintro ⟨z₀, q₀⟩
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, ?_⟩
  -- The Hamiltonian vector fields along the flow lines, read in the chart at `q₀`, are smooth on
  -- the domain times the simplex times the chart target; so is their derivative within the
  -- simplex in the starting point, as a function of the domain point and the point of `M` near
  -- `q₀`.
  set G := ω.hamiltonianVectorFieldInChartAt q₀
    (fun p : (ℝ × ℝ) × (Fin n → ℝ) ↦ -σ.H (SimplexFlowLine.curveThrough p.1.1 p.2) p.1.2)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × (Fin n → ℝ) ↦ (SimplexFlowLine.curveThrough p.1.1 p.2 : Fin n → ℝ))
      (univ ×ˢ orderPolytope (Fin n)) :=
    SimplexFlowLine.contDiffOn_coe_curveThrough_prod.comp
      (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
      fun _ (hp : _ ∈ univ ×ˢ _) ↦ ⟨mem_univ _, hp.2⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G
      ((univ ×ˢ orderPolytope (Fin n)) ×ˢ (extChartAt I q₀).target) :=
    σ.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp hg
      (contDiff_fst.snd.contDiffOn (s := univ ×ˢ orderPolytope (Fin n))) q₀
  have hD := ContDiffOn.contMDiffOn_fderivWithin_extChartAt (I := I) (m := (⊤ : ℕ∞))
    (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty c₀ hc₀) hc₀
    (F := fun (x : (ℝ × ℝ) × E) c ↦ G ((x.1, c), x.2))
    (hG.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd).contDiffOn
      fun _ (hp : _ ∈ (univ ×ˢ (extChartAt I q₀).target) ×ˢ orderPolytope (Fin n)) ↦
        ⟨⟨mem_univ _, hp.2⟩, hp.1.2⟩) (by simp)
  have hU : univ ×ˢ (extChartAt I q₀).source ∈ 𝓝 (z₀, q₀) :=
    prod_mem_nhds Filter.univ_mem (extChartAt_source_mem_nhds q₀)
  refine (((hD _ (mem_of_mem_nhds hU)).contMDiffAt hU).clm_apply
    (contMDiffAt_const (c := ċ))).congr_of_eventuallyEq ?_
  filter_upwards [hU] with p hp
  exact trivializationAt_flowHamiltonianVectorFieldDeriv σ p.1 hp.2 hc₀ ċ

end SymplecticGeometry.Floer.JHSimplex

end
