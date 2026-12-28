/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Regularity in charts of a family of Floer data over the simplex along a map

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex. This file shows that
the structures and Hamiltonian vector fields of `σ`, pulled back along a `Cᵏ` map into the
simplex and read in the charts of `M`, are `Cᵏ` jointly in the parameter and the point of the
chart:

* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`: for a map `g` into the simplex that
  is `Cᵏ` on a set `S` of a normed space, the structures `σ.J (g q)`, read in the chart at any
  point of `M`, are `Cᵏ` jointly in `q ∈ S` and the point of the chart, from
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn` applied to the smooth
  extension of `σ.J` given by `Floer.JHSimplex.exists_contDiffOn_J`; it needs no compactness;
* `Floer.JHSimplex.contMDiffAt_inCoordinates_toEndomorphism_J_comp`: for such a `g` that is `Cᵏ`
  on all of `Q`, the same structures, read in the tangent coordinates at a point of `M`, are `Cᵏ`
  jointly in the parameter and the point of `M`, by
  `TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt`;
* `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp`: likewise, for such
  `g` and a time `τ : Q → ℝ` that is `Cᵏ` on `S`, the Hamiltonian vector fields of
  `-σ.H (g q) (τ q)`, read in the chart at any point of `M`, are `Cᵏ` jointly in `q ∈ S` and the
  point of the chart, from `contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn` (in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) applied to the smooth extension of `σ.H`
  given by `Floer.JHSimplex.contMDiffOn_extend_H`; it needs no compactness either;
* `Floer.JHSimplex.contMDiff_toEndomorphism_J_comp`: for a `Cᵏ` map `g` from a normed space into
  the simplex, `(q, y) ↦ (σ.J (g q)) y` is a `Cᵏ` map into the bundle of endomorphisms of `TM`,
  from `Floer.JHSimplex.contMDiffAt_inCoordinates_toEndomorphism_J_comp`, read as a section of the
  bundle by Mathlib's `contMDiffAt_hom_bundle`;
* `Floer.JHSimplex.contMDiff_toEndomorphism_J_flowLine`: its case along a flow line `ℓ` on the
  simplex, `g (s, t) = ℓ.curve s`, smooth on the cylinder `ℝ × ℝ`;
* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_flowLine`,
  `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_flowLineHamiltonian`: along a flow
  line `ℓ`, the structures `σ.J (ℓ.curve s)` and the Hamiltonian vector fields of
  `σ.flowLineHamiltonian ℓ`, read in the chart at any point of `M`, are `Cᵏ` jointly in the point
  `(s, t)` of the cylinder and the point of the chart, for every `k`;
* `Floer.JHSimplex.contMDiff_sum_add_toEndomorphism_J_flowLine`: for a finite family of linear
  maps `S α z y : ℝ × ℝ →ₗ[ℝ] T_y M`, each `Cᵏ` in `(z, y)` on every fixed vector, the vector
  `(∑ α, S α z y) (1, 0) + J_z y ((∑ α, S α z y) (0, 1))`, with `J_z` the structure along `ℓ` at
  `z.1`, is `Cᵏ` in `(z, y)`: the combination that the thickened Floer operator on a cylinder
  adds to the Floer operator (`Floer.TrajectoryDomain.cylinderOperatorOfTerms`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
-/

public section

open Bundle Function Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **Joint regularity of the structures of a family over the simplex along a map.** If
`g : Q → orderPolytope (Fin n)` is `Cᵏ` on a set `S` of a normed space `Q`, then the structures
`σ.J (g q)`, as one family over `q ∈ S` and read in the chart at any `α`, are `Cᵏ` on
`S × (extChartAt I α).target`. -/
theorem contDiffOn_almostComplexInChartAt_J_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {S : Set Q}
    {k : ℕ∞} (hg : ContDiffOn ℝ k (fun q ↦ (g q : Fin n → ℝ)) S) (α : M) :
    ContDiffOn ℝ k (Floer.almostComplexInChartAt I α
      fun q x ↦ (σ.J (g q)).almostComplexStructureAt x) (S ×ˢ (extChartAt I α).target) := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  have hJ : (fun q x ↦ (σ.J (g q)).almostComplexStructureAt x) =
      fun q ↦ (J' (g q)).almostComplexStructureAt :=
    funext fun q ↦ by rw [← hJ'σ]
  rw [hJ]
  exact Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn
    (J := fun y ↦ (J' y).almostComplexStructureAt) ((hJ' α).of_le (by exact_mod_cast le_top)) hg
    (fun _ hq ↦ hq.1) fun q hq ↦ ⟨(g q.1).property, hq.2⟩

/-- **Joint regularity of the structures of a family over the simplex along a map, in tangent
coordinates.** If `g : Q → orderPolytope (Fin n)` is `Cᵏ` on a normed space `Q`, then the
structure `σ.J (g q)` at `y`, read in the tangent coordinates at `α`, is `Cᵏ` in `(q, y)` at
`(q₀, y₀)` for every `q₀` and every `y₀` in the source of the chart at `α`. -/
theorem contMDiffAt_inCoordinates_toEndomorphism_J_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {k : ℕ∞}
    (hg : ContDiff ℝ k (fun q ↦ (g q : Fin n → ℝ))) (α : M) (q₀ : Q) {y₀ : M}
    (hy₀ : y₀ ∈ (extChartAt I α).source) :
    ContMDiffAt (𝓘(ℝ, Q).prod I) 𝓘(ℝ, E →L[ℝ] E) k
      (fun y : Q × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α
        y.2 α y.2 ((σ.J (g y.1)).toEndomorphism y.2)) (q₀, y₀) := by
  refine (Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt hy₀
    (σ.contDiffOn_almostComplexInChartAt_J_comp hg.contDiffOn α _
      ⟨mem_univ _, (extChartAt I α).map_source hy₀⟩)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    LinearMap.toContinuousLinearMap_coe]

/-- **Joint regularity of the Hamiltonian vector fields of a family over the simplex along a
map.** If `g : Q → orderPolytope (Fin n)` and `τ : Q → ℝ` are `Cᵏ` on a set `S` of a normed space
`Q`, then the Hamiltonian vector fields of `-σ.H (g q) (τ q)`, as one family over `q ∈ S` and read
in the chart at any `α`, are `Cᵏ` on `S × (extChartAt I α).target`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {τ : Q → ℝ}
    {S : Set Q} {k : ℕ∞} (hg : ContDiffOn ℝ k (fun q ↦ (g q : Fin n → ℝ)) S)
    (hτ : ContDiffOn ℝ k τ S) (α : M) :
    ContDiffOn ℝ k (ω.hamiltonianVectorFieldInChartAt α fun q ↦ -σ.H (g q) (τ q))
      (S ×ˢ (extChartAt I α).target) := by
  -- The Hamiltonians, extended by `0` off the simplex, as one family over the simplex and time.
  set K : (Fin n → ℝ) × ℝ → M → ℝ := fun b y ↦ -Function.extend Subtype.val σ.H 0 b.1 b.2 y
    with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) (uncurry K)
      ((orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (k := (⊤ : ℕ∞) + 1) (by exact_mod_cast le_top)
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
      fun _ (hr : _ ∈ (orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) ↦ hr.1.1).neg
  have hKg : (fun q ↦ -σ.H (g q) (τ q)) = fun q ↦ K ((g q : Fin n → ℝ), τ q) :=
    funext fun q ↦ funext fun y ↦ by
      rw [hK_def]
      dsimp only
      rw [Subtype.val_injective.extend_apply σ.H 0 (g q), Pi.neg_apply]
  rw [hKg]
  exact SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn
    ((σ.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn hK α).of_le
      (by exact_mod_cast le_top)) (hg.prodMk hτ)
    (fun _ hq ↦ hq.1) fun q hq ↦ ⟨⟨(g q.1).property, mem_univ _⟩, hq.2⟩


/-- **The structures of a family over the simplex along a smooth map form a smooth family of
endomorphisms.** If `g : Q → orderPolytope (Fin n)` is `Cᵏ` on a normed space `Q`, then
`(q, y) ↦ (σ.J (g q)) y` is a `Cᵏ` map from `Q × M` to the bundle of endomorphisms of `TM`,
lying over the projection to `M`. -/
theorem contMDiff_toEndomorphism_J_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {k : ℕ∞}
    (hg : ContDiff ℝ k fun q ↦ (g q : Fin n → ℝ)) :
    ContMDiff (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) k fun p : Q × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((σ.J (g p.1)).toEndomorphism p.2) := by
  rintro ⟨q₀, y₀⟩
  rw [contMDiffAt_hom_bundle]
  exact ⟨contMDiffAt_snd,
    σ.contMDiffAt_inCoordinates_toEndomorphism_J_comp hg y₀ q₀ (mem_extChartAt_source y₀)⟩

/-- **The structures along a flow line form a smooth family of endomorphisms on the cylinder.**
For a flow line `ℓ` on the simplex, `(z, y) ↦ (σ.J (ℓ.curve z.1)) y` is a smooth map from
`(ℝ × ℝ) × M` to the bundle of endomorphisms of `TM`, lying over the projection to `M`. -/
theorem contMDiff_toEndomorphism_J_flowLine (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun p : (ℝ × ℝ) × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((σ.J (ℓ.curve p.1.1)).toEndomorphism p.2) :=
  σ.contMDiff_toEndomorphism_J_comp (g := fun z : ℝ × ℝ ↦ ℓ.curve z.1)
    ℓ.contDiff_coe_curve_comp_fst

/-- **Regularity of the structures along a flow line.** For a flow line `ℓ` of the simplex, the
structures `σ.J (ℓ.curve s)` at the domain points `z = (s, t)`, read in the chart at any `α`, are
`Cᵏ` on `ℝ² × (extChartAt I α).target`, for every `k`. -/
theorem contDiffOn_almostComplexInChartAt_flowLine (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n)
    (k : ℕ∞) (α : M) :
    ContDiffOn ℝ k (Floer.almostComplexInChartAt I α
      fun z : ℝ × ℝ ↦ (σ.J (ℓ.curve z.1)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
  σ.contDiffOn_almostComplexInChartAt_J_comp ℓ.contDiff_coe_curve_comp_fst.contDiffOn α

/-- **Regularity of the Hamiltonian vector fields along a flow line.** For a flow line `ℓ` of the
simplex, the Hamiltonian vector fields of the Hamiltonians `σ.flowLineHamiltonian ℓ z`, read in
the chart at any `α`, are `Cᵏ` on `ℝ² × (extChartAt I α).target`, for every `k`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_flowLineHamiltonian (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) (k : ℕ∞) (α : M) :
    ContDiffOn ℝ k (ω.hamiltonianVectorFieldInChartAt α (σ.flowLineHamiltonian ℓ))
      (univ ×ˢ (extChartAt I α).target) := by
  rw [flowLineHamiltonian_def]
  exact σ.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp
    ℓ.contDiff_coe_curve_comp_fst.contDiffOn contDiff_snd.contDiffOn α

/-- **The combination of terms in the thickened Floer operator on a cylinder is `Cᵏ`.** Let `ℓ`
be a flow line on the simplex and `S` a finite family of maps that send coordinates `z` on the
cylinder and a point `y` of `M` to a real-linear map `S α z y` from `ℝ × ℝ` to the tangent space
at `y`. If, for every `α` and every vector `w` of `ℝ × ℝ`, the map `(z, y) ↦ S α z y w` is
`Cᵏ` from `(ℝ × ℝ) × M` to `TM`, then so is the map sending `(z, y)` to
`(∑ α, S α z y) (1, 0) + J ((∑ α, S α z y) (0, 1))`, where `J` is the structure
`σ.J (ℓ.curve z.1)` at `y`. -/
theorem contMDiff_sum_add_toEndomorphism_J_flowLine (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n)
    {ι : Type*} [Fintype ι] {k : ℕ∞} (S : ι → ℝ × ℝ → ∀ y : M, (ℝ × ℝ) →ₗ[ℝ] TangentSpace I y)
    (hS : ∀ α w, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent k fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, S α q.1 q.2 w⟩ : TangentBundle I M)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent k fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, (∑ α, S α q.1 q.2) (1, 0) +
        (σ.J (ℓ.curve q.1.1)).toEndomorphism q.2 ((∑ α, S α q.1 q.2) (0, 1))⟩ :
          TangentBundle I M) := by
  have hsum (w : ℝ × ℝ) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent k fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, (∑ α, S α q.1 q.2) w⟩ : TangentBundle I M) := by
    simp only [LinearMap.sum_apply]
    exact ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun α _ ↦ hS α w
  exact (hsum (1, 0)).add_sectionAlong
    (((σ.contMDiff_toEndomorphism_J_flowLine ℓ).of_le (by exact_mod_cast le_top)).clm_bundle_apply
      (hsum (0, 1)))

end SymplecticGeometry.Floer.JHSimplex
