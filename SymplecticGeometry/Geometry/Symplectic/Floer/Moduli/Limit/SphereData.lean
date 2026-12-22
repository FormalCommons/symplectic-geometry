/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds

/-!
# The Floer data of the sphere components over the simplex

Let `σ` be a family of Floer data over the `n`-simplex and `φ : P → orderPolytope (Fin n)` a map
from a normed space of parameters to the simplex. The sphere components of the trajectories of
`σ` are pseudoholomorphic for a structure `σ.J b` of the family, with no Hamiltonian term. Read in
a chart of the sphere, they solve the Floer equation for the data `J p z = σ.J (φ p)`, the same
at every domain point `z`, and `K_s = K_t = 0`. This file shows that, over a parametrization `φ`
of the simplex that is `C²` on an open set `U`, such as the one of
`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`, these data satisfy the
conditions `TauCeti.SmoothTwoForm.IsNondegenerate.IsUniformFloerData` of the parametric
compactness theorem on `U × ℝ²`.

This is the analogue, without the flow along `s` and without a Hamiltonian, of the data of the
shifted cylinders in `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`.
The regularity of the structures is `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`
for the map `(p, z) ↦ φ p`, as that of the cylinders is for `φ` composed with the flow, and the
proof of the uniform bounds follows that of
`Floer.JHSimplex.exists_isUniformFloerData_cylinderJ_cylinderKt`.

## Main results

* `SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`: the
  parametrization of the simplex that the proofs on the sphere components share, with, for any
  sequence `b_k` of points of the simplex, parameters `p_k` in a compact set with `φ p_k = b_k`, a
  subsequence along which they converge to some `p₀`, and along which `b_k` converges to `φ p₀`.
* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_J_comp`: if `φ` is `Cᵏ` on a set
  `U`, the structures `σ.J (φ p)`, read in the charts of `M`, are `Cᵏ` jointly in
  `(p, z) ∈ U × ℝ²` and the point of the chart.
* `Floer.JHSimplex.exists_isUniformFloerData_J_comp`: on a compact `M`, for a `C¹` map
  `e : M → F` and `φ` that is `C²` on an open set `U`, the data `σ.J ∘ φ`, `0`, `0` satisfy
  `IsUniformFloerData` on `U × ℝ²` over the window `U × ℝ²`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function Set TauCeti Topology
open scoped Manifold

namespace SymplecticGeometry

/-- **Parameters of a sequence of points of the simplex.** There are an open set `U`, a compact
set `C ⊆ U` and a map `φ` to the simplex `orderPolytope (Fin n)`, smooth on `U` as a map to
`Fin n → ℝ`, such that for every sequence `b_k` of points of the simplex there are parameters
`p_k ∈ C` with `φ p_k = b_k`, a point `p₀ ∈ C` and a subsequence `ψ` along which `p_k` converges
to `p₀` and `b_k` to `φ p₀`.

The map is that of `exists_contDiffOn_forall_exists_eq_orderPolytope`, and the subsequence comes
from the compactness of `C`. -/
theorem exists_isCompact_forall_exists_tendsto_subseq_orderPolytope (n : ℕ) :
    ∃ (U C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)),
      IsOpen U ∧ C ⊆ U ∧ IsCompact C ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ (φ r : Fin n → ℝ)) U ∧
      ∀ b : ℕ → orderPolytope (Fin n), ∃ (p : ℕ → Fin (n + 1) → ℝ) (p₀ : Fin (n + 1) → ℝ)
        (ψ : ℕ → ℕ), (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b k) ∧ p₀ ∈ C ∧ StrictMono ψ ∧
        Tendsto (p ∘ ψ) atTop (𝓝 p₀) ∧ Tendsto (b ∘ ψ) atTop (𝓝 (φ p₀)) := by
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  refine ⟨U, C, φ, hU, hCU, hC, hφ, fun b ↦ ?_⟩
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨p₀, hp₀C, ψ, hψ, hp₀⟩ := hC.tendsto_subseq hpC
  refine ⟨p, p₀, ψ, hpC, hφp, hp₀C, hψ, hp₀, ?_⟩
  have hb : b ∘ ψ = φ ∘ (p ∘ ψ) := funext fun k ↦ (hφp (ψ k)).symm
  rw [hb]
  exact tendsto_subtype_rng.2
    ((hφ.continuousOn.continuousAt (hU.mem_nhds (hCU hp₀C))).tendsto.comp hp₀)

namespace Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Joint regularity of the structures of the sphere components.** If `φ` is `Cᵏ` on a set `U`
of parameters, then the structures `σ.J (φ p)`, as one family over the parameters
`(p, z) ∈ U × ℝ²` that does not depend on `z`, and read in the chart at any `α`, are `Cᵏ` on
`(U × ℝ²) × (extChartAt I α).target`. -/
theorem contDiffOn_almostComplexInChartAt_uncurry_J_comp (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U : Set P} {k : ℕ∞}
    (hφ : ContDiffOn ℝ k (fun p ↦ (φ p : Fin n → ℝ)) U) (α : M) :
    ContDiffOn ℝ k (Floer.almostComplexInChartAt I α
      (uncurry fun p (_ : ℝ × ℝ) x ↦ (σ.J (φ p)).almostComplexStructureAt x))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) :=
  σ.contDiffOn_almostComplexInChartAt_J_comp (g := fun q : P × (ℝ × ℝ) ↦ φ q.1)
    (hφ.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1) α

/-- **The data of the sphere components are uniformly tame and bounded.** On a compact manifold
`M`, for a `C¹` map `e : M → F` into a normed space and a map `φ` that is `C²` on an open set `U`
of parameters, there are constants `c` and `B` such that the structures `σ.J (φ p)`, the same at
every domain point, with the Hamiltonians `K_s = K_t = 0`, satisfy `IsUniformFloerData` on
`U × ℝ²` over the window `U × ℝ²`, and so, by `IsUniformFloerData.mono`, over every smaller
window. -/
theorem exists_isUniformFloerData_J_comp [CompactSpace M] (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U : Set P} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c B, σ.isNondegenerate.IsUniformFloerData e
      (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (U ×ˢ univ) U univ c B := by
  obtain ⟨c, hc, hJc⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le he
  exact ⟨c, 0,
    { isOpen := hU.prod isOpen_univ
      prod_subset := subset_rfl
      contDiffOn_almostComplex := σ.contDiffOn_almostComplexInChartAt_uncurry_J_comp hφ
      contDiffOn_hamiltonianVectorField_s α :=
        ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α
      contDiffOn_hamiltonianVectorField_t α :=
        ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α
      tames p _ _ _ := σ.tames_symplecticFormAt_J (φ p)
      pos := hc
      mul_norm_sq_le p _ _ _ := hJc (φ p)
      norm_le_s _ _ _ _ x := ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x
      norm_le_t _ _ _ _ x := ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x }⟩

end Floer.JHSimplex

end SymplecticGeometry

end
