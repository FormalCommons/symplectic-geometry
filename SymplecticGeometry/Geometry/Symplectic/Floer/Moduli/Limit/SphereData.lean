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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import TauCeti.Analysis.Complex.EquivRealProd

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

* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_J_comp`: if `φ` is `Cᵏ` on a set
  `U`, the structures `σ.J (φ p)`, read in the charts of `M`, are `Cᵏ` jointly in
  `(p, z) ∈ U × ℝ²` and the point of the chart.
* `Floer.JHSimplex.exists_isUniformFloerData_J_comp`: on a compact `M`, for a `C¹` map
  `e : M → F` and `φ` that is `C²` on an open set `U`, the data `σ.J ∘ φ`, `0`, `0` satisfy
  `IsUniformFloerData` on `U × ℝ²` over the window `U × ℝ²`.
* `Floer.JHSimplex.exists_isUniformFloerData_J_comp_closedBall` and
  `Floer.JHSimplex.exists_pos_subset_ball_isUniformFloerData_J_comp_closedBall`: for such a `φ`
  and a set `C ⊆ U`, the same data over the window `C × closedBall 0 S`, for a given radius `S`,
  or for a radius `S > 0` whose open ball holds a given finite set `Z`.
* `Floer.JHSimplex.exists_isCompact_forall_eq_isUniformFloerData_closedBall`: for a sequence
  `b_k` of points of the simplex and a finite set `Z` of `ℝ²`, a parametrization `φ` of the
  simplex with parameters `p_k` over `b_k` in a compact set `C`, and data `σ.J ∘ φ` uniform over
  `C × closedBall 0 S` for a radius `S` with `Z ⊆ ball 0 S`. The proofs on spheres in
  `Limit/SphereRootNeck.lean` and `Limit/SphereBubbleTree/Attachment.lean` start from it, as
  those on the shifted cylinders start from
  `Floer.Trajectory.exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`.
* `Floer.JHSimplex.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall`:
  for a radius `R`, a parametrization `φ` of the simplex by a compact set `C` that gives every
  sequence of the simplex parameters with a convergent subsequence, data `σ.J ∘ φ` uniform over
  `C × closedBall 0 R`, and the inclusion in `closedBall 0 R` of the preimage of the complex disc
  of radius `R`. These depend only on `σ`, `e` and `R`, so that the thresholds of the proofs on
  spheres in `Limit/SphereRootNeck.lean`, `Limit/SphereBubbleTree/Neck.lean` and
  `Limit/SphereCompactness.lean` are fixed before the spheres.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function Metric Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer.JHSimplex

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

/-- **The data of the sphere components over a set of parameters and a closed ball.** On a compact
manifold `M`, for a `C¹` map `e : M → F` into a normed space, a map `φ` that is `C²` on an open
set `U` of parameters, a set `C ⊆ U` and a radius `S`, there are constants `c` and `B` such that
the structures `σ.J (φ p)`, the same at every domain point, with the Hamiltonians
`K_s = K_t = 0`, satisfy `IsUniformFloerData` on `U × ℝ²` over the window `C × closedBall 0 S`. -/
theorem exists_isUniformFloerData_J_comp_closedBall [CompactSpace M] (σ : JHSimplex ω n)
    {φ : P → orderPolytope (Fin n)} {U C : Set P} (hU : IsOpen U) (hCU : C ⊆ U)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (S : ℝ) :
    ∃ c B, σ.isNondegenerate.IsUniformFloerData e
      (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (U ×ˢ univ) C (closedBall 0 S) c B := by
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU hφ he
  exact ⟨c, B, hF.mono hCU (subset_univ _)⟩

/-- **The data of the sphere components over a set of parameters and a ball about a finite set.**
On a compact manifold `M`, for a `C¹` map `e : M → F` into a normed space, a map `φ` that is `C²`
on an open set `U` of parameters, a set `C ⊆ U` and a finite set `Z` of `ℝ²`, there are a radius
`S > 0` with `Z ⊆ ball 0 S` and constants `c` and `B` such that the structures `σ.J (φ p)`, the
same at every domain point, with the Hamiltonians `K_s = K_t = 0`, satisfy `IsUniformFloerData`
on `U × ℝ²` over the window `C × closedBall 0 S`. The radius is positive even for `Z = ∅`, so
the window is not empty when `C` is not. -/
theorem exists_pos_subset_ball_isUniformFloerData_J_comp_closedBall [CompactSpace M]
    (σ : JHSimplex ω n) {φ : P → orderPolytope (Fin n)} {U C : Set P} (hU : IsOpen U)
    (hCU : C ⊆ U) (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (Z : Finset (ℝ × ℝ)) :
    ∃ S c B, 0 < S ∧ (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧ σ.isNondegenerate.IsUniformFloerData e
      (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (U ×ˢ univ) C (closedBall 0 S) c B := by
  obtain ⟨S, hS, hZS⟩ := Z.finite_toSet.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_J_comp_closedBall hU hCU hφ he S
  exact ⟨S, c, B, hS, hZS, hF⟩

/-- **Uniform data of the sphere components over a ball about a finite set.** Let `M` be a
compact manifold, `σ` a family of Floer data over the `n`-simplex, and `e : M → F` a `C¹` map
into a normed space. For points `b_k` of the simplex and a finite set `Z` of `ℝ²`, there are a
compact set `C` of parameters, a map `φ` from the parameters to the simplex, parameters `p_k ∈ C`,
a radius `S`, constants `c`, `B` and a set `W` such that:

* `φ p_k = b_k`;
* `Z` lies in the open ball `ball 0 S`;
* the structures `σ.J (φ p)`, the same at every domain point, with the Hamiltonians
  `K_s = K_t = 0`, satisfy `IsUniformFloerData` on `W` over the window `C × closedBall 0 S`, with
  the constants `c` and `B`.

The map `φ` is that of `SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`, and
the bounds are those of `exists_isUniformFloerData_J_comp`. -/
theorem exists_isCompact_forall_eq_isUniformFloerData_closedBall [CompactSpace M]
    (σ : JHSimplex ω n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (b : ℕ → orderPolytope (Fin n)) (Z : Finset (ℝ × ℝ)) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n))
      (p : ℕ → Fin (n + 1) → ℝ) (S c B : ℝ) (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧ (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b k) ∧ (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧
      σ.isNondegenerate.IsUniformFloerData e
        (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) W
        C (closedBall 0 S) c B := by
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨S, c, B, -, hS, hF⟩ :=
    σ.exists_pos_subset_ball_isUniformFloerData_J_comp_closedBall hU hCU (hφ.of_le (by simp)) he Z
  exact ⟨C, φ, p, S, c, B, _, hC, hpC, hφp, hS, hF⟩

/-- **Uniform data of the sphere components over the preimage of a complex disc.** Let `M` be a
compact manifold, `σ` a family of Floer data over the `n`-simplex, `e : M → F` a `C¹` map into a
normed space, and `R` a radius. There are a compact set `C` of parameters, a map `φ` from the
parameters to the simplex, constants `c`, `B` and a set `W` such that:

* every sequence `b_k` of points of the simplex has parameters `p_k ∈ C` with `φ p_k = b_k`, and a
  point `p₀ ∈ C` and a strictly monotone `ψ` such that `p_{ψ k}` tends to `p₀` and `b_{ψ k}` to
  `φ p₀`;
* the structures `σ.J (φ p)`, the same at every domain point, with the Hamiltonians
  `K_s = K_t = 0`, satisfy `IsUniformFloerData` on `W` over the window `C × closedBall 0 R`, with
  the constants `c` and `B`;
* the points of `ℝ²` whose complex coordinate has norm less than `R` lie in `closedBall 0 R`.

None of these depends on a sequence of points of the simplex. The map `φ` is that of
`SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`, and the bounds
are those of `exists_isUniformFloerData_J_comp`. -/
theorem exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall
    [CompactSpace M] (σ : JHSimplex ω n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (R : ℝ) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)) (c B : ℝ)
      (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧
      (∀ b : ℕ → orderPolytope (Fin n), ∃ (p : ℕ → Fin (n + 1) → ℝ) (p₀ : Fin (n + 1) → ℝ)
        (ψ : ℕ → ℕ), (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b k) ∧ p₀ ∈ C ∧ StrictMono ψ ∧
        Tendsto (p ∘ ψ) atTop (𝓝 p₀) ∧
        Tendsto (b ∘ ψ) atTop (𝓝 (φ p₀))) ∧
      σ.isNondegenerate.IsUniformFloerData e
        (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) W
        C (closedBall 0 R) c B ∧
      Complex.equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R ⊆ closedBall 0 R := by
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ :=
    exists_isCompact_forall_exists_tendsto_subseq_orderPolytope n
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_J_comp_closedBall hU hCU (hφ.of_le (by simp))
    he R
  exact ⟨C, φ, c, B, _, hC, hφC, hF, fun y hy ↦
    setOf_norm_equivRealProdCLM_symm_le_subset_closedBall R (mem_ball_zero_iff.1 hy).le⟩

end SymplecticGeometry.Floer.JHSimplex

end
