/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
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

* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_J_comp`: if `φ` is `Cᵏ` on a set
  `U`, the structures `σ.J (φ p)`, read in the charts of `M`, are `Cᵏ` jointly in
  `(p, z) ∈ U × ℝ²` and the point of the chart.
* `Floer.JHSimplex.exists_isUniformFloerData_J_comp`: on a compact `M`, for a `C¹` map
  `e : M → F` and `φ` that is `C²` on an open set `U`, the data `σ.J ∘ φ`, `0`, `0` satisfy
  `IsUniformFloerData` on `U × ℝ²` over the window `U × ℝ²`.
* `Floer.JHSimplex.exists_isUniformFloerData_J_comp_closedBall`: for such a `φ` and a set
  `C ⊆ U`, the same data over the window `C × closedBall 0 S`, for a given radius `S`.
* `Floer.JHSimplex.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall`:
  for a radius `R`, a parametrization `φ` of the simplex by a compact set `C` that gives every
  sequence of the simplex parameters with a convergent subsequence, data `σ.J ∘ φ` uniform over
  `C × closedBall 0 R`, and the inclusion in `closedBall 0 R` of the preimage of the complex disc
  of radius `R`. These depend only on `σ`, `e` and `R`, so that the thresholds of the proofs on
  spheres in `Limit/SphereRootNeck.lean`, `Limit/SphereBubbleTree/Neck.lean`,
  `Limit/SphereBubbleTree/Attachment.lean` and `Limit/SphereCompactness.lean` are fixed before
  the spheres.
* `Floer.JHSimplex.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint`: the
  readings of smooth spheres, pseudoholomorphic for `σ.J b_k` with `b_k = φ p_k`, in a chart of
  the Riemann sphere are `C³`, solve the Floer equation for the data `σ.J (φ p_k)`, `0`, `0`, and
  have integrable energy density, in the form that the parametric theorems on bubble trees take.
* `Floer.JHSimplex.exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_onePoint`:
  the data uniform over `C × closedBall 0 R` above, together with, for any such spheres,
  parameters in `C` over their structures at which their readings have this regularity on the
  preimage of the complex disc of radius `R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function Metric Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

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
  exact ⟨C, φ, c, B, _, hC, hφC, hF,
    Complex.preimage_equivRealProdCLM_symm_ball_subset_closedBall R⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- **The readings of the spheres solve the Floer equation for the data of the simplex.** Let
`w_k` be smooth spheres, pseudoholomorphic for the complex structure of the Riemann sphere and the
structures `σ.J b_k`, let `p_k` be parameters with `φ p_k = b_k`, and let `c : ℂ → OnePoint ℂ` be
the restriction to `ℂ` of a Möbius transformation, such as the affine chart or the chart
`invChart.symm` at `∞`. Then, on every set `U` of `ℝ²` and for every `k`, the reading
`y ↦ w_k (c y)` in the real coordinates `Complex.equivRealProdCLM` is `C³`, solves the Floer
equation for the data `σ.J (φ p_k)`, `0`, `0`: its perturbed derivative with zero Hamiltonians is
complex linear for `σ.J (φ p_k)`, and has its Floer energy density with zero Hamiltonians
integrable on `U`. These are the regularity, equation and integrability hypotheses, stated
eventually in `k`, of the parametric theorems on bubble levels and trees for the data of
`exists_isUniformFloerData_J_comp`. -/
theorem eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint
    (σ : JHSimplex ω n) {b : ℕ → orderPolytope (Fin n)} {w : ℕ → OnePoint ℂ → M}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J (b k)) (w k))
    {φ : P → orderPolytope (Fin n)} {p : ℕ → P} (hφp : ∀ k, φ (p k) = b k)
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    (U : Set (ℝ × ℝ)) :
    (∀ᶠ k in atTop,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y))) U) ∧
    (∀ᶠ k in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.J (φ (p k))).almostComplexStructureAt (w k (c (Complex.equivRealProdCLM.symm y))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y))) y).toLinearMap) ∧
    ∀ᶠ k in atTop, MeasureTheory.IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y)))) U :=
  ⟨.of_forall fun k ↦
    ((contMDiff_of_onePoint_of_exists_forall_eq_smul (hw k) hc).of_le (by simp)).contMDiffOn,
    .of_forall fun k y _ ↦ by
      simpa only [hφp] using
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul ω
          (hhol k) hc y,
    .of_forall fun k ↦
      (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul (hw k)
        hc).integrableOn⟩

/-- **Uniform data and the regularity of the readings of spheres, in parametric form.** Let `M` be
a compact manifold, `σ` a family of Floer data over the `n`-simplex, `e : M → F` a `C¹` map into a
normed space, and `R` a radius. There are a compact set `C` of parameters, a map `φ` from the
parameters to the simplex, constants `c₁`, `B` and a set `W` such that the structures
`σ.J (φ p)`, the same at every domain point, with zero Hamiltonians, satisfy `IsUniformFloerData`
on `W` over the window `C × closedBall 0 R`, the points of `ℝ²` whose complex coordinate has norm
less than `R` lie in `closedBall 0 R`, and the following holds. Let `w_k` be smooth spheres,
pseudoholomorphic for the complex structure of the Riemann sphere and the structures `σ.J b_k`,
and let `c : ℂ → OnePoint ℂ` be the restriction to `ℂ` of a Möbius transformation. Then there are
parameters `p_k ∈ C` with `φ p_k = b_k` such that, on the preimage of the complex disc of radius
`R` and eventually in `k`, the readings `y ↦ w_k (c y)` in the real coordinates
`Complex.equivRealProdCLM` are `C³`, solve the Floer equation for the structures `σ.J (φ p_k)`
with zero Hamiltonians, and have integrable energy density.

These are the data and the hypotheses on the maps that the parametric theorems on bubble levels
and trees take; the data depend only on `σ`, `e` and `R`, not on the spheres. -/
theorem exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_onePoint
    [CompactSpace M] (σ : JHSimplex ω n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (R : ℝ) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)) (c₁ B : ℝ)
      (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧
      σ.isNondegenerate.IsUniformFloerData e
        (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) W
        C (closedBall 0 R) c₁ B ∧
      Complex.equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R ⊆ closedBall 0 R ∧
      ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        OnePoint.almostComplexStructure (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∃ p : ℕ → Fin (n + 1) → ℝ, (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b k) ∧
        (∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
          (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y)))
          (Complex.equivRealProdCLM.symm ⁻¹' ball 0 R)) ∧
        (∀ᶠ k in atTop, ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J (φ (p k))).almostComplexStructureAt
              (w k (c (Complex.equivRealProdCLM.symm y))))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y))) y).toLinearMap) ∧
        ∀ᶠ k in atTop, MeasureTheory.IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (c (Complex.equivRealProdCLM.symm y))))
          (Complex.equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R) := by
  obtain ⟨C, φ, c₁, B, W, hC, hφC, hF, hDR⟩ :=
    σ.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall he R
  refine ⟨C, φ, c₁, B, W, hC, hF, hDR, fun b w hw hhol c hc ↦ ?_⟩
  obtain ⟨p, -, -, hpC, hφp, -⟩ := hφC b
  exact ⟨p, hpC, hφp,
    σ.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint hw hhol hφp hc _⟩

end SymplecticGeometry.Floer.JHSimplex

end
