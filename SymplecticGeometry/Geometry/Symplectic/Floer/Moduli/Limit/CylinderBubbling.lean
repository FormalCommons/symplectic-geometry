/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Manifold.TendstoLocallyC1On
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderIntegrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRegularity

/-!
# Convergence off bubbling points on the cylinders of a sequence of trajectories

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M` with a closed
nondegenerate two-form `ω`, and let `x_ν` be Floer trajectories of type `(σ, γx, γy ν, β ν)` with
energies `Trajectory.energy` at most `E₀`. For every `ν` pick a cylinder `i_ν` of `x_ν` and a
shift `c_ν`, and look at the shifted cylinder maps `u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)`.
This file proves that, with a threshold `δ > 0` chosen before the sequence, along a subsequence the
starting points `ℓ_{i_ν}(c_ν)` of the shifted flow lines converge to the starting point of a flow
line `ℓ` of the simplex (constant if it starts at a vertex), and the maps `u_ν` converge off the
translates `Z + (0, k)` of a finite set `Z` of the strip `ℝ × [0, 1)`, in `C¹` on compact sets, to
a solution `v` of the Floer equation along `ℓ`; every point of `Z` carries a mass at least `δ`, and
the energy of `v` over the strip plus the masses is at most `E₀`.

## Main results

* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`,
  in the namespace `SymplecticGeometry.Floer.Trajectory`: the theorem above.
* `SymplecticGeometry.Floer.Trajectory.floerEnergyDensity_cylinderMap_comp_add` and
  `SymplecticGeometry.Floer.Trajectory.setIntegral_floerEnergyDensity_cylinderMap_comp_add`: the
  energy density of a shifted cylinder is that of the cylinder composed with a translation, so its
  energy over `S × T` is that of the cylinder over `(c + S) × T`.

## Proof

The theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset`, in the
namespace `SymplecticGeometry.Floer.JHSimplex`, of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRegularity` gives the result for
the data `σ.cylinderJ φ r`, `σ.cylinderKt φ r` along the flow lines through the points `φ r` of a
parametrization `φ` of the simplex, smooth on an open set `U` and onto the simplex from a compact
`C ⊆ U`. Here `φ` is the map of
`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`. For each `ν` choose
`r_ν ∈ C` with `φ r_ν = ℓ_{i_ν}(c_ν)` (`Floer.Trajectory.exists_mem_cylinderKt_eq`); then
`u_ν` solves the Floer equation for the data at `r_ν`
(`Floer.Trajectory.isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt`), and its energy
density is that of the cylinder `i_ν` translated by `(c_ν, 0)` (Tau Ceti's
`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_add_right`). So it is integrable over the strip
(`Floer.Trajectory.integrableOn_floerEnergyDensity_cylinderMap`) with integral at most the energy
of the cylinder, which is at most that of the trajectory. The limit data at `p₀` are those along
the flow line through `φ p₀` (`Floer.JHSimplex.cylinderJ_def`, `Floer.JHSimplex.cylinderKt_def`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The energy density of the shifted map `(s, t) ↦ x.cylinderMap i (c + s, t)` of a cylinder of a
trajectory, for the Hamiltonian along the shifted flow line, is the energy density of the cylinder
composed with the translation by `(c, 0)`. -/
theorem floerEnergyDensity_cylinderMap_comp_add
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (x : Trajectory σ γx γy β) (i : Fin (x.domain.length + 1)) (c : ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
        (fun w ↦ x.cylinderMap i (c + w.1, w.2)) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i) ∘ (· + (c, 0)) := by
  have hshift (w : ℝ × ℝ) : (c + w.1, w.2) = w + (c, 0) := by
    ext <;> simp [add_comm]
  funext w
  simp only [hshift, comp_apply]
  exact ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) _ _ (c, 0) w

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The energy of the shifted map `(s, t) ↦ x.cylinderMap i (c + s, t)` of a cylinder of a
trajectory over `S × T` is the energy of the cylinder over `(c + S) × T`. -/
theorem setIntegral_floerEnergyDensity_cylinderMap_comp_add
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (x : Trajectory σ γx γy β) (i : Fin (x.domain.length + 1)) (c : ℝ) (S T : Set ℝ) :
    ∫ w in S ×ˢ T, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
        (fun w ↦ x.cylinderMap i (c + w.1, w.2)) w =
      ∫ w in ((c + ·) '' S) ×ˢ T, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) w := by
  have hS : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (((c + ·) '' S) ×ˢ T) = S ×ˢ T := by
    ext w
    simp [add_comm]
  rw [x.floerEnergyDensity_cylinderMap_comp_add, ← hS, comp_def,
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (c, 0)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (c, 0))]

/-- The energy density of the shifted map `(s, t) ↦ x.cylinderMap i (c + s, t)` of a cylinder of a
trajectory, for the Hamiltonian along the shifted flow line, is integrable over the strip
`ℝ × [0, 1)`, and its integral there is at most the energy of the trajectory. -/
theorem integrableOn_floerEnergyDensity_cylinderMap_comp_add_and_setIntegral_le_energy
    (hω : ω.IsClosed)
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (x : Trajectory σ γx γy β)
    (i : Fin (x.domain.length + 1)) (c : ℝ) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
        (fun w ↦ x.cylinderMap i (c + w.1, w.2))) (univ ×ˢ Ico 0 1) ∧
      ∫ w in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
        (fun w ↦ x.cylinderMap i (c + w.1, w.2)) w ≤ x.energy := by
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
    (x.cylinderMap i)
  -- The strip is invariant under translations in `s`.
  have hS : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico (0 : ℝ) 1) = univ ×ˢ Ico 0 1 := by
    ext w
    simp
  have hint : IntegrableOn f (univ ×ˢ Icc 0 1) :=
    x.integrableOn_floerEnergyDensity_cylinderMap hω i
  have hint' : IntegrableOn f (univ ×ˢ Ico 0 1) :=
    hint.mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  refine ⟨?_, ?_⟩
  · rw [x.floerEnergyDensity_cylinderMap_comp_add, ← hS]
    exact ((measurePreserving_add_right volume (c, 0)).integrableOn_comp_preimage
      (measurableEmbedding_addRight (c, 0))).2 hint'
  · rw [x.setIntegral_floerEnergyDensity_cylinderMap_comp_add,
      image_univ_of_surjective (add_left_surjective c)]
    calc ∫ w in univ ×ˢ Ico 0 1, f w ≤ ∫ w in univ ×ˢ Icc 0 1, f w :=
          setIntegral_mono_set hint (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg i))
            (.of_forall fun w hw ↦ prod_mono subset_rfl Ico_subset_Icc_self hw)
      _ = x.cylinderEnergy i := (x.cylinderEnergy_def i).symm
      _ ≤ x.energy := x.cylinderEnergy_le_energy i

/-- **Convergence off bubbling points on the cylinders of a sequence of trajectories.** Let `M`
be a compact boundaryless Hausdorff manifold with a closed two-form `ω`, `σ` a family of Floer
data over the `n`-simplex, and `e : M → F` an injective `C¹` map into a normed space. There is a
threshold `δ > 0` with the following property.

Let `x_ν` be trajectories of type `(σ, γx, γy ν, β ν)` with energies at most `E₀`, and for every `ν`
let `i_ν` be a cylinder of `x_ν` and `c_ν` a real. Write
`u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)`
for the shifted cylinder maps and `K_ν (s, t) = σ.flowLineHamiltonian ℓ_ν (c_ν + s, t)` for the
Hamiltonians along the shifted flow lines, `ℓ_ν` being the flow line of the cylinder `i_ν`. Then
there are a subsequence, a flow line `ℓ` of the simplex whose starting point `ℓ 0` is the limit of
the points `ℓ_ν (c_ν)` along it, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z δ ≤ E₀`, a map
`v` of period one in `t` and masses `m` such that, writing `G` for the complement of the
translates `Z + (0, k)` of `Z`, along the subsequence

* every disc about a point of `Z` eventually carries energy at least `δ`, and the energy densities
  are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the `u_ν` converge to `v` on `G`: locally uniformly after `e`,
  pointwise in `M`, and with the derivatives of their coordinate expressions in the chart at every
  point of `M`, locally uniformly where `v` lies in the chart source;
* `v` solves on `G` the Floer equation along `ℓ`, for the structures `σ.J (ℓ s)` and the
  Hamiltonian `σ.flowLineHamiltonian ℓ`, and on `G` the energy densities converge locally
  uniformly to that of `v`;
* the energy density of `v` is integrable over the strip;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies over the disc `B_ε(z)`
  converge to `m z` plus the energy of `v` over the punctured disc `B_ε(z) \ {z}`;
* the energy of `v` over the strip and the masses together are at most `E₀`.

The threshold depends on `σ` and on the auxiliary map `e`, and not on the trajectories. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset
    (hω : ω.IsClosed) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀
      ⦃γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)⦄
      ⦃x : (k : ℕ) → Trajectory σ γx (γy k) (β k)⦄ ⦃i : (k : ℕ) → Fin ((x k).domain.length + 1)⦄
      ⦃c : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ k, (x k).energy ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (ℓ : SimplexFlowLine n) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (m : ℝ × ℝ → ℝ),
        StrictMono ψ ∧
        Tendsto (fun j ↦ (x (ψ j)).flowLine (i (ψ j)) (c (ψ j))) atTop (𝓝 (ℓ 0)) ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ j in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ j)).flowLine (i (ψ j))) (c (ψ j) + w.1, w.2))
            (fun w ↦ (x (ψ j)).cylinderMap (i (ψ j)) (c (ψ j) + w.1, w.2)) y) ∧
        (∀ L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ j, ∀ y ∈ L, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ j)).flowLine (i (ψ j))) (c (ψ j) + w.1, w.2))
            (fun w ↦ (x (ψ j)).cylinderMap (i (ψ j)) (c (ψ j) + w.1, w.2)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyC1On I e
          (fun j w ↦ (x (ψ j)).cylinderMap (i (ψ j)) (c (ψ j) + w.1, w.2)) v
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap) ∧
        TendstoLocallyUniformlyOn
          (fun j ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ j)).flowLine (i (ψ j))) (c (ψ j) + w.1, w.2))
            (fun w ↦ (x (ψ j)).cylinderMap (i (ψ j)) (c (ψ j) + w.1, w.2)))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun j ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (ψ j)).flowLine (i (ψ j))) (c (ψ j) + w.1, w.2))
              (fun w ↦ (x (ψ j)).cylinderMap (i (ψ j)) (c (ψ j) + w.1, w.2)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y) +
          ∑ z ∈ Z, m z ≤ E₀ := by
  classical
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U := hφ.of_le (by simp)
  open JHSimplex in
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset
      σ he he_inj hU hCU hC hφ hφC
  refine ⟨δ, hδ, fun γy β x i c E₀ hE ↦ ?_⟩
  -- The parameters of the shifted cylinders.
  choose r hrC hr' hKt using fun k ↦ (x k).exists_mem_cylinderKt_eq hφC (i k) (c k)
  have hbd (k : ℕ) := integrableOn_floerEnergyDensity_cylinderMap_comp_add_and_setIntegral_le_energy
    hω (x k) (i k) (c k)
  obtain ⟨ψ, p₀, Z, v, m, hψ, hp₀C, hp₀, hZ, hcard, hconc, hbdd, hv, hvper, hconv, hvfl, hdens,
      hvint, hδm, hm, hmE⟩ :=
    h (p := r) (u := fun k w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) (E₀ := E₀) hrC
      (fun k ↦ (x k).contMDiff_cylinderMap_comp_add (i k) (c k))
      (fun k s t ↦ (x k).cylinderMap_add_one (i k) _ _)
      (fun k z ↦ (x k).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i k) (hr' k) z)
      (fun k ↦ by rw [hKt]; exact (hbd k).1)
      (fun k ↦ by rw [hKt]; exact (hbd k).2.trans (hE k))
  -- The limit data are those along the flow line through `φ p₀`.
  set ℓ : SimplexFlowLine n := SimplexFlowLine.through (φ p₀ : Fin n → ℝ) (φ p₀).property
  have hJ₀ : σ.cylinderJ (I := I) φ p₀ = fun y ↦ (σ.J (ℓ.curve y.1)).almostComplexStructureAt := by
    rw [JHSimplex.cylinderJ_def]
  have hK₀ : σ.cylinderKt φ p₀ = σ.flowLineHamiltonian ℓ := by
    rw [JHSimplex.cylinderKt_def]
  have hstart : Tendsto (fun j ↦ (x (ψ j)).flowLine (i (ψ j)) (c (ψ j))) atTop (𝓝 (ℓ 0)) := by
    rw [SimplexFlowLine.through_apply_zero]
    simp only [← hr']
    exact ((hφ.continuousOn.continuousAt (hU.mem_nhds (hCU hp₀C))).tendsto).comp hp₀
  simp only [hKt, hK₀] at hconc hbdd hdens hm hmE hvint
  simp only [hJ₀, hK₀] at hvfl
  exact ⟨ψ, ℓ, Z, v, m, hψ, hstart, hZ, hcard, hconc, hbdd, hv, hvper, hconv, hvfl, hdens, hvint,
    hδm, hm, hmE⟩

end SymplecticGeometry.Floer.Trajectory

end
