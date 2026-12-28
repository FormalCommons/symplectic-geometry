/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Puncture
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderSmooth
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import SymplecticGeometry.Topology.Algebra.Order.Floor

/-!
# The limit cylinder of a level, made smooth, is still the limit of the level

Let `x_k` be Floer trajectories, `i_k` a cylinder of `x_k` and `c_k` a shift, and suppose that the
shifted cylinder maps converge, off the translates `Z + (0, n)` of a finite set `Z` of the strip
`ℝ × [0, 1)`, to a limit `v` with masses `m`, as
`SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit` records, in a compact manifold `M`.
The limit `v` is only known off these translates. This file shows that it has a limit at every
point, by the removal of singularities for Floer solutions of finite energy. Changing `v` at the
translates of the points of `Z` to these limits then gives a smooth map `v'` of period one in `t`
that solves the Floer equation everywhere (`Limit/CylinderSmooth.lean`), and the level still
converges to `v'`, with the same set `Z` and the same masses.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `IsCylinderLevelLimit.exists_tendsto_nhdsNE`: the limit of a level has a limit in the
  punctured neighbourhoods of every point;
* `IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero`: the limit of a level can be
  replaced by a smooth solution of the Floer equation of period one in `t`, equal to it off the
  translates of `Z` and equal to its limit at every point, which is again the limit of the level.

## Proof

Near a point `y₀`, the other points do not lie over `Z`
(`SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`), so on a small punctured disc about `y₀`
the map `v` solves the Floer equation along `ℓ`; it is `C³` there by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), and its energy
density is integrable there by periodicity
(`TauCeti.SmoothTwoForm.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic`). The data
along `ℓ` are uniformly tame and bounded
(`Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le`,
`Floer.JHSimplex.exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le`), so
`TauCeti.SmoothTwoForm.IsNondegenerate.isUniformFloerData_const` applies, and the existence of a
limit at a puncture,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData`
(`Compactness/Neck/Puncture.lean`), gives the limit at `y₀`.

The smooth map is given by `exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto`, in the same
namespace, applied to the fields of the limit. Since it agrees with `v` off the translates of `Z`
and has period one in `t`, the level still converges to it
(`SymplecticGeometry.Floer.Trajectory.IsCylinderLevelLimit.congr_of_eqOn`). Being continuous, it
is at every point the limit of `v`, since the punctured neighbourhoods of a point eventually avoid
the translates of `Z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 4.6 (bubbling off finitely many points).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F' : Type*}
  [NormedAddCommGroup F'] {e : M → F'} {δ E₀ : ℝ}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
  {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)} {i : (k : ℕ) → Fin ((x k).domain.length + 1)}
  {c : ℕ → ℝ} {ℓ : SimplexFlowLine n} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}

/-- **The limit cylinder of a level has a limit at every point.** Let `M` be compact, `e : M → F'`
an injective `C¹` map into a normed space, and let a level of cylinders of trajectories converge
to `v`, with flow line `ℓ`, bubbling points `Z` and masses `m` (`IsCylinderLevelLimit`). Then `v`
has a limit in the punctured neighbourhoods of every point of the plane, in particular at every
point of `Z`. -/
theorem IsCylinderLevelLimit.exists_tendsto_nhdsNE [CompactSpace M] [NormedSpace ℝ F']
    (h : IsCylinderLevelLimit e δ E₀ x i c ℓ Z v m) (he : ContMDiff I 𝓘(ℝ, F') 1 e)
    (he_inj : Injective e) (y₀ : ℝ × ℝ) : ∃ q, Tendsto v (𝓝[≠] y₀) (𝓝 q) := by
  set G := {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  set J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y) :=
    fun z ↦ (σ.J (ℓ.curve z.1)).almostComplexStructureAt
  -- The structures and the Hamiltonian vector fields along `ℓ`, read in charts, are smooth.
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ (ℓ.curve z.1 : Fin n → ℝ)) := by
    simp only [SimplexFlowLine.coe_curve_apply]
    exact ℓ.contDiff.comp contDiff_fst
  have hJ (k : ℕ∞) (α : M) : ContDiffOn ℝ k (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target) :=
    σ.contDiffOn_almostComplexInChartAt_J_comp (g := fun z : ℝ × ℝ ↦ ℓ.curve z.1)
      ((hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn) α
  have hXt (k : ℕ∞) (α : M) : ContDiffOn ℝ k
      (ω.hamiltonianVectorFieldInChartAt α (σ.flowLineHamiltonian ℓ))
      (univ ×ˢ (extChartAt I α).target) := by
    rw [JHSimplex.flowLineHamiltonian_def]
    exact σ.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp
      (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn contDiff_snd.contDiffOn α
  -- A disc of radius at most `1` about `y₀` whose other points do not lie over `Z`.
  obtain ⟨r₀, hr₀, hr₀G⟩ : ∃ r > 0, ball y₀ r \ {y₀} ⊆ G := by
    have h := eventually_nhdsNE_fract_snd_notMem Z y₀
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, fun y hy ↦ h y hy.1 hy.2⟩
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hrG : ball y₀ r \ {y₀} ⊆ G :=
    (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))).trans hr₀G
  -- On the punctured disc, `v` is `C³` by elliptic regularity.
  have hD : IsOpen (ball y₀ r \ {y₀}) := isOpen_ball.sdiff isClosed_singleton
  have hsub (α : M) : (ball y₀ r \ {y₀}) ×ˢ (extChartAt I α).target ⊆
      univ ×ˢ (extChartAt I α).target := prod_mono (subset_univ _) subset_rfl
  have hfl : ∀ y ∈ ball y₀ r \ {y₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (v y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap :=
    fun y hy ↦ h.isComplexLinearMap y (hrG hy)
  have hv3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v (ball y₀ r \ {y₀}) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (ℓ := 3) hD
      (fun α ↦ (hJ 3 α).mono (hsub α))
      (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α ↦ (hXt 3 α).mono (hsub α)) (h.contMDiffOn.mono hrG) hfl
  -- The energy density of `v` is integrable on the disc, inside the strip of height two.
  have hint := ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic y₀.2 (fun _ _ ↦ rfl)
    (σ.flowLineHamiltonian_add_one ℓ) h.periodic h.integrableOn
  -- The data along `ℓ` are uniformly tame and bounded.
  obtain ⟨c', hc', hJc⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le he
  obtain ⟨B, hB₀, hB⟩ := σ.exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le he
  have hF := SmoothTwoForm.IsNondegenerate.isUniformFloerData_const (hω := σ.isNondegenerate)
    (e := e) (J := J) (Ks := fun _ _ ↦ 0) (Kt := σ.flowLineHamiltonian ℓ) (B := B) isOpen_univ
    (subset_univ (closedBall y₀ r)) (hJ 2)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (hXt 2) (fun z _ ↦ σ.tames_symplecticFormAt_J _) hc' (fun z _ ↦ hJc _)
    (fun _ _ y ↦ (ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e y).trans hB₀)
    (fun z _ y ↦ by
      rw [show σ.flowLineHamiltonian ℓ z = -σ.H (ℓ.curve z.1) z.2 from
        funext (σ.flowLineHamiltonian_apply ℓ z)]
      exact hB _ _ y) (univ : Set ℝ)
  exact σ.isNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData
    (fun y ↦ (he.mdifferentiable one_ne_zero) y) he_inj hF (mem_univ 0) hr hv3 hfl
    (hint.mono_set ((ball_subset_ball (min_le_right _ _)).trans
      (ball_subset_univ_prod_Ioo_sub_add y₀ 1)))

/-- **The limit cylinder of a level, made smooth.** Let `M` be compact, `e : M → F'` an injective
`C¹` map into a normed space, and let a level of cylinders of trajectories converge to `v`, with
flow line `ℓ`, bubbling points `Z` and masses `m` (`IsCylinderLevelLimit`). Then there is a map
`v'` that

* agrees with `v` at every `y` with `(y.1, Int.fract y.2) ∉ Z`;
* has period one in `t`, is smooth, and solves the Floer equation for the structures
  `σ.J (ℓ.curve s)` and the Hamiltonian `σ.flowLineHamiltonian ℓ` everywhere, in the form
  `floerOperator … = 0`;
* is, at every point of the plane, the limit of `v` in the punctured neighbourhoods of that point;
* is again the limit of the level, with the same flow line, bubbling points and masses. -/
theorem IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero [CompactSpace M]
    [NormedSpace ℝ F'] (h : IsCylinderLevelLimit e δ E₀ x i c ℓ Z v m)
    (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e) :
    ∃ v' : ℝ × ℝ → M,
      EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v' ∧
      (∀ z, ω.floerOperator (fun z x ↦ (σ.J (ℓ.curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian ℓ) v' z = 0) ∧
      (∀ z, Tendsto v (𝓝[≠] z) (𝓝 (v' z))) ∧
      IsCylinderLevelLimit e δ E₀ x i c ℓ Z v' m := by
  obtain ⟨v', hv'v, hper, hsm, hfl⟩ := exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto σ ℓ
    h.contMDiffOn h.periodic (fun y hy ↦ h.isComplexLinearMap y hy) h.integrableOn
    fun z _ ↦ h.exists_tendsto_nhdsNE he he_inj z
  refine ⟨v', hv'v, hper, hsm, hfl, fun z ↦ ?_, h.congr_of_eqOn hv'v hper⟩
  refine (hsm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsNE_fract_snd_notMem Z z] with y hy using hv'v hy

end SymplecticGeometry.Floer.Trajectory

end
