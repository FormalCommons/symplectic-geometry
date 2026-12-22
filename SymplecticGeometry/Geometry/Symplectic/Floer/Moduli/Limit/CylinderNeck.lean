/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The inner collars of the bubble levels of the trajectory cylinders

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, `φ` a map from
parameters to the simplex, and `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` a level of a bubble tree
(Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleLevel`) for the data `Ks = 0` and
`Kt k = σ.cylinderKt φ (p k)` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`, such as a level of the
shifted cylinder maps of a sequence of trajectories. Write `κₖ = εₖ ε'ₖ` for its composed scales
and `cₖ = sₖ + εₖ s'ₖ` for its composed centres. This file proves, when `κₖ → 0`, the hypotheses
of the inner-collar bound
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`
of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck` for such a level,
and hence that bound.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`:

* `tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_isBubbleLevel`: for maps `uₖ` that are
  differentiable and `e` continuous and injective, the energy densities of the rescaled maps
  `w ↦ uₖ(cₖ + κₖ w)`, for the rescaled data `κₖ Kt k (cₖ + κₖ w)`, converge locally uniformly off
  `Z` to the area density of `v`;
* `eventually_setIntegral_annulus_lt_atTop_of_isBubbleLevel`: if moreover the `uₖ` are `C¹` and
  the scales `κₖ` are eventually positive, then for every `η > 0` and large `R`, the inner collars
  `R κₖ / 2 ≤ |w - cₖ| ≤ 3 R κₖ / 2` of `ℂ` eventually carry energy less than `η`. The energy
  densities of the `uₖ` are continuous (`JHSimplex.continuous_floerEnergyDensity_cylinderKt`), so
  integrable on balls, which is the other hypothesis of the bound.

## Proof

The composed centres `cₖ` need not converge, so the rescaled data do not move with converging
parameters along the whole sequence. They are, however, the members of the family
`JHSimplex.rescaledKt` at the parameters `(κₖ, simplexFlow n (cₖ).1 (φ (p k)), Int.fract (cₖ).2)`
(`JHSimplex.rescaledKt_eq_mul_cylinderKt`), and the last two components lie in the compact set
`orderPolytope (Fin n) × [0, 1]`. So every subsequence has a further subsequence along which
these parameters converge, to a parameter of scale `0`, at which the family vanishes
(`JHSimplex.rescaledKt_eq_zero`). Along it,
`IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric` (in the
namespace `TauCeti.SmoothTwoForm`) of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck`, an application of
Tau Ceti's
`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`, with
the whole of `M` as the compact set, turns the `C¹` convergence of the level into the convergence
of the energy densities; its hypothesis on the Hamiltonian vector fields is
`JHSimplex.continuousOn_hamiltonianVectorFieldInChartAt_uncurry_rescaledKt`. Tau Ceti's
subsequence principle `TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq` then gives the
convergence along the whole sequence.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {P : Type*} {J₀ : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ}
  {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ}
  {a : ℝ}

/-- **The rescaled energy densities of a bubble level of the trajectory cylinders.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level for the data `Ks = 0` and
`Kt k = σ.cylinderKt φ (p k)` on a closed manifold `M`, with composed scales `κₖ = εₖ ε'ₖ → 0` and
composed centres `cₖ = sₖ + εₖ s'ₖ`, of differentiable maps `uₖ`, and let `e` be continuous and
injective.
Then off the bubbling points `Z`, the energy densities of the rescaled maps `w ↦ uₖ(cₖ + κₖ w)`, for
the rescaled data `0` and `κₖ Kt k (cₖ + κₖ w)`, converge locally uniformly to the area density of
the map `v` of the level. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_isBubbleLevel
    (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p : ℕ → P}
    (h : SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun k ↦ σ.cylinderKt φ (p k)) J₀ e u s ε w₀
      ε' s' Z v q m' a)
    (hκ : Tendsto (fun k ↦ ε k * ε' k) atTop (𝓝 0)) (hu : ∀ k, MDifferentiable 𝓘(ℝ, ℝ × ℝ) I (u k))
    (he : Continuous e) (he_inj : Injective e) :
    TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ (ε k * ε' k) * σ.cylinderKt φ (p k) (s k + ε k • s' k + (ε k * ε' k) • w) x)
        (fun w ↦ u k (s k + ε k • s' k + (ε k * ε' k) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ := by
  have hZ : IsOpen ((↑Z)ᶜ : Set (ℝ × ℝ)) := Z.finite_toSet.isClosed.isOpen_compl
  -- The point of the simplex and the time of the rescaled data, in a compact set.
  set b : ℕ → orderPolytope (Fin n) × ℝ := fun k ↦
    (⟨simplexFlow n (s k + ε k • s' k).1 (φ (p k)),
      simplexFlow_mem_orderPolytope _ (φ (p k)).property⟩, Int.fract (s k + ε k • s' k).2)
    with hb_def
  have hbK : ∀ k, b k ∈ (univ : Set (orderPolytope (Fin n))) ×ˢ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mem_univ _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine tendstoLocallyUniformlyOn_of_forall_exists_subseq hZ.isLocallyClosed fun ψ hψ ↦ ?_
  obtain ⟨b₀, -, ψ', hψ', hb⟩ :=
    (isCompact_univ.prod isCompact_Icc).tendsto_subseq (x := b ∘ ψ) fun k ↦ hbK (ψ k)
  refine ⟨ψ', hψ', ?_⟩
  have hψψ' : StrictMono (ψ ∘ ψ') := hψ.comp hψ'
  have hl := h.comp_strictMono hψψ'
  -- Along the subsequence, the parameters of the rescaled data converge to one of scale `0`.
  have hp : Tendsto (fun k ↦ (ε (ψ (ψ' k)) * ε' (ψ (ψ' k)), b (ψ (ψ' k)))) atTop
      (𝓝 ((0 : ℝ), b₀)) :=
    (hκ.comp hψψ'.tendsto_atTop).prodMk_nhds hb
  have hdens := hl.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric
    (Ks' := fun _ _ _ ↦ (0 : ℝ)) (Kt' := σ.rescaledKt) (W := univ) hp
    (fun _ ↦ by simp only [comp_apply, mul_zero])
    (fun _ ↦ by simp only [comp_apply, hb_def, rescaledKt_eq_mul_cylinderKt]) rfl
    (σ.rescaledKt_eq_zero rfl) isCompact_univ
    (fun α _ ↦ continuousOn_const.congr fun _ _ ↦ by
      rw [ω.hamiltonianVectorFieldInChartAt_uncurry, ω.hamiltonianVectorFieldInChartAt_zero,
        Pi.zero_apply])
    (fun α _ ↦ σ.continuousOn_hamiltonianVectorFieldInChartAt_uncurry_rescaledKt α)
    (fun _ _ ↦ univ_mem) he.continuousOn he_inj.injOn
    (fun k ↦ ((hu _).comp ((ContDiff.contMDiff (n := 1) (by fun_prop)).mdifferentiable
      one_ne_zero)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _)
  refine hdens.congr fun k w _ ↦ ?_
  simp only [comp_apply, mul_zero]

/-- **The inner collars of a bubble level of the trajectory cylinders.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level for the data `Ks = 0` and
`Kt k = σ.cylinderKt φ (p k)` on a closed manifold `M`, with eventually positive composed scales
`κₖ = εₖ ε'ₖ → 0` and composed centres `cₖ = sₖ + εₖ s'ₖ`, of `C¹` maps `uₖ`, and let `e` be
continuous and injective. Then for every `η > 0` and large `R`, the energy of `uₖ` over the annulus
`R κₖ / 2 ≤ |w - cₖ| ≤ 3 R κₖ / 2` of `ℂ` is eventually less than `η`. -/
theorem eventually_setIntegral_annulus_lt_atTop_of_isBubbleLevel
    (σ : JHSimplex ω n) (φ : P → orderPolytope (Fin n)) {p : ℕ → P}
    (h : SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun k ↦ σ.cylinderKt φ (p k)) J₀ e u s ε w₀
      ε' s' Z v q m' a)
    (hκ : ∀ᶠ k in atTop, 0 < ε k * ε' k) (hκ₀ : Tendsto (fun k ↦ ε k * ε' k) atTop (𝓝 0))
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) (he : Continuous e) (he_inj : Injective e) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ |
          R * (ε k * ε' k) / 2 ≤ ‖w - equivRealProdCLM.symm (s k + ε k • s' k)‖ ∧
          ‖w - equivRealProdCLM.symm (s k + ε k • s' k)‖ ≤ 3 * (R * (ε k * ε' k)) / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) (equivRealProdCLM w) <
          η := by
  have hdens := σ.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_isBubbleLevel φ h hκ₀
    (fun k ↦ (hu k).mdifferentiable one_ne_zero) he he_inj
  refine h.eventually_setIntegral_annulus_lt_atTop hκ
    (.of_forall fun R ↦ .of_forall fun k ↦
      ((σ.continuous_floerEnergyDensity_cylinderKt φ (p k) (hu k)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    (hdens.congr fun k w _ ↦ ?_)
  simp only [mul_zero]

end SymplecticGeometry.Floer.JHSimplex

end
