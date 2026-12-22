/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationLimit
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy of a bubble level over large discs

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`), with eventually positive composed scales `κₙ = εₙ ε'ₙ`
and composed centres `cₙ = sₙ + εₙ s'ₙ`. This file shows that the energy of the maps `uₙ` over
the balls `ball cₙ (κₙ R)` of `ℝ × ℝ` (squares, for its sup norm) is, for large `R` and then
large `n`, close to the area of the map `v` of the level plus the masses `m' z` of its bubbling
points `z ∈ Z`: in the limit, no energy of the level is lost between its sphere and its bubbles.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.tendsto_setIntegral_ball_mul`: for `R` with `Z ⊆ ball 0 R`, the energies of the
  `uₙ` over `ball cₙ (κₙ R)` converge to the area of `v` over `ball 0 R` plus `∑ z ∈ Z, m' z`;
* `IsBubbleLevel.eventually_abs_setIntegral_ball_mul_sub_lt`: for every `η > 0`, for large `R`
  and then large `n`, the energy of `uₙ` over `ball cₙ (κₙ R)` differs from the total area of `v`
  plus `∑ z ∈ Z, m' z` by less than `η`.

Both take the integrability of the energy densities of the `uₙ` on the discs `ball cₙ (κₙ R)`
and the locally uniform convergence off `Z` of the rescaled energy densities to the area density
of `v`: the hypothesis `hlocR` of `IsBubbleTree.isBubbleTreeNeck_of_imp` and the field `dens` of
`IsBubbleRootProperty`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`).

## Proof

By the change of variables `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale_ball`,
the energy of `uₙ` over `ball cₙ (κₙ R)` is that of the rescaled map `w ↦ uₙ(cₙ + κₙ w)` over
`ball 0 R`, and the same change of variables turns the masses of the level, in the punctured form
of Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_sdiff`, into masses
of the rescaled densities at the points of `Z`. The general concentration-limit lemma
`MeasureTheory.tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset`, applied on
`ball 0 R`, whose closure is compact and contains no point of `Z` on its boundary, then gives the
limit: the area of `v` over `ball 0 R \ Z` plus the masses. Since `Z` is finite, it is a null set,
and the area over `ball 0 R \ Z` is the area over `ball 0 R`. Finally the area of `v` outside
`ball 0 R` tends to `0` as `R → ∞` (`TauCeti.tendsto_setIntegral_compl_ball`), since the area
density of `v` is integrable.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where no energy is lost on the necks.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- **The energy of a level over a large disc.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`
be a level with eventually positive composed scales `κₙ = εₙ ε'ₙ` and composed centres
`cₙ = sₙ + εₙ s'ₙ`, and let `R` be such that `Z ⊆ ball 0 R`. Suppose that the energy densities of
the `uₙ` are eventually integrable on `ball cₙ (κₙ R)`, and that off `Z` the energy densities of
the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled data `κₙ K(cₙ + κₙ w)`, converge locally
uniformly to the area density of `v`. Then the energies of the `uₙ` over `ball cₙ (κₙ R)` converge
to the area of `v` over `ball 0 R` plus the masses `∑ z ∈ Z, m' z`. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_mul
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) {R : ℝ} (hZ : (↑Z : Set (ℝ × ℝ)) ⊆ ball 0 R)
    (hint : ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    Tendsto (fun n ↦ ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
      (𝓝 ((∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
        ∑ z ∈ Z, m' z)) := by
  classical
  -- Instance search does not see `volume` on `ℝ × ℝ` as a product measure.
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := Measure.prod.instNullSingletonClass_fst
  -- The rescaled densities are eventually integrable on `ball 0 R`.
  have hgint : ∀ᶠ n in atTop, IntegrableOn (fun w ↦ ω.floerEnergyDensity
      (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
      (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
      (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) w) (ball 0 R) := by
    filter_upwards [hκ, hint] with n hκn hn
    refine integrableOn_floerEnergyDensity_rescale ω ?_
    rwa [image_add_smul_ball hκn, smul_zero, add_zero]
  -- The concentration-limit lemma for the rescaled densities on `ball 0 R`, whose masses are
  -- those of the level, read through the change of variables.
  have hlim := tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset (μ := volume)
    isOpen_ball ((isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall) (fun z hz _ ↦ hZ hz) hgint h.integrable.integrableOn
    (hdens.mono fun _ hy ↦ hy.2) fun z hz _ ↦ by
      filter_upwards [h.tendsto_setIntegral_ball_sdiff hz] with r hr
      exact hr.congr' (hκ.mono fun n hκn ↦
        (setIntegral_floerEnergyDensity_rescale_ball ω hκn z r).symm)
  -- The bubbling points all lie in `ball 0 R`, and they are a null set.
  rw [Finset.filter_true_of_mem fun z hz ↦ hZ hz,
    setIntegral_congr_set (sdiff_null_ae_eq_self (Z.finite_toSet.countable.measure_zero _))]
    at hlim
  refine hlim.congr' (hκ.mono fun n hκn ↦ ?_)
  rw [setIntegral_floerEnergyDensity_rescale_ball ω hκn, smul_zero, add_zero]

/-- **The energy of a level over large discs is the area plus the masses.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level with eventually positive composed scales
`κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`. Suppose that, for large `R`, the energy
densities of the `uₙ` are eventually integrable on `ball cₙ (κₙ R)`, and that off `Z` the energy
densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled data `κₙ K(cₙ + κₙ w)`,
converge locally uniformly to the area density of `v`. Then for every `η > 0`, for large `R` and
then large `n`, the energy of `uₙ` over `ball cₙ (κₙ R)` differs from the area of `v` plus the
masses `∑ z ∈ Z, m' z` by less than `η`. -/
theorem IsBubbleLevel.eventually_abs_setIntegral_ball_mul_sub_lt
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n)
    (hlocR : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      |(∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R),
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) -
        ((∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z)| < η := by
  intro η hη
  -- The area of `v` outside `ball 0 R` tends to `0`.
  have hT := tendsto_setIntegral_compl_ball h.integrable (0 : ℝ × ℝ)
  have hRZ : ∀ᶠ R in atTop, (↑Z : Set (ℝ × ℝ)) ⊆ ball 0 R := by
    filter_upwards [(eventually_all_finset Z).2 fun z _ ↦ eventually_gt_atTop (dist z 0)]
      with R hR z hz using hR z hz
  filter_upwards [hRZ, hlocR, hT.eventually (ball_mem_nhds 0 (half_pos hη))]
    with R hRZ hint hTR
  filter_upwards [(h.tendsto_setIntegral_ball_mul hκ hRZ hint hdens).eventually
    (ball_mem_nhds _ (half_pos hη))] with n hn
  rw [Real.dist_eq] at hn hTR
  rw [← integral_add_compl measurableSet_ball h.integrable]
  rw [sub_zero] at hTR
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hn
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hTR
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end TauCeti.SmoothTwoForm

end
