/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.MetricSpace.SeparatedBalls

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
of `v`: the hypotheses `hlocR` and `hdens` of `IsBubbleTree.isBubbleTreeNeck_of_imp`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck.lean`).

A step of the proof is stated on its own, at the root namespace:

* `TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`: if `gₙ → f` locally
  uniformly on `U`, the set integrals over a set `S` of finite measure inside a compact subset of
  `U` converge.

## Proof

By the change of variables `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale_ball`,
the energy of `uₙ` over `ball cₙ (κₙ R)` is that of the rescaled map `w ↦ uₙ(cₙ + κₙ w)` over
`ball 0 R`. Choose `r > 0` so small that the balls `ball z r`, `z ∈ Z`, are disjoint, lie in
`ball 0 R`, and carry the mass of `z` (Tau Ceti's
`TauCeti.eventually_closedBall_subset_and_lt_dist` and the field `tendsto_setIntegral_ball` of the
level). Split `ball 0 R` into these balls and the rest `D`, with Tau Ceti's
`MeasureTheory.setIntegral_eq_setIntegral_sdiff_iUnion_add_sum`. On each `ball z r` the rescaled
energies tend to `m' z` plus the area of `v` over `ball z r`. The set `D` lies in the compact set
`closedBall 0 R \ ⋃ z ∈ Z, ball z r`, which avoids `Z`, so there the rescaled densities converge
uniformly and their integrals converge to the area of `v` over `D`
(`TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`, from
`tendsto_integral_of_L1` and Tau Ceti's `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`).
Adding up, the radius `r` drops out. Finally the area of `v` outside `ball 0 R` tends to `0` as
`R → ∞` (`TauCeti.tendsto_setIntegral_compl_ball`), since the area density of `v` is integrable.

The proof follows that of `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop` in
`BubbleTreeNeck.lean`, which treats an annulus of the level in the same way, with the union of the
small balls about the bubbling points added.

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

/-- **Set integrals pass to locally uniform limits on compact sets.** If `gₙ → f` locally
uniformly on a set `U`, and `S` is a set of finite measure contained in a compact set
`K ⊆ U`, such that `f` is almost everywhere strongly measurable on `S` and the `gₙ` are
eventually integrable on `S`, then `∫ y in S, gₙ y ∂μ → ∫ y in S, f y ∂μ`. -/
theorem _root_.TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact
    {X G ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure X} {l : Filter ι} {g : ι → X → G} {f : X → G}
    {U K S : Set X} (h : TendstoLocallyUniformlyOn g f l U) (hKU : K ⊆ U)
    (hK : IsCompact K) (hSK : S ⊆ K) (hS : μ S ≠ ⊤) (hf : AEStronglyMeasurable f (μ.restrict S))
    (hg : ∀ᶠ n in l, IntegrableOn (g n) S μ) :
    Tendsto (fun n ↦ ∫ y in S, g n y ∂μ) l (𝓝 (∫ y in S, f y ∂μ)) :=
  tendsto_integral_of_L1 f hf hg
    ((((h.mono hKU).tendstoUniformlyOn hK).mono hSK).tendsto_setLIntegral_enorm_sub hS)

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
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  set g : ℕ → ℝ × ℝ → ℝ := fun n ↦ ω.floerEnergyDensity
    (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) with hg
  -- The rescaled densities are eventually integrable on `ball 0 R`.
  have hgint : ∀ᶠ n in atTop, IntegrableOn (g n) (ball 0 R) := by
    filter_upwards [hκ, hint] with n hκn hn
    refine integrableOn_floerEnergyDensity_rescale ω ?_
    rwa [image_add_smul_ball hκn, smul_zero, add_zero]
  -- A radius `r` for which the balls about the bubbling points are disjoint, lie in `ball 0 R`
  -- and carry the masses.
  obtain ⟨r, hr0, ⟨hrR, hsep⟩, hmass⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_closedBall_subset_and_lt_dist Z.finite_toSet (U := fun _ ↦ ball 0 R)
      fun z hz ↦ isOpen_ball.mem_nhds (hZ hz)).filter_mono nhdsWithin_le_nhds).and
    ((eventually_all_finset Z).2 fun z hz ↦ h.tendsto_setIntegral_ball z hz))).exists
  set B := ⋃ z : Z, ball (z : ℝ × ℝ) r
  -- Integrals over `ball 0 R` split into the rest `ball 0 R \ B` and the balls about `Z`.
  have hsplit (φ : ℝ × ℝ → ℝ) (hφ : IntegrableOn φ (ball 0 R)) :
      ∫ y in ball 0 R, φ y = (∫ y in ball 0 R \ B, φ y) + ∑ z : Z, ∫ y in ball (z : ℝ × ℝ) r, φ y :=
    setIntegral_eq_setIntegral_sdiff_iUnion_add_sum (A := fun z : Z ↦ ball (z : ℝ × ℝ) r)
      (fun _ ↦ measurableSet_ball)
      (pairwise_disjoint_ball_of_two_mul_le_dist fun z z' hzz ↦
        (hsep z z.property z' z'.property (Subtype.coe_injective.ne hzz)).le)
      (fun z ↦ ball_subset_closedBall.trans (hrR z z.property)) hφ
  -- On the rest, which lies in a compact set off `Z`, the integrals of the rescaled densities
  -- converge.
  have hK : IsCompact (closedBall (0 : ℝ × ℝ) R \ B) :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ ↦ isOpen_ball)
  have hKZ : closedBall (0 : ℝ × ℝ) R \ B ⊆ (↑Z)ᶜ := fun y hy hyZ ↦
    hy.2 (mem_iUnion.2 ⟨⟨y, hyZ⟩, mem_ball_self hr0⟩)
  have hlimD := hdens.tendsto_setIntegral_of_subset_isCompact hKZ hK
    (sdiff_subset_sdiff_left ball_subset_closedBall)
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    h.integrable.integrableOn.aestronglyMeasurable (hgint.mono fun _ hn ↦ hn.mono_set sdiff_subset)
  -- On each ball about a bubbling point, the rescaled energies converge to the mass plus the area.
  have hball (z : Z) : Tendsto (fun n ↦ ∫ y in ball (z : ℝ × ℝ) r, g n y) atTop
      (𝓝 (m' z + ∫ y in ball (z : ℝ × ℝ) r, f y)) :=
    (hmass z z.property).congr' (hκ.mono fun n hκn ↦
      (setIntegral_floerEnergyDensity_rescale_ball ω hκn z r).symm)
  have hlim := hlimD.add (tendsto_finsetSum Finset.univ fun z _ ↦ hball z)
  have hL : (∫ y in ball 0 R \ B, f y) + ∑ z : Z, (m' z + ∫ y in ball (z : ℝ × ℝ) r, f y) =
      (∫ y in ball 0 R, f y) + ∑ z ∈ Z, m' z := by
    rw [hsplit f h.integrable.integrableOn, Finset.sum_add_distrib, Finset.sum_coe_sort Z m']
    ring
  rw [hL] at hlim
  refine hlim.congr' ?_
  filter_upwards [hκ, hgint] with n hκn hn
  rw [← hsplit _ hn, hg, setIntegral_floerEnergyDensity_rescale_ball ω hκn, smul_zero, add_zero]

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
