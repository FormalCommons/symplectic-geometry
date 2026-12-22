/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Limits of integrals that concentrate at finitely many points

Let `U` be an open set with compact closure, and let `f k` converge to `F` locally uniformly on
the closure of `U` off a finite set `Z`, no point of which lies on the boundary of `U`.
Suppose that every point `z` of `Z` in `U` carries a mass `m z`: for small `ε > 0`, the integrals
of `f k` over the ball `ball z ε` converge to `m z` plus the integral of `F` over the punctured
ball. Then the integrals of `f k` over `U` converge to the integral of `F` over `U \ Z` plus the
masses of the points of `Z` in `U`
(`MeasureTheory.tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset`): no mass is lost
on `U` apart from the masses at the points of `Z`.

This is how the energy of a sequence of pseudoholomorphic curves on a compact domain passes to
the limit after bubbling at finitely many points.

## Proof

Fix one radius `ε` small enough that the balls `ball z ε` about the points of `Z` are pairwise
disjoint, lie in `U` for the points in `U`, and miss `U` for the others, and that the masses are
seen at `ε`. The rest of `U` lies in a compact subset of the closure of `U` off `Z`, where the
convergence is uniform, so the integrals converge there (Tau Ceti's
`TendstoUniformlyOn.tendsto_setIntegral_norm_sub_of_ae_eq_of_notMem`). On each ball the masses
give the limit. Points have measure zero, so the punctures cost nothing.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points: the energy of the limit and of the bubbles).
-/

public section

open Filter Function Metric Set Topology

namespace MeasureTheory

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] {l : Filter ι}

open scoped Classical in
/-- **Integrals that converge off finitely many points of concentration.** Let `μ` be a measure
that is finite on compact sets and gives every point measure zero. Let `U` be an open set
with compact closure, `Z` a finite set such that every point of `Z` in the closure of `U` lies in
`U`, and let `f k` converge to `F` locally uniformly on the closure of `U` off `Z`. Let `f k`
(eventually) and `F` be integrable on `U`. If every point `z` of `Z` in `U` carries a mass `m z`,
in that for every small `ε > 0` the integrals of `f k` over `ball z ε` converge to `m z` plus the
integral of `F` over `ball z ε \ {z}`, then the integrals of `f k` over `U` converge to the
integral of `F` over `U \ Z` plus the sum of the masses of the points of `Z` in `U`. -/
theorem tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset {U : Set X}
    {Z : Finset X} {f : ι → X → ℝ} {F m : X → ℝ} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hZU : ∀ z ∈ Z, z ∈ closure U → z ∈ U)
    (hf : ∀ᶠ k in l, IntegrableOn (f k) U μ) (hF : IntegrableOn F U μ)
    (hlim : TendstoLocallyUniformlyOn f F l (closure U \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ U → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y ∂μ) l
      (𝓝 (m z + ∫ y in ball z ε \ {z}, F y ∂μ))) :
    Tendsto (fun k ↦ ∫ y in U, f k y ∂μ) l
      (𝓝 ((∫ y in U \ ↑Z, F y ∂μ) + ∑ z ∈ Z with z ∈ U, m z)) := by
  set Z₀ := Z.filter (· ∈ U)
  -- A radius at which the balls separate the points and see the masses.
  have hsmall {z : X} {S : Set X} (hS : IsOpen S) (hz : z ∈ S) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ball z ε ⊆ S := by
    obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 hS z hz
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε
    exact (ball_subset_ball hε.le).trans hδS
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      (∀ z ∈ Z₀, Tendsto (fun k ↦ ∫ y in ball z ε, f k y ∂μ) l
        (𝓝 (m z + ∫ y in ball z ε \ {z}, F y ∂μ))) ∧
      (∀ z ∈ Z₀, ball z ε ⊆ U) ∧ (∀ z ∈ Z, z ∉ U → ball z ε ⊆ (closure U)ᶜ) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ε + ε ≤ dist z z') := by
    refine (eventually_mem_nhdsWithin).and <| ((eventually_all_finset _).2 fun z hz ↦
      hm z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2).and <|
      ((eventually_all_finset _).2 fun z hz ↦ hsmall hU (Finset.mem_filter.1 hz).2).and <|
      ((eventually_all_finset _).2 fun z hz ↦ eventually_imp_distrib_left.2 fun hzU ↦
        hsmall isClosed_closure.isOpen_compl fun h ↦ hzU (hZU z hz h)).and <|
      (eventually_all_finset _).2 fun z _ ↦ (eventually_all_finset _).2 fun z' _ ↦
        eventually_imp_distrib_left.2 fun hzz' ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (dist_pos.2 hzz')))] with ε hε
    linarith [mem_Iio.1 hε]
  obtain ⟨ε, hε0, hT, hsub, hout, hsep⟩ := hev.exists
  -- The rest of `U` lies in a compact subset of `closure U \ Z`, where the convergence is uniform.
  set B : Set X := ⋃ z ∈ Z₀, ball z ε
  set K : Set X := closure U \ ⋃ z ∈ Z, ball z ε
  have hKc : IsCompact K :=
    hUc.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hKm : MeasurableSet K :=
    (isClosed_closure.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_ball)).measurableSet
  have hKZ : K ⊆ closure U \ ↑Z := fun x hx ↦
    ⟨hx.1, fun hxZ ↦ hx.2 (mem_iUnion₂.2 ⟨x, hxZ, mem_ball_self hε0⟩)⟩
  have hBm : MeasurableSet B := (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
  have hUB : U \ B ⊆ K := by
    refine fun x ⟨hxU, hxB⟩ ↦ ⟨subset_closure hxU, fun hx ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    by_cases hzU : z ∈ U
    · exact hxB (mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzU⟩, hxz⟩)
    · exact hout z hz hzU hxz (subset_closure hxU)
  have hBU : B ⊆ U := iUnion₂_subset hsub
  have hunif : TendstoUniformlyOn f F l K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 (hlim.mono hKZ)
  have hrest : Tendsto (fun k ↦ ∫ y in U \ B, f k y ∂μ) l (𝓝 (∫ y in U \ B, F y ∂μ)) := by
    have h0 := hunif.tendsto_setIntegral_norm_sub_of_ae_eq_of_notMem (μ := μ) hKm
      hKc.measure_lt_top.ne (s := fun _ ↦ U \ B) (Eventually.of_forall fun _ ↦
        ae_restrict_of_forall_mem (hU.measurableSet.diff hBm) fun x hx hxK ↦ (hxK (hUB hx)).elim)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ h0)
    filter_upwards [hf] with k hk
    rw [← integral_sub (hk.mono_set sdiff_subset) (hF.mono_set sdiff_subset)]
    exact norm_integral_le_integral_norm _
  -- Split `U` into the balls about the points of `Z` in `U` and the rest.
  have hdisj : (↑Z₀ : Set X).Pairwise (Disjoint on fun z ↦ ball z ε) := fun z hz z' hz' hzz' ↦
    ball_disjoint_ball (hsep z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hzz')
  have hsplit {g : X → ℝ} (hg : IntegrableOn g U μ) :
      ∫ y in U, g y ∂μ = (∫ y in U \ B, g y ∂μ) + ∑ z ∈ Z₀, ∫ y in ball z ε, g y ∂μ := by
    rw [← integral_inter_add_sdiff hBm hg, inter_eq_right.2 hBU, add_comm,
      integral_biUnion_finset _ (fun _ _ ↦ measurableSet_ball) hdisj
        fun z hz ↦ hg.mono_set (hsub z hz)]
  have hnull (S : Set X) (T : Finset X) : (S \ ↑T : Set X) =ᵐ[μ] S :=
    sdiff_null_ae_eq_self (T.finite_toSet.countable.measure_zero μ)
  have hlimit : (∫ y in U \ ↑Z, F y ∂μ) + ∑ z ∈ Z₀, m z =
      (∫ y in U \ B, F y ∂μ) + ∑ z ∈ Z₀, (m z + ∫ y in ball z ε \ {z}, F y ∂μ) := by
    rw [setIntegral_congr_set (hnull U Z), hsplit hF, Finset.sum_add_distrib]
    simp only [← Finset.coe_singleton, setIntegral_congr_set (hnull _ {_})]
    ring
  rw [hlimit]
  refine (hrest.add (tendsto_finsetSum _ hT)).congr' ?_
  filter_upwards [hf] with k hk
  exact (hsplit hk).symm

end MeasureTheory

end
