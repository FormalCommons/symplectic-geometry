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
import SymplecticGeometry.MeasureTheory.Integral.Bochner.UniformLimit
import TauCeti.Topology.MetricSpace.SeparatedBalls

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
disjoint, lie in `U` for the points in `U`, and miss `U` for the others (Tau Ceti's
`TauCeti.eventually_closedBall_subset_and_lt_dist`), and that the masses are seen at `ε`. The
rest of `U` lies in a compact subset of the closure of `U` off `Z`, where the convergence is
uniform, so the integrals converge there
(`TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`). On each ball the masses
give the limit. Points have measure zero, so the punctures cost nothing.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points: the energy of the limit and of the bubbles).
-/

public section

open Filter Function Metric Set Topology

namespace MeasureTheory

variable {X ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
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
    {Z : Finset X} {f : ι → X → E} {F m : X → E} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hZU : ∀ z ∈ Z, z ∈ closure U → z ∈ U)
    (hf : ∀ᶠ k in l, IntegrableOn (f k) U μ) (hF : IntegrableOn F U μ)
    (hlim : TendstoLocallyUniformlyOn f F l (closure U \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ U → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y ∂μ) l
      (𝓝 (m z + ∫ y in ball z ε \ {z}, F y ∂μ))) :
    Tendsto (fun k ↦ ∫ y in U, f k y ∂μ) l
      (𝓝 ((∫ y in U \ ↑Z, F y ∂μ) + ∑ z ∈ Z with z ∈ U, m z)) := by
  set Z₀ := Z.filter (· ∈ U)
  -- A radius at which the balls separate the points and see the masses.
  have hnhds : ∀ z ∈ (Z : Set X), (if z ∈ U then U else (closure U)ᶜ) ∈ 𝓝 z := fun z hz ↦ by
    split_ifs with hzU
    · exact hU.mem_nhds hzU
    · exact isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hzU (hZU z hz h)
  obtain ⟨ε, hε0, hT, hball, hsep⟩ := (eventually_mem_nhdsWithin.and <|
    ((eventually_all_finset Z₀).2 fun z hz ↦
      hm z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2).and <| nhdsWithin_le_nhds <|
    TauCeti.eventually_closedBall_subset_and_lt_dist Z.finite_toSet hnhds).exists
  have hsub : ∀ z ∈ Z₀, ball z ε ⊆ U := fun z hz ↦ by
    obtain ⟨hz, hzU⟩ := Finset.mem_filter.1 hz
    have := hball z hz
    rw [ite_eq_left hzU] at this
    exact ball_subset_closedBall.trans this
  have hout : ∀ z ∈ Z, z ∉ U → ball z ε ⊆ (closure U)ᶜ := fun z hz hzU ↦ by
    have := hball z hz
    rw [ite_eq_right hzU] at this
    exact ball_subset_closedBall.trans this
  -- The rest of `U` lies in a compact subset of `closure U \ Z`, where the convergence is uniform.
  set B : Set X := ⋃ z ∈ Z₀, ball z ε
  set K : Set X := closure U \ ⋃ z ∈ Z, ball z ε
  have hKc : IsCompact K :=
    hUc.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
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
  have hrest : Tendsto (fun k ↦ ∫ y in U \ B, f k y ∂μ) l (𝓝 (∫ y in U \ B, F y ∂μ)) :=
    hlim.tendsto_setIntegral_of_subset_isCompact hKZ hKc hUB
      ((measure_mono hUB).trans_lt hKc.measure_lt_top).ne
      (hF.mono_set sdiff_subset).aestronglyMeasurable (hf.mono fun _ hk ↦ hk.mono_set sdiff_subset)
  -- Split `U` into the balls about the points of `Z` in `U` and the rest.
  have hdisj : (↑Z₀ : Set X).Pairwise (Disjoint on fun z ↦ ball z ε) := fun z hz z' hz' hzz' ↦
    ball_disjoint_ball <| by
      linarith [hsep z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hzz']
  have hsplit {g : X → E} (hg : IntegrableOn g U μ) :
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
    abel
  rw [hlimit]
  refine (hrest.add (tendsto_finsetSum _ hT)).congr' ?_
  filter_upwards [hf] with k hk
  exact (hsplit hk).symm

end MeasureTheory

end
