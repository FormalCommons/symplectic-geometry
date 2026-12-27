/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.MeasureTheory.Integral.Bochner.UniformLimit
import SymplecticGeometry.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Limits of integrals that concentrate at finitely many points

Let `U` be an open set with compact closure, and let `f k` converge to `F` locally uniformly on
the closure of `U` off a finite set `Z`, no point of which lies on the boundary of `U`.
Suppose that every point `z` of `Z` in `U` carries a mass `m z`: for small `ε > 0`, the integrals
of `f k` over the ball `ball z ε` converge to `m z` plus the integral of `F` over the punctured
ball. Then the integrals of `f k` over `U` converge to the integral of `F` over `U` plus the
masses of the points of `Z` in `U`
(`MeasureTheory.tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset`): no mass is lost
on `U` apart from the masses at the points of `Z`.

This is how the energy of a sequence of pseudoholomorphic curves on a compact domain passes to
the limit after bubbling at finitely many points.

For functions on `ℝ × ℝ` of period one in the second variable, such as the energy densities of
maps on the cylinder `ℝ × S¹` lifted to the strip, the same holds over a rectangle
`[-R, R] × [0, 1]` of the strip that contains the points of concentration in its interior in `s`,
with the convergence given off the translates of `Z` by `{0} × ℤ`
(`MeasureTheory.tendsto_setIntegral_Icc_prod_Icc_of_periodic`). No sign of the functions is
needed.

## Proof

Fix one radius `ε` small enough that the balls `ball z ε` about the points of `Z` are pairwise
disjoint, lie in `U` for the points in `U`, and miss `U` for the others (Tau Ceti's
`TauCeti.eventually_closedBall_subset_and_lt_dist`), and that the masses are seen at `ε`. The
rest of `U` lies in a compact subset of the closure of `U` off `Z`, where the convergence is
uniform, so the integrals converge there
(`TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`). On each ball the masses
give the limit. Points have measure zero, so the punctures cost nothing.

For the periodic version, points of `Z` may lie on the edge `t = 0` of the strip, where the lemma
above does not apply. So first choose a height `b ∈ (0, 1)` that no point of `Z` has, and work
on the open window `U = (-R, R) × (b - 1, b)`. Each point of `Z` has exactly one translate by
`{0} × ℤ` in `U`, none on its boundary, and the ball integrals at that translate are those at the
point (Tau Ceti's `TauCeti.setIntegral_ball_add_of_periodic`). By periodicity, the integrals and
the integrability over `U` are those over `[-R, R] × [0, 1)`
(`TauCeti.setIntegral_prod_Ico_eq_of_periodic`, `TauCeti.integrableOn_prod_Ico_iff_of_periodic`),
since the boundaries of these rectangles have measure zero.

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
integral of `F` over `U` plus the sum of the masses of the points of `Z` in `U`. -/
theorem tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset {U : Set X}
    {Z : Finset X} {f : ι → X → E} {F m : X → E} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hZU : ∀ z ∈ Z, z ∈ closure U → z ∈ U)
    (hf : ∀ᶠ k in l, IntegrableOn (f k) U μ) (hF : IntegrableOn F U μ)
    (hlim : TendstoLocallyUniformlyOn f F l (closure U \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ U → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y ∂μ) l
      (𝓝 (m z + ∫ y in ball z ε \ {z}, F y ∂μ))) :
    Tendsto (fun k ↦ ∫ y in U, f k y ∂μ) l
      (𝓝 ((∫ y in U, F y ∂μ) + ∑ z ∈ Z with z ∈ U, m z)) := by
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
  have hlimit : (∫ y in U, F y ∂μ) + ∑ z ∈ Z₀, m z =
      (∫ y in U \ B, F y ∂μ) + ∑ z ∈ Z₀, (m z + ∫ y in ball z ε \ {z}, F y ∂μ) := by
    rw [hsplit hF, Finset.sum_add_distrib]
    simp only [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton (μ := μ) _))]
    abel
  rw [hlimit]
  refine (hrest.add (tendsto_finsetSum _ hT)).congr' ?_
  filter_upwards [hf] with k hk
  exact (hsplit hk).symm

/-- A step of `tendsto_setIntegral_Icc_prod_Icc_of_periodic`: for functions of period one in the
second variable, a mass at `z` is also a mass at its translate `(z.1, z.2 - 1)`. -/
private lemma eventually_tendsto_setIntegral_ball_sub_one_of_periodic {f : ι → ℝ × ℝ → E}
    {g : ℝ × ℝ → E} {z : ℝ × ℝ} {m₀ : E} (hfper : ∀ k s t, f k (s, t + 1) = f k (s, t))
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hm : ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y) l
      (𝓝 (m₀ + ∫ y in ball z ε \ {z}, g y))) :
    ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball (z.1, z.2 - 1) ε, f k y) l
      (𝓝 (m₀ + ∫ y in ball (z.1, z.2 - 1) ε \ {(z.1, z.2 - 1)}, g y)) := by
  -- Ball integrals at the translate are those at `z`, and puncturing a ball changes nothing.
  have hball {h : ℝ × ℝ → E} (hper : ∀ s t, h (s, t + 1) = h (s, t)) (ε : ℝ) :
      ∫ y in ball (z.1, z.2 - 1) ε, h y = ∫ y in ball z ε, h y := by
    have := TauCeti.setIntegral_ball_add_of_periodic (μ := volume) hper z.1 (z.2 - 1) ε
    rw [sub_add_cancel, Prod.mk.eta, ← Measure.volume_eq_prod] at this
    exact this.symm
  have hpunct {h : ℝ × ℝ → E} (p : ℝ × ℝ) (ε : ℝ) :
      ∫ y in ball p ε \ {p}, h y = ∫ y in ball p ε, h y :=
    setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton _))
  filter_upwards [hm] with ε hε
  have hballf (k : ι) : ∫ y in ball (z.1, z.2 - 1) ε, f k y = ∫ y in ball z ε, f k y :=
    hball (hfper k) ε
  simpa only [hpunct, hball hgper, hballf] using hε

/-- **Concentration limits over a rectangle of the strip, for functions of period one in `t`.**
Let `f k` and `g` be functions on `ℝ × ℝ` of period one in the second variable, and let `Z` be a
finite subset of `(-R, R) × [0, 1)`. Let `f k` (eventually) and `g` be integrable on
`[-R, R] × [0, 1)`, and let `f k` converge to `g`
locally uniformly off the translates of `Z` by `{0} × ℤ`, that is, on the points `y` with
`(y.1, Int.fract y.2) ∉ Z`. If every point `z` of `Z` carries a mass `m z`, in that for every
small `ε > 0` the integrals of `f k` over `ball z ε` converge to `m z` plus the integral of `g`
over `ball z ε \ {z}`, then the integrals of `f k` over `[-R, R] × [0, 1]` converge to the
integral of `g` over `[-R, R] × [0, 1)` plus the sum of the masses. -/
theorem tendsto_setIntegral_Icc_prod_Icc_of_periodic {f : ι → ℝ × ℝ → E} {g m : ℝ × ℝ → E}
    {Z : Finset (ℝ × ℝ)} {R : ℝ} (hfper : ∀ k s t, f k (s, t + 1) = f k (s, t))
    (hgper : ∀ s t, g (s, t + 1) = g (s, t)) (hZ : (Z : Set (ℝ × ℝ)) ⊆ Ioo (-R) R ×ˢ Ico 0 1)
    (hf : ∀ᶠ k in l, IntegrableOn (f k) (Icc (-R) R ×ˢ Ico 0 1))
    (hg : IntegrableOn g (Icc (-R) R ×ˢ Ico 0 1))
    (hlim : TendstoLocallyUniformlyOn f g l {y | (y.1, Int.fract y.2) ∉ Z})
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y) l
      (𝓝 (m z + ∫ y in ball z ε \ {z}, g y))) :
    Tendsto (fun k ↦ ∫ y in Icc (-R) R ×ˢ Icc 0 1, f k y) l
      (𝓝 ((∫ y in Icc (-R) R ×ˢ Ico 0 1, g y) + ∑ z ∈ Z, m z)) := by
  -- A height `b ∈ (0, 1)` that no point of `Z` has: the window `(b - 1, b)` in `t` has no point
  -- of a translate of `Z` on its boundary.
  obtain ⟨b, hb, hbZ⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset (Z.image Prod.snd)
  have hbZ' : ∀ z ∈ Z, z.2 ≠ b := fun z hz h ↦ hbZ (Finset.mem_image.2 ⟨z, hz, h⟩)
  set U : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo (b - 1) b
  have hUW : U =ᵐ[volume.prod volume] Icc (-R) R ×ˢ Ico (b - 1) (b - 1 + 1) := by
    rw [sub_add_cancel]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Ico
  -- Over the window, integrals and integrability are those over one period.
  have hwin {h : ℝ × ℝ → E} (hper : ∀ s t, h (s, t + 1) = h (s, t)) :
      ∫ y in U, h y = ∫ y in Icc (-R) R ×ˢ Ico 0 1, h y := by
    rw [Measure.volume_eq_prod, setIntegral_congr_set hUW]
    exact TauCeti.setIntegral_prod_Ico_eq_of_periodic one_pos measurableSet_Icc hper _
  have hwinI {h : ℝ × ℝ → E} (hper : ∀ s t, h (s, t + 1) = h (s, t))
      (hh : IntegrableOn h (Icc (-R) R ×ˢ Ico 0 1)) : IntegrableOn h U := by
    rw [Measure.volume_eq_prod] at hh ⊢
    exact ((TauCeti.integrableOn_prod_Ico_iff_of_periodic one_pos hper _).2 hh).congr_set_ae hUW
  -- Each point of `Z` has exactly one translate in the window.
  let sh : ℝ × ℝ → ℝ × ℝ := fun z ↦ if z.2 < b then z else (z.1, z.2 - 1)
  let unsh : ℝ × ℝ → ℝ × ℝ := fun y ↦ if y.2 < 0 then (y.1, y.2 + 1) else y
  have hshU : ∀ z ∈ Z, sh z ∈ U := fun z hz ↦ by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hZ hz
    obtain ⟨hb0, hb1⟩ := hb
    by_cases hzb : z.2 < b
    · simp only [sh, hzb, ↓reduceIte]
      exact ⟨⟨h1, h2⟩, by linarith, hzb⟩
    · simp only [sh, hzb, ↓reduceIte]
      have := lt_of_le_of_ne (not_lt.1 hzb) (hbZ' z hz).symm
      exact ⟨⟨h1, h2⟩, show b - 1 < z.2 - 1 by linarith, show z.2 - 1 < b by linarith⟩
  have hunsh : ∀ z ∈ Z, unsh (sh z) = z := fun z hz ↦ by
    have h3 := (hZ hz).2.1
    by_cases hzb : z.2 < b
    · simp [sh, unsh, hzb, not_lt.2 h3]
    · have : z.2 - 1 < 0 := by linarith [(hZ hz).2.2]
      simp [sh, unsh, hzb, this]
  set Z' := Z.image sh
  have hclU : closure U ⊆ Icc (-R) R ×ˢ Icc (b - 1) b :=
    closure_minimal (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isClosed_Icc.prod isClosed_Icc)
  -- Off the translates of `Z`, the closure of the window avoids `Z'`.
  have hlim' : TendstoLocallyUniformlyOn f g l (closure U \ ↑Z') := by
    refine hlim.mono fun y ⟨hyU, hyZ'⟩ hyZ ↦ hyZ' ?_
    obtain ⟨-, hy1, hy2⟩ := hclU hyU
    obtain ⟨hb0, hb1⟩ := hb
    refine Finset.mem_image.2 ⟨_, hyZ, ?_⟩
    rcases le_or_gt 0 y.2 with h0 | h0
    · have hfr : Int.fract y.2 = y.2 := Int.fract_eq_self.2 ⟨h0, by linarith⟩
      have hlt : y.2 < b := lt_of_le_of_ne hy2 fun h ↦ hbZ' _ hyZ (by rw [hfr, h])
      simp [sh, hfr, hlt]
    · have hfr : Int.fract y.2 = y.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      have : ¬ y.2 + 1 < b := by linarith
      simp [sh, hfr, this]
  have hm' : ∀ z ∈ Z', z ∈ U → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f k y) l
      (𝓝 ((m ∘ unsh) z + ∫ y in ball z ε \ {z}, g y)) := by
    intro z' hz' _
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    rw [comp_apply, hunsh z hz]
    by_cases hzb : z.2 < b
    · simpa only [sh, hzb, ↓reduceIte] using hm z hz
    · simpa only [sh, hzb, ↓reduceIte] using
        eventually_tendsto_setIntegral_ball_sub_one_of_periodic hfper hgper (hm z hz)
  have key := tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset (μ := volume)
    (isOpen_Ioo.prod isOpen_Ioo)
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hclU)
    (fun z hz _ ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz; exact hshU w hw)
    (hf.mono fun k hk ↦ hwinI (hfper k) hk)
    (hwinI hgper hg) hlim' hm'
  have hfil [DecidablePred (· ∈ U)] : Z'.filter (· ∈ U) = Z' :=
    Finset.filter_true_of_mem fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact hshU w hw
  rw [@hfil fun _ ↦ Classical.propDecidable _, Finset.sum_image fun x hx y hy h ↦ by
    rw [← hunsh x hx, ← hunsh y hy, h]] at key
  have hsum : ∑ z ∈ Z, (m ∘ unsh) (sh z) = ∑ z ∈ Z, m z :=
    Finset.sum_congr rfl fun z hz ↦ by rw [comp_apply, hunsh z hz]
  have hIcc : Icc (-R) R ×ˢ Icc (0 : ℝ) 1 =ᵐ[volume] Icc (-R) R ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Icc) Ico_ae_eq_Icc.symm
  rw [hwin hgper, hsum] at key
  refine key.congr' (Eventually.of_forall fun k ↦ ?_)
  rw [hwin (hfper k)]
  exact (setIntegral_congr_set hIcc).symm

end MeasureTheory

end
