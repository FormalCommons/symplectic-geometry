/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import SymplecticGeometry.Analysis.Complex.Pi
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Thickening
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cut-offs around the non-integrable part of a totally real disc, in a chart

This file works in `ι → ℝ` and `ι → ℂ` for a finite type `ι`, and writes `re` for the
inclusion `Complex.piOfRealCLM ι` of the real points. In the construction, after
[CieliebakEliashberg2012], Proposition 8.12, of an integrable complex structure near a totally
real disc, the disc is read in a chart as a compact set `B ⊆ ι → ℝ` of real points. The given
structure is integrable over an open set `Y ⊆ ι → ℝ`, and the changes must stay inside an open
set `O ⊆ ι → ℂ` which contains `re '' (B \ Y)`. This file builds the cut-off data that the
local construction `exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM`
takes as hypotheses: a closed band `P` around `B \ Y` whose real points lie in `O`, a cut-off
`β` which is `1` off `P` and vanishes near `B \ Y`, a cut-off `c` with compact support in `Y`
which is `1` near `B ∩ P ∩ tsupport β`, and a bump `μ` at `0` in the
imaginary direction, with support small enough that the points with real part in the support of
`c` and imaginary part in the support of `μ` lie in `O`. The cut-offs come from Mathlib's
`exists_contDiff_zero_iff_one_iff_of_isClosed`, the library's
`exists_contDiff_cutoff_cthickening` and a `ContDiffBump`.

## Main declarations

* `SymplecticGeometry.exists_pos_forall_mem_of_image_piOfRealCLM_subset`: if the real points
  over a compact `C` lie in an open `O`, then so does every point whose real part lies in `C`
  and whose imaginary part is small enough.
* `SymplecticGeometry.exists_band_cutoffs_piOfRealCLM`: the cut-off data.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8.
-/

public section

open Set Metric Function
open scoped ContDiff

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- If the real points `re '' C` over a compact set `C ⊆ ι → ℝ` lie in an open set `O`, then
there is `r > 0` such that `O` contains every `z : ι → ℂ` whose real part lies in `C` and whose
imaginary part has norm less than `r`. -/
theorem exists_pos_forall_mem_of_image_piOfRealCLM_subset {C : Set (ι → ℝ)} (hC : IsCompact C)
    {O : Set (ι → ℂ)} (hO : IsOpen O) (hCO : Complex.piOfRealCLM ι '' C ⊆ O) :
    ∃ r > 0, ∀ z : ι → ℂ, (fun i ↦ (z i).re) ∈ C → ‖fun i ↦ (z i).im‖ < r → z ∈ O := by
  obtain ⟨r, hr, hrO⟩ :=
    (hC.image (Complex.piOfRealCLM ι).continuous).exists_thickening_subset_open hO hCO
  refine ⟨r, hr, fun z hz hzr ↦ hrO (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)⟩
  refine (dist_pi_lt_iff hr).2 fun i ↦ ?_
  rw [Complex.piOfRealCLM_apply, Complex.dist_of_re_eq (by simp), Complex.ofReal_im,
    Real.dist_eq, sub_zero]
  exact (norm_le_pi_norm (fun i ↦ (z i).im) i).trans_lt hzr

/-- **Cut-offs around the non-integrable part of the disc.** Let `B ⊆ ι → ℝ` be compact, `Y` an
open set of real points (where the structure is integrable, in the construction) and `O` an open
set of `ι → ℂ` with `re '' (B \ Y) ⊆ O`, where `re = Complex.piOfRealCLM ι`. Then there are

* a closed set `P` and a compact `K ⊆ B` with `B ∩ P ⊆ K`, `re x ∈ O` for `x ∈ K`, and
  `B \ interior P ⊆ Y`;
* a smooth `β`, equal to `1` off `P`, and an open set `A ⊇ K ∩ tsupport β`;
* a smooth `c` with compact support in `Y`, values in `[0, 1]`, equal to `1` on `A`, and a
  bound `L` on the norm of its derivative;
* a smooth `μ` with compact support and `μ 0 = 1`, such that every `z : ι → ℂ` whose real part
  lies in `tsupport c` and whose imaginary part lies in `tsupport μ` lies in `O`. -/
theorem exists_band_cutoffs_piOfRealCLM {B Y : Set (ι → ℝ)} {O : Set (ι → ℂ)}
    (hB : IsCompact B) (hY : IsOpen Y) (hO : IsOpen O)
    (hBYO : Complex.piOfRealCLM ι '' (B \ Y) ⊆ O) :
    ∃ (P K A : Set (ι → ℝ)) (β c μ : (ι → ℝ) → ℝ) (L : ℝ),
      IsClosed P ∧ IsCompact K ∧ K ⊆ B ∧ B ∩ P ⊆ K ∧ B \ interior P ⊆ Y ∧
      ContDiff ℝ ∞ β ∧ (∀ x ∉ P, β x = 1) ∧ IsOpen A ∧ K ∩ tsupport β ⊆ A ∧
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (∀ x, 0 ≤ c x) ∧ (∀ x, c x ≤ 1) ∧
      (∀ x, ‖fderiv ℝ c x‖ ≤ L) ∧ (∀ x ∈ A, c x = 1) ∧ tsupport c ⊆ Y ∧
      ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧ μ 0 = 1 ∧
      (∀ x ∈ K, Complex.piOfRealCLM ι x ∈ O) ∧
      ∀ z : ι → ℂ, (fun i ↦ (z i).re) ∈ tsupport c → (fun i ↦ (z i).im) ∈ tsupport μ →
        z ∈ O := by
  set re := Complex.piOfRealCLM ι
  -- The band `P`: a closed thickening of `B \ Y` whose real points lie in `O`.
  have hBY : IsCompact (B \ Y) := hB.diff hY
  obtain ⟨δ, hδ, hδO⟩ := hBY.exists_cthickening_subset_open (hO.preimage re.continuous)
    (image_subset_iff.1 hBYO)
  set P := cthickening δ (B \ Y)
  have hPO : ∀ x ∈ P, re x ∈ O := fun x hx ↦ hδO hx
  have hBYP : B \ Y ⊆ interior (cthickening (δ / 2) (B \ Y)) :=
    (self_subset_thickening (by positivity) _).trans (thickening_subset_interior_cthickening _ _)
  -- The cut-off `β`: zero on the half band, one off the open band.
  obtain ⟨β, hβ, -, hβ0, hβ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isClosed_cthickening (δ := δ / 2) (E := B \ Y)) isOpen_thickening.isClosed_compl
    (disjoint_compl_right_iff_subset.2
      (cthickening_subset_thickening' hδ (by linarith) (B \ Y)))
  have hβP : ∀ x ∉ P, β x = 1 := fun x hx ↦
    (hβ1 x).1 fun h ↦ hx (thickening_subset_cthickening _ _ h)
  have hβY : ∀ x ∈ B, x ∈ tsupport β → x ∈ Y := by
    intro x hxB hx
    by_contra hxY
    have hsub : support β ⊆ (cthickening (δ / 2) (B \ Y))ᶜ := fun y hy hy' ↦ hy ((hβ0 y).1 hy')
    have hcl := closure_mono hsub hx
    rw [closure_compl] at hcl
    exact hcl (hBYP ⟨hxB, hxY⟩)
  -- The compact set `K₀` where `c` must be `1`, and a closed thickening of it inside `Y ∩ re⁻¹ O`.
  set K := B ∩ P
  have hK : IsCompact K := hB.inter_right isClosed_cthickening
  set K₀ := K ∩ tsupport β
  have hK₀ : IsCompact K₀ := hK.inter_right (isClosed_tsupport β)
  obtain ⟨ε, hε, hεG⟩ := hK₀.exists_cthickening_subset_open (hY.inter (hO.preimage re.continuous))
    fun x hx ↦ ⟨hβY x hx.1.1 hx.2, hPO x hx.1.2⟩
  -- The cut-off `c`: one on the closed `ε / 3`-thickening of `K₀`, supported in the closed
  -- `ε`-thickening.
  obtain ⟨c, hc, hcI, hc1, htc, hL⟩ :=
    exists_contDiff_cutoff_cthickening K₀ (by positivity : 0 < ε / 3)
  rw [show 3 * (ε / 3) = ε by ring] at htc
  have hC : IsCompact (cthickening ε K₀) := hK₀.cthickening
  -- The bump `μ` in the imaginary direction.
  obtain ⟨r, hr, hrO⟩ := exists_pos_forall_mem_of_image_piOfRealCLM_subset hC hO
    (image_subset_iff.2 fun x hx ↦ (hεG hx).2)
  let μ : ContDiffBump (0 : ι → ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨P, K, thickening (ε / 3) K₀, β, c, μ, 1 / (ε / 3), isClosed_cthickening, hK,
    inter_subset_left, subset_rfl, fun x hx ↦ ?_, hβ, hβP, isOpen_thickening,
    self_subset_thickening (by positivity) _, hc,
    hC.of_isClosed_subset (isClosed_tsupport c) htc, fun x ↦ (hcI x).1, fun x ↦ (hcI x).2, hL,
    fun x hx ↦ hc1 (thickening_subset_cthickening _ _ hx), fun x hx ↦ (hεG (htc hx)).1,
    μ.contDiff, μ.hasCompactSupport, μ.one_of_mem_closedBall (mem_closedBall_self μ.rIn_pos.le),
    fun x hx ↦ hPO x hx.2, fun z hz hzμ ↦ hrO z (htc hz) ?_⟩
  · by_contra hxY
    exact hx.2 (interior_mono (cthickening_mono (by linarith) _) (hBYP ⟨hx.1, hxY⟩))
  · rw [μ.tsupport_eq, mem_closedBall_zero_iff] at hzμ
    exact hzμ.trans_lt (show r / 2 < r by linarith)

end SymplecticGeometry

end
