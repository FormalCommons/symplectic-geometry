/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import SymplecticGeometry.Analysis.Calculus.ContDiff.BoundedDerivatives
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Bounded derivatives of maps on `ℝ × ℝ` that are periodic in the second variable

This file gives a criterion for a smooth map `f : ℝ × ℝ → G`, of period one in the second
variable `t`, to lie in Tau Ceti's `TauCeti.smoothBoundedDerivatives`: its derivatives on the
strip `[-S, S] × ℝ` are bounded by periodicity and compactness, so only the two ends `s > S` and
`s < -S` need bounds. At each end `f` is allowed to be read as `Θ (t, w (s, t))`, with `Θ` smooth
near `ℝ × K` for a compact set `K`, of period one in `t`, and `w` a map into `K` whose derivatives
are bounded there; the Faà di Bruno bound then bounds the derivatives of `f`.

## Main results

* `TauCeti.BddDerivOn.comp_snd_prodMk_of_periodic`: if `w` has bounded derivatives up to order
  `k` on an open set `s` and maps it into a compact set `K`, and `Θ` is `Cᵏ` near `ℝ × K` and of
  period one in its first variable, then `p ↦ Θ (p.2, w p)` has bounded derivatives up to order
  `k` on `s`.
* `SymplecticGeometry.exists_bound_iteratedFDeriv_comp_snd_prodMk_of_periodic`: the same at every
  order, for `Θ` and `w` smooth and the derivatives of `w` of each order bounded on `s`.
* `SymplecticGeometry.mem_smoothBoundedDerivatives_of_periodic`: a smooth map of period one in
  `t` whose derivatives of every order are bounded on `s > S` and on `s < -S` lies in
  `TauCeti.smoothBoundedDerivatives`.
* `SymplecticGeometry.mem_smoothBoundedDerivatives_of_periodic_of_eq_comp`: the same when `f`
  reads as `Θ (t, w (s, t))` for `s > S` and as `Θ' (t, w' (s, t))` for `s < -S`, with `w` and
  `w'` as above at all orders.

The composition step is `TauCeti.bddDerivOn_of_forall_eventuallyEq_comp`, from
`SymplecticGeometry.Analysis.Calculus.ContDiff.BoundedDerivatives`, applied at each point `(s, t)`
to the map `q ↦ (q.2 - ⌊t⌋, w q)`: by periodicity `Θ` takes the same values along it, and it sends
`(s, t)` into the compact set `[0, 1] × K`.
-/

public section

open Set Filter Topology
open scoped ContDiff

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace TauCeti

/-- **Bounded derivatives through a function periodic in time.** Let `Θ : ℝ × W → G` be `Cᵏ` on
an open set `U` containing `ℝ × K`, for a compact set `K ⊆ W`, and of period one in its first
variable. If `w : ℝ × ℝ → W` has bounded derivatives up to order `k` on an open set `s` and maps
`s` into `K`, then `p ↦ Θ (p.2, w p)` has bounded derivatives up to order `k` on `s`. -/
theorem BddDerivOn.comp_snd_prodMk_of_periodic {Θ : ℝ × W → G} {U : Set (ℝ × W)} {K : Set W}
    {w : ℝ × ℝ → W} {s : Set (ℝ × ℝ)} {k : ℕ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : univ ×ˢ K ⊆ U) (hΘ : ContDiffOn ℝ k Θ U) (hper : Function.Periodic Θ (1, 0))
    (hs : IsOpen s) (hw : BddDerivOn ℝ k w s) (hwK : MapsTo w s K) :
    BddDerivOn ℝ k (fun p ↦ Θ (p.2, w p)) s := by
  obtain ⟨C, hC⟩ := hw.exists_bound
  refine bddDerivOn_of_forall_eventuallyEq_comp hU
    (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hK)
    ((prod_mono (subset_univ _) subset_rfl).trans hKU) hΘ (C := max 1 C) fun p hp ↦ ?_
  have hwp : ContDiffAt ℝ k w p := hw.contDiffOn.contDiffAt (hs.mem_nhds hp)
  -- Shift `t` by the integer `⌊p.2⌋`, which does not change `Θ`, so that the point lies in
  -- `[0, 1] × K`.
  refine ⟨fun q ↦ (q.2, w q) - ⌊p.2⌋ • ((1 : ℝ), (0 : W)),
    Eventually.of_forall fun q ↦ (hper.sub_zsmul_eq _).symm, ⟨⟨?_, ?_⟩, ?_⟩,
    (contDiffAt_snd.prodMk hwp).sub contDiffAt_const, fun j hj₁ hj ↦ ?_⟩
  · simp
  · simpa using (Int.fract_lt_one p.2).le
  · simpa using hwK hp
  -- The derivatives of the shifted map of positive order are those of `q ↦ (q.2, w q)`.
  rw [iteratedFDeriv_sub_const_apply hj₁, iteratedFDeriv_prodMk contDiffAt_snd
    hwp (by exact_mod_cast hj), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (norm_iteratedFDeriv_snd_le_one hj₁ p) (hC j hj p hp)

end TauCeti

namespace SymplecticGeometry

/-- **Bounded derivatives of a periodic map from bounds at the ends.** A smooth map
`f : ℝ × ℝ → G` of period one in the second variable, whose derivatives of each order are bounded
on `s > S` and on `s < -S`, has bounded derivatives of every order: on the strip `[-S, S] × ℝ`
they are bounded by periodicity and compactness. -/
theorem mem_smoothBoundedDerivatives_of_periodic {f : ℝ × ℝ → G} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f (0, 1)) {S : ℝ}
    (htop : ∀ m : ℕ, ∃ C, ∀ s > S, ∀ t, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ C)
    (hbot : ∀ m : ℕ, ∃ C, ∀ s < -S, ∀ t, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ C) :
    f ∈ TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) G := by
  refine (TauCeti.mem_smoothBoundedDerivatives ℝ (ℝ × ℝ) G).2 ⟨hf, fun m ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := htop m
  obtain ⟨C₂, hC₂⟩ := hbot m
  obtain ⟨M, -, hM⟩ := (hf.of_le (by exact_mod_cast le_top : ((m : ℕ∞) : ℕ∞ω) ≤ ∞)).contDiffOn
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
      ((isCompact_Icc (a := -S) (b := S)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (subset_univ _)
  refine ⟨max M (max C₁ C₂), fun p ↦ ?_⟩
  obtain ⟨s, t⟩ := p
  rcases lt_or_ge S s with hs | hs
  · exact (hC₁ s hs t).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases lt_or_ge s (-S) with hs' | hs'
  · exact (hC₂ s hs' t).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- In the strip, shift `t` by the integer `⌊t⌋` into `[0, 1]`.
  rw [← (hper.iteratedFDeriv m).sub_zsmul_eq ⌊t⌋]
  refine (hM m le_rfl _ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩).trans (le_max_left _ _)
  · simpa using hs'
  · simpa using hs
  · simp
  · simpa using (Int.fract_lt_one t).le

/-- The derivatives of every order of `p ↦ Θ (p.2, w p)` are bounded on an open set `s` where `w`
is smooth with bounded derivatives of every order and takes values in a compact set `K`, for `Θ`
smooth near `ℝ × K` and of period one in its first variable. -/
theorem exists_bound_iteratedFDeriv_comp_snd_prodMk_of_periodic {Θ : ℝ × W → G}
    {U : Set (ℝ × W)} {K : Set W} {w : ℝ × ℝ → W} {s : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : univ ×ˢ K ⊆ U) (hΘ : ContDiffOn ℝ ∞ Θ U)
    (hper : Function.Periodic Θ (1, 0)) (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w s)
    (hwK : MapsTo w s K) (hwb : ∀ m : ℕ, ∃ C, ∀ p ∈ s, ‖iteratedFDeriv ℝ m w p‖ ≤ C) (m : ℕ) :
    ∃ C, ∀ p ∈ s, ‖iteratedFDeriv ℝ m (fun p ↦ Θ (p.2, w p)) p‖ ≤ C := by
  have hle : ((m : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := (TauCeti.BddDerivOn.comp_snd_prodMk_of_periodic hU hK hKU (hΘ.of_le hle)
    hper hs (TauCeti.bddDerivOn_of_forall_exists_bound (hw.of_le hle) fun i _ ↦ hwb i)
    hwK).exists_bound
  exact ⟨C, hC m le_rfl⟩

/-- **Bounded derivatives of a periodic map read at each end through a bounded map.** Let
`f : ℝ × ℝ → G` be smooth and of period one in the second variable `t`. Suppose that for `s > S`
it equals `Θ (t, w (s, t))`, where `Θ` is smooth on an open set containing `ℝ × K` for a compact
set `K`, of period one in its first variable, and `w` is smooth on `s > a`, takes values in `K`
there, and has every derivative bounded there; and similarly for `s < -S`, with `Θ'`, `K'` and a
map `w'` smooth and bounded with every derivative on `s < a'`. Then `f` has bounded derivatives of
every order. -/
theorem mem_smoothBoundedDerivatives_of_periodic_of_eq_comp {f : ℝ × ℝ → G} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f (0, 1)) {S a a' : ℝ}
    {Θ Θ' : ℝ × W → G} {U U' : Set (ℝ × W)} {K K' : Set W} {w w' : ℝ × ℝ → W}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : univ ×ˢ K ⊆ U) (hΘ : ContDiffOn ℝ ∞ Θ U)
    (hΘper : Function.Periodic Θ (1, 0)) (hw : ContDiffOn ℝ ∞ w {p | a < p.1})
    (hwK : ∀ s > a, ∀ t, w (s, t) ∈ K)
    (hwb : ∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m w (s, t)‖ ≤ C)
    (hfw : ∀ s > S, ∀ t, f (s, t) = Θ (t, w (s, t)))
    (hU' : IsOpen U') (hK' : IsCompact K') (hKU' : univ ×ˢ K' ⊆ U') (hΘ' : ContDiffOn ℝ ∞ Θ' U')
    (hΘper' : Function.Periodic Θ' (1, 0)) (hw' : ContDiffOn ℝ ∞ w' {p | p.1 < a'})
    (hwK' : ∀ s < a', ∀ t, w' (s, t) ∈ K')
    (hwb' : ∀ m : ℕ, ∃ C, ∀ s < a', ∀ t, ‖iteratedFDeriv ℝ m w' (s, t)‖ ≤ C)
    (hfw' : ∀ s < -S, ∀ t, f (s, t) = Θ' (t, w' (s, t))) :
    f ∈ TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) G := by
  refine mem_smoothBoundedDerivatives_of_periodic hf hper (S := max S (max a (-a')))
    (fun m ↦ ?_) (fun m ↦ ?_)
  · obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_comp_snd_prodMk_of_periodic
      hU hK hKU hΘ hΘper (isOpen_lt continuous_const continuous_fst) hw (fun p hp ↦ hwK p.1 hp p.2)
      (fun m ↦ (hwb m).imp fun _ h p hp ↦ h p.1 hp p.2) m
    refine ⟨C, fun s hs t ↦ ?_⟩
    have hsS : S < s := (le_max_left _ _).trans_lt hs
    have hsa : a < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
    have hev : f =ᶠ[𝓝 (s, t)] fun p ↦ Θ (p.2, w p) :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s, t) ∈ {p : ℝ × ℝ | S < p.1} from hsS)) fun p hp ↦ hfw p.1 hp p.2
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
    exact hC (s, t) hsa
  · obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_comp_snd_prodMk_of_periodic
      hU' hK' hKU' hΘ' hΘper' (isOpen_lt continuous_fst continuous_const) hw'
      (fun p hp ↦ hwK' p.1 hp p.2)
      (fun m ↦ (hwb' m).imp fun _ h p hp ↦ h p.1 hp p.2) m
    refine ⟨C, fun s hs t ↦ ?_⟩
    have hsS : s < -S := hs.trans_le (neg_le_neg (le_max_left _ _))
    have hsa : s < a' := hs.trans_le (by
      rw [neg_le]; exact (le_max_right _ _).trans (le_max_right _ _))
    have hev : f =ᶠ[𝓝 (s, t)] fun p ↦ Θ' (p.2, w' p) :=
      eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (s, t) ∈ {p : ℝ × ℝ | p.1 < -S} from hsS)) fun p hp ↦ hfw' p.1 hp p.2
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
    exact hC (s, t) hsa

end SymplecticGeometry

end
