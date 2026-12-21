/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.ConnectingCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalTrajectorySign
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableSet
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints

/-!
# The normal degree of the pushed-down attaching sphere is the signed trajectory count

Let `X` be a Morse–Smale pseudo-gradient adapted to the Morse function `f`, with orientation data
`𝔬 : TauCeti.MorseOrientation f X`, let `D : 𝔬.BandCellChoice a b c` be choices of width `ε` for a
band whose critical points lie on the level `c`, and let `q` be a critical point of index `m` on
that level. Let `p` be a critical point of index `m + 1`, `σ_d` the attaching sphere of the cell of
`p` pushed down to a level `d` with `c < d ≤ c + ε`, and `W` the open set of points of the sphere
that `σ_d` sends into the neighbourhood `V_q` of the stable disc of `q`. We show that the normal
degree `TauCeti.IsAdaptedPseudoGradient.normalDegree` of `σ_d` at `q` on `W` is

`(-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q * hX.signedMorseBoundaryCoeff 𝔬 p q`

(`MorseOrientation.BandCellChoice.normalDegree_eq_neg_one_pow_mul_signedMorseBoundaryCoeff`).
For two consecutive bands, the coefficient on `q` of the image of the basis vector of `p` under
the connecting map of the triple of sublevels is therefore `(-1) ^ m` times the integral Morse
boundary coefficient
(`MorseOrientation.bandCellEquiv_singularHomologyδ_symm_single_eq_signedMorseBoundaryCoeff`).

## The argument

On `W`, the zeros of the normal map are the points that `σ_d` sends into `W^s(q)`
(`TauCeti.MorseOrientation.BandCellChoice.mem_stableDiscNeighborhood_and_normalMap_eq_zero_iff`),
and every such point lies in `W`. They are finitely many
(`TauCeti.IsAdaptedPseudoGradient.finite_sphere_pushedMorseCellMap_mem_stableSet`), so the normal
degree is the sum of the local indices at these zeros
(`TauCeti.IsAdaptedPseudoGradient.normalDegree_eq_sum_localIndex`). At each of them, `0` is a time
of linear forward flow in the chart at `q`
(`TauCeti.MorseOrientation.BandCellChoice.zero_mem_linearForwardTimes_of_mem_stableSet`), and the
local index is `(-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q` times the sign of the
trajectory through the zero
(`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_trajectorySign`).
Pushing on to the middle level `(f p + f q) / 2` carries the zeros bijectively onto the
trajectory slice `hX.morseTrajectorySlice p q`
(`TauCeti.IsAdaptedPseudoGradient.bijOn_pushedMorseCellMap_sphere_morseTrajectorySlice`), without
changing the signs (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow`), and the sum of the
signs over that slice is the boundary coefficient
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_finsum_mem`).

Milnor (§7) computes the boundary coefficients of the cellular chain complex of a Morse function
as intersection numbers of the attaching sphere of `p` with the belt sphere of `q`. Here the
intersection points are counted as the trajectories from `p` to `q`, with the trajectory signs
of Tau Ceti, which follow Hutchings (§2.3). The sign `(-1) ^ m` comes from orienting the attaching
sphere as the boundary of the disc and the trajectories through `𝔬` independently, as
`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_trajectorySign`
explains; this file does not compare it with the conventions of Milnor.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

noncomputable section

open CategoryTheory Function Metric Set Module TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X}

namespace MorseOrientation.BandCellChoice

variable {a b c : ℝ} (D : 𝔬.BandCellChoice a b c) {m : ℕ}
  (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
  (hX : IsAdaptedPseudoGradient f X) (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {p : criticalPoints 𝓘(ℝ, E) f} (hk : m + 1 ≤ finrank ℝ E)
  (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) {δ : ℝ} (hδ : 0 < δ)
  (hdisc : closedBall 0 √δ ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
    (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - δ) (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - δ))
  (hcd : c < d) (hdc : d ≤ c + D.ε)

include h hf hcd

/-- **The normal degree of the pushed-down attaching sphere is the signed trajectory count.** Let
`X` be Morse–Smale and `f` Morse, `D` choices of width `ε` for a band whose critical points lie on
the level `c`, `q` a critical point of index `m` on that level and `p` one of index `m + 1`. Push
the attaching sphere `w ↦ ψ⁻¹(√δ • (w, 0))` of the cell of `p` down to a level `d` with
`c < d ≤ c + ε` and `d ≤ f p - δ`, such that no critical value lies in `[d, f p - δ]`, and let `W`
be the open set of points of the sphere that the push-down sends into the neighbourhood `V_q` of
the stable disc of `q`. Then the normal degree of the pushed-down sphere at `q` on `W`, for the
chart `𝔬.chart q`, is `(-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q` times the integral
Morse boundary coefficient `hX.signedMorseBoundaryCoeff 𝔬 p q`. -/
theorem normalDegree_eq_neg_one_pow_mul_signedMorseBoundaryCoeff :
    hX.normalDegree (𝔬.chart p) (𝔬.chart q.val) hk δ d
        (D.preimageStableDiscNeighborhoodOpens q
          (hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd
            hgap ≫ TopCat.ofHom (sublevelInclusion f d (c + D.ε) hdc))) =
      (-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q.val.val *
        hX.signedMorseBoundaryCoeff 𝔬 p q.val.val := by
  set σ := hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd
    hgap ≫ TopCat.ofHom (sublevelInclusion f d (c + D.ε) hdc)
  set W := D.preimageStableDiscNeighborhoodOpens q σ
  set ν := hX.normalMap (𝔬.chart p) (𝔬.chart q.val) hk δ d
  have hpq : manifoldMorseIndex 𝓘(ℝ, E) f p =
      manifoldMorseIndex 𝓘(ℝ, E) f (q.val.val : M) + 1 := by
    rw [hkp, q.property]
  have hqd : f q.val.val < d := by rw [q.val.property]; exact hcd
  have hσ (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      (σ (ULift.up w) : M) = hX.pushedMorseSphereMap (𝔬.chart p) hk δ d w :=
    (coe_sublevelInclusion_apply f hdc _).trans
      (hX.coe_pushedMorseAttachingMap_apply _ _ hk hkp hδ hdisc hd hgap (ULift.up w))
  have hlevel (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      f (hX.pushedMorseSphereMap (𝔬.chart p) hk δ d w) ≤ c + D.ε :=
    (hX.apply_pushedMorseSphereMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd hgap
      w).trans_le hdc
  -- A point of the sphere is a zero of the normal map on `W` exactly when the push-down sends it
  -- into `W^s(q)`.
  have hzero (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      w ∈ W ∧ ν w = 0 ↔
        hX.pushedMorseCellMap (𝔬.chart p) hk δ d w ∈ hX.flow.stableSet q.val.val := by
    rw [D.mem_preimageStableDiscNeighborhoodOpens_iff, hσ,
      ← IsAdaptedPseudoGradient.pushedMorseSphereMap_apply]
    exact D.mem_stableDiscNeighborhood_and_normalMap_eq_zero_iff q hX _ hk δ d (hlevel w)
  have hcont : ContinuousOn ν W :=
    hX.continuousOn_normalMap (𝔬.chart p) (𝔬.chart q.val) hk δ d (𝔬.coord_mfderiv_chart p) hkp
      hδ hdisc hd hgap fun w hw ↦ by
        have hV := (D.mem_preimageStableDiscNeighborhoodOpens_iff q σ).1 hw
        rw [hσ] at hV
        have hs := ((D.mem_stableDiscNeighborhood_iff q).1 hV).1
        rw [D.chart_source] at hs
        exact hs.1
  -- The zeros of the normal map on `W`, as points of `W`, correspond to the trajectory slice.
  set Z := (W : Set _).domRestrict ν ⁻¹' {0}
  have hZ : BijOn (fun w : W ↦ hX.pushedMorseCellMap (𝔬.chart p) hk δ ((f p + f q.val.val) / 2)
      (w : EuclideanSpace ℝ (Fin (m + 1)))) Z (hX.morseTrajectorySlice p q.val.val) := by
    have hB := hX.bijOn_pushedMorseCellMap_sphere_morseTrajectorySlice (𝔬.chart p)
      (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hqd hd hgap
    refine ⟨fun w hw ↦ hB.mapsTo ⟨w.val.property, (hzero w).1 ⟨w.property, hw⟩⟩,
      fun w _ w' _ hww' ↦ ?_, fun z hz ↦ ?_⟩
    · exact Subtype.val_injective (Subtype.val_injective (hB.injOn
        ⟨w.val.property, (hzero w).1 ⟨w.property, ‹w ∈ Z›⟩⟩
        ⟨w'.val.property, (hzero w').1 ⟨w'.property, ‹w' ∈ Z›⟩⟩ hww'))
    · obtain ⟨v, ⟨hv, hvq⟩, rfl⟩ := hB.surjOn hz
      obtain ⟨hvW, hv0⟩ := (hzero ⟨v, hv⟩).2 hvq
      exact ⟨⟨⟨v, hv⟩, hvW⟩, hv0, rfl⟩
  have hfin : Z.Finite :=
    hZ.finite_iff_finite.2
      (IsAdaptedPseudoGradient.IsMorseSmale.finite_morseTrajectorySlice h hf hpq)
  rw [hX.normalDegree_eq_sum_localIndex _ _ _ _ _ hcont hfin, ← finsum_mem_coe_finset,
    Finite.coe_toFinset,
    IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_finsum_mem hpq, mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn _ hZ fun w hw ↦ ?_
  have hwq := (hzero w).1 ⟨w.property, hw⟩
  have hlev := hlevel w.val
  rw [IsAdaptedPseudoGradient.pushedMorseSphereMap_apply] at hlev
  rw [dite_eq_left hpq]
  refine (IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_trajectorySign hX 𝔬 h hf
    hk q.property hpq hδ hdisc hd hgap w hwq
    (D.zero_mem_linearForwardTimes_of_mem_stableSet q hX hwq hlev) W w.property hcont).trans ?_
  -- The trajectory signs at the points of an orbit on the levels `d` and `(f p + f q) / 2` agree.
  have hx : (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.morseCellMap hk δ
      (w : EuclideanSpace ℝ (Fin (m + 1))) ∈
        hX.flow.unstableSet p ∩ hX.flow.stableSet q.val.val :=
    ⟨hX.mapsTo_morseCellMap_closedBall_unstableSet (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp
        hδ hdisc (sphere_subset_closedBall w.val.property),
      (hX.levelPoint_mem_stableSet_iff d).1
        (by rwa [IsAdaptedPseudoGradient.pushedMorseCellMap_apply] at hwq)⟩
  rw [IsAdaptedPseudoGradient.pushedMorseCellMap_apply,
    IsAdaptedPseudoGradient.pushedMorseCellMap_apply, IsAdaptedPseudoGradient.levelPoint_def,
    IsAdaptedPseudoGradient.levelPoint_def,
    IsAdaptedPseudoGradient.trajectorySign_flow (𝔬.coord_mfderiv_chart p)
      (𝔬.coord_mfderiv_chart q.val) h hf hx,
    IsAdaptedPseudoGradient.trajectorySign_flow (𝔬.coord_mfderiv_chart p)
      (𝔬.coord_mfderiv_chart q.val) h hf hx]

end MorseOrientation.BandCellChoice

namespace MorseOrientation

variable {a b c c₀ c₁ : ℝ}
  (D' : 𝔬.BandCellChoice a b c₀) (D : 𝔬.BandCellChoice b c c₁) {m : ℕ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc b c → f x = c₁)
  (hX : IsAdaptedPseudoGradient f X) (h : hX.IsMorseSmale)
  (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m + 1})
  (q : {q : {q : criticalPoints 𝓘(ℝ, E) f // f q = c₀} //
    manifoldMorseIndex 𝓘(ℝ, E) f (q : M) = m})

include h in
/-- **The coefficients of the connecting map are the signed trajectory counts.** Let `X` be
Morse–Smale, let the critical points of `f` in the band `f⁻¹[a, b]` lie on the level `c₀` and
those in `f⁻¹[b, c]` on the level `c₁`, and let `p` be a critical point of index `m + 1` on the
level `c₁` and `q` one of index `m` on the level `c₀`. Then the coefficient on `q`, in the
oriented cell basis of `H_m(M_b, M_a; ℤ)`, of the image under the connecting map of the triple
`M_a ⊆ M_b ⊆ M_c` of the basis vector of `p` in the oriented cell basis of
`H_{m+1}(M_c, M_b; ℤ)` is `(-1) ^ m` times the integral Morse boundary coefficient
`hX.signedMorseBoundaryCoeff 𝔬 p q`, the signed count of the trajectories from `p` to `q`. -/
theorem bandCellEquiv_singularHomologyδ_symm_single_eq_signedMorseBoundaryCoeff :
    bandCellEquiv D' m ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit' hf
        ((TopTriple.ofInclusions (X := TopCat.of M)
            (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
            (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl
          ((bandCellEquiv D (m + 1) ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact)
            hcrit hf).symm (Finsupp.single p 1))) q =
      (-1) ^ m * hX.signedMorseBoundaryCoeff 𝔬 p.val.val q.val.val := by
  -- Push the attaching sphere of `p` down to the level `c₀ + ε'`: no critical value lies in
  -- `[c₀ + ε', c₁ - ε]`, and `q` lies below that level.
  have hp : f p = c₁ := p.val.property
  have hd : c₀ + D'.ε ≤ f p - D.ε := by rw [hp]; exact D'.add_ε_le.trans D.le_sub_ε
  have hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc (c₀ + D'.ε) (f p - D.ε) := by
    rintro r hr ⟨hr₁, hr₂⟩
    rcases le_total (f r) b with hrb | hrb
    · have := hcrit' r hr ⟨D'.le_sub_ε.trans (by linarith [D'.ε_pos]), hrb⟩
      linarith [D'.ε_pos]
    · have := hcrit r hr ⟨hrb, by linarith [D.ε_pos, D.add_ε_le]⟩
      linarith [D.ε_pos]
  rw [bandCellEquiv_singularHomologyδ_bandCellEquiv_symm_single D' D hf hcrit' hcrit hX p q le_rfl
      hgap,
    D'.normalDegree_eq_neg_one_pow_mul_signedMorseBoundaryCoeff q hX h hf _ p.property D.ε_pos
      _ hd hgap (by linarith [D'.ε_pos]) le_rfl]
  obtain hp | hp := Int.units_eq_one_or (𝔬.normalizedSign p.val.val) <;>
  obtain hq | hq := Int.units_eq_one_or (𝔬.normalizedSign q.val.val) <;>
  simp only [hp, hq] <;> push_cast <;> ring

end MorseOrientation

end TauCeti

end
