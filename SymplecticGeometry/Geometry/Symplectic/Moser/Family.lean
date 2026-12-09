/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Velocity.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Basic
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
import SymplecticGeometry.Geometry.Symplectic.Moser.Field
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Real
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.TimeExtension
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.OneFormCorrection
import SymplecticGeometry.Geometry.Symplectic.Manifold.Family
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Moser's argument along a family and with a parameter

This file holds three forms of Moser's argument near a compact set. In the first, a family of
two-forms runs in the Moser time, and the argument is relative to a compact set or fixes a compact
embedded submanifold. In the second, every value `t ∈ [0, 1]` of a parameter has its own Moser
problem, and the solutions form one diffeotopy in `t`. In the third, a family of two-forms is
pulled back to its first member on a compact set that the diffeotopy maps onto itself. All of
them use the cut-off Moser field `SymplecticGeometry.moserField`.

## Moser's argument along a family

Let `σ` be a two-form and `γ` a one-form on `ℝ × M`, with slices `σ_t` and `γ_t`, such that for
`t ∈ [0, 1]` the slice `σ_t` is closed and `∂_t σ_t = dγ_t` near a compact set `K`. If `γ_t`
vanishes and `σ_t` is nondegenerate at the points of `K`, the flow from time `0` of the cut-off
Moser field `SymplecticGeometry.moserField σ γ ρ`, for a cutoff `ρ` on `ℝ × M` equal to `1` near
`[0, 1] × K`, is a compactly supported diffeotopy `Ψ` fixing `K` with `Ψ_t^* σ_t = σ_0` near `K`
for every `t ∈ [0, 1]`: Moser's equation holds where `ρ = 1`, and trajectories starting near `K`
stay there up to time `1`. For a compact embedded submanifold `f : Q → M` it is enough that
`f^* γ_t = 0`: the correction `γ_t - dφ_t` of
`TauCeti.SmoothEmbedding.exists_contMDiff_mextDeriv_eq_mpullback_prodMk` has the same exterior
derivative and vanishes at the points of `f(Q)`.

The construction of `Ψ` and the computation of `Ψ_t^* σ_t` along a trajectory that stays where
`ρ = 1` do not use the vanishing of `γ_t` on `K`; they are
`TauCeti.SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv`, on which the last section
also rests.

## Moser's argument with a parameter

Let `ω₀` be a closed two-form on `N`, and `σ` a two-form and `β` a one-form on `[0, 1] × N`
with `dβ_t = σ_t - ω₀` and `β_0 = 0`. If every `β_t` vanishes at the points of a compact set `K`
and the forms `ω₀ + s (σ_t - ω₀)`, `s ∈ [0, 1]`, are nondegenerate there, Moser's argument for
the segment from `ω₀` to `σ_t` with the primitive `β_t`, constant in `s`, gives a time-one map
`χ_t` with `χ_t^* σ_t = ω₀` near `K`. To make `χ_t` smooth in `t`, the slices of `σ` and `β`
are extended to all `t ∈ ℝ` (`TauCeti.SmoothForm.timeExtendSlice`), and the Moser fields
`X_{t,s}` are those of one family of two-forms over the points `(t, s)` of `ℝ × ℝ`, with one
cutoff on `(ℝ × ℝ) × N`. They are then jointly smooth in `(t, s, x)`, and so are their flows, by
`TauCeti.contMDiff_timeDependentFlowOf_param_of_complete`; for the time-one maps `χ_t` this is
`TauCeti.contMDiff_timeDependentFlowDiffeomorph_param`. The family `t ↦ χ_t` over `ℝ` starts at
the identity because `β_0 = 0`, and `TauCeti.Diffeotopy.ofReal` restricts it to a diffeotopy.

## Moser's argument mapping a compact set onto itself

Let `τ_t`, `t ∈ [0, 1]`, be two-forms on `N`, nondegenerate at the points of a compact set `K`,
with `τ_0` closed and a smooth family of primitives `β_t` of `τ_t - τ_0` that vanish at the
points of the frontier of `K`. Seeley's time extension `B` of the family `β`
(`TauCeti.SmoothForm.timeExtend`) gives the closed form `σ = pr^* τ_0 + dB` on `ℝ × N`, whose
slices are the `τ_t`, and by Cartan's formula `∂_t σ = d (∂_t B)`. The slices of `∂_t B` vanish
on the frontier of `K`, where every slice of `B` does, so the cut-off Moser field vanishes there
and its flow fixes the frontier. A diffeotopy fixing the frontier of `K` maps `K` onto itself
(`TauCeti.Diffeotopy.image_timeSlice_eq_of_forall_mem_frontier`), so the trajectories starting
in `K` stay in `K`, where Moser's equation holds, and `Φ_t^* τ_t = τ_0` at the points of `K`.

## Main results

* `TauCeti.SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv`: the flow of the
  cut-off Moser field along a family pulls `σ_t` back to `σ_0` at the points whose trajectories
  stay near `[0, 1] × K`.
* `TauCeti.SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv`: Moser's
  argument along a family, relative to a compact set on which the primitives vanish.
* `TauCeti.SmoothEmbedding.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv`: Moser's
  argument along a family, fixing a compact embedded submanifold to which the primitives pull
  back to `0`.
* `TauCeti.SmoothTwoForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`:
  Moser's argument with a parameter in `[0, 1]`, relative to a compact set on which the
  primitives vanish.
* `TauCeti.SmoothTwoForm.exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily`: Moser's
  argument along a family whose primitives vanish on the frontier of a compact set `K`, by a
  diffeotopy mapping `K` onto itself.

All these proofs adapt that of Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`
(`TauCeti/Geometry/Symplectic/Manifold/RelativeMoser.lean`). The proof of
`TauCeti.SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv` runs its
trajectory argument for every time `t ∈ [0, 1]` along a general family instead of for time one
along a reparametrized segment. The proof of
`TauCeti.SmoothTwoForm.exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily` takes the
time extension of the primitives from that of
`TauCeti.SmoothTwoForm.exists_diffeotopy_mpullback_eq_of_isSmoothFamily` (`Moser/Stability.lean`)
and adapts the trajectory argument of
`TauCeti.SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv` to a set that is
mapped onto itself rather than fixed. The proof of
`TauCeti.SmoothTwoForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub` runs
it for time one along the segments `ω₀ + s (σ_t - ω₀)`, with one neighbourhood of `K` for all
values of the parameter.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2
  (Moser's argument).
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

open Filter SymplecticGeometry
open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- **The flow of the cut-off Moser field along a family.** Let `σ` be a two-form and `γ` a
one-form on `ℝ × M`, `M` boundaryless and Hausdorff, with slices `σ_t` and `γ_t` at `t ∈ ℝ`. Let
`K ⊆ M` be compact, and suppose that for `t ∈ [0, 1]` the slice `σ_t` is closed and nondegenerate
at the points of `K`, and that `∂_t σ_t = dγ_t` near `[0, 1] × K`. Then there are a diffeotopy
`Ψ` and an open set `U ⊆ ℝ × M` containing `[0, 1] × K` such that `Ψ` fixes every point outside
a compact set at all times, fixes at all times every point `x` at which `γ_t` vanishes for every
`t ∈ [0, 1]`, has a velocity `X_t` with `ι_{X_t} σ_t = -γ_t` at every `x` with `(t, x) ∈ U` for
`t ∈ [0, 1]`, and satisfies `(Ψ_t^* σ_t)ₓ = (σ_0)ₓ` at every `x` whose trajectory
`s ↦ (s, Ψ_s x)`, `s ∈ [0, t]`, stays in `U`. -/
theorem exists_diffeotopy_mpullback_apply_eq_of_timeDeriv
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (γ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) {K : Set M} (hK : IsCompact K)
    (hγ : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K),
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          σ.timeDeriv).val p.2 =
        mextDeriv (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          γ).val p.2)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ((SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ).bilinFormAt x).Nondegenerate) :
    ∃ Ψ : Diffeotopy I ∞ M, (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, Ψ (t, x) = x) ∧
      (∀ t x, (∀ s ∈ Icc (0 : ℝ) 1,
        (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) γ).val x = 0) →
          Ψ (t, x) = x) ∧
      ∃ U : Set (ℝ × M), IsOpen U ∧ Icc (0 : ℝ) 1 ×ˢ K ⊆ U ∧
        (∀ (t : unitInterval) (x : M), ((t : ℝ), x) ∈ U →
          RoughForm.interior (Ψ.velocity t)
              (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
                σ).val x =
            -(SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
              γ).val x) ∧
        ∀ (t : unitInterval) (x : M), (∀ s : unitInterval, s ≤ t → ((s : ℝ), Ψ (s, x)) ∈ U) →
          (SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
            (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
              σ)).val x =
            (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) σ).val x := by
  -- The points `(t, x)` at which `σ_t` is nondegenerate form an open set containing `[0, 1] × K`.
  set O := {p : ℝ × M | (SmoothTwoForm.flat
    (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ)
      p.2).IsInvertible}
  have hO : IsOpen O := SmoothTwoForm.isOpen_setOfPred_isInvertible_flat_mpullback_prodMk σ
  have hKO : Icc (0 : ℝ) 1 ×ˢ K ⊆ O := fun p hp ↦
    SmoothTwoForm.isInvertible_flat_iff.2 (hnd _ hp.1 _ hp.2)
  obtain ⟨ρ, hρ, hρ1, hρc, hρO, -⟩ :=
    (isCompact_Icc.prod hK).exists_contMDiff_one_nhds_tsupport_subset (𝓘(ℝ, ℝ).prod I) hO hKO
  set X := moserField σ γ ρ
  have hX := contMDiff_moserField σ γ hρ fun p hp ↦ hρO hp
  have hX₁ := hX.of_le (m := 1) (by simp)
  obtain ⟨C, hC, hXC⟩ := exists_isCompact_moserField_eq_zero (σ := σ) (β := γ) hρc
  have hc := isCompleteVectorField_timeDependentSuspensionField hX₁ hC hXC
  let Ψ := timeDependentFlowDiffeotopy (by simp) hX hc
  -- The flow from time `0` to a time `t ∈ [0, 1]` fixes every point at which `γ_s` vanishes for
  -- all `s ∈ [0, 1]`, since the field vanishes there up to `t`.
  have hfix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (hx : ∀ s ∈ Icc (0 : ℝ) 1,
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) γ).val x = 0) :
      timeDependentFlowOf X 0 t x = x :=
    timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hX₁ 0 t fun u hu ↦
      moserField_eq_zero_of_apply_eq_zero
        (hx u (Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1).subset hu)))
  -- `S`: the points near which `ρ = 1`, `σ_t` is nondegenerate and `∂_t σ_t = dγ_t`, where
  -- Moser's equation holds.
  set S := {p : ℝ × M | ∀ᶠ q in 𝓝 p, ρ q = 1 ∧ q ∈ O ∧
    (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id)
        σ.timeDeriv).val q.2 =
      mextDeriv (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id)
        γ).val q.2}
  have hOK : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K), q ∈ O := hO.mem_nhdsSet.2 hKO
  have hKS : Icc (0 : ℝ) 1 ×ˢ K ⊆ S :=
    eventually_nhdsSet_iff_forall.1 (hρ1.and (hOK.and hγ))
  refine ⟨Ψ, ⟨C, hC, fun t x hx ↦ timeDependentFlowDiffeotopy_apply_of_forall_eq_zero _ _ _
    (fun u ↦ hXC u x hx) t⟩, fun t x hx ↦
    (timeDependentFlowDiffeotopy_apply _ _ _ _).trans (hfix t t.property x hx),
    S, isOpen_setOfPred_eventually_nhds, hKS, fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  -- On `S`, where `ρ = 1` and the flat map of `σ_t` is invertible, `ι_{X_t} σ_t = -γ_t`.
  · obtain ⟨hρx, hOx, -⟩ := hx.self_of_nhds
    rw [funext (Diffeotopy.velocity_timeDependentFlowDiffeotopy _ hX hc t),
      interior_moserField σ γ ρ hOx, hρx, neg_one_smul]
  -- Moser's equation holds at every point `(s, y)` of `S` with `s ∈ [0, 1]`.
  have hrate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : M) (hy : (s, y) ∈ S) :
      (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) +
        mlieDerivForm (X s) (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s) σ.val)) y = 0 :=
    moserField_rate_eq_zero (congrFun ((SmoothForm.isClosed_def _).1 (hσ s hs)) y)
      (((Continuous.prodMk_right s).continuousAt.eventually hy).mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
      hy.self_of_nhds.2.2
  have hJ : uIcc (0 : ℝ) t ⊆ Icc 0 1 :=
    (uIcc_of_le t.property.1).trans_subset (Icc_subset_Icc_right t.property.2)
  have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc
    (hX.of_le (by simp)) hc (fun _ _ ↦ (σ.contMDiff.of_le (by simp)).contMDiffAt)
    (s := 0) (t := t) (x := x) fun s hs ↦ by
      have hst := hx ⟨s, hJ hs⟩ (Subtype.coe_le_coe.1
        (by rw [uIcc_of_le t.property.1] at hs; exact hs.2))
      rw [timeDependentFlowDiffeotopy_apply] at hst
      exact hrate s (hJ hs) _ hst
  rw [SmoothForm.coe_mpullback, Diffeotopy.timeSlice_timeDependentFlowDiffeotopy,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact h

/-- **Moser's argument along a family, relative to a compact set.** Let `σ` be a two-form and `γ`
a one-form on `ℝ × M`, `M` boundaryless and Hausdorff, with slices `σ_t` and `γ_t` at `t ∈ ℝ`.
Let `K ⊆ M` be compact, and suppose that for `t ∈ [0, 1]` the slice `σ_t` is closed, `σ_t` is
nondegenerate and `γ_t` vanishes at the points of `K`, and that `∂_t σ_t = dγ_t` near
`[0, 1] × K`. Then there is a diffeotopy `Ψ` which fixes every point outside a compact set at all
times, fixes every point of `K` at all times, fixes at all times every point `x` of `M` at which
`γ_t` vanishes for every `t ∈ [0, 1]`, and satisfies `Ψ_t^* σ_t = σ_0` for every `t ∈ [0, 1]` on
one neighbourhood of `K`. -/
theorem exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (γ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) {K : Set M} (hK : IsCompact K)
    (hγ : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K),
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          σ.timeDeriv).val p.2 =
        mextDeriv (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          γ).val p.2)
    (hγK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ).val x = 0)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ((SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ).bilinFormAt x).Nondegenerate) :
    ∃ Ψ : Diffeotopy I ∞ M, (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, Ψ (t, x) = x) ∧
      (∀ t, ∀ x ∈ K, Ψ (t, x) = x) ∧
      (∀ t x, (∀ s ∈ Icc (0 : ℝ) 1,
        (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) γ).val x = 0) →
          Ψ (t, x) = x) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ t : unitInterval,
        (SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
          (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
            σ)).val x =
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) σ).val x := by
  obtain ⟨Ψ, hΨC, hΨ0, U, hU, hKU, -, hΨU⟩ :=
    exists_diffeotopy_mpullback_apply_eq_of_timeDeriv σ hσ γ hK hγ hnd
  have hfix (t : unitInterval) (x : M) (hx : x ∈ K) : Ψ (t, x) = x :=
    hΨ0 t x fun s hs ↦ hγK s hs x hx
  refine ⟨Ψ, hΨC, hfix, hΨ0, ?_⟩
  -- The trajectories starting near `K` stay in `U` up to time `1`.
  have hT : IsOpen {p : unitInterval × M | ((p.1 : ℝ), Ψ p) ∈ U} :=
    hU.preimage (continuous_subtypeVal.fst'.prodMk Ψ.contMDiff.continuous)
  obtain ⟨u, W, -, hW, hu, hKW, huW⟩ := generalized_tube_lemma isCompact_univ hK hT
    fun p hp ↦ by
      rw [mem_ofPred_eq, hfix p.1 p.2 hp.2]
      exact hKU ⟨p.1.property, hp.2⟩
  filter_upwards [hW.mem_nhdsSet.2 hKW] with x hx t
  exact hΨU t x fun s _ ↦ huW (mk_mem_prod (hu (mem_univ s)) hx)

end TauCeti.SmoothForm

namespace TauCeti.SmoothEmbedding

open Filter
open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]

/-- **Moser's argument along a family fixing a compact submanifold.** Let `σ` be a two-form and
`γ` a one-form on `ℝ × M`, `M` boundaryless, Hausdorff and second-countable, with slices `σ_t`
and `γ_t` at `t ∈ ℝ`, and let `f : Q → M` be a compact embedded submanifold. Suppose that for
`t ∈ [0, 1]` the slice `σ_t` is closed and nondegenerate at the points of `f(Q)` and
`f^* γ_t = 0`, and that `∂_t σ_t = dγ_t` near `[0, 1] × f(Q)`. Then there is a diffeotopy `Ψ`
which fixes every point outside a compact set at all times, fixes every point of `f(Q)` at all
times, and satisfies `Ψ_t^* σ_t = σ_0` for every `t ∈ [0, 1]` on one neighbourhood of `f(Q)`. -/
theorem exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv
    (f : SmoothEmbedding J I ∞ Q M)
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (γ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hγ : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ range f),
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          σ.timeDeriv).val p.2 =
        mextDeriv (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          γ).val p.2)
    (hγf : ∀ t ∈ Icc (0 : ℝ) 1, SmoothForm.mpullback f f.contMDiff
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ) = 0)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      ((SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ).bilinFormAt (f q)).Nondegenerate) :
    ∃ Ψ : Diffeotopy I ∞ M, (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, Ψ (t, x) = x) ∧
      (∀ t q, Ψ (t, f q) = f q) ∧
      ∀ᶠ x in 𝓝ˢ (range f), ∀ t : unitInterval,
        (SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
          (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
            σ)).val x =
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) σ).val x := by
  -- Correct `γ` by the differential of a function `φ` on `ℝ × M`, so that the slices of the
  -- corrected form `γ'` vanish along `f(Q)` as covectors on `M`.
  obtain ⟨φ, hφ, -, -, hdφ⟩ :=
    f.exists_contMDiff_mextDeriv_eq_mpullback_prodMk γ isOpen_univ (subset_univ _)
  set Φ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 0 := SmoothForm.ofFunction ⟨φ, hφ⟩
  have hΦ : Φ.val = RoughForm.ofFunction (𝓘(ℝ, ℝ).prod I) φ := SmoothForm.coe_ofFunction _
  set γ' := γ - mextDerivₗ (𝓘(ℝ, ℝ).prod I) 0 Φ
  have hslice (t : ℝ) :
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ' =
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ -
          mextDerivₗ I 0 (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            Φ) := by
    rw [map_sub, SmoothForm.mextDerivₗ_mpullback]
  -- The slices of `γ'` have the same exterior derivative as those of `γ`.
  have hdγ' (t : ℝ) :
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ').val =
        mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          γ).val := by
    rw [← mextDerivₗ_apply, ← mextDerivₗ_apply, hslice, map_sub, AddSubgroupClass.coe_sub,
      mextDerivₗ_apply, mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv,
      sub_zero]
  -- They vanish at the points of `f(Q)` for `t ∈ [0, 1]`.
  have hγ'f (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : Q) :
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) γ').val (f q) =
        0 := by
    have hq := hdφ t q (by rw [hγf t ht, SmoothBundleForm.zero_apply])
    rw [hslice, SmoothBundleForm.sub_apply, mextDerivₗ_apply,
      SmoothForm.coe_mpullback (Prod.mk t) _ Φ, hΦ, mpullback_ofFunction, ← hq,
      Function.comp_def, sub_self]
  obtain ⟨Ψ, hΨC, hΨf, -, hΨ⟩ :=
    SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv σ hσ γ'
      (isCompact_range f.contMDiff.continuous) (hγ.mono fun p hp ↦ by rw [hp, hdγ'])
      (by rintro t ht _ ⟨q, rfl⟩; exact hγ'f t ht q)
      (by rintro t ht _ ⟨q, rfl⟩; exact hnd t ht q)
  exact ⟨Ψ, hΨC, fun t q ↦ hΨf t _ (mem_range_self q), hΨ⟩

end TauCeti.SmoothEmbedding

namespace TauCeti.SmoothTwoForm

open Filter SymplecticGeometry
open scoped Topology

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **Moser's argument with a parameter, relative to a compact set.** Let `N` be a boundaryless
Hausdorff manifold, `ω₀` a closed two-form on `N`, and `σ` a two-form and `β` a one-form on
`[0, 1] × N`, with slices `σ_t` and `β_t`, such that `dβ_t = σ_t - ω₀` for every `t` and
`β_0 = 0`. Let `K ⊆ N` be compact, and suppose that every `β_t` vanishes at the points of `K` and
that every form `ω₀ + s (σ_t - ω₀)`, `s ∈ [0, 1]`, is nondegenerate at the points of `K`. Then
there is a diffeotopy `χ` which fixes every point of `K` at all times, fixes every point outside
a compact set at all times, is the identity at every time `t` with `β_t = 0`, and satisfies
`χ_t^* σ_t = ω₀` for every `t` on one neighbourhood of `K`. -/
theorem exists_diffeotopy_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub
    {ω₀ : SmoothTwoForm I N} (hω₀ : ω₀.IsClosed)
    (σ : SmoothForm ((𝓡∂ 1).prod I) (unitInterval × N) ℝ 2)
    (β : SmoothForm ((𝓡∂ 1).prod I) (unitInterval × N) ℝ 1)
    (hβ : ∀ t, mextDeriv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val =
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ - ω₀).val)
    (hβ₀ : SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) β = 0)
    {K : Set N} (hK : IsCompact K)
    (hβK : ∀ t, ∀ x ∈ K,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x = 0)
    (hnd : ∀ t, ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((ω₀ + s •
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ - ω₀)).bilinFormAt
        x).Nondegenerate) :
    ∃ χ : Diffeotopy I ∞ N, (∀ t, ∀ x ∈ K, χ (t, x) = x) ∧
      (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, χ (t, x) = x) ∧
      (∀ t, SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β = 0 →
        ∀ x, χ (t, x) = x) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ t,
        (SmoothForm.mpullback (χ.timeSlice t) (χ.timeSlice t).contMDiff
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ)).val x =
          ω₀.val x := by
  -- Extend the slices `σ_t` and `β_t` to all real `t`.
  set σ' := SmoothForm.timeExtendSlice σ
  set β' := SmoothForm.timeExtendSlice β
  have hσ' {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : σ' τ =
      SmoothForm.mpullback (Prod.mk ⟨τ, hτ⟩) (contMDiff_const.prodMk contMDiff_id) σ :=
    SmoothForm.timeExtendSlice_coe σ ⟨τ, hτ⟩
  have hβ' {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : β' τ =
      SmoothForm.mpullback (Prod.mk ⟨τ, hτ⟩) (contMDiff_const.prodMk contMDiff_id) β :=
    SmoothForm.timeExtendSlice_coe β ⟨τ, hτ⟩
  -- The forms `ω₀ + s (σ'_τ - ω₀)` and `β'_τ`, as families over the points `(τ, s)` of `ℝ × ℝ`.
  obtain ⟨Ω, hΩ⟩ := isSmoothFamily_def.mp <| show IsSmoothFamily (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × ℝ ↦ ω₀ + p.2 • (σ' p.1 - ω₀)) from
    (isSmoothFamily_const ω₀).add ((((isSmoothFamily_timeExtendSlice σ).comp Prod.fst
      contMDiff_fst).sub (isSmoothFamily_const ω₀)).fun_smul contMDiff_snd)
  obtain ⟨B, hB⟩ := isSmoothFamily_def.mp <|
    show IsSmoothFamily (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun p : ℝ × ℝ ↦ β' p.1) from
    (isSmoothFamily_timeExtendSlice β).comp Prod.fst contMDiff_fst
  -- A cutoff near `[0, 1]² × K`, supported where the forms of `Ω` are nondegenerate.
  set O := {p : (ℝ × ℝ) × N | (SmoothTwoForm.flat
    (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) Ω)
      p.2).IsInvertible}
  have hO : IsOpen O := SmoothTwoForm.isOpen_setOfPred_isInvertible_flat_mpullback_prodMk Ω
  have hKO : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K ⊆ O := by
    rintro ⟨⟨τ, s⟩, x⟩ ⟨⟨hτ, hs⟩, hx⟩
    simp only [O, mem_ofPred_eq, hΩ]
    rw [SmoothTwoForm.isInvertible_flat_iff, hσ' hτ]
    exact hnd _ x hx s hs
  obtain ⟨ρ, hρ, hρ1, hρc, hρO, -⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod hK).exists_contMDiff_one_nhds_tsupport_subset
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) hO hKO
  -- The Moser fields `Y τ s`, jointly smooth in `(τ, s, x)` and supported in a compact set.
  set Y : ℝ → ℝ → (x : N) → TangentSpace I x := fun τ s ↦ moserField Ω B ρ (τ, s)
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I.tangent ∞
      (fun p : ℝ × ℝ × N ↦ (⟨p.2.2, Y p.1 p.2.1 p.2.2⟩ : TangentBundle I N)) :=
    (contMDiff_moserField Ω B hρ fun p hp ↦ hρO hp).comp
      ((contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd)
  have hYτ (τ : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × N ↦ (⟨p.2, Y τ p.1 p.2⟩ : TangentBundle I N)) :=
    hY.comp (contMDiff_const.prodMk contMDiff_id)
  have hY0 {τ : ℝ} {x : N} (h : (β' τ).val x = 0) (s : ℝ) : Y τ s x = 0 :=
    moserField_eq_zero_of_apply_eq_zero (by rw [hB]; exact h)
  obtain ⟨C, hC, hXC⟩ := exists_isCompact_moserField_eq_zero (σ := Ω) (β := B) hρc
  have hYC (τ s : ℝ) (y : N) (hy : y ∉ C) : Y τ s y = 0 := hXC (τ, s) y hy
  have hc (τ : ℝ) := isCompleteVectorField_timeDependentSuspensionField
    ((hYτ τ).of_le (m := 1) (by simp)) hC (hYC τ)
  have hflow := contMDiff_timeDependentFlowOf_param_of_complete le_top hY hc
  -- `χ_τ` is the time-one map of the flow of `Y τ`.
  set ψ : ℝ → N ≃ₘ⟮I, I⟯ N := fun τ ↦ timeDependentFlowDiffeomorph (hc τ) le_top (hYτ τ) 0 1
  have hψ (τ : ℝ) (x : N) : ψ τ x = timeDependentFlowOf (Y τ) 0 1 x :=
    timeDependentFlowDiffeomorph_apply _ _ _ _ _ _
  have hψs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × N ↦ ψ p.1 p.2) :=
    (contMDiff_timeDependentFlowDiffeomorph_param le_top hY hc 0).comp
      (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have hψ0 (τ : ℝ) (x : N) (h : ∀ s, Y τ s x = 0) : ψ τ x = x := by
    rw [hψ]
    exact timeDependentFlowOf_eq_self_of_forall_eq_zero ((hYτ τ).of_le (by simp)) h 0 1
  have hψ₀ (x : N) : ψ 0 x = x := hψ0 0 x <| hY0 <| by
    rw [← Set.Icc.coe_zero, hβ' (0 : unitInterval).property, Subtype.coe_eta, hβ₀,
      SmoothBundleForm.zero_apply]
  let χ := Diffeotopy.ofReal ψ hψs hψ₀
  have hχ (t : unitInterval) (x : N) : χ (t, x) = ψ t x := Diffeotopy.ofReal_apply ψ hψs hψ₀ _
  refine ⟨χ, fun t x hx ↦ (hχ t x).trans (hψ0 t x (hY0 (by rw [hβ' t.property]; exact hβK t x hx))),
    ⟨C, hC, fun t x hx ↦ (hχ t x).trans (hψ0 t x fun s ↦ hYC t s x hx)⟩,
    fun t ht x ↦ (hχ t x).trans (hψ0 t x (hY0 (by
      rw [hβ' t.property, ht, SmoothBundleForm.zero_apply]))), ?_⟩
  -- `S`: the points near which `ρ = 1` and the forms of `Ω` are nondegenerate, where Moser's
  -- equation holds.
  set S := {p : (ℝ × ℝ) × N | ∀ᶠ q in 𝓝 p, ρ q = 1 ∧ q ∈ O}
  have hKS : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K ⊆ S :=
    eventually_nhdsSet_iff_forall.1 (hρ1.and (hO.mem_nhdsSet.2 hKO))
  -- The trajectories starting near `K` stay in `S` up to time `1`, for every `τ ∈ [0, 1]`.
  have hφ :
      Continuous fun p : (ℝ × ℝ) × N ↦ (p.1, timeDependentFlowOf (Y p.1.1) 0 p.1.2 p.2) :=
    continuous_fst.prodMk (hflow.comp (contMDiff_fst.fst.prodMk
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst.snd).prodMk
        contMDiff_snd))).continuous
  have hT : IsOpen {p : (ℝ × ℝ) × N | (p.1, timeDependentFlowOf (Y p.1.1) 0 p.1.2 p.2) ∈ S} :=
    isOpen_setOfPred_eventually_nhds.preimage hφ
  obtain ⟨u, W, -, hW, hu, hKW, huW⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc) hK hT fun p hp ↦ by
      have hp0 : ∀ s, Y p.1.1 s p.2 = 0 := hY0 (by
        rw [hβ' hp.1.1]
        exact hβK _ _ hp.2)
      rw [mem_ofPred_eq, timeDependentFlowOf_eq_self_of_forall_eq_zero
        ((hYτ _).of_le (by simp)) hp0 0 p.1.2]
      exact hKS hp
  filter_upwards [hW.mem_nhdsSet.2 hKW] with x hx t
  -- For this `t`, `Y t` is the Moser field of the segment `ω₀ + s (σ_t - ω₀)`, with the
  -- primitive `β_t` constant in `s`.
  have hYt : Y t = moserField (SmoothForm.lineMapFamily ω₀ (σ' t) contDiff_id)
      (SmoothForm.mpullback Prod.snd contMDiff_snd (β' t)) fun q ↦ ρ ((t, q.1), q.2) := by
    funext s
    exact moserField_congr (by rw [hΩ, SmoothForm.mpullback_prodMk_lineMapFamily, id])
      (by rw [hB, SmoothForm.mpullback_prodMk_mpullback_snd]) fun _ ↦ rfl
  have hYt' := hYτ t
  have hct := hc t
  rw [hYt] at hYt' hct
  rw [SmoothForm.coe_mpullback, Diffeotopy.timeSlice_ofReal, funext (hψ t), ← hσ' t.property,
    hYt]
  refine mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply hω₀
    (SmoothForm.mextDerivₗ_eq_iff.2 (by rw [hσ' t.property, hβ' t.property, hβ t])).symm
    (hYt'.of_le (by simp)) hct
    fun s hs ↦ ?_
  -- The trajectory stays in `S`, where `ρ = 1` and the forms of `Ω` are nondegenerate.
  have hS : (((t : ℝ), s), timeDependentFlowOf (Y t) 0 s x) ∈ S :=
    huW (mk_mem_prod (hu (mk_mem_prod t.property hs)) hx)
  rw [hYt] at hS
  refine ((Continuous.prodMk_right ((t : ℝ), s)).continuousAt.eventually hS).mono
    fun z hz ↦ ⟨hz.1, ?_⟩
  have h := hz.2
  simp only [O, mem_ofPred_eq, hΩ] at h
  exact h


/-- **Moser's argument mapping a compact set onto itself.** Let `N` be a boundaryless Hausdorff
manifold and `τ_t`, `t ∈ [0, 1]`, two-forms on `N` with `τ_0` closed, and let `β_t` be a smooth
family of one-forms with `dβ_t = τ_t - τ_0`. Let `K ⊆ N` be compact, and suppose that every
`τ_t` is nondegenerate at the points of `K` and every `β_t` vanishes at the points of the
frontier of `K`. Then there is a diffeotopy `Φ` which fixes every point of the frontier of `K` at
all times, maps `K` onto itself at every time, and satisfies `(Φ_t^* τ_t)ₓ = (τ_0)ₓ` for every
`t` and every `x ∈ K`. -/
theorem exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily
    {τ : unitInterval → SmoothTwoForm I N} (hτ : (τ 0).IsClosed)
    {β : unitInterval → SmoothForm I N ℝ 1} (hβ : IsSmoothFamily (𝓡∂ 1) β)
    (hdβ : ∀ t, mextDeriv (β t).val = (τ t - τ 0).val)
    {K : Set N} (hK : IsCompact K)
    (hnd : ∀ t, ∀ x ∈ K, ((τ t).bilinFormAt x).Nondegenerate)
    (hβK : ∀ t, ∀ x ∈ frontier K, (β t).val x = 0) :
    ∃ Φ : Diffeotopy I ∞ N, (∀ t, ∀ x ∈ frontier K, Φ (t, x) = x) ∧
      (∀ t, Φ.timeSlice t '' K = K) ∧
      ∀ t, ∀ x ∈ K,
        (SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff (τ t)).val x =
          (τ 0).val x := by
  -- The closed form `σ = pr^* τ_0 + dB` on `ℝ × N`, `B` the time extension of the family `β`,
  -- has the slices `τ_t` for `t ∈ [0, 1]`.
  obtain ⟨Ω, hΩ⟩ := isSmoothFamily_def.mp hβ
  set B := SmoothForm.timeExtend Ω
  set σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × N) ℝ 2 :=
    SmoothForm.mpullback Prod.snd contMDiff_snd (τ 0) + mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 B with hσ
  obtain ⟨hσc, hσI⟩ : σ.IsClosed ∧ ∀ t : unitInterval,
      SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) σ = τ t :=
    SmoothForm.isClosed_mpullback_snd_add_mextDerivₗ_timeExtend_and_mpullback_prodMk_eq hτ hΩ hdβ
  -- Its time derivative is `d (∂_t B)`.
  have hσγ : σ.timeDeriv = mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 B.timeDeriv := by
    rw [← SmoothForm.mextDerivₗ_timeInterior hσc, hσ, SmoothForm.timeInterior_add,
      SmoothForm.timeInterior_mpullback_snd, zero_add,
      SmoothForm.mextDerivₗ_timeInterior (SmoothForm.isClosed_mextDerivₗ B),
      SmoothForm.timeDeriv_mextDerivₗ]
  -- The slices of `∂_t B` vanish on the frontier of `K`, where all slices of `B` vanish.
  have hγK (s : ℝ) (x : N) (hx : x ∈ frontier K) :
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
        B.timeDeriv).val x = 0 :=
    SmoothForm.mpullback_prodMk_timeDeriv_apply_eq_zero (fun u ↦ by
      rw [SmoothForm.mpullback_prodMk_timeExtend_eq_timeExtendSlice]
      exact SmoothForm.timeExtendSlice_apply_eq_zero (fun t ↦ by rw [hΩ]; exact hβK t x hx) u) s
  obtain ⟨Φ, -, hΦ0, U, -, hKU, -, hΦU⟩ :=
    SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv σ
      (fun t _ ↦ hσc.mpullback _ _) B.timeDeriv hK
      (Eventually.of_forall fun p ↦ by
        rw [hσγ, ← SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_apply])
      fun t ht x hx ↦ by
        have h := hσI ⟨t, ht⟩
        rw [Subtype.coe_mk] at h
        rw [h]
        exact hnd _ x hx
  -- The diffeotopy fixes the frontier of `K`, so the trajectories starting in `K` stay in `K`.
  have hfront (t : unitInterval) (x : N) (hx : x ∈ frontier K) : Φ (t, x) = x :=
    hΦ0 t x fun s _ ↦ hγK s x hx
  refine ⟨Φ, hfront, Φ.image_timeSlice_eq_of_forall_mem_frontier hfront, fun t x hx ↦ ?_⟩
  have h := hΦU t x fun s _ ↦
    hKU ⟨s.property, (Φ.apply_mem_iff_of_forall_mem_frontier hfront (s, x)).2 hx⟩
  have h₀ := hσI 0
  rw [Icc.coe_zero] at h₀
  rwa [hσI, h₀] at h
end TauCeti.SmoothTwoForm
