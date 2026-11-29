/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.Morse.ConvexCombination
import SymplecticGeometry.Geometry.Manifold.Morse.LocalFunctionChange
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Changing the function of a Weinstein structure near a critical point

Let `(ω, X, f)` be a Weinstein structure and `p` a critical point of `f`. Let `f'` be smooth on an
open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'` near `p`. Then for every `ε > 0`
there are a compact `K ⊆ U`, with `p` in its interior, and a Weinstein homotopy
`(ω, X, F t)`, `t ∈ [0, 1]`, with the form and the field fixed, such that

* `F 0 = f`, and every `F t` equals `f` outside `K`;
* `F 1` equals `f'` near `p`;
* every `F t` maps `K` into `(f p - ε, f p + ε)`, and has no critical point in `K` but `p`;
* every regular value of `f` outside `(f p - ε, f p + ε)` is a regular value of every `F t`.

The last point is the barrier condition: a regular barrier of the constant family of `f` that
stays away from `(f p - ε, f p + ε)` is one of the homotopy, so that it can be glued to others by
`SymplecticGeometry.IsWeinsteinHomotopy.trans`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`: the
  homotopy of functions near a critical point, with the form and the field fixed.

## Implementation notes

The family `F` is that of `Morse/LocalFunctionChange.lean`:
`IsManifoldNondegenerateCriticalPoint.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul`
at a nondegenerate critical point and
`BirthDeathChart.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul` at the centre
of a birth–death chart, one of which applies since `f` is generalized Morse. Each `(ω, X, F t)` is
a Weinstein structure by `SymplecticGeometry.IsWeinsteinStructure.of_eqOn_compl`, since `F t`
equals `f` off the compact set `K` and has no critical point in `K` but `p`. Near `p`,
`F t = (1 - t) • f + t • f'`, and `p` keeps its type by
`TauCeti.IsManifoldNondegenerateCriticalPoint.one_sub_smul_add_smul` and
`SymplecticGeometry.BirthDeathChart.nonempty_one_sub_smul_add_smul`
(`Morse/ConvexCombination.lean`).

A regular value `c` of `f` outside `(f p - ε, f p + ε)` is not taken by `F t` on `K`, so it is a
regular value of `F t` by `TauCeti.IsRegularValue.of_eqOn_compl`. The regular
barrier of the homotopy is that of the constant family
(`SymplecticGeometry.IsWeinsteinHomotopy.refl`), with its first terms dropped so that every term
is at least `f p + ε`; it is constant in `t`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23 (a)
-/

public section

open Filter Set TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Changing the function of a Weinstein structure near a critical point.** Let `(ω, X, f)` be
a Weinstein structure on a Hausdorff manifold and `p` a critical point of `f`. Let `f'` be smooth
on an open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'` near `p`. Then for every
`ε > 0` there are a compact `K ⊆ U`, with `p` in its interior, and a Weinstein homotopy
`(ω, X, F t)` with the form and the field fixed, such that `F 0 = f`, `F t = f` outside `K`,
`F 1 = f'` near `p`, `F t '' K ⊆ (f p - ε, f p + ε)`, no `F t` has a critical point in `K` other
than `p`, and every regular value of `f` outside `(f p - ε, f p + ε)` is a regular value of every
`F t`. -/
theorem exists_isWeinsteinHomotopy_function_eq_nhds [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) {f' : M → ℝ}
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U) (hX' : IsGradientLikeAt f' X p)
    (hff' : f' p = f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ F : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧ F 1 =ᶠ[𝓝 p] f' ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  have htype := hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty hp
  obtain ⟨K, hK, hKU, hpK, F, hFs, hF0, hFK, hFp, hF1, hFX, hFim, hFcrit⟩ :
      ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
        ∃ F : unitInterval → M → ℝ,
          ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
            (fun q : unitInterval × M ↦ F q.1 q.2) ∧
          F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧
          (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
          F 1 =ᶠ[𝓝 p] f' ∧ (∀ t, IsGradientLike (F t) X) ∧
          (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
          ∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p := by
    rcases htype with hnd | hφ
    · exact hnd.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hW.isGradientLike hf
        hU hpU hf' hX' hff' hε
    · exact hφ.some.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hW.isGradientLike
        hf hU hpU hf' hX' hff' hε
  -- Off `K`, each `F t` agrees with `f`; on `K` its values lie in the interval.
  have hFK' (t : unitInterval) : EqOn (F t) f Kᶜ := fun x hx ↦ hFK t x hx
  have hreg (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
      (hcε : c ∉ Ioo (f p - ε) (f p + ε)) (t : unitInterval) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c :=
    hc.of_eqOn_compl hK.isClosed (hFK' t) fun h ↦ hcε (hFim t h)
  -- Each `(ω, X, F t)` is a Weinstein structure: its only critical point in `K` is `p`, near
  -- which `F t = (1 - t) • f + t • f'`.
  have hWt (t : unitInterval) : IsWeinsteinStructure ω X (F t) := by
    refine hW.of_eqOn_compl hK (hFs.comp (contMDiff_const.prodMk contMDiff_id)) (hFX t) (hFK' t)
      fun x hxK hx ↦ ?_
    rw [hFcrit t x hxK hx]
    have hXp := hW.isGradientLike.isGradientLikeAt p
    rcases htype with hnd | hφ
    · refine .inl ((hnd.one_sub_smul_add_smul ?_ hXp hX' (hW.mdifferentiableAt_field p)
        (unitInterval.nonneg t) (unitInterval.le_one t)).congr_of_eventuallyEq (hFp t).symm)
      exact ((hf'.contMDiffAt (hU.mem_nhds hpU)).contDiffAt_comp_extChartAt_symm).of_le
        (by simp)
    · refine .inr ((hφ.some.nonempty_one_sub_smul_add_smul ?_ hXp hX'
        ((hW.contMDiff_field p).of_le (by simp)) t.property).some.nonempty_of_eventuallyEq
          (hFp t).symm)
      filter_upwards [hU.mem_nhds hpU] with y hy using hf'.contMDiffAt (hU.mem_nhds hy)
  -- The regular barrier of the constant family, from the first term at least `f p + ε` on.
  obtain ⟨c, hc⟩ := (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier
  obtain ⟨N, hN⟩ := (hc.eventually_le (f p + ε)).exists_forall_of_atTop
  refine ⟨K, hK, hKU, hpK, F, ⟨isSmoothFamily_const ω, hW.contMDiff_field.comp contMDiff_snd,
    hFs, hWt, ⟨fun k ↦ c (k + N), fun k ↦ hc.contMDiff _, fun t ↦ ?_, fun C ↦ ?_,
      fun k t ↦ ?_⟩⟩, hF0, hFK, hF1, hFim, hFcrit, hreg⟩
  · exact (hc.strictMono t).comp (strictMono_id.add_const N)
  · exact (tendsto_add_atTop_nat N).eventually (hc.eventually_le C)
  · exact hreg _ (hc.isRegularValue _ t) (fun h ↦ h.2.not_ge (hN _ (by omega) t)) t

end IsWeinsteinStructure

end SymplecticGeometry

end
