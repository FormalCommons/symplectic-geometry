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
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Manifold.Riemannian.Cutoff

/-!
# Changing the function of a Weinstein structure near a critical point or a disc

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

The file also proves the version along a disc `Δ = ι '' closedBall 0 1`. There `X` is
gradient-like for `f'` near each point of `Δ`, has no zero on `Δ \ O` for an open `O`, and
`f' = f` on `Δ` and on `U ∩ O`. The homotopy then equals `f` on `O` as well as off a compact
`C ⊆ U`, ends equal to `f'` near `Δ`, and keeps the values on `C` in the `ε`-thickening of
`f '' Δ`, with the barrier condition for the regular values of `f` outside that thickening.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`: the
  homotopy of functions near a critical point, with the form and the field fixed.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet_image_closedBall`: the
  version along a disc, in the namespace `SymplecticGeometry`.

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

Along a disc the family is `G t = f + t β (f' - f)`, for a cut-off `β` equal to `1` near `Δ`.
Its differential is `(1 - t β) df + t β df' + t (f' - f) dβ`. Measured in a smooth metric
(`TauCeti.nonempty_contMDiffRiemannianMetric`), the last term is small for the cut-off of
`IsCompact.exists_cutoff_of_forall_eq_zero`, since `f' - f` vanishes on `Δ`, and it vanishes
on `O`. So `SymplecticGeometry.exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`
keeps `X` gradient-like for `G t` near `Δ`; off the support of `β`, `G t = f`. The support
of `β` is chosen so small that `f` has no critical point there outside `O`, and that `f` and
`f' - f` stay within `ε / 2` of `f '' Δ` and of `0`. Since `X` is gradient-like for both `f`
and `G t` there, they have the same critical points, near which `G t = f`. The rest is as
above.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23 (a), and its proof for the version along a disc
-/

public section

open Bundle Filter Set Metric TauCeti TauCeti.Manifold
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

/-- **Changing the function of a Weinstein structure along a disc.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold, `U` an open set, and `Δ = ι '' closedBall 0 1` the
image of the closed unit ball of a finite-dimensional real normed space under a continuous map
`ι`, with `Δ ⊆ U`. Let `O` be an open set such that `X` has no zero on `Δ \ O`, and `f'` a
function smooth on `U` such that `X` is gradient-like for `f'` near each point of `Δ`, and
`f' = f` on `Δ` and on `U ∩ O`. Then for every `ε > 0` there are a family `G t`, `t ∈ [0, 1]`,
of functions such that `(ω, X, G t)` is a Weinstein homotopy with the form and the field fixed,
and a compact `C ⊆ U`, such that `G 0 = f`, every `G t` equals `f` off `C` and on `O`, `G 1`
equals `f'` near `Δ`, every `G t` maps `C` into the `ε`-thickening of `f '' Δ`, every critical
point of `G t` in `C` is a critical point of `f`, and every regular value of `f` outside that
thickening is a regular value of every `G t`. -/
theorem exists_isWeinsteinHomotopy_function_eq_nhdsSet_image_closedBall [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : Set M} (hU : IsOpen U) {f' : M → ℝ}
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : F → M}
    (hι : Continuous ι) (hΔ : ι '' closedBall 0 1 ⊆ U) {O : Set M} (hO : IsOpen O)
    (hX₀ : ∀ x ∈ ι '' closedBall 0 1 \ O, X x ≠ 0)
    (hf'X : ∀ x ∈ ι '' closedBall 0 1, IsGradientLikeAt f' X x)
    (hf'Δ : ∀ x ∈ ι '' closedBall 0 1, f' x = f x) (hf'O : ∀ x ∈ U ∩ O, f' x = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) G ∧ G 0 = f ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ (∀ t, EqOn (G t) f Cᶜ) ∧ (∀ t, EqOn (G t) f O) ∧
        G 1 =ᶠ[𝓝ˢ (ι '' closedBall 0 1)] f' ∧
        (∀ t, G t '' C ⊆ thickening ε (f '' (ι '' closedBall 0 1))) ∧
        (∀ t, ∀ x ∈ C, x ∈ criticalPoints 𝓘(ℝ, E) (G t) → x ∈ criticalPoints 𝓘(ℝ, E) f) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ thickening ε (f '' (ι '' closedBall 0 1)) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  set Δ := ι '' closedBall (0 : F) 1
  set S := f '' Δ
  have hΔc : IsCompact Δ := (isCompact_closedBall 0 1).image hι
  have hh : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (f' - f) U := hf'.sub hf.contMDiffOn
  have hha (x : M) (hx : x ∈ U) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (f' - f) x :=
    (hh x hx).contMDiffAt (hU.mem_nhds hx)
  have hf'a (x : M) (hx : x ∈ U) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f' x :=
    ((hf' x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x := (hf x).mdifferentiableAt (by simp)
  -- A smooth metric, in which the differentials are measured.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (F := E) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) (⊤ : ℕ∞) E
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- Near `Δ`, `X` stays gradient-like for small perturbations of convex combinations of `f`, `f'`.
  obtain ⟨V, hV, hΔV, δ, hδ, hgl⟩ := exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le
    g hΔc hO (fun x _ ↦ hW.isGradientLike.isGradientLikeAt x) hf'X
    (fun x _ ↦ (hW.contMDiff_field x).of_le (by simp)) hX₀
  -- The open set in which the cut-off lives: there `f` has no critical point off `O`, and the
  -- values of `f` and `f' - f` stay close to `S` and to `0`.
  set W := V ∩ ((criticalPoints 𝓘(ℝ, E) f)ᶜ ∪ O) ∩ f ⁻¹' thickening (ε / 2) S ∩
    (U ∩ (f' - f) ⁻¹' ball 0 (ε / 2))
  have hWo : IsOpen W :=
    ((hV.inter (hW.isGeneralizedMorse.isClosed_criticalPoints.isOpen_compl.union hO)).inter
      (isOpen_thickening.preimage hf.continuous)).inter
      (hh.continuousOn.isOpen_inter_preimage hU isOpen_ball)
  have hΔW : Δ ⊆ W := fun x hx ↦ by
    refine ⟨⟨⟨hΔV hx, ?_⟩, self_subset_thickening (by positivity) _ (mem_image_of_mem f hx)⟩,
      hΔ hx, ?_⟩
    · by_cases hxO : x ∈ O
      · exact .inr hxO
      · exact .inl fun hc ↦ hX₀ x ⟨hx, hxO⟩
          (((hW.isGradientLike.isGradientLikeAt x).eq_zero_iff).2 hc)
    · simp [hf'Δ x hx, half_pos hε]
  -- A cut-off `β`, equal to `1` near `Δ`, with `|f' - f| ‖dβ‖ ≤ δ`.
  obtain ⟨β, hβs, hβI, hβ1, hβc, hβW, hβh⟩ :=
    hΔc.exists_cutoff_of_forall_eq_zero hU hΔ (hh.of_le (by simp))
      (fun x hx ↦ sub_eq_zero.2 (hf'Δ x hx)) hδ hWo hΔW
  have hβU {x : M} (hx : x ∈ tsupport β) : x ∈ U := (hβW hx).2.1
  have hβa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) β x := (hβs x).mdifferentiableAt (by simp)
  have hdβ (x : M) (hx : x ∉ tsupport β) : mvfderiv 𝓘(ℝ, E) β x = 0 := by
    rw [Filter.EventuallyEq.mvfderiv_eq (f := fun _ ↦ (0 : ℝ)) ?_, mvfderiv_const]
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (β * (f' - f)) := contMDiff_of_tsupport fun x hx ↦
    (hβs x).mul (hha x (hβU (tsupport_mul_subset_left hx)))
  -- The family `G t = f + t β (f' - f)`.
  set G : unitInterval → M → ℝ := fun t ↦ f + fun x ↦ (t : ℝ) • (β * (f' - f)) x with hG
  have hGapp (t : unitInterval) (x : M) : G t x = f x + t * (β x * (f' x - f x)) := rfl
  have hGoff (t : unitInterval) {x : M} (hx : x ∉ tsupport β) : G t x = f x := by
    simp [hGapp, image_eq_zero_of_notMem_tsupport hx]
  have hGO (t : unitInterval) : EqOn (G t) f O := fun x hx ↦ by
    by_cases hxβ : x ∈ tsupport β
    · simp [hGapp, hf'O x ⟨hβU hxβ, hx⟩]
    · exact hGoff t hxβ
  have hGeq (t : unitInterval) {x : M} (hx : x ∈ (tsupport β)ᶜ ∪ U ∩ O) : G t =ᶠ[𝓝 x] f := by
    filter_upwards [((isClosed_tsupport β).isOpen_compl.union (hU.inter hO)).mem_nhds hx]
      with y hy
    rcases hy with hy | hy
    · exact hGoff t hy
    · exact hGO t hy.2
  -- Its differential: a convex combination of `df` and `df'`, plus `t (f' - f) dβ`.
  have hdG (t : unitInterval) (x : M) : mvfderiv 𝓘(ℝ, E) (G t) x =
      (1 - t * β x) • mvfderiv 𝓘(ℝ, E) f x + (t * β x) • mvfderiv 𝓘(ℝ, E) f' x +
        (t * (f' x - f x)) • mvfderiv 𝓘(ℝ, E) β x := by
    by_cases hx : x ∈ tsupport β
    · have hxU := hβU hx
      have hk' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (β * (f' - f)) x :=
        (hβa x).mul ((hf'a x hxU).sub (hfa x))
      simp only [hG]
      rw [mvfderiv_add (g' := fun y ↦ (t : ℝ) • (β * (f' - f)) y) (hfa x)
        (hk'.const_smul _), mvfderiv_const_smul hk',
        mvfderiv_mul (hβa x) ((hf'a x hxU).sub (hfa x)), mvfderiv_sub (hf'a x hxU) (hfa x)]
      simp only [Pi.sub_apply]
      module
    · rw [(hGeq t (.inl hx)).mvfderiv_eq, image_eq_zero_of_notMem_tsupport hx, hdβ x hx]
      simp
  have hnorm (t : unitInterval) (x : M) :
      ‖(t * (f' x - f x)) • mvfderiv 𝓘(ℝ, E) β x‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v ↦ ?_
    have h := hβh x v
    rw [norm_tangentSpace_vectorSpace, Pi.sub_apply] at h
    rw [smul_apply, smul_eq_mul, norm_mul, mvfderiv_apply_eq_mfderiv_apply,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitInterval.nonneg t), mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (unitInterval.le_one t)).trans h
  -- Every `G t` has `X` as a gradient-like field.
  have hGgl (t : unitInterval) : IsGradientLike (G t) X := by
    refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    by_cases hx : x ∈ V
    · refine hgl (G t) (fun y ↦ t * β y) (fun y _ ↦ ⟨mul_nonneg (unitInterval.nonneg t)
        (hβI y).1, (mul_le_of_le_one_left (hβI y).1 (unitInterval.le_one t)).trans (hβI y).2⟩)
        (fun y _ ↦ ?_) (fun y hy ↦ ?_) x hx
      · rw [hdG, add_sub_cancel_left]
        exact hnorm t y
      · rw [hdG]
        by_cases hyβ : y ∈ tsupport β
        · simp [hf'O y ⟨hβU hyβ, hy.2⟩]
        · simp [hdβ y hyβ]
    · exact (hW.isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
        (hGeq t (.inl fun h ↦ hx (hβW h).1.1.1))
  -- In the support of `β`, the critical points of `G t` are critical points of `f` in `O`, near
  -- which `G t = f`.
  have hcrit (t : unitInterval) (x : M) (hx : x ∈ tsupport β)
      (hxc : x ∈ criticalPoints 𝓘(ℝ, E) (G t)) :
      x ∈ criticalPoints 𝓘(ℝ, E) f ∧ G t =ᶠ[𝓝 x] f := by
    have hxW := hβW hx
    have hfc : x ∈ criticalPoints 𝓘(ℝ, E) f :=
      ((hW.isGradientLike.isGradientLikeAt x).eq_zero_iff).1
        (((hGgl t).isGradientLikeAt x).eq_zero_iff.2 hxc)
    exact ⟨hfc, hGeq t (.inr ⟨hxW.2.1, hxW.1.1.2.resolve_left (not_not.2 hfc)⟩)⟩
  have hGs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ G q.1 q.2) :=
    (hf.comp contMDiff_snd).add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      (hk.comp contMDiff_snd))
  have hGC (t : unitInterval) : EqOn (G t) f (tsupport β)ᶜ := fun _ hx ↦ hGoff t hx
  have hWt (t : unitInterval) : IsWeinsteinStructure ω X (G t) := by
    refine hW.of_eqOn_compl hβc (hGs.comp (contMDiff_const.prodMk contMDiff_id)) (hGgl t)
      (hGC t) fun x hx hxc ↦ ?_
    obtain ⟨hfc, hGf⟩ := hcrit t x hx hxc
    rcases hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty hfc with
      hnd | hφ
    · exact .inl (hnd.congr_of_eventuallyEq hGf.symm)
    · exact .inr (hφ.some.nonempty_of_eventuallyEq hGf.symm)
  -- On the support of `β`, `G t` stays within `ε / 2` of `f`, which stays within `ε / 2` of `S`.
  have himg (t : unitInterval) : G t '' tsupport β ⊆ thickening ε S := by
    rintro _ ⟨x, hx, rfl⟩
    have hxW := hβW hx
    obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hxW.1.2
    have hh' : |f' x - f x| < ε / 2 := by simpa using hxW.2.2
    have hle : |t * (β x * (f' x - f x))| ≤ |f' x - f x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.nonneg t), abs_of_nonneg (hβI x).1,
        ← mul_assoc]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (hβI x).1 (unitInterval.le_one t)).trans (hβI x).2)
    refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
    rw [Real.dist_eq] at hdz ⊢
    rw [hGapp, show f x + t * (β x * (f' x - f x)) - z = (f x - z) + t * (β x * (f' x - f x))
      by ring]
    linarith [abs_add_le (f x - z) (t * (β x * (f' x - f x)))]
  have hreg (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) (hcε : c ∉ thickening ε S)
      (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G t) c :=
    hc.of_eqOn_compl (isClosed_tsupport β) (hGC t) fun h ↦ hcε (himg t h)
  -- The regular barrier of the constant family, from the first term above the thickening on.
  obtain ⟨B, hB⟩ := (hΔc.image hf.continuous).isBounded.thickening.bddAbove
  obtain ⟨c, hc⟩ := (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier
  obtain ⟨N, hN⟩ := (hc.eventually_le (B + 1)).exists_forall_of_atTop
  refine ⟨G, ⟨isSmoothFamily_const ω, hW.contMDiff_field.comp contMDiff_snd, hGs, hWt,
    ⟨fun k ↦ c (k + N), fun k ↦ hc.contMDiff _, fun t ↦ ?_, fun C ↦ ?_, fun k t ↦ ?_⟩⟩, ?_,
    tsupport β, hβc, fun x hx ↦ hβU hx, hGC, hGO, ?_, himg,
    fun t x hx hxc ↦ (hcrit t x hx hxc).1, hreg⟩
  · exact (hc.strictMono t).comp (strictMono_id.add_const N)
  · exact (tendsto_add_atTop_nat N).eventually (hc.eventually_le C)
  · exact hreg _ (hc.isRegularValue _ t)
      (fun h ↦ by linarith [hB h, hN (k + N) (by omega) t]) t
  · funext x
    simp [hGapp]
  · filter_upwards [hβ1] with x hx
    simp [hGapp, hx]

end IsWeinsteinStructure

end SymplecticGeometry

end
