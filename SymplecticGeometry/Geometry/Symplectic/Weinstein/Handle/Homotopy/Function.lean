/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import SymplecticGeometry.Geometry.Manifold.Morse.ConvexCombination
import SymplecticGeometry.Geometry.Manifold.Morse.LocalFunctionChange
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.Cutoff
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Changing the function of a Weinstein structure near a critical point or a compact set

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

The file also proves the version near a compact set `K ⊆ U`, such as a disc. There `X` is
gradient-like for `f'` near each point of `K`, has no zero on `K \ O` for an open `O`, and
`f' = f` on `K` and on `U ∩ O`. The homotopy then equals `f` on `O` as well as off a compact
`C ⊆ U`, ends equal to `f'` near `K`, and keeps the values on `C` in the `ε`-thickening of
`f '' K`, with the barrier condition for the regular values of `f` outside that thickening.

Last, the file reparametrizes the function: for a smooth `κ : ℝ → ℝ` with positive derivative that
is the identity outside a bounded interval `(a, b)`, the functions `(1 - s) • f + s • (κ ∘ f)`
join `f` to `κ ∘ f` by a Weinstein homotopy that is fixed where `f ∉ (a, b)`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`: the
  homotopy of functions near a critical point, with the form and the field fixed.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`: the
  version near a compact set.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_comp`: the homotopy from
  `f` to `κ ∘ f`, with the form and the field fixed.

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

Since `F t` equals `f` off `K` and maps `K` into the bounded interval `(f p - ε, f p + ε)`,
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl` makes it a
Weinstein homotopy and gives the barrier condition: its regular barrier is a time-independent
sequence of regular values of `f` above the interval.

Near a compact set `K` the family is `G t = f + t β (f' - f)`, for a cut-off `β` equal to `1`
near `K`.
Its differential is `(1 - t β) df + t β df' + t (f' - f) dβ`. Measured in a smooth metric
(`TauCeti.nonempty_contMDiffRiemannianMetric`), the last term is small for the cut-off of
`IsCompact.exists_cutoff_of_forall_eq_zero`, since `f' - f` vanishes on `K`, and it vanishes
on `O`. So `SymplecticGeometry.exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`
keeps `X` gradient-like for `G t` near `K`; off the support of `β`, `G t = f`. The support
of `β` is chosen so small that `f` has no critical point there outside `O`, and that `f` and
`f' - f` stay within `ε / 2` of `f '' K` and of `0`. Since `X` is gradient-like for both `f`
and `G t` there, they have the same critical points, near which `G t = f`. The rest is as
above.

For the reparametrization, each `(1 - s) • id + s • κ` is smooth with positive derivative, so
`SymplecticGeometry.IsWeinsteinStructure.comp` makes each `(ω, X, F s)` a Weinstein structure,
and `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl` applies with the
compact set `f ⁻¹' [a, b]`. Its regular values are moved by the injective reparametrization,
which fixes those outside `(a, b)` (`TauCeti.IsRegularValue.scalar_comp`).

## References)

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
  have hFK' (t : unitInterval) : EqOn (F t) f Kᶜ := fun x hx ↦ hFK t x hx
  -- Each `(ω, X, F t)` is a Weinstein structure: its only critical point in `K` is `p`, near
  -- which `F t = (1 - t) • f + t • f'`.
  have hWt (t : unitInterval) : IsWeinsteinStructure ω X (F t) := by
    refine hW.of_eqOn_compl hK isCompact_empty hW.contMDiff_field hW.isLiouvilleVectorField
      (eqOn_refl _ _) (hFs.comp (contMDiff_const.prodMk contMDiff_id)) (hFX t) (hFK' t)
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
  obtain ⟨hFW, hreg⟩ := hW.isWeinsteinHomotopy_of_eqOn_compl
    (hW.contMDiff_field.comp contMDiff_snd) hFs hWt hK.isClosed hFK'
    bddAbove_Ioo hFim
  exact ⟨K, hK, hKU, hpK, F, hFW, hF0, hFK, hF1, hFim, hFcrit, hreg⟩

/-- **Changing the function of a Weinstein structure near a compact set.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold, `U` an open set, and `K ⊆ U` a compact set, such as
a disc. Let `O` be an open set such that `X` has no zero on `K \ O`, and `f'` a function smooth
on `U` such that `X` is gradient-like for `f'` near each point of `K`, and `f' = f` on `K` and
on `U ∩ O`. Then for every `ε > 0` there are a family `G t`, `t ∈ [0, 1]`,
of functions such that `(ω, X, G t)` is a Weinstein homotopy with the form and the field fixed,
and a compact `C ⊆ U`, such that `G 0 = f`, every `G t` equals `f` off `C` and on `O`, `G 1`
equals `f'` near `K`, every `G t` maps `C` into the `ε`-thickening of `f '' K`, every critical
point of `G t` in `C` is a critical point of `f`, and every regular value of `f` outside that
thickening is a regular value of every `G t`. -/
theorem exists_isWeinsteinHomotopy_function_eq_nhdsSet [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : Set M} (hU : IsOpen U) {f' : M → ℝ}
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {O : Set M} (hO : IsOpen O)
    (hX₀ : ∀ x ∈ K \ O, X x ≠ 0) (hf'X : ∀ x ∈ K, IsGradientLikeAt f' X x)
    (hf'K : ∀ x ∈ K, f' x = f x) (hf'O : ∀ x ∈ U ∩ O, f' x = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) G ∧ G 0 = f ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ (∀ t, EqOn (G t) f Cᶜ) ∧ (∀ t, EqOn (G t) f O) ∧
        G 1 =ᶠ[𝓝ˢ K] f' ∧ (∀ t, G t '' C ⊆ thickening ε (f '' K)) ∧
        (∀ t, ∀ x ∈ C, x ∈ criticalPoints 𝓘(ℝ, E) (G t) → x ∈ criticalPoints 𝓘(ℝ, E) f) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ thickening ε (f '' K) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  set S := f '' K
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
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- Near `K`, `X` stays gradient-like for small perturbations of convex combinations of `f`, `f'`.
  obtain ⟨V, hV, hKV, δ, hδ, hgl⟩ := exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le
    g hK hO (fun x _ ↦ hW.isGradientLike.isGradientLikeAt x) hf'X
    (fun x _ ↦ (hW.contMDiff_field x).of_le (by simp)) hX₀
  -- The open set in which the cut-off lives: there `f` has no critical point off `O`, and the
  -- values of `f` and `f' - f` stay close to `S` and to `0`.
  set W := V ∩ ((criticalPoints 𝓘(ℝ, E) f)ᶜ ∪ O) ∩ f ⁻¹' thickening (ε / 2) S ∩
    (U ∩ (f' - f) ⁻¹' ball 0 (ε / 2))
  have hWo : IsOpen W :=
    ((hV.inter (hW.isGeneralizedMorse.isClosed_criticalPoints.isOpen_compl.union hO)).inter
      (isOpen_thickening.preimage hf.continuous)).inter
      (hh.continuousOn.isOpen_inter_preimage hU isOpen_ball)
  have hKW : K ⊆ W := fun x hx ↦ by
    refine ⟨⟨⟨hKV hx, ?_⟩, self_subset_thickening (by positivity) _ (mem_image_of_mem f hx)⟩,
      hKU hx, ?_⟩
    · by_cases hxO : x ∈ O
      · exact .inr hxO
      · exact .inl fun hc ↦ hX₀ x ⟨hx, hxO⟩
          (((hW.isGradientLike.isGradientLikeAt x).eq_zero_iff).2 hc)
    · simp [hf'K x hx, half_pos hε]
  -- A cut-off `β`, equal to `1` near `K`, with `|f' - f| ‖dβ‖ ≤ δ`.
  obtain ⟨β, hβs, hβI, hβ1, hβc, hβW, hβh⟩ :=
    hK.exists_cutoff_of_forall_eq_zero hU hKU (hh.of_le (by simp))
      (fun x hx ↦ sub_eq_zero.2 (hf'K x hx)) hδ hWo hKW
  have hβU {x : M} (hx : x ∈ tsupport β) : x ∈ U := (hβW hx).2.1
  have hβa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) β x := (hβs x).mdifferentiableAt (by simp)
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
    · rw [(hGeq t (.inl hx)).mvfderiv_eq, image_eq_zero_of_notMem_tsupport hx,
        mvfderiv_of_notMem_tsupport hx]
      simp
  have hnorm (t : unitInterval) (x : M) :
      ‖(t * (f' x - f x)) • mvfderiv 𝓘(ℝ, E) β x‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v ↦ ?_
    have h := hβh x v
    rw [Pi.sub_apply] at h
    rw [smul_apply, smul_eq_mul, norm_mul, ← norm_mfderiv_apply_eq_norm_mvfderiv_apply,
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
        · simp [mvfderiv_of_notMem_tsupport hyβ]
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
    refine hW.of_eqOn_compl hβc isCompact_empty hW.contMDiff_field hW.isLiouvilleVectorField
      (eqOn_refl _ _) (hGs.comp (contMDiff_const.prodMk contMDiff_id)) (hGgl t)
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
    have hh' : |f' x - f x| < ε / 2 := by simpa using hxW.2.2
    have hle : |t * (β x * (f' x - f x))| ≤ |f' x - f x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.nonneg t), abs_of_nonneg (hβI x).1,
        ← mul_assoc]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (hβI x).1 (unitInterval.le_one t)).trans (hβI x).2)
    rw [← add_halves ε]
    refine thickening_thickening_subset (ε / 2) (ε / 2) S (mem_thickening_iff.2 ⟨f x, hxW.1.2, ?_⟩)
    rw [Real.dist_eq, hGapp, add_sub_cancel_left]
    exact hle.trans_lt hh'
  obtain ⟨hGW, hreg⟩ := hW.isWeinsteinHomotopy_of_eqOn_compl
    (hW.contMDiff_field.comp contMDiff_snd) hGs hWt (isClosed_tsupport β) hGC
    (hK.image hf.continuous).isBounded.thickening.bddAbove himg
  refine ⟨G, hGW, ?_, tsupport β, hβc, fun x hx ↦ hβU hx, hGC, hGO, ?_, himg,
    fun t x hx hxc ↦ (hcrit t x hx hxc).1, hreg⟩
  · funext x
    simp [hGapp]
  · filter_upwards [hβ1] with x hx
    simp [hGapp, hx]

/-- **Reparametrizing the function of a Weinstein structure.** Let `(ω, X, f)` be a Weinstein
structure on a Hausdorff manifold, and `κ : ℝ → ℝ` smooth with positive derivative, equal to the
identity on `(-∞, a]` and on `[b, ∞)`. Then the functions `F s = (1 - s) • f + s • (κ ∘ f)`,
`s ∈ [0, 1]`, form a Weinstein homotopy `(ω, X, F s)` with the form and the field fixed, from
`F 0 = f` to `F 1 = κ ∘ f`. Every `F s` equals `f` where `f ≤ a` or `b ≤ f`, and every regular
value of `f` outside `(a, b)` is a regular value of every `F s`. -/
theorem exists_isWeinsteinHomotopy_comp [T2Space M] (hW : IsWeinsteinStructure ω X f)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκ' : ∀ y, 0 < deriv κ y) {a b : ℝ} (hκa : EqOn κ id (Iic a)) (hκb : EqOn κ id (Ici b)) :
    ∃ F : unitInterval → M → ℝ, (∀ s x, F s x = (1 - s) * f x + s * κ (f x)) ∧
      IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F ∧ F 0 = f ∧ F 1 = κ ∘ f ∧
      (∀ s x, f x ≤ a ∨ b ≤ f x → F s x = f x) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a b →
        ∀ s, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F s) c := by
  have hf := hW.isGeneralizedMorse.contMDiff
  -- The reparametrizations `h s = (1 - s) • id + s • κ`, smooth with positive derivative.
  set h : unitInterval → ℝ → ℝ := fun s y ↦ (1 - s) * y + s * κ y with hh
  have hhs (s : unitInterval) : ContDiff ℝ (⊤ : ℕ∞) (h s) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hκ)
  have hderiv (s : unitInterval) (y : ℝ) : 0 < deriv (h s) y := by
    have hd : HasDerivAt (h s) ((1 - s) * 1 + s * deriv κ y) y :=
      ((hasDerivAt_id y).const_mul _).add
        (((hκ.differentiable (by simp)) y).hasDerivAt.const_mul _)
    rw [hd.deriv]
    rcases (unitInterval.nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    · nlinarith [hκ' y, unitInterval.le_one s]
  have hmono (s : unitInterval) : StrictMono (h s) := strictMono_of_deriv_pos (hderiv s)
  have hid (s : unitInterval) {y : ℝ} (hy : y ≤ a ∨ b ≤ y) : h s y = y := by
    have : κ y = y := hy.elim (fun hy ↦ hκa hy) fun hy ↦ hκb hy
    simp only [hh, this]
    ring
  set F : unitInterval → M → ℝ := fun s ↦ h s ∘ f
  have hFapp (s : unitInterval) (x : M) : F s x = (1 - s) * f x + s * κ (f x) := rfl
  -- Off the compact set `f ⁻¹' [a, b]`, every `F s` equals `f`; on it, `F s` stays in `[a, b]`.
  set C := f ⁻¹' Icc a b
  have hC : IsCompact C := hW.isProperMap.isCompact_preimage isCompact_Icc
  have hFC (s : unitInterval) : EqOn (F s) f Cᶜ := fun x hx ↦ by
    simp only [C, mem_compl_iff, mem_preimage, mem_Icc, not_and_or, not_le] at hx
    exact hid s (hx.imp le_of_lt le_of_lt)
  have hFS (s : unitInterval) : F s '' C ⊆ Icc a b := by
    rintro _ ⟨x, ⟨hxa, hxb⟩, rfl⟩
    rw [← hid s (.inl le_rfl), ← hid s (.inr (le_refl b))]
    exact ⟨(hmono s).monotone hxa, (hmono s).monotone hxb⟩
  have hWs (s : unitInterval) : IsWeinsteinStructure ω X (F s) := by
    refine hW.comp (hhs s) (fun x ↦ hderiv s (f x)) ?_ ?_
    · exact hW.isProperMap.congr_cocompact ((hhs s).continuous.comp hf.continuous)
        (eventuallyEq_of_mem hC.compl_mem_cocompact (hFC s))
    · obtain ⟨m, hm⟩ := hW.bddBelow
      refine ⟨h s m, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (hmono s).monotone (hm ⟨x, rfl⟩)
  have hFs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ F q.1 q.2) := by
    have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun q : unitInterval × M ↦ (q.1 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have hfx : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun q : unitInterval × M ↦ f q.2 :=
      hf.comp contMDiff_snd
    exact ((contMDiff_const.sub ht).mul hfx).add (ht.mul (hκ.contMDiff.comp hfx))
  refine ⟨F, hFapp, (hW.isWeinsteinHomotopy_of_eqOn_compl
    (hW.contMDiff_field.comp contMDiff_snd) hFs hWs hC.isClosed hFC bddAbove_Icc hFS).1, ?_,
    ?_, fun s x hx ↦ hid s hx, fun c hc hcab s ↦ ?_⟩
  · funext x
    simp [hFapp]
  · funext x
    simp [hFapp]
  · -- `F s = h s ∘ f` with `h s` injective, and `h s` fixes `c`.
    have hc' := hc.scalar_comp (hf.mdifferentiable (by simp)) (hmono s).injective
      fun x ↦ (hderiv s (f x)).ne'
    rwa [hid s (by rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcab; exact hcab)] at hc'

end IsWeinsteinStructure

end SymplecticGeometry

end
