/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Perturbation
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Rescale
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import SymplecticGeometry.Geometry.Manifold.Morse.ConvexCombination
import SymplecticGeometry.Geometry.Manifold.Morse.LocalFunctionChange
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.Cutoff
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Support

/-!
# Changing the function of a Weinstein structure, with the form and the field fixed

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

This is Proposition 9.23 (a) of [CieliebakEliashberg2012] for the field of a Weinstein structure,
with functions for which the field is gradient-like in place of the book's weak Lyapunov functions.

The same holds at any point `p` with `f + δ` in place of `f'`, for every `δ` small enough and
one `K` for all of them: near `p` the function is shifted by a constant, which moves a critical
value.

The file also proves the version near a compact set `K ⊆ U`, such as a disc. There `X` is
gradient-like for `f'` near each point of `K`, has no zero on `K \ O` for an open `O`, and
`f' = f` on `K` and on `U ∩ O`. The homotopy then equals `f` on `O` as well as off a compact
`C ⊆ U`, ends equal to `f'` near `K`, and keeps the values on `C` in the `ε`-thickening of
`f '' K`, with the barrier condition for the regular values of `f` outside that thickening.

Last, the file reparametrizes the function: for a smooth `κ : ℝ → ℝ` with positive derivative that
is the identity outside a bounded interval `(a, b)`, the functions `(1 - s) • f + s • (κ ∘ f)`
join `f` to `κ ∘ f` by a Weinstein homotopy that is fixed where `f ∉ (a, b)`.

With these two steps the file changes `f`, with the form and the field fixed, into a function
whose sublevel set `c₁` is a prescribed one `{θ ≤ c₁}`: here `θ` is smooth on an open set `R`,
`X` is gradient-like for `θ` on the compact set `{θ ≤ c₂}`, `θ = f` on `{f < a'}` and near the
critical points of `θ` in `{θ ≤ c₂}`, `θ > a` on `R` where `f > a`, and `a < a' < c₁ < c₂`. The
homotopy is fixed on `{f ≤ a}`, off a compact set and at the critical points of `f` from `c₄` on,
stays above `a` on `{f > a}`, ends equal to `θ` near `{θ ≤ c₁}`, and keeps the regular values of
`f` outside `(a, c₄)` regular, for any given `c₄ > c₂`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`: the
  homotopy of functions near a critical point, with the form and the field fixed.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_add_const_eq_nhds`: the
  homotopy that shifts the function by a small constant near a point.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`: the
  version near a compact set.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp`: the homotopy from `f` to
  `κ ∘ f`, with the form and the field fixed.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet_sublevel`:
  the homotopy to a function with the prescribed sublevel set `{θ ≤ c₁}`.
* `SymplecticGeometry.IsPrescribedSublevelHomotopy`: the conclusions of
  `exists_isWeinsteinHomotopy_function_eq_nhdsSet_sublevel`, bundled as a predicate on the family
  of functions.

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

For the shift by a constant `δ`, the family is `G t = f + t δ β`, for a cut-off `β` equal to `1`
near `p` whose support `K` lies in `U`, contains no critical point of `f` but `p`, and on which
`f` stays within `ε / 2` of `f p` (`IsCompact.exists_cutoff_of_forall_eq_zero` with `h = 0`).
Its differential differs from `df` by `t δ dβ`, which vanishes where `β = 1` and is bounded by
`|δ|` times a bound on `‖dβ‖` (`HasCompactSupport.exists_pos_bound_norm_mvfderiv`), so
`SymplecticGeometry.exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le` keeps `X`
gradient-like for `G t` once `|δ|` is small. At a critical point, `X` is then gradient-like for
both `f` and `G t`, which passes the type of the critical point of `f` to `G t`
(`TauCeti.IsManifoldNondegenerateCriticalPoint.of_isGradientLikeAt` and
`SymplecticGeometry.BirthDeathChart.nonempty_of_isGradientLikeAt`). Every critical point of `G t`
is thus a critical point of `f`, and in `K` it is `p`.

For the reparametrization, `κ` is the identity from `b` on, so it tends to infinity, and the
homotopy is the case of an unbounded reparametrization,
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp_of_tendsto`
(`Weinstein/Rescale.lean`). Each `(1 - s) • id + s • κ` is injective with positive derivative
(`deriv_mul_add_one_sub_mul_pos`) and fixes the values outside `(a, b)`, so it keeps those
regular values of `f` (`TauCeti.IsRegularValue.scalar_comp`). That `h ∘ f` is a Weinstein
structure for such an `h` is
`SymplecticGeometry.IsWeinsteinStructure.comp_of_tendsto_atTop`.

For the prescribed sublevel set, `κ` is the identity up to `a` and from `c₄` on, and at least
`c₂` from `a'` on (`Real.exists_contDiff_strictMono_eqOn_id_Iic_Ici_le_deriv_pos`). After the
homotopy from `f` to `κ ∘ f`, the family is
`G s = κ ∘ f + s β(θ) (θ - κ ∘ f)`, for an antitone cut-off `β` equal to `1` up to some
`d₁ > c₁` and `0` from some `d₂ < c₂` on
(`SymplecticGeometry.exists_contDiff_antitone_cutoff_mul_abs_deriv_le_deriv_deriv`), and `β(θ)`
extended by `0` off `R` (`ContMDiffOn.contMDiff_indicator_of_isClosed`). Its differential is
`(1 - s β(θ)) d(κ ∘ f) + (s β(θ) + s β'(θ) (θ - κ ∘ f)) dθ`, and `β'(θ) (θ - κ ∘ f) ≥ 0`:
where `β'(θ) ≠ 0`, `θ > a'`, so `f ≥ a'` and `κ ∘ f ≥ c₂ ≥ θ`. So `dG(X) > 0` where `X ≠ 0`
(`SymplecticGeometry.mvfderiv_add_mul_sub_apply_pos`), and
`SymplecticGeometry.isGradientLikeAt_of_mvfderiv_apply_pos` makes `X` gradient-like there.
At a zero of `X` in `{θ ≤ c₂}`, `θ = f` nearby, so `G s = H s ∘ f` for
`H s y = κ y + s β(y) (y - κ y)`, which has positive derivative (`Real.deriv_add_mul_sub_pos`)
and is the identity outside `(a, b)`; off `{θ ≤ c₂}`, `G s = κ ∘ f`. This gives the Weinstein
structures and the regular values, by
`SymplecticGeometry.IsWeinsteinStructure.of_eqOn_compl_of_eventuallyEq_comp`. The two
homotopies are joined by `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`. On
`R`, each `G s` is a combination of `κ ∘ f` and `θ` with weights in `[0, 1]`, so it lies above
`a` where `f` does, and above `c₁` where `f ≥ a'` and `θ > c₁`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23 (a), and its proof for the version along a disc; the proof of Theorem 13.6,
  for the change of the function to one with a prescribed sublevel set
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

/-- **Shifting the value of the function of a Weinstein structure near a point.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `p` a point, `U ∋ p` open and
`ε > 0`. Then there are `δ₀ > 0` and a compact `K ⊆ U`, with `p` in its interior, such that for
every `δ` with `|δ| < δ₀` there is a Weinstein homotopy `(ω, X, F t)` with the form and the field
fixed, such that `F 0 = f`, `F t = f` outside `K`, `F 1 = f + δ` near `p`,
`F t '' K ⊆ (f p - ε, f p + ε)`, every critical point of an `F t` in `K` is `p` and is a critical
point of `f`, and every regular value of `f` outside `(f p - ε, f p + ε)` is a regular value of
every `F t`. -/
theorem exists_isWeinsteinHomotopy_add_const_eq_nhds [T2Space M]
    (hW : IsWeinsteinStructure ω X f) (p : M) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧ ∀ δ : ℝ, |δ| < δ₀ →
      ∃ F : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧ F 1 =ᶠ[𝓝 p] (fun x ↦ f x + δ) ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) →
          x = p ∧ x ∈ criticalPoints 𝓘(ℝ, E) f) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  have hfa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have hXgl (x : M) : IsGradientLikeAt f X x := hW.isGradientLike.isGradientLikeAt x
  -- A smooth metric, in which the differentials are measured.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (F := E) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
    (I := 𝓘(ℝ, E)) (M := M)
  -- An open `W₀ ∋ p` inside `U`, with no critical point of `f` but `p`, on which `f` stays
  -- within `ε / 2` of `f p`.
  have hfp : f p ∈ Ioo (f p - ε / 2) (f p + ε / 2) := by constructor <;> linarith
  obtain ⟨W₀, hW₀, hW₀o, hpW₀⟩ := mem_nhds_iff.1 ((hU.eventually_mem hpU).and
    ((hW.isGeneralizedMorse.eventually_eq_of_mem_criticalPoints p).and
      (hf.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hfp))))
  -- A cut-off `β`, equal to `1` near `p`, with compact support `K` inside `W₀`.
  obtain ⟨β, hβs, hβI, hβ1, hβc, hβW, -⟩ :=
    (isCompact_singleton (x := p)).exists_cutoff_of_forall_eq_zero (I := 𝓘(ℝ, E)) (h := 0)
      isOpen_univ (subset_univ _) contMDiffOn_const (fun _ _ ↦ rfl) one_pos hW₀o
      (singleton_subset_iff.2 hpW₀)
  rw [nhdsSet_singleton] at hβ1
  have hβa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) β x := (hβs x).mdifferentiableAt (by simp)
  set K := tsupport β
  have hKW₀ {x : M} (hx : x ∈ K) := hW₀ (hβW hx)
  -- `O`, the interior of `{β = 1}`: a neighbourhood of `p` on which `dβ = 0`.
  set O := interior {x | β x = 1}
  have hpO : p ∈ O := mem_interior_iff_mem_nhds.2 hβ1
  have hdβO {x : M} (hx : x ∈ O) : mvfderiv 𝓘(ℝ, E) β x = 0 := by
    have hβx : β =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := mem_interior_iff_mem_nhds.1 hx
    rw [hβx.mvfderiv_eq, mvfderiv_const]
  have hpK : p ∈ interior K :=
    interior_mono (show {x | β x = 1} ⊆ K from TauCeti.preimage_one_subset_tsupport β) hpO
  -- Near `K`, `X` stays gradient-like for small perturbations of the differential of `f`.
  obtain ⟨V, -, hKV, η, hη, hgl⟩ := exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le
    g hβc isOpen_interior (fun x _ ↦ hXgl x) (fun x _ ↦ hXgl x)
    (fun x _ ↦ (hW.contMDiff_field x).of_le (by simp)) fun x hx hX0 ↦
      hx.2 ((hKW₀ hx.1).2.1 ((hXgl x).eq_zero_iff.1 hX0) ▸ hpO)
  -- A bound `C` on `‖dβ‖`.
  obtain ⟨C, hC, hβC'⟩ := hβc.exists_pos_bound_norm_mvfderiv (hβs.of_le (by simp))
  refine ⟨min (ε / 2) (η / C), lt_min (half_pos hε) (div_pos hη hC), K, hβc,
    fun x hx ↦ (hKW₀ hx).1, hpK, fun δ hδ ↦ ?_⟩
  have hδε : |δ| < ε / 2 := hδ.trans_le (min_le_left _ _)
  have hδη : |δ| * C ≤ η := ((lt_div_iff₀ hC).1 (hδ.trans_le (min_le_right _ _))).le
  -- The family `G t = f + t δ β`.
  set G : unitInterval → M → ℝ := fun t ↦ f + fun x ↦ ((t : ℝ) * δ) • β x with hG
  have hGapp (t : unitInterval) (x : M) : G t x = f x + t * δ * β x := rfl
  have hGoff (t : unitInterval) {x : M} (hx : x ∉ K) : G t x = f x := by
    simp [hGapp, image_eq_zero_of_notMem_tsupport hx]
  have hGC (t : unitInterval) : EqOn (G t) f Kᶜ := fun _ hx ↦ hGoff t hx
  have hdG (t : unitInterval) (x : M) : mvfderiv 𝓘(ℝ, E) (G t) x =
      mvfderiv 𝓘(ℝ, E) f x + ((t : ℝ) * δ) • mvfderiv 𝓘(ℝ, E) β x := by
    rw [hG, mvfderiv_add (g' := fun y ↦ ((t : ℝ) * δ) • β y) (hfa x) ((hβa x).const_smul _),
      TauCeti.mvfderiv_const_smul (hβa x)]
  have hGs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ G q.1 q.2) :=
    (hf.comp contMDiff_snd).add (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      contMDiff_const).mul (hβs.comp contMDiff_snd))
  have hGs₁ (t : unitInterval) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (G t) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  -- Every `G t` has `X` as a gradient-like field.
  have hGgl (t : unitInterval) : IsGradientLike (G t) X := by
    refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    by_cases hx : x ∈ V
    · refine hgl (G t) 0 (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) (fun y _ ↦ ?_) (fun y hy ↦ ?_) x hx
      · rw [hdG, Pi.zero_apply, sub_zero, zero_smul, add_zero, one_smul, add_sub_cancel_left]
        refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun v ↦ ?_
        rw [smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (unitInterval.nonneg t)]
        calc (t : ℝ) * |δ| * ‖mvfderiv 𝓘(ℝ, E) β y v‖ ≤ 1 * |δ| * (C * ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (unitInterval.le_one t) (abs_nonneg δ))
                ((ContinuousLinearMap.le_opNorm _ v).trans
                  (mul_le_mul_of_nonneg_right (hβC' y) (norm_nonneg v)))
                (norm_nonneg _) (by positivity)
          _ ≤ η * ‖v‖ := by
              rw [one_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hδη (norm_nonneg v)
      · rw [hdG, hdβO hy.2]
        simp
    · refine (hXgl x).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds fun h ↦ hx (hKV h)]
        with y hy using hGoff t hy
  -- A critical point of `G t` is a zero of `X`, so a critical point of `f`.
  have hcrit (t : unitInterval) {x : M} (hxc : x ∈ criticalPoints 𝓘(ℝ, E) (G t)) :
      x ∈ criticalPoints 𝓘(ℝ, E) f :=
    (((hGgl t).isGradientLikeAt x).mem_criticalPoints_iff (hXgl x)).1 hxc
  -- Each `(ω, X, G t)` is a Weinstein structure: at a critical point, `X` is gradient-like for
  -- both `f` and `G t`, so the type of the critical point of `f` passes to `G t`.
  have hWt (t : unitInterval) : IsWeinsteinStructure ω X (G t) := by
    refine hW.of_eqOn_compl hβc isCompact_empty hW.contMDiff_field hW.isLiouvilleVectorField
      (eqOn_refl _ _) (hGs₁ t) (hGgl t) (hGC t) fun x _ hxc ↦ ?_
    have hXG := (hGgl t).isGradientLikeAt x
    rcases hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty
      (hcrit t hxc) with hnd | hφ
    · exact .inl (hnd.of_isGradientLikeAt
        (((hGs₁ t).contMDiffAt.contDiffAt_comp_extChartAt_symm).of_le (by simp)) (hXgl x) hXG
        (hW.mdifferentiableAt_field x))
    · exact .inr (hφ.some.nonempty_of_isGradientLikeAt
        (Eventually.of_forall fun y ↦ (hGs₁ t).contMDiffAt) (hXgl x) hXG
        ((hW.contMDiff_field x).of_le (by simp)))
  -- On `K`, `f` stays within `ε / 2` of `f p`, and `G t` within `ε / 2` of `f`.
  have himg (t : unitInterval) : G t '' K ⊆ Ioo (f p - ε) (f p + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hfx₁, hfx₂⟩ := (hKW₀ hx).2.2
    have hle : |(t : ℝ) * δ * β x| ≤ |δ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.nonneg t), abs_of_nonneg (hβI x).1]
      calc (t : ℝ) * |δ| * β x ≤ 1 * |δ| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (unitInterval.le_one t) (abs_nonneg δ))
              (hβI x).2 (hβI x).1 (by positivity)
        _ = |δ| := by ring
    rw [abs_le] at hle
    rw [hGapp]
    constructor <;> linarith
  obtain ⟨hGW, hreg⟩ := hW.isWeinsteinHomotopy_of_eqOn_compl
    (hW.contMDiff_field.comp contMDiff_snd) hGs hWt (isClosed_tsupport β) hGC bddAbove_Ioo himg
  refine ⟨G, hGW, ?_, fun t x hx ↦ hGoff t hx, ?_, himg, fun t x hx hxc ↦
    ⟨(hKW₀ hx).2.1 (hcrit t hxc), hcrit t hxc⟩, hreg⟩
  · funext x
    simp [hGapp]
  · filter_upwards [hβ1] with x hx
    simp [hGapp, hx]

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
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
    (I := 𝓘(ℝ, E)) (M := M)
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
        (hk'.const_smul _), TauCeti.mvfderiv_const_smul hk',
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
    · refine hgl (G t) (fun y ↦ t * β y) (fun y _ ↦ unitInterval.mul_mem t.property (hβI y))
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
      ((hGgl t).criticalPoints_eq hW.isGradientLike).subset hxc
    exact ⟨hfc, hGeq t (.inr ⟨hxW.2.1, hxW.1.1.2.resolve_left (notMem_compl_iff.2 hfc)⟩)⟩
  have hGs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ G q.1 q.2) :=
    (hf.comp contMDiff_snd).add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      (hk.comp contMDiff_snd))
  have hGC (t : unitInterval) : EqOn (G t) f (tsupport β)ᶜ := fun _ hx ↦ hGoff t hx
  have hWt (t : unitInterval) : IsWeinsteinStructure ω X (G t) := by
    refine hW.of_eqOn_compl hβc isCompact_empty hW.contMDiff_field hW.isLiouvilleVectorField
      (eqOn_refl _ _) (hGs.comp (contMDiff_const.prodMk contMDiff_id)) (hGgl t)
      (hGC t) fun x hx hxc ↦ ?_
    obtain ⟨-, hGf⟩ := hcrit t x hx hxc
    exact hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty_of_eventuallyEq
      hGf hxc
  -- On the support of `β`, `G t` stays within `ε / 2` of `f`, which stays within `ε / 2` of `S`.
  have himg (t : unitInterval) : G t '' tsupport β ⊆ thickening ε S := by
    rintro _ ⟨x, hx, rfl⟩
    have hxW := hβW hx
    have hh' : |f' x - f x| < ε / 2 := by simpa using hxW.2.2
    have hle : |t * (β x * (f' x - f x))| ≤ |f' x - f x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.nonneg t), abs_of_nonneg (hβI x).1,
        ← mul_assoc]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (unitInterval.mul_mem t.property (hβI x)).2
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
structure, and `κ : ℝ → ℝ` smooth with positive derivative, equal to the
identity on `(-∞, a]` and on `[b, ∞)`. Then the functions `F s = (1 - s) • f + s • (κ ∘ f)`,
`s ∈ [0, 1]`, which join `f` to `κ ∘ f`, form a Weinstein homotopy `(ω, X, F s)` with the form
and the field fixed. Every `F s` equals `f` where `f ≤ a` or `b ≤ f`, and every regular value of
`f` outside `(a, b)` is a regular value of every `F s`. -/
theorem isWeinsteinHomotopy_comp (hW : IsWeinsteinStructure ω X f)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκ' : ∀ y, 0 < deriv κ y) {a b : ℝ} (hκa : EqOn κ id (Iic a)) (hκb : EqOn κ id (Ici b)) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X)
        (fun (s : unitInterval) x ↦ (1 - s) * f x + s * κ (f x)) ∧
      (∀ (s : unitInterval) x, f x ≤ a ∨ b ≤ f x → (1 - s) * f x + s * κ (f x) = f x) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a b →
        ∀ s : unitInterval, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ)
          (fun x ↦ (1 - s) * f x + s * κ (f x)) c := by
  have hf := hW.isGeneralizedMorse.contMDiff
  -- The reparametrizations `h s = (1 - s) • id + s • κ`, smooth with positive derivative.
  set h : unitInterval → ℝ → ℝ := fun s y ↦ (1 - s) * y + s * κ y with hh
  have hderiv (s : unitInterval) (y : ℝ) : 0 < deriv (h s) y := by
    have : h s = fun y ↦ s * κ y + (1 - s) * y := funext fun y ↦ by simp only [hh]; ring
    rw [this]
    exact deriv_mul_add_one_sub_mul_pos (hκ' y) (by simp) (unitInterval.nonneg s)
      (unitInterval.le_one s)
  have hmono (s : unitInterval) : StrictMono (h s) := strictMono_of_deriv_pos (hderiv s)
  have hid (s : unitInterval) {y : ℝ} (hy : y ≤ a ∨ b ≤ y) : h s y = y := by
    have : κ y = y := hy.elim (fun hy ↦ hκa hy) fun hy ↦ hκb hy
    simp only [hh, this]
    ring
  -- `κ` is the identity from `b` on, so it tends to infinity, and the homotopy is that of
  -- `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp_of_tendsto`.
  have hκt : Tendsto κ atTop atTop :=
    tendsto_id.congr' (hκb.eventuallyEq_of_mem (Ici_mem_atTop b)).symm
  refine ⟨(hW.isWeinsteinHomotopy_comp_of_tendsto hκ hκ' hκt).1, fun s x hx ↦ hid s hx,
    fun c hc hcab s ↦ ?_⟩
  · -- `F s = h s ∘ f` with `h s` injective, and `h s` fixes `c`.
    have hc' := hc.scalar_comp (hf.mdifferentiable (by simp)) (hmono s).injective
      fun x ↦ (hderiv s (f x)).ne'
    rwa [hid s (by rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcab; exact hcab)] at hc'

end IsWeinsteinStructure

/-- **A change of the function to one with a prescribed sublevel set.** Let `(ω, X, f)` be a
structure on `M`, `R` a set, `θ : M → ℝ` and `a`, `c₁`, `c₄` levels. A family of functions
`F : [0, 1] → M → ℝ` is such a change if
* `(ω, X, F t)` is a Weinstein homotopy, with the form and the field fixed, and `F 0 = f`;
* every `F t` equals `f` on `{f ≤ a}`, is greater than `a` on `{f > a}`, and equals `f` at each
  critical point `x` of `f` with `c₄ ≤ f x` and off a compact set that does not depend on `t`;
* `F 1 = θ` near `{x ∈ R | θ x ≤ c₁}`, and this set is the sublevel set `{F 1 ≤ c₁}`;
* every regular value of `f` outside `(a, c₄)` is a regular value of every `F t`. -/
structure IsPrescribedSublevelHomotopy (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (R : Set M) (θ : M → ℝ)
    (a c₁ c₄ : ℝ) (F : unitInterval → M → ℝ) : Prop where
  isWeinsteinHomotopy : IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F
  apply_zero : F 0 = f
  apply_of_le (t : unitInterval) (x : M) : f x ≤ a → F t x = f x
  lt_apply (t : unitInterval) (x : M) : a < f x → a < F t x
  apply_of_mem_criticalPoints (t : unitInterval) (x : M) :
    x ∈ criticalPoints 𝓘(ℝ, E) f → c₄ ≤ f x → F t x = f x
  exists_isCompact_eqOn_compl : ∃ C : Set M, IsCompact C ∧ ∀ t, EqOn (F t) f Cᶜ
  apply_one_eventuallyEq : F 1 =ᶠ[𝓝ˢ {x ∈ R | θ x ≤ c₁}] θ
  sublevel_apply_one : {x | F 1 x ≤ c₁} = {x ∈ R | θ x ≤ c₁}
  isRegularValue (c : ℝ) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a c₄ →
    ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c

/-- Every function `F t` of a family with `IsPrescribedSublevelHomotopy` has the critical points
of `f`, since the field `X` is gradient-like for all of them. -/
theorem IsPrescribedSublevelHomotopy.criticalPoints_eq {R : Set M} {θ : M → ℝ} {a c₁ c₄ : ℝ}
    {F : unitInterval → M → ℝ} (h : IsPrescribedSublevelHomotopy ω X f R θ a c₁ c₄ F)
    (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (F t) = criticalPoints 𝓘(ℝ, E) f := by
  have h0 := h.isWeinsteinHomotopy.isWeinsteinStructure 0
  rw [h.apply_zero] at h0
  exact (h.isWeinsteinHomotopy.isWeinsteinStructure t).isGradientLike.criticalPoints_eq
    h0.isGradientLike

/-- A value `(1 - u) p + u q` with `u ∈ [0, 1]` lies above `m` when `p` and `q` do. -/
private theorem lt_one_sub_mul_add_mul {m p q u : ℝ} (hp : m < p) (hq : m < q)
    (hu : u ∈ Icc (0 : ℝ) 1) : m < (1 - u) * p + u * q := by
  simpa using convex_Ioi m hp hq (sub_nonneg.2 hu.2) hu.1 (by ring)

namespace IsWeinsteinStructure

/-- **Changing the function of a Weinstein structure to one with a prescribed sublevel set.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `R` an open set and `θ` a function
smooth on `R`, with `X` gradient-like for `θ` near every point `x ∈ R` with `θ x ≤ c₂`. Let
`a < a' < c₁ < c₂ < c₄`, such that `{x ∈ R | θ x ≤ c₂}` is compact, `{f < a'} ⊆ R` with
`θ = f` there, `θ > a` wherever `f > a` on `R`, and `θ = f` near every critical point `x ∈ R` of
`θ` with `θ x ≤ c₂`. Then there is a Weinstein homotopy `(ω, X, F t)`, with the form and the
field fixed, such that `F 0 = f`, every `F t` equals `f` on `{f ≤ a}` and off a compact set
and is greater than `a` on `{f > a}`, every `F t` equals `f` at each critical point `x` of `f`
with `c₄ ≤ f x`, `F 1 = θ` near `{x ∈ R | θ x ≤ c₁}`, the sublevel set
`{F 1 ≤ c₁}` is `{x ∈ R | θ x ≤ c₁}`, and every regular value of `f` outside `(a, c₄)` is a
regular value of every `F t`: the family has `IsPrescribedSublevelHomotopy ω X f R θ a c₁ c₄`. -/
theorem exists_isWeinsteinHomotopy_function_eq_nhdsSet_sublevel [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {R : Set M} (hR : IsOpen R) {θ : M → ℝ}
    (hθ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) θ R) {a a' c₁ c₂ c₄ : ℝ}
    (hθX : ∀ x ∈ R, θ x ≤ c₂ → IsGradientLikeAt θ X x)
    (haa' : a < a') (ha'c₁ : a' < c₁) (hc₁₂ : c₁ < c₂) (hc₂₄ : c₂ < c₄)
    (hK : IsCompact {x ∈ R | θ x ≤ c₂}) (hfR : f ⁻¹' Iio a' ⊆ R)
    (hθf : EqOn θ f (f ⁻¹' Iio a')) (haθ : ∀ x ∈ R, a < f x → a < θ x)
    (hcrit : ∀ x ∈ R, θ x ≤ c₂ → x ∈ criticalPoints 𝓘(ℝ, E) θ → θ =ᶠ[𝓝 x] f) :
    ∃ F : unitInterval → M → ℝ, IsPrescribedSublevelHomotopy ω X f R θ a c₁ c₄ F := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  have hθs {x : M} (hx : x ∈ R) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) θ x :=
    (hθ x hx).contMDiffAt (hR.mem_nhds hx)
  -- First step: the homotopy from `f` to `κ ∘ f`, for a `κ` that is at least `c₂` from `a'` on.
  set b := c₄
  obtain ⟨κ, hκ, hκm, hκ', hκa, hκb, hκc⟩ :=
    Real.exists_contDiff_strictMono_eqOn_id_Iic_Ici_le_deriv_pos haa' (by linarith) hc₂₄
  obtain ⟨hF₁, hF₁f, hF₁reg⟩ := hW.isWeinsteinHomotopy_comp hκ hκ' hκa hκb
  have hκt : Tendsto κ atTop atTop :=
    tendsto_id.congr' (hκb.eventuallyEq_of_mem (Ici_mem_atTop b)).symm
  have hWκ : IsWeinsteinStructure ω X (κ ∘ f) := hW.comp_of_tendsto_atTop hκ hκ' hκt
  have hκid {y : ℝ} (hy : y ∉ Ioo a b) : κ y = y := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
    exact hy.elim (fun hy ↦ hκa hy) fun hy ↦ hκb hy
  have hκfa {x : M} (hx : a < f x) : a < κ (f x) := (hκa (mem_Iic.2 le_rfl)).symm.trans_lt (hκm hx)
  -- The weights `βs s = s β` of the second step, for a cut-off `β` equal to `1` up to `d₁` and
  -- `0` from `d₂` on.
  set d₁ := (2 * c₁ + c₂) / 3
  set d₂ := (c₁ + 2 * c₂) / 3
  have hd₁ : c₁ < d₁ := by simp only [d₁]; linarith
  have hd₂ : d₂ < c₂ := by simp only [d₂]; linarith
  obtain ⟨β, hβ, hβI, hβm, hβ1, hβ0, hβ'1, hβ'0, -, -⟩ :=
    exists_contDiff_antitone_cutoff_mul_abs_deriv_le_deriv_deriv
      (show d₁ < d₂ by simp only [d₁, d₂]; linarith)
  set βs : unitInterval → ℝ → ℝ := fun s z ↦ s * β z with hβs
  have hβsd (s : unitInterval) : Differentiable ℝ (βs s) :=
    (contDiff_const.mul hβ).differentiable (by simp)
  have hβsI (s : unitInterval) (z : ℝ) : βs s z ∈ Icc (0 : ℝ) 1 :=
    unitInterval.mul_mem s.prop (hβI z)
  -- Where `β' ≠ 0`, the value lies above `a'`, where `κ` is at least `c₂`.
  have hβsκ (s : unitInterval) {y z : ℝ} (hyz : a' ≤ y → a' ≤ z) :
      0 ≤ deriv (βs s) y * (y - κ z) := by
    rw [hβs, deriv_const_mul _ (hβ.differentiable (by simp) y), mul_assoc]
    refine mul_nonneg (unitInterval.nonneg s) ?_
    by_cases h1 : y ≤ d₁
    · simp [hβ'1 h1]
    by_cases h2 : d₂ ≤ y
    · simp [hβ'0 h2]
    exact mul_nonneg_of_nonpos_of_nonpos hβm.deriv_nonpos
      (by linarith [hκc z (hyz (by linarith))])
  -- The reparametrizations `H s = κ + βs s (id - κ)`, which `G s` is near its critical points.
  set H : unitInterval → ℝ → ℝ := fun s y ↦ κ y + βs s y * (y - κ y) with hH
  have hHpos (s : unitInterval) (y : ℝ) : 0 < deriv (H s) y :=
    Real.deriv_add_mul_sub_pos (ψ := fun y ↦ y) (hκ.differentiable (by simp) y)
      differentiableAt_id (hβsd s y) (hκ' y) (by simp) (hβsI s y).1 (hβsI s y).2 (hβsκ s id)
  have hHfix (s : unitInterval) {y : ℝ} (hy : y ∉ Ioo a b) : H s y = y := by
    simp [hH, hκid hy]
  have hWH (s : unitInterval) : IsWeinsteinStructure ω X (H s ∘ f) :=
    hW.comp_of_tendsto_atTop (hκ.add ((contDiff_const.mul hβ).mul (contDiff_id.sub hκ)))
      (hHpos s)
      (tendsto_id.congr' (EqOn.eventuallyEq_of_mem (g := id)
        (fun _ hy ↦ hHfix s fun h ↦ not_lt.2 hy h.2) (Ici_mem_atTop b)).symm)
  -- The correction `k = β(θ) (θ - κ ∘ f)` on `R`, extended by `0`; it vanishes off `K`.
  set K := {x ∈ R | θ x ≤ c₂}
  set k : M → ℝ := R.indicator fun x ↦ β (θ x) * (θ x - κ (f x)) with hk
  have hkR {x : M} (hx : x ∈ R) : k x = β (θ x) * (θ x - κ (f x)) := indicator_of_mem hx _
  have hkK {x : M} (hx : x ∉ K) : k x = 0 := by
    by_cases hxR : x ∈ R
    · rw [hkR hxR, hβ0 (mem_Ici.2 (by have : ¬θ x ≤ c₂ := fun h ↦ hx ⟨hxR, h⟩; linarith)),
        Pi.zero_apply, zero_mul]
    · exact indicator_of_notMem hxR _
  have hks : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) k :=
    ((hβ.contMDiff.comp_contMDiffOn hθ).mul
      (hθ.sub (hκ.contMDiff.comp hf).contMDiffOn)).contMDiff_indicator_of_isClosed hR
      hK.isClosed (fun x hx ↦ hx.1) fun x ⟨hxR, hx⟩ ↦ by_contra fun hxK ↦ hx (by
        simpa [hkR hxR] using hkK hxK)
  -- The second step: `G s = κ ∘ f + s k`.
  set G : unitInterval → M → ℝ := fun s x ↦ κ (f x) + s * k x with hG
  have hGK (s : unitInterval) {x : M} (hx : x ∉ K) : G s x = κ (f x) := by simp [hG, hkK hx]
  have hGR (s : unitInterval) {x : M} (hx : x ∈ R) :
      G s =ᶠ[𝓝 x] fun y ↦ κ (f y) + βs s (θ y) * (θ y - κ (f y)) := by
    filter_upwards [hR.mem_nhds hx] with y hy
    simp [hG, hβs, hkR hy, mul_assoc]
  have hGs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ G q.1 q.2) :=
    ((hκ.contMDiff.comp hf).comp contMDiff_snd).add
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul (hks.comp contMDiff_snd))
  have hGs₁ (s : unitInterval) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (G s) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  -- On `K`, where `X ≠ 0`, `G s` increases along `X`, as `κ ∘ f` and `θ` do.
  have hpos (s : unitInterval) {x : M} (hxK : x ∈ K) (hX : X x ≠ 0) :
      0 < mvfderiv 𝓘(ℝ, E) (G s) x (X x) := by
    have hdθ := (hθs hxK.1).mdifferentiableAt (by simp)
    have hθXx := hθX x hxK.1 hxK.2
    rw [(hGR s hxK.1).mvfderiv_eq]
    refine mvfderiv_add_mul_sub_apply_pos (φ := κ ∘ f)
      ((hWκ.isGeneralizedMorse.contMDiff x).mdifferentiableAt (by simp)) hdθ
      ((hβsd s _).mdifferentiableAt.comp x hdθ)
      (hWκ.isGradientLike.mvfderiv_apply_pos_of_ne_zero hX)
      (hθXx.mvfderiv_apply_pos_of_ne_zero hX) (hβsI s _).1 (hβsI s _).2 ?_
    rw [mvfderiv_scalar_comp hdθ (hβsd s _), smul_apply, smul_eq_mul, mul_right_comm]
    refine mul_nonneg (hβsκ s fun h ↦ ?_) hθXx.mvfderiv_apply_nonneg
    by_contra hfx
    have hxa : x ∈ f ⁻¹' Iio a' := not_le.1 hfx
    linarith [hθf hxa, show f x < a' from hxa]
  -- Near each point, `G s` is `κ ∘ f`, or `H s ∘ f`, or increases along `X`.
  have hloc (s : unitInterval) (x : M) : G s =ᶠ[𝓝 x] κ ∘ f ∨ G s =ᶠ[𝓝 x] H s ∘ f ∨
      0 < mvfderiv 𝓘(ℝ, E) (G s) x (X x) := by
    by_cases hxK : x ∈ K
    · by_cases hX : X x = 0
      · refine .inr (.inl ?_)
        filter_upwards [hGR s hxK.1, hcrit x hxK.1 hxK.2
          ((hθX x hxK.1 hxK.2).eq_zero_iff.1 hX)] with y hy h
        simp [hy, hH, h]
      · exact .inr (.inr (hpos s hxK hX))
    · exact .inl (Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK)
        fun y hy ↦ hGK s hy)
  have hGgl (s : unitInterval) : IsGradientLike (G s) X := by
    refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    rcases hloc s x with h | h | h
    · exact (hWκ.isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq h
    · exact ((hWH s).isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq h
    · exact isGradientLikeAt_of_mvfderiv_apply_pos ((hGs₁ s x).of_le (by simp))
        ((hW.contMDiff_field x).of_le (by simp)) h
  -- So each `(ω, X, G s)` is a Weinstein structure that keeps the regular values of `f`
  -- outside `(a, b)`.
  have hWG (s : unitInterval) := hW.of_eqOn_compl_of_eventuallyEq_comp hWκ hK (hGs₁ s) (hGgl s)
    (fun x hx ↦ hGK s hx) (a := a) (b := b) fun x hx ↦ by
      rcases hloc s x with h | h | h
      · exact ⟨κ, hκm, fun y hy ↦ hκid hy, hWκ, h⟩
      · exact ⟨H s, strictMono_of_deriv_pos (hHpos s), fun y hy ↦ hHfix s hy, hWH s, h⟩
      · exact (notMem_criticalPoints_of_mvfderiv_apply_pos h hx).elim
  set S := (fun q : unitInterval × M ↦ G q.1 q.2) '' (univ ×ˢ K)
  have hGW := (hWκ.isWeinsteinHomotopy_of_eqOn_compl (hW.contMDiff_field.comp contMDiff_snd) hGs
    (fun s ↦ (hWG s).1) hK.isClosed (fun s x hx ↦ hGK s hx) (S := S)
    ((isCompact_univ.prod hK).image hGs.continuous).bddAbove
    fun s ↦ by rintro _ ⟨x, hx, rfl⟩; exact ⟨(s, x), ⟨trivial, hx⟩, rfl⟩).1
  -- The two steps joined.
  have hF₁G : (fun (s : unitInterval) x ↦ (1 - s) * f x + s * κ (f x)) 1 = G 0 := by
    funext x
    simp [hG]
  obtain ⟨hF, hFreg⟩ := hF₁.trans_of_isRegularValue hGW rfl rfl hF₁G hW.isGeneralizedMorse
    hW.isProperMap bddAbove_Ioo hF₁reg fun c hc hcab s ↦ (hWG s).2 c hc hcab
  rw [collaredConcat_const, collaredConcat_const] at hF
  -- On `R`, `G s` is a combination of `κ ∘ f` and `θ`, and `G 1 = θ` where `β ∘ θ = 1`.
  have hGθ (s : unitInterval) {x : M} (hx : x ∈ R) :
      G s x = (1 - βs s (θ x)) * κ (f x) + βs s (θ x) * θ x := by
    rw [(hGR s hx).eq_of_nhds]
    ring
  have hG₁ {x : M} (hx : x ∈ R) (hθx : θ x ≤ d₁) : G 1 x = θ x := by
    simp [hG, hkR hx, hβ1 hθx]
  refine ⟨_,
    { isWeinsteinHomotopy := hF
      apply_zero := by simp
      apply_of_le := fun t x hx ↦ ?_
      lt_apply := fun t x hx ↦ ?_
      apply_of_mem_criticalPoints := fun t x hx hfx ↦ ?_
      exists_isCompact_eqOn_compl := ⟨f ⁻¹' Icc a b ∪ K,
        (hW.isProperMap.isCompact_preimage isCompact_Icc).union hK, fun t x hx ↦ ?_⟩
      apply_one_eventuallyEq := ?_
      sublevel_apply_one := ?_
      isRegularValue := hFreg }⟩
  · refine collaredConcat_mem (s := {g : M → ℝ | g x = f x}) (fun s ↦ hF₁f s x (.inl hx))
      (fun s ↦ ?_) t
    have hxa : x ∈ f ⁻¹' Iio a' := show f x < a' by linarith
    simp [hG, hkR (hfR hxa), hθf hxa, hκa (show f x ∈ Iic a from hx)]
  · refine collaredConcat_mem (s := {g : M → ℝ | a < g x})
      (fun s ↦ lt_one_sub_mul_add_mul hx (hκfa hx) s.prop) (fun s ↦ ?_) t
    rw [mem_ofPred_eq]
    by_cases hxR : x ∈ R
    · rw [hGθ s hxR]
      exact lt_one_sub_mul_add_mul (hκfa hx) (haθ x hxR hx) (hβsI s _)
    · simpa [hG, hk, indicator_of_notMem hxR] using hκfa hx
  · -- A critical point of `f` in `K` is a zero of `X`, so a critical point of `θ`, near which
    -- `θ = f`; then `f x = θ x ≤ c₂ < b`. So `x ∉ K`, where `G s = κ ∘ f`, and `κ` fixes `f x`.
    have hxK : x ∉ K := fun hxK ↦ by
      have hθx := (hcrit x hxK.1 hxK.2 ((hθX x hxK.1 hxK.2).eq_zero_iff.1
        ((hW.isGradientLike.isGradientLikeAt x).eq_zero_iff.2 hx))).eq_of_nhds
      linarith [hxK.2]
    refine collaredConcat_mem (s := {g : M → ℝ | g x = f x}) (fun s ↦ hF₁f s x (.inr hfx))
      (fun s ↦ ?_) t
    rw [mem_ofPred_eq, hGK s hxK]
    exact hκb hfx
  · simp only [mem_compl_iff, mem_union, mem_preimage, mem_Icc, not_or, not_and_or,
      not_le] at hx
    have hfab : f x ≤ a ∨ b ≤ f x := hx.1.imp le_of_lt le_of_lt
    refine collaredConcat_mem (s := {g : M → ℝ | g x = f x}) (fun s ↦ hF₁f s x hfab)
      (fun s ↦ ?_) t
    rw [mem_ofPred_eq, hGK s hx.2]
    exact hfab.elim (fun h ↦ hκa h) fun h ↦ hκb h
  · rw [collaredConcat_one]
    have hV : IsOpen {x ∈ R | θ x < d₁} := hθ.continuousOn.isOpen_inter_preimage hR isOpen_Iio
    filter_upwards [hV.mem_nhdsSet.2 fun x hx ↦ ⟨hx.1, hx.2.trans_lt hd₁⟩] with x hx
    exact hG₁ hx.1 hx.2.le
  · rw [collaredConcat_one]
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hx
      by_contra hxθ
      have hfx : a' ≤ f x := by
        by_contra hfx
        have hxa : x ∈ f ⁻¹' Iio a' := not_le.1 hfx
        exact hxθ ⟨hfR hxa, by rw [hθf hxa]; linarith [show f x < a' from hxa]⟩
      have hκx : c₁ < κ (f x) := by linarith [hκc _ hfx]
      by_cases hxR : x ∈ R
      · rw [hGθ 1 hxR] at hx
        exact not_lt.2 hx
          (lt_one_sub_mul_add_mul hκx (not_le.1 fun h ↦ hxθ ⟨hxR, h⟩) (hβsI 1 _))
      · have : G 1 x = κ (f x) := by simp [hG, hk, indicator_of_notMem hxR]
        linarith
    · rintro ⟨hxR, hθx⟩
      rw [hG₁ hxR (hθx.trans hd₁.le)]
      exact hθx

end IsWeinsteinStructure

end SymplecticGeometry

end
