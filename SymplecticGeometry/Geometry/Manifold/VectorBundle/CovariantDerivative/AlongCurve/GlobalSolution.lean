/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalSolution
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Global solutions of the linear equation of parallel transport along a curve

Let `γ : ℝ → M` be a smooth curve, `cov` a smooth covariant derivative on `TM`, and
`A s : T_(γ s) M →L[ℝ] T_(γ s) M` a smooth family of endomorphisms along `γ`. This file proves
that for every `s₀ : ℝ` and every `v : T_(γ s₀) M` the linear equation

`cov.alongCurve γ V s + A s (V s) = 0`

has a solution `V` along all of `γ` with `V s₀ = v`, smooth as a map `s ↦ (γ s, V s)` into the
tangent bundle (`CovariantDerivative.exists_contMDiff_alongCurve_add_eq_zero`). For `A = 0` these
are the parallel fields along `γ`. Neither a metric nor a torsion condition on `cov` is assumed.
By `CovariantDerivative.eq_of_alongCurve_add_eq_zero` with `S = univ`, the solution is unique.

The proof glues local solutions. Around each parameter there is an open set on which solutions
exist with any value at any of its parameters
(`CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`). The set
of parameters `t` that lie, with `s₀`, in an open interval carrying a solution with value `v` at
`s₀` is open, and it is closed: near a limit point `t` of it, a local solution around `t` that
matches such an interval's solution at one parameter agrees with it on the overlap, by
uniqueness, and the two fit together on the union of the two intervals. So that set is all of
`ℝ`, and by uniqueness again the solutions on these intervals agree where their intervals
overlap, so their values define the global solution. Tau Ceti's
`TauCeti.Manifold.IsGeodesicCurve.exists_parallel` glues local parallel fields along a geodesic
of the Levi-Civita connection in a similar way, from radial pieces on compact intervals.

## Main results

* `CovariantDerivative.exists_contMDiff_alongCurve_add_eq_zero`: global existence of smooth
  solutions of `cov.alongCurve γ V + A V = 0` with any initial value.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

omit [T2Space M] in
/-- A field that agrees near `r` with a field smooth at `r` and solving the equation there is
smooth at `r` and solves the equation there. -/
private lemma contMDiffAt_and_alongCurve_add_eq_zero_of_eventuallyEq {γ : ℝ → M}
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)} {V W : ∀ s, TangentSpace I (γ s)}
    {r : ℝ} (h : ∀ᶠ s in 𝓝 r, W s = V s)
    (hV : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) r)
    (hV₀ : cov.alongCurve γ V r + A r (V r) = 0) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (W s)) r ∧
      cov.alongCurve γ W r + A r (W r) = 0 :=
  ⟨hV.congr_of_eventuallyEq (h.mono fun s hs ↦ by simp only [hs]), by
    rw [alongCurve_congr cov γ W h, h.self_of_nhds]; exact hV₀⟩

/-- Two solutions on open sets `U` and `U'`, smooth there, agree on a preconnected set
`S ⊆ U ∩ U'` once they agree at one of its points. -/
private lemma eq_of_contMDiffOn_of_alongCurve_add_eq_zero [ContMDiffCovariantDerivative cov 0]
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    {U U' S : Set ℝ} (hU : IsOpen U) (hU' : IsOpen U') (hS : IsPreconnected S)
    (hSU : S ⊆ U ∩ U') {V W : ∀ s, TangentSpace I (γ s)}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) U)
    (hV₀ : ∀ s ∈ U, cov.alongCurve γ V s + A s (V s) = 0)
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (W s)) U')
    (hW₀ : ∀ s ∈ U', cov.alongCurve γ W s + A s (W s) = 0)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (h : V a = W a) : V b = W b :=
  eq_of_alongCurve_add_eq_zero cov hS (fun t _ ↦ (hγ t).of_le (by simp))
    (fun t _ ↦ (hA t).continuousAt)
    (fun t ht ↦ ((hV t (hSU ht).1).contMDiffAt (hU.mem_nhds (hSU ht).1)).mdifferentiableAt
      (by simp))
    (fun t ht ↦ ((hW t (hSU ht).2).contMDiffAt (hU'.mem_nhds (hSU ht).2)).mdifferentiableAt
      (by simp))
    (fun t ht ↦ hV₀ t (hSU ht).1) (fun t ht ↦ hW₀ t (hSU ht).2) ha hb h

/-- Around each parameter `t` there is a symmetric open interval on which solutions exist,
smooth there, with any value at any of its parameters. -/
private lemma exists_pos_forall_exists_contMDiffOn_Ioo_alongCurve_add_eq_zero
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    (t : ℝ) :
    ∃ ε > 0, ∀ t' ∈ Ioo (t - ε) (t + ε), ∀ w : TangentSpace I (γ t'),
      ∃ W : ∀ s, TangentSpace I (γ s), W t' = w ∧
        ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (W s))
          (Ioo (t - ε) (t + ε)) ∧
        ∀ s ∈ Ioo (t - ε) (t + ε), cov.alongCurve γ W s + A s (W s) = 0 := by
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    .of_le (n := ∞) (by simp)
  obtain ⟨U, hU, htU, h⟩ := exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero cov
    (fun x ↦ contMDiffCovariantDerivativeOn_of_isOpen cov
      (trivializationAt E (TangentSpace I) x).open_baseSet) hγ hA t
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU t htU
  rw [Real.ball_eq_Ioo] at hεU
  refine ⟨ε, hε, fun t' ht' w ↦ ?_⟩
  obtain ⟨W, hWt, hW, hW₀⟩ := h t' (hεU ht') w
  exact ⟨W, hWt, hW.mono hεU, fun s hs ↦ hW₀ s (hεU hs)⟩

/-- Two solutions, smooth on `Ioo a b` and on `Ioo c d`, that agree at a point `p` of both
intervals glue to a solution smooth on `Ioo (min a c) (max b d)` that equals the first one on
`Ioo a b`. -/
private lemma exists_contMDiffOn_Ioo_min_max_alongCurve_add_eq_zero
    [ContMDiffCovariantDerivative cov 0] {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    {a b c d p : ℝ} {V W : ∀ s, TangentSpace I (γ s)}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) (Ioo a b))
    (hV₀ : ∀ s ∈ Ioo a b, cov.alongCurve γ V s + A s (V s) = 0)
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (W s)) (Ioo c d))
    (hW₀ : ∀ s ∈ Ioo c d, cov.alongCurve γ W s + A s (W s) = 0)
    (hpab : p ∈ Ioo a b) (hpcd : p ∈ Ioo c d) (hp : V p = W p) :
    ∃ V' : ∀ s, TangentSpace I (γ s), (∀ s ∈ Ioo a b, V' s = V s) ∧
      ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V' s))
        (Ioo (min a c) (max b d)) ∧
      ∀ s ∈ Ioo (min a c) (max b d), cov.alongCurve γ V' s + A s (V' s) = 0 := by
  -- `V` and `W` agree on the overlap of their intervals.
  have hVW : ∀ r ∈ Ioo a b ∩ Ioo c d, V r = W r := fun r hr ↦
    eq_of_contMDiffOn_of_alongCurve_add_eq_zero cov hγ hA isOpen_Ioo isOpen_Ioo
      ((convex_Ioo a b).inter (convex_Ioo c d)).isPreconnected
      subset_rfl hV hV₀ hW hW₀ ⟨hpab, hpcd⟩ hr hp
  classical
  let V' : ∀ s, TangentSpace I (γ s) := fun s ↦ if s ∈ Ioo a b then V s else W s
  have hV'V : ∀ r ∈ Ioo a b, V' r = V r := fun r hr ↦ by simp only [V', hr, ↓reduceIte]
  have hV'W : ∀ r ∈ Ioo c d, V' r = W r := fun r hr ↦ by
    by_cases hr' : r ∈ Ioo a b
    · rw [hV'V r hr', hVW r ⟨hr', hr⟩]
    · simp only [V', hr', ↓reduceIte]
  -- On the union of the two intervals, `V'` is smooth and solves the equation.
  have hV' : ∀ r ∈ Ioo a b ∪ Ioo c d,
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V' s)) r ∧
        cov.alongCurve γ V' r + A r (V' r) = 0 := by
    rintro r (hr | hr)
    · exact contMDiffAt_and_alongCurve_add_eq_zero_of_eventuallyEq cov
        (eventually_of_mem (isOpen_Ioo.mem_nhds hr) hV'V)
        ((hV r hr).contMDiffAt (isOpen_Ioo.mem_nhds hr)) (hV₀ r hr)
    · exact contMDiffAt_and_alongCurve_add_eq_zero_of_eventuallyEq cov
        (eventually_of_mem (isOpen_Ioo.mem_nhds hr) hV'W)
        ((hW r hr).contMDiffAt (isOpen_Ioo.mem_nhds hr)) (hW₀ r hr)
  rw [Ioo_union_Ioo' (hpcd.1.trans hpab.2) (hpab.1.trans hpcd.2)] at hV'
  exact ⟨V', hV'V, fun r hr ↦ (hV' r hr).1.contMDiffWithinAt, fun r hr ↦ (hV' r hr).2⟩

/-- **Global solutions of the equation of parallel transport with a term of order zero.** Let
`cov` be a smooth covariant derivative on `TM`, `γ : ℝ → M` a smooth curve, and
`A s : T_(γ s) M →L[ℝ] T_(γ s) M` endomorphisms along `γ` that form a smooth map into the bundle
of endomorphisms of `TM`. Then for every `s₀ : ℝ` and `v : T_(γ s₀) M` there is a field `V`
along `γ` with `V s₀ = v`, smooth as a map `s ↦ (γ s, V s)` into the tangent bundle, such that
`cov.alongCurve γ V s + A s (V s) = 0` for every `s`. Neither a metric nor a torsion condition is
assumed. By `CovariantDerivative.eq_of_alongCurve_add_eq_zero`, such a field is unique.

do Carmo [doCarmo1992] and Lee [Lee2018] prove this for parallel fields, `A = 0`, along a smooth
curve on an interval; this theorem adds the term `A`. -/
theorem exists_contMDiff_alongCurve_add_eq_zero [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    ∃ V : ∀ s, TangentSpace I (γ s), V s₀ = v ∧
      ContMDiff 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) ∧
      ∀ s, cov.alongCurve γ V s + A s (V s) = 0 := by
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    .of_le (n := ∞) (by simp)
  have : ContMDiffCovariantDerivative cov 0 :=
    ContMDiffCovariantDerivative.of_le (n := ∞) inferInstance (by simp)
  have hball := exists_pos_forall_exists_contMDiffOn_Ioo_alongCurve_add_eq_zero cov hγ hA
  -- A solution on `U` with value `v` at `s₀`.
  let Sol (U : Set ℝ) (V : ∀ s, TangentSpace I (γ s)) : Prop := V s₀ = v ∧
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) U ∧
    ∀ s ∈ U, cov.alongCurve γ V s + A s (V s) = 0
  -- The parameters that lie, with `s₀`, in an open interval carrying such a solution.
  let T : Set ℝ := {t | ∃ a b, s₀ ∈ Ioo a b ∧ t ∈ Ioo a b ∧ ∃ V, Sol (Ioo a b) V}
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun t ⟨a, b, hs₀, ht, hV⟩ ↦
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun t' ht' ↦ ⟨a, b, hs₀, ht', hV⟩
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    obtain ⟨ε, hε, hW⟩ := hball t
    obtain ⟨t', ⟨a, b, hs₀, ht'ab, V, hVs₀, hV, hV₀⟩, htt'⟩ := Metric.mem_closure_iff.1 ht ε hε
    have ht'ε : t' ∈ Ioo (t - ε) (t + ε) := by
      rw [← Real.ball_eq_Ioo, Metric.mem_ball, dist_comm]; exact htt'
    obtain ⟨W, hWt', hW, hW₀⟩ := hW t' ht'ε (V t')
    obtain ⟨V', hV'V, hV', hV'₀⟩ := exists_contMDiffOn_Ioo_min_max_alongCurve_add_eq_zero cov
      hγ hA hV hV₀ hW hW₀ ht'ab ht'ε hWt'.symm
    have hmem : ∀ r ∈ Ioo a b ∪ Ioo (t - ε) (t + ε), r ∈ Ioo (min a (t - ε)) (max b (t + ε)) :=
      fun r hr ↦ (Ioo_union_Ioo' (ht'ε.1.trans ht'ab.2) (ht'ab.1.trans ht'ε.2)) ▸ hr
    exact ⟨_, _, hmem s₀ (.inl hs₀), hmem t (.inr ⟨by linarith, by linarith⟩), V',
      (hV'V s₀ hs₀).trans hVs₀, hV', hV'₀⟩
  have hT : T = univ := by
    refine IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨s₀, ?_⟩
    obtain ⟨ε, hε, hW⟩ := hball s₀
    have hs₀ε : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨W, hWs₀, hW, hW₀⟩ := hW s₀ hs₀ε v
    exact ⟨_, _, hs₀ε, hs₀ε, W, hWs₀, hW, hW₀⟩
  -- For each `s`, an interval around `s₀` and `s` with a solution, and the glued field.
  choose a b hs₀ hs Vs hVs using fun s ↦ (hT ▸ mem_univ s : s ∈ T)
  have hagree (s : ℝ) : ∀ r ∈ Ioo (a s) (b s), Vs r r = Vs s r := fun r hr ↦
    eq_of_contMDiffOn_of_alongCurve_add_eq_zero cov hγ hA isOpen_Ioo isOpen_Ioo
      ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
      subset_rfl (hVs r).2.1 (hVs r).2.2 (hVs s).2.1 (hVs s).2.2 ⟨hs₀ r, hs₀ s⟩ ⟨hs r, hr⟩
      ((hVs r).1.trans (hVs s).1.symm)
  have hV (s : ℝ) := contMDiffAt_and_alongCurve_add_eq_zero_of_eventuallyEq cov
    (W := fun r ↦ Vs r r) (eventually_of_mem (isOpen_Ioo.mem_nhds (hs s)) (hagree s))
    (((hVs s).2.1 s (hs s)).contMDiffAt (isOpen_Ioo.mem_nhds (hs s))) ((hVs s).2.2 s (hs s))
  exact ⟨fun r ↦ Vs r r, (hVs s₀).1, fun s ↦ (hV s).1, fun s ↦ (hV s).2⟩

end CovariantDerivative

end
