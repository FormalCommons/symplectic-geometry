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
import SymplecticGeometry.Topology.Order.LocalToGlobal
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

The proof glues local solutions with the library's
`Real.exists_forall_of_locally_exists_of_unique`, for the property of being smooth at a parameter
and solving the equation there, which depends only on the germ of the field. Around each
parameter there is an open set on which solutions exist with any value at any of its parameters
(`CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`), and two
solutions on an open interval that agree at one parameter agree on all of it
(`CovariantDerivative.eq_of_alongCurve_add_eq_zero`). Tau Ceti's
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
  -- Around each parameter, solutions with any value at any parameter of an open set, smooth at
  -- each of its points.
  have hloc (t : ℝ) : ∃ U ∈ 𝓝 t, ∀ t' ∈ U, ∀ w : TangentSpace I (γ t'),
      ∃ W : ∀ s, TangentSpace I (γ s), W t' = w ∧ ∀ r ∈ U,
        ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (W s)) r ∧
          cov.alongCurve γ W r + A r (W r) = 0 := by
    obtain ⟨U, hU, htU, h⟩ := exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero
      cov (fun x ↦ contMDiffCovariantDerivativeOn_of_isOpen cov
        (trivializationAt E (TangentSpace I) x).open_baseSet) hγ hA t
    refine ⟨U, hU.mem_nhds htU, fun t' ht' w ↦ ?_⟩
    obtain ⟨W, hWt, hW, hW₀⟩ := h t' ht' w
    exact ⟨W, hWt, fun r hr ↦ ⟨hW.contMDiffAt (hU.mem_nhds hr), hW₀ r hr⟩⟩
  obtain ⟨W₀, hW₀s₀, hW₀⟩ := hloc s₀
  obtain ⟨V₀, hV₀s₀, hV₀⟩ := hW₀ s₀ (mem_of_mem_nhds hW₀s₀) v
  -- Glue the property of being smooth at `r` and solving the equation there.
  obtain ⟨V, hVs₀, hV⟩ := Real.exists_forall_of_locally_exists_of_unique
    (p := fun r (V : ∀ s, TangentSpace I (γ s)) ↦
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) r ∧
        cov.alongCurve γ V r + A r (V r) = 0)
    (fun r V W h hV ↦ contMDiffAt_and_alongCurve_add_eq_zero_of_eventuallyEq cov
      (h.mono fun _ hs ↦ hs.symm) hV.1 hV.2)
    (fun t ↦ by
      obtain ⟨U, hU, h⟩ := hloc t
      exact ⟨U, hU, fun t' ht' W _ ↦ h t' ht' (W t')⟩)
    (fun a b V W hV hW t ht hVW r hr ↦
      eq_of_alongCurve_add_eq_zero cov isPreconnected_Ioo (fun u _ ↦ (hγ u).of_le (by simp))
        (fun u _ ↦ (hA u).continuousAt) (fun u hu ↦ (hV u hu).1.mdifferentiableAt (by simp))
        (fun u hu ↦ (hW u hu).1.mdifferentiableAt (by simp)) (fun u hu ↦ (hV u hu).2)
        (fun u hu ↦ (hW u hu).2) ht hr hVW)
    (hV₀ s₀ (mem_of_mem_nhds hW₀s₀))
  exact ⟨V, hVs₀.trans hV₀s₀, fun s ↦ (hV s).1, fun s ↦ (hV s).2⟩

end CovariantDerivative

end
