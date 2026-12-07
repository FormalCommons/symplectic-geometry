/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith

/-!
# `C¹` closeness of maps read in finitely many charts

Let `φ ψ : F → M` be maps from a normed space into a topological space, `e k` partial
homeomorphisms of `M` onto open sets of a normed space `E` (in practice, charts of a manifold
structure on `M`), and `C k` subsets of `F`. The map `ψ` is `C¹`-close to `φ` within `ε` along
`(e, C)` (`SymplecticGeometry.C1CloseInCharts`) if at every point `x` of each `C k`, `ψ x` lies
in the source of `e k`, and `e k ∘ ψ` and its derivative at `x` are within `ε` of `e k ∘ φ` and
its derivative.

The predicate does not ask that `ψ` be differentiable: `fderiv` is `0` where a map is not
differentiable, so a map such as `|·|` on `ℝ` is close to `0` along `{0}` within every `ε > 0`.
Among the maps `ψ` with each `e k ∘ ψ` differentiable at the points of `C k`, and when the
`C k` are compact, `φ` maps each into the source of `e k`, and `κ` is finite, those that are
close to `φ` within some `ε > 0` along a fixed `(e, C)` are the members of the basic
neighbourhoods of `φ` that the stability and approximation theorems for totally real maps into a
complex manifold are stated with. A fixed `ε` describes such a neighbourhood because
the charts are fixed in advance; with `chartAt` at each point instead, neither the sizes of the
chart sources nor the derivatives of the chart maps need be uniform.

## Main results

* `SymplecticGeometry.C1CloseInCharts.mono`: closeness within `ε` gives closeness within any
  larger `ε'`.
* `SymplecticGeometry.C1CloseInCharts.refl`: `φ` is close to itself within every `ε > 0`, when it
  maps each `C k` into the source of `e k`.
* `SymplecticGeometry.C1CloseInCharts.trans`: the triangle inequality.
* `SymplecticGeometry.C1CloseInCharts.congr`: closeness depends only on the germs of `φ` and `ψ`
  at the points of the `C k`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 5.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] {κ : Type*}

/-- The map `ψ : F → M` is `C¹`-close to `φ` within `ε` along the partial homeomorphisms
`e k : M → E` and the sets `C k ⊆ F`: at every point `x` of each `C k`, `ψ x` lies in the source
of `e k`, and `‖e k (ψ x) - e k (φ x)‖ < ε` and
`‖fderiv 𝕜 (e k ∘ ψ) x - fderiv 𝕜 (e k ∘ φ) x‖ < ε`. It does not include differentiability of
`e k ∘ ψ`, whose `fderiv` is `0` where it is not differentiable; only among maps `ψ` with
`e k ∘ ψ` differentiable at the points of `C k` does it describe a basic `C¹` neighbourhood. -/
def C1CloseInCharts (e : κ → OpenPartialHomeomorph M E) (C : κ → Set F) (ε : ℝ)
    (φ ψ : F → M) : Prop :=
  ∀ k, ∀ x ∈ C k, ψ x ∈ (e k).source ∧ ‖e k (ψ x) - e k (φ x)‖ < ε ∧
    ‖fderiv 𝕜 (e k ∘ ψ) x - fderiv 𝕜 (e k ∘ φ) x‖ < ε

variable {𝕜}

/-- The definition of `C1CloseInCharts`, unfolded. -/
theorem c1CloseInCharts_def {e : κ → OpenPartialHomeomorph M E} {C : κ → Set F} {ε : ℝ}
    {φ ψ : F → M} :
    C1CloseInCharts 𝕜 e C ε φ ψ ↔ ∀ k, ∀ x ∈ C k, ψ x ∈ (e k).source ∧
      ‖e k (ψ x) - e k (φ x)‖ < ε ∧ ‖fderiv 𝕜 (e k ∘ ψ) x - fderiv 𝕜 (e k ∘ φ) x‖ < ε :=
  Iff.rfl

namespace C1CloseInCharts

variable {e : κ → OpenPartialHomeomorph M E} {C : κ → Set F} {ε ε' : ℝ} {φ ψ χ : F → M}

/-- A map `C¹`-close to `φ` along `(e, C)` maps each `C k` into the source of `e k`. -/
theorem mapsTo (h : C1CloseInCharts 𝕜 e C ε φ ψ) (k : κ) : MapsTo ψ (C k) (e k).source :=
  fun x hx ↦ (h k x hx).1

/-- Closeness in value of a map `C¹`-close to `φ` along `(e, C)`. -/
theorem norm_sub_lt (h : C1CloseInCharts 𝕜 e C ε φ ψ) {k : κ} {x : F} (hx : x ∈ C k) :
    ‖e k (ψ x) - e k (φ x)‖ < ε :=
  (h k x hx).2.1

/-- Closeness in derivative of a map `C¹`-close to `φ` along `(e, C)`. -/
theorem norm_fderiv_sub_lt (h : C1CloseInCharts 𝕜 e C ε φ ψ) {k : κ} {x : F} (hx : x ∈ C k) :
    ‖fderiv 𝕜 (e k ∘ ψ) x - fderiv 𝕜 (e k ∘ φ) x‖ < ε :=
  (h k x hx).2.2

/-- Closeness within `ε` gives closeness within any `ε' ≥ ε`. -/
theorem mono (h : C1CloseInCharts 𝕜 e C ε φ ψ) (hε : ε ≤ ε') : C1CloseInCharts 𝕜 e C ε' φ ψ :=
  fun k x hx ↦ ⟨(h k x hx).1, (h k x hx).2.1.trans_le hε, (h k x hx).2.2.trans_le hε⟩

/-- A map that sends each `C k` into the source of `e k` is `C¹`-close to itself within every
`ε > 0`. -/
theorem refl (hφ : ∀ k, MapsTo φ (C k) (e k).source) (hε : 0 < ε) :
    C1CloseInCharts 𝕜 e C ε φ φ :=
  fun k x hx ↦ ⟨hφ k hx, by simpa using hε, by simpa using hε⟩

/-- The triangle inequality: if `ψ` is `C¹`-close to `φ` within `ε` and `χ` is `C¹`-close to `ψ`
within `ε'`, along the same `(e, C)`, then `χ` is `C¹`-close to `φ` within `ε + ε'`. -/
theorem trans (h : C1CloseInCharts 𝕜 e C ε φ ψ) (h' : C1CloseInCharts 𝕜 e C ε' ψ χ) :
    C1CloseInCharts 𝕜 e C (ε + ε') φ χ := by
  intro k x hx
  refine ⟨(h' k x hx).1, ?_, ?_⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub (e k (χ x)) (e k (ψ x)) (e k (φ x)),
      (h k x hx).2.1, (h' k x hx).2.1]
  · linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv 𝕜 (e k ∘ χ) x) (fderiv 𝕜 (e k ∘ ψ) x)
      (fderiv 𝕜 (e k ∘ φ) x), (h k x hx).2.2, (h' k x hx).2.2]

/-- Closeness along `(e, C)` depends only on the germs of `φ` and `ψ` at the points of the
`C k`: if `φ'` and `ψ'` agree with `φ` and `ψ` near each such point, then `ψ'` is close to `φ'`
whenever `ψ` is close to `φ`. -/
theorem congr {φ' ψ' : F → M} (h : C1CloseInCharts 𝕜 e C ε φ ψ)
    (hφ : ∀ k, ∀ x ∈ C k, φ =ᶠ[𝓝 x] φ') (hψ : ∀ k, ∀ x ∈ C k, ψ =ᶠ[𝓝 x] ψ') :
    C1CloseInCharts 𝕜 e C ε φ' ψ' := by
  intro k x hx
  have hφe : e k ∘ φ =ᶠ[𝓝 x] e k ∘ φ' := (hφ k x hx).fun_comp (e k)
  have hψe : e k ∘ ψ =ᶠ[𝓝 x] e k ∘ ψ' := (hψ k x hx).fun_comp (e k)
  rw [← (hφ k x hx).eq_of_nhds, ← (hψ k x hx).eq_of_nhds, ← hφe.fderiv_eq, ← hψe.fderiv_eq]
  exact h k x hx

end C1CloseInCharts

end SymplecticGeometry

end
