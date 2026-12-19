/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Derivatives of maps out of a disjoint union

Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiff/Sigma.lean` shows that, in the charts of
`ChartedSpace.sigma`, a map out of `Σ i, M i` is near `⟨i, x⟩` the same as its restriction to `M i`
near `x`, and deduces that smoothness is checked componentwise (`TauCeti.contMDiffAt_sigma_iff`).
This file draws the same conclusion for differentiability and for the derivative.

## Main results

* `TauCeti.mdifferentiableAt_sigma_iff`: a map out of `Σ i, M i` is differentiable at `⟨i, x⟩`
  exactly when its restriction to `M i` is differentiable at `x`.
* `TauCeti.mfderiv_sigma`: the derivative at `⟨i, x⟩` is that of the restriction at `x`.
* `TauCeti.contMDiff_comp_mfderiv_of_sigma`: for a smooth map `φ : (Σ i, M i) → Σ j, M' j` and a
  map `Φ` out of the tangent bundle of `Σ j, M' j` that is smooth on the tangent bundle of each
  component, `v ↦ Φ (φ ⟨i, v.proj⟩, dφ v)` is smooth on the tangent bundle of each `M i`. The
  tangent bundle of `Σ j, M' j` is used only as a type. Since `φ` may send `M i` into several
  components, the proof reads `φ` near each point of `M i` as a map into one component `M' j`, and
  applies Mathlib's `ContMDiffAt.contMDiffAt_tangentMap` to that reading.

The proofs of the first two follow that of Tau Ceti's `TauCeti.contMDiffAt_sigma_iff`.
-/

public section

open Set Topology
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

namespace TauCeti

/-- In coordinates, a map out of a disjoint union at `⟨i, x⟩` is its restriction to `M i` at
`x`. -/
theorem writtenInExtChartAt_sigma {F : (Σ i, M i) → N} {i : ι} (x : M i) :
    writtenInExtChartAt I I' (Sigma.mk i x) F = writtenInExtChartAt I I' x (F ∘ Sigma.mk i) := by
  simp only [writtenInExtChartAt, extChartAt_sigmaMk_symm]
  -- Both sides are the same composite, bracketed differently.
  rfl

/-- A map out of a disjoint union is differentiable at `⟨i, x⟩` exactly when its restriction to
`M i` is differentiable at `x`. -/
theorem mdifferentiableAt_sigma_iff {F : (Σ i, M i) → N} {i : ι} {x : M i} :
    MDifferentiableAt I I' F ⟨i, x⟩ ↔ MDifferentiableAt I I' (F ∘ Sigma.mk i) x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, writtenInExtChartAt_sigma,
    extChartAt_sigmaMk_apply, ← IsOpenEmbedding.sigmaMk.continuousAt_iff]

/-- The derivative of a map out of a disjoint union at `⟨i, x⟩` is the derivative of its
restriction to `M i` at `x`. -/
theorem mfderiv_sigma (F : (Σ i, M i) → N) {i : ι} (x : M i) :
    mfderiv I I' F ⟨i, x⟩ = mfderiv I I' (F ∘ Sigma.mk i) x := by
  by_cases h : MDifferentiableAt I I' (F ∘ Sigma.mk i) x
  · simp only [mfderiv, mdifferentiableAt_sigma_iff.2 h, h, ↓reduceIte,
      writtenInExtChartAt_sigma, extChartAt_sigmaMk_apply]
    -- The two sides differ only in `tangentSpaceCastModel` at `⟨i, x⟩` and at `x`, which are
    -- both the identity of `E`.
    rfl
  · simp only [mfderiv, mt mdifferentiableAt_sigma_iff.1 h, h, ↓reduceIte]
    -- Both sides are the zero map, at tangent spaces that are both `E` and `E'` by definition.
    rfl

/-- The derivative of the inclusion of a component into a disjoint union is the identity. -/
theorem mfderiv_sigmaMk (i : ι) (x : M i) :
    mfderiv I I (Sigma.mk i : M i → Σ i, M i) x = ContinuousLinearMap.id 𝕜 E := by
  have h := mfderiv_sigma (I := I) (I' := I) id x
  rw [mfderiv_id] at h
  exact h.symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {κ : Type*} {M' : κ → Type*} [∀ j, TopologicalSpace (M' j)]
  [∀ j, ChartedSpace G (M' j)] [∀ i, IsManifold I 1 (M i)] [∀ j, IsManifold J 1 (M' j)]
  {m n : WithTop ℕ∞}

/-- Let `φ : (Σ i, M i) → Σ j, M' j` be a `C^n` map of disjoint unions, and let `Φ` be a map out
of the tangent bundle of `Σ j, M' j` whose restriction to the tangent bundle of each component
`M' j`, `w ↦ Φ (⟨j, w.proj⟩, w.snd)`, is `C^m`, where `m + 1 ≤ n`. Then for every `i` the map
`v ↦ Φ (φ ⟨i, v.proj⟩, dφ v)` on the tangent bundle of `M i` is `C^m`. -/
theorem contMDiff_comp_mfderiv_of_sigma
    {φ : (Σ i, M i) → Σ j, M' j} (hφ : ContMDiff I J n φ) {Φ : TangentBundle J (Σ j, M' j) → N}
    (hΦ : ∀ j, ContMDiff J.tangent I' m fun w : TangentBundle J (M' j) ↦
      Φ ⟨⟨j, w.proj⟩, w.snd⟩) (hmn : m + 1 ≤ n) (i : ι) :
    ContMDiff I.tangent I' m fun v : TangentBundle I (M i) ↦
      Φ ⟨φ ⟨i, v.proj⟩, mfderiv I J φ ⟨i, v.proj⟩ v.snd⟩ := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd hmn (by simp)
  intro p
  -- Near `p.proj`, `φ` lands in the component `M' j` of `φ ⟨i, p.proj⟩`, and is read there as the
  -- map `f : M i → M' j`.
  set j := (φ ⟨i, p.proj⟩).1
  have : Nonempty (M' j) := ⟨(φ ⟨i, p.proj⟩).2⟩
  set f : M i → M' j := fun x ↦ Function.invFun (Sigma.mk j) (φ ⟨i, x⟩)
  have hφi : ContMDiff I J n fun x : M i ↦ φ ⟨i, x⟩ := hφ.comp (contMDiff_sigmaMk i)
  have hU : IsOpen {x : M i | φ ⟨i, x⟩ ∈ Set.range (Sigma.mk j)} :=
    isOpen_range_sigmaMk.preimage hφi.continuous
  have hfU : ∀ x ∈ {x : M i | φ ⟨i, x⟩ ∈ Set.range (Sigma.mk j)},
      Sigma.mk j (f x) = φ ⟨i, x⟩ := fun x hx ↦ Function.invFun_eq hx
  have hmem : p.proj ∈ {x : M i | φ ⟨i, x⟩ ∈ Set.range (Sigma.mk j)} := ⟨_, rfl⟩
  -- On that open set, `Sigma.mk j ∘ f` is `φ` on `M i`, so `f` is smooth there with the same
  -- derivative.
  have hfx : ∀ x ∈ {x : M i | φ ⟨i, x⟩ ∈ Set.range (Sigma.mk j)}, ContMDiffAt I J n f x ∧
      (mfderiv I J φ ⟨i, x⟩ : E →L[𝕜] F) = mfderiv I J f x := by
    intro x hx
    have hev : φ ∘ Sigma.mk i =ᶠ[nhds x] Sigma.mk j ∘ f :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (hfU y hy).symm
    have hc : ContMDiffAt I J n f x :=
      contMDiffAt_sigmaMk_iff.1 ((hφi x).congr_of_eventuallyEq hev.symm)
    refine ⟨hc, ?_⟩
    rw [mfderiv_sigma, hev.mfderiv_eq, mfderiv_comp x
      ((contMDiff_sigmaMk (n := 1) j).mdifferentiableAt one_ne_zero) (hc.mdifferentiableAt hn),
      mfderiv_sigmaMk]
    -- `tangentSpaceCast` is the identity of `F`, by definition.
    rfl
  have hT : ContMDiffAt I.tangent J.tangent m (tangentMap I J f) p :=
    (hfx _ hmem).1.contMDiffAt_tangentMap hmn
  refine ((hΦ j _).comp p hT).congr_of_eventuallyEq ?_
  filter_upwards [(hU.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hmem]
    with q hq
  have h1 := hfU _ hq
  simp only [Function.comp_apply, tangentMap, (hfx _ hq).2]
  generalize φ ⟨i, q.proj⟩ = w at h1 ⊢
  subst h1
  rfl

end TauCeti
