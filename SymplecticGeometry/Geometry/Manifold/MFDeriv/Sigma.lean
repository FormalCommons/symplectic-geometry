/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# Derivatives of maps out of and into a disjoint union

Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiff/Sigma.lean` shows that, in the charts of
`ChartedSpace.sigma`, a map out of `Σ i, M i` is near `⟨i, x⟩` the same as its restriction to `M i`
near `x`, and deduces that smoothness is checked componentwise (`TauCeti.contMDiffAt_sigma_iff`).
This file draws the same conclusion for differentiability and for the derivative.

## Main results

* `TauCeti.mdifferentiableAt_sigma_iff`: a map out of `Σ i, M i` is differentiable at `⟨i, x⟩`
  exactly when its restriction to `M i` is differentiable at `x`.
* `TauCeti.mfderiv_sigma`: the derivative at `⟨i, x⟩` is that of the restriction at `x`.
* `TauCeti.mfderiv_sigmaMk`: the derivative of the inclusion `Sigma.mk i` is the identity
  (`TauCeti.hasMFDerivAt_sigmaMk`, as a `HasMFDerivAt` statement).
* `TauCeti.contMDiff_sigmaMk_tangentBundle`: the inclusion of the tangent bundle of `M i` into
  that of `Σ i, M i` is smooth.
* `TauCeti.contMDiff_comp_mfderiv_into_sigma`: for a smooth map `g : X → Σ j, M' j` into a
  disjoint union and a map `Φ` out of the tangent bundle of `Σ j, M' j` that is smooth on the
  tangent bundle of each component, `v ↦ Φ (g v.proj, dg v)` is smooth on the tangent bundle of
  `X`. The tangent bundle of `Σ j, M' j` is used only as a type. Since `g` may send `X` into
  several components, the proof reads `g` near each point of `X` as a map into one component
  `M' j`, and applies Mathlib's `ContMDiffAt.contMDiffAt_tangentMap` to that reading.
  `TauCeti.contMDiffOn_comp_mfderiv_into_sigma` is the same for `g` smooth on an open set, over
  that set.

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
    rw [tangentSpaceCastModel_symm_comp_comp, tangentSpaceCastModel_symm_comp_comp]
  · simp only [mfderiv, mt mdifferentiableAt_sigma_iff.1 h, h, ↓reduceIte]
    -- Both sides are the zero map, at tangent spaces that are both `E` and `E'` by definition.
    rfl

/-- The derivative of the inclusion of a component into a disjoint union is the identity. -/
theorem mfderiv_sigmaMk (i : ι) (x : M i) :
    mfderiv I I (Sigma.mk i : M i → Σ i, M i) x = ContinuousLinearMap.id 𝕜 E := by
  have h := mfderiv_sigma (I := I) (I' := I) id x
  rw [mfderiv_id] at h
  exact h.symm

/-- The inclusion of a component into a disjoint union has the identity as derivative. -/
theorem hasMFDerivAt_sigmaMk (i : ι) (x : M i) :
    HasMFDerivAt I I (Sigma.mk i : M i → Σ i, M i) x (ContinuousLinearMap.id 𝕜 E) := by
  have h :=
    ((contMDiff_sigmaMk (I := I) (n := 1) i).mdifferentiableAt one_ne_zero (x := x)).hasMFDerivAt
  rwa [mfderiv_sigmaMk] at h

/-- The inclusion of the tangent bundle of a component `M i` into that of the disjoint union,
`v ↦ (⟨i, v.proj⟩, v.snd)`, is `C^m` for every `m`. -/
theorem contMDiff_sigmaMk_tangentBundle [∀ i, IsManifold I 1 (M i)] (i : ι) {m : WithTop ℕ∞} :
    ContMDiff I.tangent I.tangent m fun v : TangentBundle I (M i) ↦
      (⟨⟨i, v.proj⟩, v.snd⟩ : TangentBundle I (Σ i, M i)) :=
  ((contMDiff_sigmaMk (n := m + 1) i).contMDiff_tangentMap le_rfl).congr fun v ↦ by
    rw [tangentMap, mfderiv_sigmaMk]
    -- `ContinuousLinearMap.id_apply` does not match: the tangent spaces are `E` only by
    -- definition.
    rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {κ : Type*} {M' : κ → Type*} [∀ j, TopologicalSpace (M' j)]
  [∀ j, ChartedSpace G (M' j)] [∀ j, IsManifold J 1 (M' j)]
  {m n : WithTop ℕ∞}

/-- Let `V` be an open subset of `X`, let `g : X → Σ j, M' j` be a map into a disjoint union that
is `C^n` on `V`, and let `Φ` be a map out of the tangent bundle of `Σ j, M' j` whose restriction
to the tangent bundle of each component `M' j`, `w ↦ Φ (⟨j, w.proj⟩, w.snd)`, is `C^m`, where
`m + 1 ≤ n`. Then the map `v ↦ Φ (g v.proj, dg v)` on the tangent bundle of `X` is `C^m` on the
part of the tangent bundle over `V`. -/
theorem contMDiffOn_comp_mfderiv_into_sigma {V : Set X} (hV : IsOpen V)
    {g : X → Σ j, M' j} (hg : ContMDiffOn I J n g V) {Φ : TangentBundle J (Σ j, M' j) → N}
    (hΦ : ∀ j, ContMDiff J.tangent I' m fun w : TangentBundle J (M' j) ↦
      Φ ⟨⟨j, w.proj⟩, w.snd⟩) (hmn : m + 1 ≤ n) :
    ContMDiffOn I.tangent I' m (fun v : TangentBundle I X ↦
      Φ ⟨g v.proj, mfderiv I J g v.proj v.snd⟩) (Bundle.TotalSpace.proj ⁻¹' V) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd hmn (by simp)
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  -- Near `p.proj`, `g` lands in the component `M' j` of `g p.proj`, and is read there as the
  -- map `f : X → M' j`.
  set j := (g p.proj).1
  have : Nonempty (M' j) := ⟨(g p.proj).2⟩
  set f : X → M' j := fun x ↦ Function.invFun (Sigma.mk j) (g x)
  set W := V ∩ g ⁻¹' Set.range (Sigma.mk j)
  have hU : IsOpen W := hg.continuousOn.isOpen_inter_preimage hV isOpen_range_sigmaMk
  have hfU : ∀ x ∈ W, Sigma.mk j (f x) = g x := fun x hx ↦ Function.invFun_eq hx.2
  have hmem : p.proj ∈ W := ⟨hp, _, rfl⟩
  -- On that open set, `Sigma.mk j ∘ f` is `g`, so `f` is smooth there with the same derivative.
  have hfx : ∀ x ∈ W, ContMDiffAt I J n f x ∧
      (mfderiv I J g x : E →L[𝕜] F) = mfderiv I J f x := by
    intro x hx
    have hev : g =ᶠ[nhds x] Sigma.mk j ∘ f :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (hfU y hy).symm
    have hc : ContMDiffAt I J n f x := contMDiffAt_sigmaMk_iff.1
      ((hg.contMDiffAt (hV.mem_nhds hx.1)).congr_of_eventuallyEq hev.symm)
    refine ⟨hc, ?_⟩
    rw [hev.mfderiv_eq, mfderiv_comp x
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
  generalize g q.proj = w at h1 ⊢
  subst h1
  rfl

/-- Let `g : X → Σ j, M' j` be a `C^n` map into a disjoint union, and let `Φ` be a map out of the
tangent bundle of `Σ j, M' j` whose restriction to the tangent bundle of each component `M' j`,
`w ↦ Φ (⟨j, w.proj⟩, w.snd)`, is `C^m`, where `m + 1 ≤ n`. Then the map `v ↦ Φ (g v.proj, dg v)`
on the tangent bundle of `X` is `C^m`. -/
theorem contMDiff_comp_mfderiv_into_sigma
    {g : X → Σ j, M' j} (hg : ContMDiff I J n g) {Φ : TangentBundle J (Σ j, M' j) → N}
    (hΦ : ∀ j, ContMDiff J.tangent I' m fun w : TangentBundle J (M' j) ↦
      Φ ⟨⟨j, w.proj⟩, w.snd⟩) (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent I' m fun v : TangentBundle I X ↦
      Φ ⟨g v.proj, mfderiv I J g v.proj v.snd⟩ := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_comp_mfderiv_into_sigma isOpen_univ hg.contMDiffOn hΦ hmn

end TauCeti
