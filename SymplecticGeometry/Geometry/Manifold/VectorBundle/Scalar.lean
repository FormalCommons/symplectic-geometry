/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiable scalar rescaling of maps into a vector bundle

Multiplying a map `g : M → TotalSpace F V` into a vector bundle, whose base point may vary, by a
scalar function `a : M → 𝕜'` gives the map `y ↦ ⟨(g y).proj, a y • (g y).snd⟩`. This file shows
that it is differentiable within a set at a point, at a point, on a set, or everywhere, where
`a` and `g` are (`MDifferentiableWithinAt.smul_totalSpace` and its variants). Mathlib's
`MDifferentiableWithinAt.smul_section` covers only the case of sections, where `g y` lies over
`y`.

The proof adapts Tau Ceti's `ContMDiffWithinAt.smul_totalSpace`
(`TauCeti.Geometry.Manifold.VectorBundle.Scalar`), with the differentiability of scalar
multiplication, `contDiff_smul` at order one, in place of its smoothness.
-/

public section

open Bundle Filter Topology
open scoped Manifold

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜' (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜' F V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {a : M → 𝕜'} {g : M → TotalSpace F V} {s : Set M} {x : M}

/-- Multiplying a map into a vector bundle by a scalar function, both differentiable within a
set at a point, gives a map differentiable within that set there. The base point of the map may
vary. -/
theorem MDifferentiableWithinAt.smul_totalSpace (ha : MDifferentiableWithinAt J 𝓘(𝕜, 𝕜') a s x)
    (hg : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) g s x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) s x := by
  obtain ⟨hb, hv⟩ := (mdifferentiableWithinAt_totalSpace _ _).1 hg
  refine (mdifferentiableWithinAt_totalSpace _ _).2 ⟨hb, ?_⟩
  let e := trivializationAt F V (g x).proj
  have he : ∀ᶠ y in 𝓝[s] x, (g y).proj ∈ e.baseSet :=
    hb.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (g x).proj))
  refine ((contDiff_smul.contMDiff.mdifferentiable one_ne_zero _).comp_mdifferentiableWithinAt
    x (ha.prodMk_space hv)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with y hy
    exact (e.linear 𝕜' hy).map_smul (a y) (g y).snd
  · exact (e.linear 𝕜' (mem_baseSet_trivializationAt F V (g x).proj)).map_smul
      (a x) (g x).snd

/-- Multiplying a map into a vector bundle by a scalar function, both differentiable at a point,
gives a map differentiable there. The base point of the map may vary. -/
theorem MDifferentiableAt.smul_totalSpace (ha : MDifferentiableAt J 𝓘(𝕜, 𝕜') a x)
    (hg : MDifferentiableAt J (I.prod 𝓘(𝕜, F)) g x) :
    MDifferentiableAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) x :=
  mdifferentiableWithinAt_univ.1
    (ha.mdifferentiableWithinAt.smul_totalSpace hg.mdifferentiableWithinAt)

/-- Multiplying a map into a vector bundle by a scalar function, both differentiable on a set,
gives a map differentiable on that set. The base point of the map may vary. -/
theorem MDifferentiableOn.smul_totalSpace (ha : MDifferentiableOn J 𝓘(𝕜, 𝕜') a s)
    (hg : MDifferentiableOn J (I.prod 𝓘(𝕜, F)) g s) :
    MDifferentiableOn J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) s :=
  fun y hy ↦ (ha y hy).smul_totalSpace (hg y hy)

/-- Multiplying a differentiable map into a vector bundle by a differentiable scalar function
gives a differentiable map. The base point of the map may vary. -/
theorem MDifferentiable.smul_totalSpace (ha : MDifferentiable J 𝓘(𝕜, 𝕜') a)
    (hg : MDifferentiable J (I.prod 𝓘(𝕜, F)) g) :
    MDifferentiable J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) :=
  fun y ↦ (ha y).smul_totalSpace (hg y)

end
