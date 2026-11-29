/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# Families of `C^n` maps that are smooth over an open set of parameters

This file adds to Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiffMap/Chart/ManifoldFamily.lean`,
which proves that a family of `C^n` maps whose uncurried map is `C^n` on the whole product is
continuous for the weak Whitney topology (`ContMDiff.continuous_manifoldWeakWhitney`).

## Main results

`ContMDiffOn.continuousOn_manifoldWeakWhitney`: a family `f : P → C^n⟮I, M; J, N⟯` whose
uncurried map `(p, x) ↦ f p x` is `C^n` on `s ×ˢ univ`, for an open set `s` of parameters, is
continuous on `s` for the weak Whitney topology. The open set is a manifold of its own, on which
Tau Ceti's `ContMDiff.continuous_manifoldWeakWhitney` applies.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology).
-/

public section

open Set
open scoped Manifold TauCeti.ManifoldWeakWhitney

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold I' n P] [IsManifold J n N]

/-- A family of `C^n` maps whose uncurried map `(p, x) ↦ f p x` is `C^n` on `s ×ˢ univ`, for an
open set `s` of the parameter manifold, is continuous on `s` for the weak Whitney topology. -/
theorem ContMDiffOn.continuousOn_manifoldWeakWhitney {f : P → C^n⟮I, M; J, N⟯} {s : Set P}
    (hs : IsOpen s) (hf : ContMDiffOn (I'.prod I) J n (fun z : P × M ↦ f z.1 z.2) (s ×ˢ univ)) :
    ContinuousOn f s := by
  obtain ⟨s, rfl⟩ : ∃ s' : TopologicalSpace.Opens P, (s' : Set P) = s := ⟨⟨s, hs⟩, rfl⟩
  have h : ContMDiff (I'.prod I) J n (fun z : s × M ↦ f z.1 z.2) :=
    hf.comp_contMDiff (contMDiff_subtypeVal.prodMap contMDiff_id) fun z ↦ ⟨z.1.property, trivial⟩
  have h' : Continuous fun p : s ↦ f p := h.continuous_manifoldWeakWhitney
  exact continuousOn_iff_continuous_domRestrict.2 h'

end
