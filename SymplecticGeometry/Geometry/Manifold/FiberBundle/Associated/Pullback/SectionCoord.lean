/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import SymplecticGeometry.Topology.FiberBundle.Pullback
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Coordinates of sections of a pulled-back associated bundle

Let `P` be a principal `G`-bundle over `B`, let `G` act linearly on a finite-dimensional normed
space `F`, and let `f : B' → B` be continuous. A section `u` of `AssociatedBundle G P F` along
`f ∘ h`, for a map `h : N → B'`, gives the section `p ↦ (e (h p))⁻¹ (u p)` of
`AssociatedBundle G (f *ᵖ P) F` along `h`, where `e y` is Tau Ceti's comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv 𝕜' f y`. This file shows that, near a
point `z` at which `h` is continuous, the two sections have the same coordinates
(`TauCeti.Manifold.sectionCoord`) in the preferred trivializations at `h z` and at `f (h z)`. It
follows from Tau Ceti's `TauCeti.AssociatedBundle.trivializationAt_pullbackEquiv_snd`.

## Main results

* `TauCeti.AssociatedBundle.sectionCoord_pullbackContinuousLinearEquiv_symm`: the two coordinate
  readings agree near `z`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  §§10.7 and 10.11.
-/

public section

open Bundle TauCeti.Manifold
open scoped Topology

namespace TauCeti.AssociatedBundle

variable {𝕜 𝕜' B B' G F N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NontriviallyNormedField 𝕜'] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace N]
  [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedSpace 𝕜' F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [SMulCommClass G 𝕜' F] [ContinuousSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

/-- Let `u` be a section of `AssociatedBundle G P F` along `f ∘ h`, and `h` continuous at `z`.
Near `z`, the coordinate reading in the preferred trivialization at `h z` of the section
`p ↦ (e (h p))⁻¹ (u p)` of `AssociatedBundle G (f *ᵖ P) F` along `h` is the coordinate reading
of `u` in the preferred trivialization at `f (h z)`. Here `e y` is
`pullbackContinuousLinearEquiv 𝕜' f y`. -/
theorem sectionCoord_pullbackContinuousLinearEquiv_symm {h : N → B'} {z : N}
    (hh : ContinuousAt h z) (u : Π p, AssociatedBundle G P F (f (h p))) :
    sectionCoord 𝕜 (F := F) h
        (fun p ↦ (pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜' f (h p)).symm
          (u p)) (h z)
      =ᶠ[𝓝 z] sectionCoord 𝕜 (F := F) ((f : B' → B) ∘ h) u (f (h z)) := by
  set e₀ := trivializationAt F (AssociatedBundle G P F) (f (h z))
  set e₁ := trivializationAt F (AssociatedBundle G ((f : B' → B) *ᵖ P) F) (h z)
  filter_upwards [((map_continuous f).continuousAt.comp hh).eventually_mem_baseSet_trivializationAt
    G P] with p hp
  rw [sectionCoord_apply, sectionCoord_apply,
    e₁.continuousLinearMapAt_apply_of_mem 𝕜 (by rwa [baseSet_trivializationAt]),
    e₀.continuousLinearMapAt_apply_of_mem 𝕜 (by rwa [baseSet_trivializationAt]),
    trivializationAt_pullbackEquiv_snd f hp,
    pullbackContinuousLinearEquiv_symm_apply (G := G) (F := F) (𝕜 := 𝕜') f (h p) (u p),
    Equiv.apply_symm_apply (pullbackEquiv (G := G) (P := P) (F := F) f (h p)) (u p)]
  -- The two sides differ only in the instances of the fibre of `AssociatedBundle G P F` at
  -- `f (h p)`, seen on the left as a fibre of the pull-back `f *ᵖ AssociatedBundle G P F`.
  rfl

end TauCeti.AssociatedBundle

end
