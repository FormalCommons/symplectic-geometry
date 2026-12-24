/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Families of linear maps into the fibres, read in a trivialization

Let `L x : G →L[𝕜] V (f x)` be a family of linear maps from a finite-dimensional space `G` into the
fibres of a vector bundle `V` along a map `f : D → B`. This file shows that if each vector
`L x v` moves `C^n` in the total space, then the family, read in the trivialization of `V` at
`f x₀` through `Trivialization.continuousLinearMapAt`, is a `C^n` family of maps `G →L[𝕜] F` into
the model fibre, and that a family of maps written relative to a moving family of isomorphisms
onto the fibres is `C^n` as well. Its continuous counterpart reads a point of the fibres, moving
continuously in the total space, in a continuously moving family of isomorphisms.

The first statement puts together Tau Ceti's
`ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt`, which treats one vector at a time,
and Mathlib's `contDiffWithinAt_clm_apply`, which passes from vectors to operators on a
finite-dimensional space. For the second, the reading of a family of isomorphisms `A x` in the
trivialization stays invertible near `x₀`, so its inverse is `C^n` by Mathlib's
`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, and the trivialization cancels in
`(A x)⁻¹ ∘ ψ x`. The continuous counterpart follows the same steps, with Mathlib's
`continuousAt_clm_apply` and the library's `ContinuousAt.continuousLinearMapAt_trivializationAt`
in place of the smooth readings. Tau Ceti's `TauCeti.continuous_symm_apply_of_continuous_frame`
proves a global version by the same route, for frames whose source is the model fibre and which
are continuous jointly in the point and the vector; the statement here asks only for the
continuity of each vector of the frame at one point, and allows any finite-dimensional source.

## Main results

* `Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`: a family of linear maps from a
  finite-dimensional space into the fibres of a vector bundle along a map, each of whose vectors
  moves `C^n` in the bundle, is `C^n` when read in the trivialization at a point.
* `Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt`: for two such families, the
  first made of isomorphisms `A x`, the family `(A x)⁻¹ ∘ ψ x` is `C^n`.
* `Bundle.continuousAt_continuousLinearEquiv_symm_apply`: for isomorphisms `A x` onto the fibres
  whose vectors move continuously in the bundle, and a point `s x` of the fibres that moves
  continuously, the coordinates `(A x)⁻¹ (s x)` are continuous; here `x` lies in a topological
  space and the bundle need not be smooth.
-/

public section

open scoped Manifold ContDiff
open Bundle Filter Topology

namespace Bundle

variable {𝕜 B F D G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞}

/-- **A family of linear maps into the fibres, read in a trivialization.** Let `L x : G → V (f x)`
be linear maps from a finite-dimensional space into the fibres of a vector bundle along a map
`f : D → B`, such that each vector `L x v` moves `C^n` in the total space at `x₀`. Then, read
in the trivialization of the bundle at `f x₀`, the family `x ↦ L x` is a `C^n` family of maps
`G →L[𝕜] F` at `x₀`. -/
theorem contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt {f : D → B}
    {L : ∀ x, G →L[𝕜] V (f x)} {x₀ : D}
    (hL : ∀ v, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (L x v)) x₀) :
    ContDiffAt 𝕜 n
      (fun x ↦ ((trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x)).comp (L x)) x₀ := by
  refine contDiffWithinAt_univ.1 (contDiffWithinAt_clm_apply.2 fun v ↦ ?_)
  exact contDiffWithinAt_univ.2
    (ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt (hL v))

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] [FiniteDimensional 𝕜 G']

/-- **A frame relative to a moving frame of a vector bundle.** Let `A x : G ≃ V (f x)` and
`ψ x : G' → V (f x)` be linear maps from finite-dimensional spaces into the fibres of a vector
bundle along a map `f : D → B`, the `A x` isomorphisms, such that each vector `A x v` and `ψ x w`
moves `C^n` in the total space at `x₀`. Then `x ↦ (A x)⁻¹ ∘ ψ x`, a family of maps
`G' →L[𝕜] G`, is `C^n` at `x₀`. -/
theorem contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt {f : D → B}
    {A : ∀ x, G ≃L[𝕜] V (f x)} {ψ : ∀ x, G' →L[𝕜] V (f x)} {x₀ : D}
    (hA : ∀ v, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (A x v)) x₀)
    (hψ : ∀ w, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (ψ x w)) x₀) :
    ContDiffAt 𝕜 n (fun x ↦ ((A x).symm : V (f x) →L[𝕜] G).comp (ψ x)) x₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (f x₀)
  have hf : ∀ᶠ x in 𝓝 x₀, f x ∈ e.baseSet :=
    ((contMDiffAt_totalSpace_iff.1 (hA 0)).1.continuousAt).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (f x₀)))
  -- Where `f x` lies in the base set, `A x` read in `e` is an isomorphism `G ≃ F`.
  have hequiv (x : D) (hx : f x ∈ e.baseSet) :
      e.continuousLinearMapAt 𝕜 (f x) ∘L (A x : G →L[𝕜] V (f x)) =
        ((A x).trans (e.continuousLinearEquivAt 𝕜 (f x) hx) : G →L[𝕜] F) := by
    rw [← ContinuousLinearEquiv.comp_coe, e.coe_continuousLinearEquivAt_eq' hx]
  have hinv := hequiv x₀ (mem_baseSet_trivializationAt F V (f x₀)) ▸
    ContinuousLinearMap.isInvertible_equiv
  refine ((hinv.contDiffAt_map_inverse.comp x₀
    (contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt (L := fun x ↦ (A x : G →L[𝕜] V (f x)))
      hA)).clm_comp
    (contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt hψ)).congr_of_eventuallyEq ?_
  filter_upwards [hf] with x hx
  simp only [Function.comp_apply]
  rw [hequiv x hx, ContinuousLinearMap.inverse_equiv, ← e.coe_continuousLinearEquivAt_eq' hx]
  ext w
  simp [e.symm_apply_apply_mk hx]

section Continuous

variable {X : Type*} [TopologicalSpace X]

/-- **A point of the fibres read in a moving frame.** Let `A x : G ≃ V (f x)` be isomorphisms from
a finite-dimensional space onto the fibres of a vector bundle along a map `f : X → B`, and
`s x ∈ V (f x)`, such that each vector `A x v`, and the point `s x`, move continuously in the
total space at `x₀`. Then the coordinates `(A x)⁻¹ (s x) ∈ G` are continuous at `x₀`. -/
theorem continuousAt_continuousLinearEquiv_symm_apply {f : X → B}
    {A : ∀ x, G ≃L[𝕜] V (f x)} {s : ∀ x, V (f x)} {x₀ : X}
    (hA : ∀ v, ContinuousAt (fun x ↦ TotalSpace.mk' F (f x) (A x v)) x₀)
    (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F (f x) (s x)) x₀) :
    ContinuousAt (fun x ↦ (A x).symm (s x)) x₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (f x₀)
  have hf : ∀ᶠ x in 𝓝 x₀, f x ∈ e.baseSet :=
    ((FiberBundle.continuousAt_totalSpace _ _).1 hs).1.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (f x₀)))
  -- Where `f x` lies in the base set, `A x` read in `e` is an isomorphism `G ≃ F`.
  have hequiv (x : X) (hx : f x ∈ e.baseSet) :
      e.continuousLinearMapAt 𝕜 (f x) ∘L (A x : G →L[𝕜] V (f x)) =
        ((A x).trans (e.continuousLinearEquivAt 𝕜 (f x) hx) : G →L[𝕜] F) := by
    rw [← ContinuousLinearEquiv.comp_coe, e.coe_continuousLinearEquivAt_eq' hx]
  have hinv := hequiv x₀ (mem_baseSet_trivializationAt F V (f x₀)) ▸
    ContinuousLinearMap.isInvertible_equiv
  have hL : ContinuousAt
      (fun x ↦ e.continuousLinearMapAt 𝕜 (f x) ∘L (A x : G →L[𝕜] V (f x))) x₀ :=
    continuousAt_clm_apply.2 fun v ↦ (hA v).continuousLinearMapAt_trivializationAt (R := 𝕜)
  refine (((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp (x := x₀) hL).clm_apply
    (hs.continuousLinearMapAt_trivializationAt (R := 𝕜))).congr_of_eventuallyEq ?_
  filter_upwards [hf] with x hx
  simp only [Function.comp_apply]
  rw [hequiv x hx, ContinuousLinearMap.inverse_equiv, ← e.coe_continuousLinearEquivAt_eq' hx]
  simp [e.symm_apply_apply_mk hx]

end Continuous

end Bundle

end
