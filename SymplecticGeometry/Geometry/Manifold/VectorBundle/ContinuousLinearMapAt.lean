/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Families of linear maps into the fibres, read in a trivialization

Let `L x : G →L[𝕜] V (f x)` be a family of linear maps from a finite-dimensional space `G` into the
fibres of a vector bundle `V` along a map `f : N → B` out of a manifold. This file shows that if
each vector `L x v` moves `C^n` in the total space, then the family, read in the trivialization of
`V` at `f x₀` through `Trivialization.continuousLinearMapAt`, is a `C^n` family of maps
`G →L[𝕜] F` into the model fibre; that the map `(x, y) ↦ L x y` from `N × G` to the total space
is then jointly `C^n`; and that a family of points of the fibres, or of maps, written relative to
a moving family of isomorphisms onto the fibres is `C^n` as well.

The first statement reads each `L x v` in the trivialization by Mathlib's
`contMDiffAt_totalSpace_iff` and `Trivialization.continuousLinearMapAt_apply_of_mem`, and passes
from vectors to operators on a finite-dimensional space by Tau Ceti's
`TauCeti.contMDiffAt_clm_apply`; it takes the same steps as Tau Ceti's
`ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt`, with a manifold as
source. The joint statement follows: in the trivialization, the fibre
coordinate of `L x y` is that family evaluated at `y`, which is `C^n` by Mathlib's
`ContMDiffAt.clm_apply`. For the last statement, the reading of a family of isomorphisms `A x` in
the trivialization stays invertible near `x₀`, so its inverse is `C^n` by Mathlib's
`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, and the trivialization cancels in
`(A x)⁻¹ (s x)`. The case of a family of maps `(A x)⁻¹ ∘ ψ x` out of a finite-dimensional space
follows, vector by vector, by `TauCeti.contMDiffAt_clm_apply`.

## Main results

* `Bundle.contMDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`: a family of linear maps from a
  finite-dimensional space into the fibres of a vector bundle along a map, each of whose vectors
  moves `C^n` in the bundle, is `C^n` when read in the trivialization at a point;
  `Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt` is its case of a normed space
  as source.
* `Bundle.contMDiffAt_totalSpace_mk_apply_of_contMDiffAt` and
  `Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff`: for such a family, `(x, y) ↦ L x y` is
  jointly `C^n` as a map into the total space.
* `Bundle.contDiffAt_continuousLinearEquiv_symm_apply_of_contMDiffAt`: for such a family made of
  isomorphisms `A x`, and a point `s x` of the fibres moving `C^n`, the coordinates
  `(A x)⁻¹ (s x)` are `C^n`; `Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt`
  is the same for a second family `ψ x` of maps, giving `(A x)⁻¹ ∘ ψ x`.
* `Bundle.contDiffAt_inverse_apply_of_contMDiffAt`: the same for maps `A x` into the fibres,
  invertible at `x₀`, with `(A x).inverse (s x)` in place of `(A x)⁻¹ (s x)`.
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
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {n : WithTop ℕ∞}

/-- **A family of linear maps into the fibres, read in a trivialization.** Let
`L x : G →L[𝕜] V (f x)` be linear maps from a finite-dimensional space into the fibres of a vector
bundle along a map `f : N → B` out of a manifold, such that each vector `L x v` moves `C^n` in the
total space at `x₀`. Then, read in the trivialization of the bundle at `f x₀`, the family
`x ↦ L x` is a `C^n` map `N → (G →L[𝕜] F)` at `x₀`. -/
theorem contMDiffAt_continuousLinearMapAt_comp_of_contMDiffAt {f : N → B}
    {L : ∀ x, G →L[𝕜] V (f x)} {x₀ : N}
    (hL : ∀ v, ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (L x v)) x₀) :
    ContMDiffAt IN 𝓘(𝕜, G →L[𝕜] F) n
      (fun x ↦ ((trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x)).comp (L x)) x₀ := by
  have hf : ∀ᶠ x in 𝓝 x₀, f x ∈ (trivializationAt F V (f x₀)).baseSet :=
    (contMDiffAt_totalSpace_iff.1 (hL 0)).1.continuousAt.eventually
      (FiberBundle.eventually_mem_baseSet_trivializationAt F V (f x₀))
  refine TauCeti.contMDiffAt_clm_apply.2 fun v ↦
    (contMDiffAt_totalSpace_iff.1 (hL v)).2.congr_of_eventuallyEq ?_
  filter_upwards [hf] with x hx
  exact (trivializationAt F V (f x₀)).continuousLinearMapAt_apply_of_mem 𝕜 hx (L x v)

/-- **A family of linear maps into the fibres, read in a trivialization**, over a normed space
`D`: the case `N = D` of `contMDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`, read with
`ContDiffAt`. -/
theorem contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt {f : D → B}
    {L : ∀ x, G →L[𝕜] V (f x)} {x₀ : D}
    (hL : ∀ v, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (L x v)) x₀) :
    ContDiffAt 𝕜 n
      (fun x ↦ ((trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x)).comp (L x)) x₀ :=
  contMDiffAt_iff_contDiffAt.1 (contMDiffAt_continuousLinearMapAt_comp_of_contMDiffAt hL)

/-- **Joint smoothness of a family of linear maps into the fibres.** Let
`L x : G →L[𝕜] V (f x)` be linear maps from a finite-dimensional space into the fibres of a vector
bundle along a map `f : N → B` out of a manifold, such that each vector `L x v` moves `C^n` in the
total space at `x₀`. Then `(x, y) ↦ L x y`, as a map `N × G → TotalSpace F V`, is `C^n` at
`(x₀, y₀)` for every `y₀ : G`. -/
theorem contMDiffAt_totalSpace_mk_apply_of_contMDiffAt {f : N → B}
    {L : ∀ x, G →L[𝕜] V (f x)} {x₀ : N}
    (hL : ∀ v, ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (L x v)) x₀) (y₀ : G) :
    ContMDiffAt (IN.prod 𝓘(𝕜, G)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : N × G ↦ TotalSpace.mk' F (f p.1) (L p.1 p.2)) (x₀, y₀) := by
  have hf : ContMDiffAt IN IB n f x₀ := (contMDiffAt_totalSpace_iff.1 (hL 0)).1
  have hb : ∀ᶠ p in 𝓝 (x₀, y₀), f p.1 ∈ (trivializationAt F V (f x₀)).baseSet :=
    (hf.continuousAt.comp continuousAt_fst).eventually
      (FiberBundle.eventually_mem_baseSet_trivializationAt F V (f x₀))
  refine contMDiffAt_totalSpace_iff.2 ⟨hf.comp (f := Prod.fst) (x₀, y₀) contMDiffAt_fst, ?_⟩
  refine (((contMDiffAt_continuousLinearMapAt_comp_of_contMDiffAt hL).comp (x₀, y₀)
    contMDiffAt_fst).clm_apply contMDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [hb] with p hp
  exact ((trivializationAt F V (f x₀)).continuousLinearMapAt_apply_of_mem 𝕜 hp (L p.1 p.2)).symm

/-- **Joint smoothness of a family of linear maps into the fibres.** Let
`L x : G →L[𝕜] V (f x)` be linear maps from a finite-dimensional space into the fibres of a vector
bundle along a map `f : N → B` out of a manifold, such that each vector `L x v` moves `C^n` in the
total space. Then `(x, y) ↦ L x y`, as a map `N × G → TotalSpace F V`, is `C^n`. -/
theorem contMDiff_totalSpace_mk_apply_of_contMDiff {f : N → B} {L : ∀ x, G →L[𝕜] V (f x)}
    (hL : ∀ v, ContMDiff IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (f x) (L x v))) :
    ContMDiff (IN.prod 𝓘(𝕜, G)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : N × G ↦ TotalSpace.mk' F (f p.1) (L p.1 p.2)) :=
  fun p ↦ contMDiffAt_totalSpace_mk_apply_of_contMDiffAt (fun v ↦ hL v p.1) p.2

/-- **A point of the fibres read through a moving family of maps onto them.** Let
`A x : G →L[𝕜] V (f x)` be linear maps from a finite-dimensional space into the fibres of a vector
bundle along a map `f : D → B`, with `A x₀` invertible, and `s x ∈ V (f x)`, such that each vector
`A x v`, and the point `s x`, move `C^n` in the total space at `x₀`. Then `(A x).inverse (s x) ∈ G`
is `C^n` at `x₀`. -/
theorem contDiffAt_inverse_apply_of_contMDiffAt {f : D → B}
    {A : ∀ x, G →L[𝕜] V (f x)} {s : ∀ x, V (f x)} {x₀ : D} (hA₀ : (A x₀).IsInvertible)
    (hA : ∀ v, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (A x v)) x₀)
    (hs : ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (f x) (s x)) x₀) :
    ContDiffAt 𝕜 n (fun x ↦ (A x).inverse (s x)) x₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (f x₀)
  have hf : ∀ᶠ x in 𝓝 x₀, f x ∈ e.baseSet :=
    (contMDiffAt_totalSpace_iff.1 hs).1.continuousAt.eventually
      (FiberBundle.eventually_mem_baseSet_trivializationAt F V (f x₀))
  have hinv := (e.isInvertible_continuousLinearMapAt_comp_iff
    (mem_baseSet_trivializationAt F V (f x₀)) (A := A x₀)).2 hA₀
  refine ((hinv.contDiffAt_map_inverse.comp x₀
    (contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt hA)).clm_apply
    (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_totalSpace_iff.1 hs).2)).congr_of_eventuallyEq ?_
  filter_upwards [hf] with x hx
  rw [Function.comp_apply, ← e.continuousLinearMapAt_apply_of_mem 𝕜 hx (s x)]
  exact (e.inverse_continuousLinearMapAt_comp_apply' hx (A x) (s x)).symm

/-- **A point of the fibres read in a moving frame of a vector bundle.** Let
`A x : G ≃ V (f x)` be isomorphisms from a finite-dimensional space onto the fibres of a vector
bundle along a map `f : D → B`, and `s x ∈ V (f x)`, such that each vector `A x v`, and the point
`s x`, move `C^n` in the total space at `x₀`. Then the coordinates `(A x)⁻¹ (s x) ∈ G` are `C^n`
at `x₀`. -/
theorem contDiffAt_continuousLinearEquiv_symm_apply_of_contMDiffAt {f : D → B}
    {A : ∀ x, G ≃L[𝕜] V (f x)} {s : ∀ x, V (f x)} {x₀ : D}
    (hA : ∀ v, ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (f x) (A x v)) x₀)
    (hs : ContMDiffAt 𝓘(𝕜, D) (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (f x) (s x)) x₀) :
    ContDiffAt 𝕜 n (fun x ↦ (A x).symm (s x)) x₀ := by
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe] using
    contDiffAt_inverse_apply_of_contMDiffAt (A := fun x ↦ (A x : G →L[𝕜] V (f x)))
      ContinuousLinearMap.isInvertible_equiv hA hs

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
  exact contMDiffAt_iff_contDiffAt.1 (TauCeti.contMDiffAt_clm_apply.2 fun w ↦
    contMDiffAt_iff_contDiffAt.2
      (contDiffAt_continuousLinearEquiv_symm_apply_of_contMDiffAt hA (hψ w)))

end Bundle

end
