/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Frames along a solution, read through the linearized flow

Let `X` be a jointly `C^n` time-dependent vector field on a boundaryless manifold `M` modelled on a
finite-dimensional real space `E`, and `γ` a solution defined for all time, with linearized flow
`Φ(t) = dφ_{0,t}(γ 0) : T_(γ 0) M ≃ T_(γ t) M` (Tau Ceti's `TauCeti.linearizedFlowAlong`). A
frame along `γ` is a family `ψ t : F → T_(γ t) M`, and it is written relative to the linearized
flow as `ψ t = Φ(t) ∘ Ψ t` with `Ψ t = Φ(t)⁻¹ ∘ ψ t : F → T_(γ 0) M = E`. This file shows that `Ψ`
is a `C^m` family of linear maps into the fixed space `E` as soon as `m + 1 ≤ n` and each vector
`ψ t v` moves `C^m` in the tangent bundle (`TauCeti.contDiff_linearizedFlowAlong_symm_comp`). This
is the form in which Tau Ceti's `SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp` takes a
frame along a periodic orbit.

The proof is local in `t` and holds for any vector bundle. Read in the trivialization at `f x₀`,
each vector of a family of linear maps into the fibres along a map `f` that moves `C^n` in the
total space is a `C^n` map into the model fibre (Tau Ceti's
`ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt`), so when the source is
finite-dimensional the family is a `C^n` family of maps into the model fibre (Mathlib's
`contDiffWithinAt_clm_apply`; `Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`). For
a family of isomorphisms `A x` this reading stays invertible near `x₀`, and its inverse is `C^n`
by Mathlib's `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, so `(A x)⁻¹ ∘ ψ x` is
`C^n` (`Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt`). Each vector `Φ(t) v`
moves `C^m` in the tangent bundle by Tau Ceti's
`TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf`, which gives the theorem.

## Main results

* `Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`: a family of linear maps from a
  finite-dimensional space into the fibres of a vector bundle along a map, each of whose vectors
  moves `C^n` in the bundle, is `C^n` when read in the trivialization at a point.
* `Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt`: for two such families, the
  first made of isomorphisms `A x`, the family `(A x)⁻¹ ∘ ψ x` is `C^n`.
* `TauCeti.contDiff_linearizedFlowAlong_symm_comp`: a frame along a solution, smooth into the
  tangent bundle, is smooth into the fibre at the start of the solution once composed with the
  inverse of the linearized flow.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (frames along a periodic
  orbit, written relative to its linearized flow).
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

end Bundle

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {γ : ℝ → M} (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A frame along a solution, read through the linearized flow.** Let `X` be a jointly `C^n`
time-dependent vector field on a boundaryless manifold modelled on a finite-dimensional space `E`,
`γ` a solution defined for all time, and `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` its linearized flow. Let
`ψ t : F →L[ℝ] E` be linear maps from a finite-dimensional space, such that for each `v` the
tangent vector `ψ t v` at `γ t` moves `C^m` in the tangent bundle, where `m + 1 ≤ n`. Then
`t ↦ Φ(t)⁻¹ ∘ ψ t`, a family of maps `F →L[ℝ] E` into the tangent space at `γ 0`, is `C^m`. -/
theorem contDiff_linearizedFlowAlong_symm_comp {m n : ℕ∞} (hmn : m + 1 ≤ n) [IsManifold I n M]
    (hXn : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent m fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)) :
    ContDiff (F := F →L[ℝ] E) ℝ m fun t ↦
      (linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap.comp (ψ t) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ ↦ ?_
  -- Each vector `Φ(t) v` moves `C^m` in the tangent bundle.
  have hΦ (v : TangentSpace I (γ 0)) : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) m
      (fun t ↦ TotalSpace.mk' E (γ t) (linearizedFlowAlong hX hγ t v)) t₀ := by
    have h := contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf hmn hXn v
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 t₀)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    -- The flow carries `γ 0` to `γ t`, so the two tangent vectors have the same base point.
    rw [linearizedFlowAlong_apply, timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 t]
  -- The tangent spaces of `M` are `E` by definition, so `Φ(t)` is an isomorphism from `E`.
  exact contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt (G := E) (F := E) (IB := I)
    (V := TangentSpace I) (f := γ) (A := fun t ↦ linearizedFlowAlong hX hγ t) hΦ
    fun w ↦ (hψ w).contMDiffAt

end TauCeti

end
