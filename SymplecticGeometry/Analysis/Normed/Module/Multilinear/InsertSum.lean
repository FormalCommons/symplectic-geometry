/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.Analysis.Normed.Operator.Trilinear

/-!
# Inserting an endomorphism in each slot of a multilinear map

For a continuous multilinear map `T` of vectors of `E` indexed by a finite type `ι` and an
endomorphism `g` of `E`, the sum `∑ i, T(u₁, …, g uᵢ, …)` over the slots is continuous and
bilinear in `(g, T)`. This is the action of `g` on multilinear maps as a derivation, and it is
how a connection on `E` acts on the multilinear maps of `E` that iterated covariant derivatives
take values in.

## Main definitions

* `ContinuousMultilinearMap.insertSum 𝕜 E F ι`: the continuous bilinear map
  `(g, T) ↦ (u ↦ ∑ i, T (Function.update u i (g (u i))))`.

## Main results

* `ContinuousMultilinearMap.insertSum_apply`: its value.
* `ContinuousMultilinearMap.insertSum_apply_eq_fderivCompContinuousLinearMap`: it is Mathlib's
  `ContinuousMultilinearMap.fderivCompContinuousLinearMap` at the identity, the derivative of
  `g ↦ T ∘ (g, …, g)` at `g = id`.
* `ContinuousMultilinearMap.norm_insertSum_le`: its norm is at most the cardinality of `ι`.

Instance search does not find the operator norm on the space of continuous bilinear maps that
`insertSum` lies in, so its norm bound is stated with Tau Ceti's shortcuts
`TauCeti.instNormedAddCommGroupBilinOp` and `TauCeti.instNormedSpaceBilinOp` as local instances.
Files that use the bound switch them on with `attribute [local instance]`.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

attribute [local instance] TauCeti.instNormedAddCommGroupBilinOp TauCeti.instNormedSpaceBilinOp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (𝕜 E F ι) in
/-- The continuous bilinear map `(g, T) ↦ (u ↦ ∑ i, T(u₁, …, g uᵢ, …))`, which inserts an
endomorphism of `E` in each slot of a continuous multilinear map in turn and sums. -/
def insertSum :
    (E →L[𝕜] E) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F :=
  ∑ i : ι, (compContinuousLinearMapContinuousMultilinear 𝕜
    (fun _ : ι ↦ E) (fun _ : ι ↦ E) F).toContinuousLinearMap (fun _ ↦ .id 𝕜 E) i

@[simp]
theorem insertSum_apply (g : E →L[𝕜] E) (T : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F)
    (u : ι → E) :
    insertSum 𝕜 E F ι g T u = ∑ i, T (Function.update u i (g (u i))) := by
  simp only [insertSum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [toContinuousLinearMap_apply,
    compContinuousLinearMapContinuousMultilinear_apply_apply, compContinuousLinearMap_apply]
  congr 1
  funext k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

/-- `insertSum` is the derivative `fderivCompContinuousLinearMap` of `g ↦ T ∘ (g, …, g)` at the
identity. -/
theorem insertSum_apply_eq_fderivCompContinuousLinearMap (g : E →L[𝕜] E)
    (T : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    insertSum 𝕜 E F ι g T = T.fderivCompContinuousLinearMap (fun _ ↦ .id 𝕜 E) (fun _ ↦ g) := by
  ext u
  simp only [insertSum_apply, fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg T (funext fun k ↦ ?_)
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

/-- `insertSum` has norm at most the number of slots. -/
theorem norm_insertSum_le : ‖insertSum 𝕜 E F ι‖ ≤ Fintype.card ι := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (Nat.cast_nonneg _) fun g T ↦ ?_
  refine opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [insertSum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖T (Function.update u i (g (u i)))‖
      ≤ ∑ _i : ι, ‖T‖ * (‖g‖ * ∏ k, ‖u k‖) := by
        refine Finset.sum_le_sum fun i _ ↦ (T.le_opNorm _).trans ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)],
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        calc ‖T‖ * (‖g (u i)‖ * ∏ k ∈ Finset.univ.erase i, ‖u k‖)
            ≤ ‖T‖ * ((‖g‖ * ‖u i‖) * ∏ k ∈ Finset.univ.erase i, ‖u k‖) := by
              gcongr
              exact g.le_opNorm (u i)
          _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end ContinuousMultilinearMap

end
