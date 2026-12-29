/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Aeval

/-!
# Generalized eigenspaces at the roots of a polynomial

Let `g` be an endomorphism of a module over an algebraically closed field `K`. This file shows that
the kernel of `P(g)`, for a nonzero polynomial `P`, lies in the sum of the maximal generalized
eigenspaces of `g` at the roots of `P`, with no finiteness assumption on the module. Hence a vector
lies in the sum of the maximal generalized eigenspaces at the points of a set `S` exactly when it
is killed by `P(g)` for some nonzero `P` whose roots all lie in `S`.

## Main results

* `Module.End.ker_aeval_le_biSup_maxGenEigenspace`: the kernel of `P(g)` lies in the sum of the
  maximal generalized eigenspaces of `g` at the roots of `P`. Its proof adapts one half of Tau
  Ceti's `Module.End.ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace`, which is about a factor of
  the characteristic polynomial in finite dimension, to any nonzero polynomial on any module.
* `Module.End.mem_biSup_maxGenEigenspace_iff`: membership in the sum of the maximal generalized
  eigenspaces at the points of `S`, through a single polynomial with roots in `S`.
-/

public section

open Polynomial

namespace Module.End

variable {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]

/-- Over an algebraically closed field, the kernel of `P(g)` for a nonzero polynomial `P` lies in
the sum of the maximal generalized eigenspaces of `g` at the roots of `P`. -/
theorem ker_aeval_le_biSup_maxGenEigenspace (g : End K W) {P : K[X]} (hP : P ≠ 0) :
    LinearMap.ker (aeval g P) ≤ ⨆ (z) (_ : P.IsRoot z), g.maxGenEigenspace z := by
  classical
  have hP' : P = C P.leadingCoeff *
      ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
    rw [← prod_multiset_root_eq_finset_root,
      C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree]
  have hker : LinearMap.ker (aeval g P) = LinearMap.ker
      (aeval g (∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a)) := by
    have h := congrArg (fun Q ↦ LinearMap.ker (aeval g Q)) hP'
    simp only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    rw [h]
    exact LinearMap.ker_smul _ _ (leadingCoeff_ne_zero.2 hP)
  rw [hker, ← iSup_ker_aeval_eq_ker_aeval_prod]
  · refine iSup₂_le fun a ha ↦ ?_
    refine le_trans ?_ (le_iSup₂_of_le a ((mem_roots hP).1 (Multiset.mem_toFinset.1 ha)) le_rfl)
    rw [← genEigenspace_nat_eq_ker_aeval]
    exact (g.genEigenspace a).mono le_top
  · exact fun a _ b _ hab ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow

/-- Over an algebraically closed field, a vector lies in the sum of the maximal generalized
eigenspaces of `g` at the points of `S` if and only if it is killed by `P(g)` for a nonzero
polynomial `P` whose roots all lie in `S`. -/
theorem mem_biSup_maxGenEigenspace_iff (g : End K W) {S : Set K} {v : W} :
    v ∈ ⨆ z ∈ S, g.maxGenEigenspace z ↔
      ∃ P : K[X], P ≠ 0 ∧ (∀ z, P.IsRoot z → z ∈ S) ∧ aeval g P v = 0 := by
  constructor
  · intro hv
    rw [iSup_subtype'] at hv
    induction hv using Submodule.iSup_induction' with
    | mem z v hv =>
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hv
      refine ⟨(X - C z.val) ^ k, pow_ne_zero _ (X_sub_C_ne_zero _), fun w hw ↦ ?_, ?_⟩
      · rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C] at hw
        exact sub_eq_zero.1 (pow_eq_zero_iff'.1 hw).1 ▸ z.property
      · simpa [Algebra.algebraMap_eq_smul_one] using hk
    | zero => exact ⟨1, one_ne_zero, by simp, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨P, hP0, hPS, hPv⟩ := hv
      obtain ⟨Q, hQ0, hQS, hQw⟩ := hw
      exact ⟨P * Q, mul_ne_zero hP0 hQ0, fun z hz ↦ (root_mul.1 hz).elim (hPS z) (hQS z),
        sup_ker_aeval_le_ker_aeval_mul (Submodule.add_mem_sup hPv hQw)⟩
  · rintro ⟨P, hP0, hPS, hPv⟩
    exact (iSup₂_mono' fun z hz ↦ ⟨z, hPS z hz, le_rfl⟩ :
      _ ≤ ⨆ z ∈ S, g.maxGenEigenspace z) (ker_aeval_le_biSup_maxGenEigenspace g hP0 hPv)

end Module.End
