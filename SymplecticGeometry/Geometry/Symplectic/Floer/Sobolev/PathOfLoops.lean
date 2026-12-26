/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary

/-!
# The coefficient field of the weighted trivial cylinder

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Sobolev/PathOfLoops.lean`, copied at commit
`9417c6f053b8881b189573ee368b2d9a9610d05a`, the commit the library is on. It holds one
declaration of that file, `TauCeti.Floer.stationaryJetCoeff_sub_smul_fst_apply`, which Tau Ceti
keeps `private`: shifting the stationary field `∂s + i (∂t - S_t)` by `-λ(s)` on values gives
the field of the path of loops `S - λ(s) i`.

Changes to Tau Ceti's code: the declaration is public here, where Tau Ceti has it `private`; of
the file's `variable` lines only those that it uses are kept, and the binders `{cbot ctop : ℝ}`,
which it does not use, are dropped from the last of them; the local notation and local instance
that it does not use are left out; the file-level `open MeasureTheory Set Filter
TopologicalSpace`, `open TauCeti.StripSobolev (stripMeasure)` and
`open scoped ENNReal InnerProductSpace Topology` are left out, and `open Complex CylinderSobolev`
in the namespace `TauCeti.Floer` is shortened to `open Complex`, since the declaration needs none
of the rest.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the
  operator `d/ds + A(s)` on paths of loops, and its index as a Conley–Zehnder difference.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {lam : ℝ → ℝ}

/-- The coefficient field of the weighted trivial cylinder `∂s + i (∂t - S_t) - λ(s)` is that of
`∂s + i (∂t - S'(s, t))` for the path of loops `S'(s) = S - λ(s) i`. -/
theorem stationaryJetCoeff_sub_smul_fst_apply (z : ℝ × ℝ) (v : F × F × F) :
    (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)) v =
      v.2.1 + I • (v.2.2 - (S - lam z.1 • ContinuousMap.const (AddCircle (1 : ℝ))
        (I • ContinuousLinearMap.id ℝ F)) (z.2 : AddCircle (1 : ℝ)) v.1) := by
  simp only [sub_apply, stationaryJetCoeff_apply,
    AlmostComplexStructure.ofComplexModule_apply,
    ContinuousMap.const_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', smul_sub]
  rw [smul_comm I (lam z.1) (I • v.1), smul_smul, I_mul_I, neg_one_smul, smul_neg]
  abel

end TauCeti.Floer
