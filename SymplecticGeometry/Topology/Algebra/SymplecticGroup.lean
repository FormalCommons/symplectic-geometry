/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Reindex
public import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of reindexing the symplectic group, and σ-compactness

Reindexing a symplectic matrix along an equivalence of index types
(`TauCeti.GLSymplectic.reindex`) permutes its entries, so it is continuous for the topology of
`TauCeti.GLSymplectic ι R` as a subgroup of the units of the matrix ring: it is the restriction
of Tau Ceti's continuous reindexing `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv` of
invertible matrices along `e ⊕ e`. This complements Tau Ceti's file of the same name,
which proves the continuity of the direct sum `TauCeti.GLSymplectic.sum`. Since the inverse of
reindexing along `e` is reindexing along `e.symm`, reindexing is an isomorphism of topological
groups.

Over a σ-compact ring the symplectic group is σ-compact, as a closed subgroup of the σ-compact
group of invertible matrices.

## Main definitions and results

* `TauCeti.GLSymplectic.continuous_reindex`: reindexing is continuous.
* `TauCeti.GLSymplectic.reindexContinuousMulEquiv`: reindexing as an isomorphism
  `GLSymplectic ι R ≃ₜ* GLSymplectic κ R` of topological groups, with
  `reindexContinuousMulEquiv_apply` and `symm_reindexContinuousMulEquiv`.
* The `SigmaCompactSpace (TauCeti.GLSymplectic ι R)` instance.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.2.
-/

public section

open Matrix

namespace TauCeti.GLSymplectic

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
  [TopologicalSpace R]

/-- Reindexing a symplectic matrix along an equivalence of index types is continuous. -/
@[continuity, fun_prop]
theorem continuous_reindex (e : ι ≃ κ) : Continuous (reindex R e) :=
  -- On `GL`, reindexing along `e ⊕ e` is Tau Ceti's continuous reindexing of invertible
  -- matrices.
  continuous_induced_rng.2 <|
    ((GeneralLinearGroup.reindexContinuousMulEquiv R (e.sumCongr e)).continuous.comp
      continuous_subtypeVal).congr fun A ↦
      (GeneralLinearGroup.reindexContinuousMulEquiv_apply _ A.val).trans (coe_reindex e A).symm

variable (R) in
/-- Reindexing symplectic matrices along an equivalence `e : ι ≃ κ` of index types, as an
isomorphism of topological groups `GLSymplectic ι R ≃ₜ* GLSymplectic κ R`. Its inverse is
reindexing along `e.symm`. -/
def reindexContinuousMulEquiv (e : ι ≃ κ) : GLSymplectic ι R ≃ₜ* GLSymplectic κ R where
  toMulEquiv := reindex R e
  continuous_toFun := continuous_reindex e
  continuous_invFun := by
    rw [MulEquiv.invFun_eq_symm, symm_reindex]
    exact continuous_reindex e.symm

@[simp]
theorem reindexContinuousMulEquiv_apply (e : ι ≃ κ) (A : GLSymplectic ι R) :
    reindexContinuousMulEquiv R e A = reindex R e A :=
  (rfl)

@[simp]
theorem symm_reindexContinuousMulEquiv (e : ι ≃ κ) :
    (reindexContinuousMulEquiv R e).symm = reindexContinuousMulEquiv R e.symm :=
  ContinuousMulEquiv.ext fun A ↦ DFunLike.congr_fun (symm_reindex (R := R) e) A

/-- The symplectic group over a σ-compact `T₁` topological ring is σ-compact: it is a closed
subgroup (`TauCeti.isClosed_GLSymplectic`) of the σ-compact group of invertible matrices. -/
instance [IsTopologicalRing R] [T1Space R] [SigmaCompactSpace R] :
    SigmaCompactSpace (GLSymplectic ι R) :=
  (isClosed_GLSymplectic ι R).sigmaCompactSpace

end TauCeti.GLSymplectic

end
