/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.LinearAlgebra.Matrix.UpperEntries

/-!
# Upper-triangular entries as continuous linear maps

Tau Ceti's `Matrix.upperEntries`, which reads the entries of a square matrix on and above the
diagonal, and `Matrix.ofUpperEntries`, which builds the symmetric matrix with prescribed such
entries, are linear and continuous. This file bundles them as continuous linear maps over any
semiring `S` acting on the entries.

## Main definitions

* `Matrix.upperEntriesCLM S`: `Matrix.upperEntries` as a continuous `S`-linear map, the product
  of the entry maps `Matrix.entryContinuousLinearMap`.
* `Matrix.ofUpperEntriesCLM S`: `Matrix.ofUpperEntries` as a continuous `S`-linear map.

## Main results

* `Matrix.ofUpperEntries_add`, `Matrix.ofUpperEntries_smul`: `Matrix.ofUpperEntries` is linear.
* `Matrix.upperEntriesCLM_comp_ofUpperEntriesCLM`: reading off the upper-triangular entries of
  the symmetric matrix they determine gives them back.
-/

public section

open TauCeti

namespace Matrix

/-- `Matrix.ofUpperEntries` is additive. -/
@[simp]
theorem ofUpperEntries_add {R : Type*} [Add R] {p : ℕ} (u v : upperTriangle p → R) :
    ofUpperEntries (u + v) = ofUpperEntries u + ofUpperEntries v := by
  ext i j
  rcases le_total i j with h | h <;>
    simp [ofUpperEntries_apply_of_le, ofUpperEntries_apply_of_ge, h]

/-- `Matrix.ofUpperEntries` commutes with scalar multiplication. -/
@[simp]
theorem ofUpperEntries_smul {S R : Type*} [SMul S R] {p : ℕ} (c : S)
    (u : upperTriangle p → R) :
    ofUpperEntries (c • u) = c • ofUpperEntries u := by
  ext i j
  rcases le_total i j with h | h <;>
    simp [ofUpperEntries_apply_of_le, ofUpperEntries_apply_of_ge, h]

variable (S : Type*) {R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
  [TopologicalSpace R] {p : ℕ}

/-- The entries on and above the diagonal of a `p × p` matrix (`Matrix.upperEntries`), as a
continuous linear map. -/
noncomputable def upperEntriesCLM : Matrix (Fin p) (Fin p) R →L[S] (upperTriangle p → R) :=
  ContinuousLinearMap.pi fun ij ↦ entryContinuousLinearMap S R ij.val.1 ij.val.2

@[simp]
theorem coe_upperEntriesCLM :
    ⇑(upperEntriesCLM S : Matrix (Fin p) (Fin p) R →L[S] (upperTriangle p → R)) = upperEntries :=
  (rfl)

/-- The symmetric `p × p` matrix with prescribed entries on and above the diagonal
(`Matrix.ofUpperEntries`), as a continuous linear map. -/
noncomputable def ofUpperEntriesCLM : (upperTriangle p → R) →L[S] Matrix (Fin p) (Fin p) R where
  toFun := ofUpperEntries
  map_add' := ofUpperEntries_add
  map_smul' := ofUpperEntries_smul
  cont := continuous_ofUpperEntries

@[simp]
theorem coe_ofUpperEntriesCLM :
    ⇑(ofUpperEntriesCLM S : (upperTriangle p → R) →L[S] Matrix (Fin p) (Fin p) R) =
      ofUpperEntries :=
  (rfl)

/-- Reading off the upper-triangular entries of the symmetric matrix that they determine gives
them back. -/
@[simp]
theorem upperEntriesCLM_comp_ofUpperEntriesCLM :
    upperEntriesCLM S ∘L ofUpperEntriesCLM S =
      ContinuousLinearMap.id S (upperTriangle p → R) :=
  ContinuousLinearMap.ext fun u ↦ by simp

end Matrix

end
