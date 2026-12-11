/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Stratum
public import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Basic
import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Transverse
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.OrthogonalPath
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Quotient
import Mathlib.Analysis.Convex.PathConnected

/-!
# The strata of the Lagrangian Grassmannian are path connected

In the Lagrangian Grassmannian `ℒ ι` of the standard model `(StdSpace ι, ω₀)`, with the topology
of orthogonal projections, a Lagrangian `V` cuts out the strata
`Σ_k(V) = {Λ | dim (Λ ∩ V) = k}` of [RobbinSalamon1993], §4. This file proves that `Σ_k(V)` is
path connected, and nonempty, exactly when `k ≤ n = Fintype.card ι`, which is the
connectedness of the strata used in [RobbinSalamon1993], §4 (Theorem 4.2 and Corollary 4.4).
The smooth structure of the strata is not treated here.

A first step: for each finite set `s` of indices, the Lagrangians `Λ` with
`Λ ∩ {y = 0} = E s = span {eᵢ | i ∈ s}` form a path-connected set, which lies in
`Σ_k({y = 0})` for `k` the size of `s`.

## Main results

* `SymplecticGeometry.LagrangianGrassmannian.continuous_graphYOn`: the Lagrangian
  `graphYOn s S` depends continuously on the symmetric matrix `S`.
* `SymplecticGeometry.LagrangianGrassmannian.isPathConnected_setOf_inf_horizontal_eq`: the
  Lagrangians that meet `{y = 0}` in `StdSpace.horizontalOn s` form a nonempty path-connected
  set.
* `SymplecticGeometry.LagrangianGrassmannian.isPathConnected_setOf_finrank_inf_eq_iff`: the
  stratum `Σ_k(V)` is path connected (so nonempty) iff `k ≤ Fintype.card ι`.

The first set is the image of the vector space of symmetric matrices under
`S ↦ graphYOn s S` (`LagrangianGrassmannian.range_graphYOn`), which is continuous since it is
the Lagrangian spanned by a frame that depends continuously on `S`
(`LagrangianGrassmannian.continuous_ofFrame`). For `V = {y = 0}`, a path of orthogonal matrices
joins every point of `Σ_k(V)`, inside the stratum, to a Lagrangian meeting `{y = 0}` in some
`E s` (`LagrangianGrassmannian.exists_joinedIn_inf_horizontal_eq_span`). A general `V` is
`U • {y = 0}` for a unitary `U` (`LagrangianGrassmannian.unitaryFrame_surjective`), and
`Λ ↦ U • Λ` carries `Σ_k({y = 0})` onto `Σ_k(V)`
(`LagrangianGrassmannian.finrank_inf_unitaryFrame`).

## References

* [J. Robbin, D. Salamon, *The Maslov index for paths*][RobbinSalamon1993], §4.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace

variable {ι : Type*} [Fintype ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

/-- The Lagrangian `graphYOn s S` depends continuously on the symmetric matrix `S`. -/
@[continuity, fun_prop]
theorem continuous_graphYOn (s : Finset ι) :
    Continuous (graphYOn s : selfAdjoint (Matrix ι ι ℝ) → ℒ ι) := by
  classical
  rw [show (graphYOn s : selfAdjoint (Matrix ι ι ℝ) → ℒ ι) = _ from funext (graphYOn_eq_ofFrame s)]
  refine continuous_ofFrame ?_ continuous_const _
  simp only [graphYOnFrameX_def]
  exact continuous_const.add ((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul
    continuous_const)

/-- **Lagrangians with a fixed intersection with `{y = 0}`.** For every finite set `s` of indices,
the Lagrangian subspaces `Λ` with `Λ ∩ {y = 0} = span {eᵢ | i ∈ s}` form a nonempty
path-connected subset of the Lagrangian Grassmannian. -/
theorem isPathConnected_setOf_inf_horizontal_eq (s : Finset ι) :
    IsPathConnected
      {Λ : ℒ ι | (Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι = horizontalOn s} := by
  have : PathConnectedSpace (selfAdjoint (Matrix ι ι ℝ)) := isPathConnected_iff_pathConnectedSpace.1
    (selfAdjoint.submodule ℝ (Matrix ι ι ℝ)).isPathConnected
  rw [← range_graphYOn]
  exact isPathConnected_range (continuous_graphYOn s)

/-- A Lagrangian meets `{y = 0}` in dimension at most `n`. -/
theorem finrank_inf_horizontal_le (Λ : ℒ ι) :
    Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) ≤ Fintype.card ι :=
  calc Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι)
      _ ≤ Module.finrank ℝ (horizontal ι : Submodule ℝ (StdSpace ι)) :=
        Submodule.finrank_mono inf_le_right
      _ = Fintype.card ι := by
        rw [coe_horizontal, ← horizontalOn_univ, finrank_horizontalOn, Finset.card_univ]

/-- For `k ≤ n`, the stratum `Σ_k({y = 0})` of the Lagrangians meeting `{y = 0}` in dimension `k`
is path connected. -/
theorem isPathConnected_setOf_finrank_inf_horizontal_eq {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsPathConnected
      {Λ : ℒ ι | Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) = k} := by
  classical
  obtain ⟨s, -, rfl⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using hk)
  have hsub : {Λ : ℒ ι | (Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι = horizontalOn s} ⊆
      {Λ : ℒ ι | Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) = s.card} :=
    fun Λ hΛ ↦ by simp only [Set.mem_ofPred_eq] at hΛ ⊢; rw [hΛ, finrank_horizontalOn]
  obtain ⟨Λ₀, hΛ₀, hjoin⟩ := isPathConnected_setOf_inf_horizontal_eq s
  refine ⟨Λ₀, hsub hΛ₀, fun {Λ} hΛ ↦ ?_⟩
  obtain ⟨Λ', hΛΛ', hΛ'⟩ := exists_joinedIn_inf_horizontal_eq_span Λ hΛ
  have hΛ's : (Λ' : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι = horizontalOn s := by
    simp only [hΛ', horizontalOn_eq_span, ofX_single]
  exact ((hjoin hΛ's).mono hsub).trans hΛΛ'.symm

/-- **The strata of the Lagrangian Grassmannian are path connected.** For a Lagrangian `V`, the
stratum `Σ_k(V) = {Λ | dim (Λ ∩ V) = k}` is path connected, and in particular nonempty, if and
only if `k ≤ n`; for `k > n` it is empty. This is the connectedness of the strata in
[RobbinSalamon1993], §4; it says nothing of their smooth structure. -/
theorem isPathConnected_setOf_finrank_inf_eq_iff (V : ℒ ι) {k : ℕ} :
    IsPathConnected {Λ : ℒ ι |
        Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ (V : Submodule ℝ (StdSpace ι))) = k} ↔
      k ≤ Fintype.card ι := by
  classical
  obtain ⟨U, rfl⟩ := unitaryFrame_surjective V
  have hset : {Λ : ℒ ι | Module.finrank ℝ
        ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ (unitaryFrame U : Submodule ℝ (StdSpace ι))) = k} =
      (U • ·) '' {Λ : ℒ ι |
        Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) = k} := by
    ext Λ
    simp only [Set.mem_ofPred_eq, finrank_inf_unitaryFrame, Set.mem_image]
    exact ⟨fun h ↦ ⟨U⁻¹ • Λ, h, smul_inv_smul U Λ⟩, by rintro ⟨Λ, h, rfl⟩; rwa [inv_smul_smul]⟩
  rw [hset]
  refine ⟨fun ⟨_, ⟨Λ, hΛ, _⟩, _⟩ ↦ hΛ ▸ finrank_inf_horizontal_le Λ, fun hk ↦
    (isPathConnected_setOf_finrank_inf_horizontal_eq hk).image (continuous_const_smul U)⟩

end LagrangianGrassmannian

end SymplecticGeometry

end
