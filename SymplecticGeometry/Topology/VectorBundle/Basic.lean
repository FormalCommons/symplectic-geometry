/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Linear trivializations, scaling in the fibre and the zero section

Facts about the linear trivializations and the zero section of a vector bundle, complementing
Mathlib's `Mathlib/Topology/VectorBundle/Basic.lean` and Tau Ceti's
`TauCeti/Topology/VectorBundle/Trivialization.lean`.

## Main results

* `Bundle.Trivialization.symm_smul_snd`: for a linear trivialization `e` and a point `y` over its
  base set, `e.symm y.proj (c • (e y).2) = c • y.snd`.
* `Bundle.Trivialization.isLinear_restrOpen`: the restriction of a linear trivialization to an
  open set (Mathlib's `Bundle.Trivialization.restrOpen`) is linear.
* `Bundle.Trivialization.coordChangeL_continuousLinearMapAt`: over a point of the base sets of
  two linear trivializations `e` and `e'`, the coordinate change from `e` to `e'` sends the
  `e`-coordinate of a vector to its `e'`-coordinate.
* `Bundle.Trivialization.inverse_symmL`: for a linear trivialization `e` and a point `b` of its
  base set, the inverse of `e⁻¹_b : F → E b` is `e_b`.
* `Bundle.zeroSection_def`: Mathlib's zero section `Bundle.zeroSection F E` sends `x` to
  `⟨x, 0⟩`, which Mathlib's `zeroSection_proj` and `zeroSection_snd` state only componentwise.
-/

public section

namespace Bundle

/-- The zero section of a bundle sends a point `x` of the base to the zero of the fibre over `x`,
as a point of the total space. -/
theorem zeroSection_def {B : Type*} (F : Type*) (E : B → Type*) [∀ x, Zero (E x)] (x : B) :
    zeroSection F E x = ⟨x, 0⟩ :=
  (rfl)

end Bundle

namespace Bundle.Trivialization

section Semiring

variable {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F] [TopologicalSpace B]
  [AddCommMonoid F] [Module R F] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- For a linear trivialization `e` and a point `y` over its base set, the point of the fibre of
`y` with fibre coordinate `c` times that of `y` is `c • y`. -/
theorem symm_smul_snd (e : Trivialization F (π F E)) [e.IsLinear R] {y : TotalSpace F E}
    (hy : y.proj ∈ e.baseSet) (c : R) : e.symm y.proj (c • (e y).2) = c • y.snd := by
  rw [e.symm_apply_smul hy, e.symm_proj_apply y hy]

/-- The restriction of an `R`-linear trivialization to an open set is `R`-linear. -/
instance isLinear_restrOpen (e : Trivialization F (π F E)) [e.IsLinear R] (s : Set B)
    (hs : IsOpen s) : (e.restrOpen s hs).IsLinear R where
  linear _ hb := e.linear R hb.1

end Semiring

section Normed

variable {R B F : Type*} {E : B → Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
  [NormedSpace R F] [TopologicalSpace B] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- For a linear trivialization `e` and a point `b` of its base set, the inverse of the map
`e⁻¹_b : F → E b` is `e_b : E b → F`. -/
theorem inverse_symmL (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) : (e.symmL R b).inverse = e.continuousLinearMapAt R b := by
  rw [← e.symm_continuousLinearEquivAt_eq' hb, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.symm_symm, e.coe_continuousLinearEquivAt_eq' hb]

/-- Over a point `b` of the base sets of two linear trivializations `e` and `e'`, the coordinate
change from `e` to `e'` sends the `e`-coordinate `e_b v` of a vector `v` of the fibre to its
`e'`-coordinate `e'_b v`. -/
theorem coordChangeL_continuousLinearMapAt (e e' : Trivialization F (π F E)) [e.IsLinear R]
    [e'.IsLinear R] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) (v : E b) :
    e.coordChangeL R e' b (e.continuousLinearMapAt R b v) = e'.continuousLinearMapAt R b v := by
  rw [e.coordChangeL_apply e' hb, e.continuousLinearMapAt_apply_of_mem R hb.1,
    e.symm_apply_apply_mk hb.1, e'.continuousLinearMapAt_apply_of_mem R hb.2]

end Normed

end Bundle.Trivialization

end
