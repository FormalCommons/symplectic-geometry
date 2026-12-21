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
* `Bundle.Trivialization.inverse_symmL`: for a linear trivialization `e` and a point `b` of its
  base set, the inverse of `e⁻¹_b : F → E b` is `e_b`.
* `Bundle.Trivialization.symmL_comp_continuousLinearMapAt`: for a linear trivialization `e` and a
  point `b` of its base set, `e⁻¹_b ∘ e_b` is the identity of `E b`, so that
  `(f ∘ e⁻¹_b) ∘ e_b = f` for a continuous linear map `f` on `E b`
  (`Bundle.Trivialization.comp_symmL_comp_continuousLinearMapAt`).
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

/-- For a linear trivialization `e` and a point `b` of its base set, the map `e_b : E b → F`
followed by its inverse `e⁻¹_b : F → E b` is the identity of `E b`. -/
theorem symmL_comp_continuousLinearMapAt (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) :
    e.symmL R b ∘L e.continuousLinearMapAt R b = ContinuousLinearMap.id R (E b) :=
  ContinuousLinearMap.ext (e.symmL_continuousLinearMapAt hb)

/-- For a linear trivialization `e` and a point `b` of its base set, a continuous linear map `f`
on `E b`, read on `F` through `e⁻¹_b` and then pulled back to `E b` through `e_b`, is `f`. -/
theorem comp_symmL_comp_continuousLinearMapAt {G : Type*} [AddCommMonoid G] [Module R G]
    [TopologicalSpace G] (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) (f : E b →L[R] G) :
    (f ∘L e.symmL R b) ∘L e.continuousLinearMapAt R b = f := by
  rw [ContinuousLinearMap.comp_assoc, e.symmL_comp_continuousLinearMapAt hb,
    ContinuousLinearMap.comp_id]

end Normed

end Bundle.Trivialization

end
