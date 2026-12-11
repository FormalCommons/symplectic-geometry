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
* `Bundle.Trivialization.comp_symmL_eq`, `Bundle.Trivialization.inverse_comp_symmL`: for a
  linear trivialization `e`, a point `b` of its base set and a continuous linear equivalence
  `L` from the fibre over `b` to a space `F'`, the map `L ∘ e⁻¹_b` is an equivalence, and its
  inverse is `e_b ∘ L⁻¹`.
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

variable {R B F F' : Type*} {E : B → Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
  [NormedSpace R F] [TopologicalSpace B] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [AddCommMonoid F'] [Module R F'] [TopologicalSpace F']

/-- For a linear trivialization `e`, a point `b` of its base set and a continuous linear
equivalence `L : E b ≃L F'`, the composite `L ∘ e⁻¹_b : F → F'` is the continuous linear
equivalence `e_b⁻¹ ≫ L`. -/
theorem comp_symmL_eq (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) (L : E b ≃L[R] F') :
    (L : E b →L[R] F') ∘L e.symmL R b =
      ((e.continuousLinearEquivAt R b hb).symm.trans L : F →L[R] F') := by
  rw [← e.symm_continuousLinearEquivAt_eq' hb, ContinuousLinearEquiv.comp_coe]

/-- For a linear trivialization `e`, a point `b` of its base set and a continuous linear
equivalence `L : E b ≃L F'`, the inverse of the composite `L ∘ e⁻¹_b : F → F'` is
`e_b ∘ L⁻¹`. -/
theorem inverse_comp_symmL (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) (L : E b ≃L[R] F') :
    ((L : E b →L[R] F') ∘L e.symmL R b).inverse =
      e.continuousLinearMapAt R b ∘L (L.symm : F' →L[R] E b) := by
  rw [e.comp_symmL_eq hb, ContinuousLinearMap.inverse_equiv]
  ext w
  simp [e.coe_continuousLinearEquivAt_eq hb]

end Normed

end Bundle.Trivialization

end
