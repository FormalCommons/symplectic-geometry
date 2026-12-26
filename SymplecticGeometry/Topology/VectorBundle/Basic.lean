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
* `Bundle.Trivialization.isInvertible_continuousLinearMapAt`: for a linear trivialization `e`
  and a point `b` of its base set, `e_b : E b → F` is invertible.
* `Bundle.Trivialization.continuousLinearMapAt_comp_coe`,
  `Bundle.Trivialization.isInvertible_continuousLinearMapAt_comp`,
  `Bundle.Trivialization.inverse_continuousLinearMapAt_comp_apply`: for an isomorphism
  `A : G ≃ E b` onto a fibre over the base set, `e_b ∘ A` is `A` followed by the fibre
  equivalence of `e`; it is invertible, and its inverse sends `e_b y` to `A⁻¹ y`.
* `Bundle.Trivialization.inverse_continuousLinearMapAt_comp_apply'`: for any continuous linear
  map `A : G → E b`, the inverse of `e_b ∘ A` sends `e_b y` to `A.inverse y`.
* `ContinuousAt.continuousLinearMapAt_trivializationAt`: a map into the total space of a vector
  bundle that is continuous at `x₀` has, in the trivialization at the base point of its value at
  `x₀`, a fibre coordinate continuous at `x₀`.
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

/-- For a linear trivialization `e` and a point `b` of its base set, the map `e_b : E b → F` is
invertible. -/
theorem isInvertible_continuousLinearMapAt (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) : (e.continuousLinearMapAt R b).IsInvertible :=
  ⟨e.continuousLinearEquivAt R b hb, e.coe_continuousLinearEquivAt_eq' hb⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace R G]

/-- For a linear trivialization `e`, a point `b` of its base set and an isomorphism
`A : G ≃ E b`, the map `e_b ∘ A : G → F` is the isomorphism `A` followed by the fibre
equivalence of `e` at `b`. -/
theorem continuousLinearMapAt_comp_coe (e : Trivialization F (π F E)) [e.IsLinear R] {b : B}
    (hb : b ∈ e.baseSet) (A : G ≃L[R] E b) :
    e.continuousLinearMapAt R b ∘L (A : G →L[R] E b) =
      ((A.trans (e.continuousLinearEquivAt R b hb) : G ≃L[R] F) : G →L[R] F) := by
  rw [← ContinuousLinearEquiv.comp_coe, e.coe_continuousLinearEquivAt_eq' hb]

/-- For a linear trivialization `e`, a point `b` of its base set and an isomorphism
`A : G ≃ E b`, the map `e_b ∘ A : G → F` is invertible. -/
theorem isInvertible_continuousLinearMapAt_comp (e : Trivialization F (π F E)) [e.IsLinear R]
    {b : B} (hb : b ∈ e.baseSet) (A : G ≃L[R] E b) :
    (e.continuousLinearMapAt R b ∘L (A : G →L[R] E b)).IsInvertible :=
  e.continuousLinearMapAt_comp_coe hb A ▸ ContinuousLinearMap.isInvertible_equiv

/-- For a linear trivialization `e`, a point `b` of its base set and any continuous linear map
`A : G → E b`, the inverse of `e_b ∘ A : G → F` sends the reading `e_b y` of a point `y` of the
fibre to `A.inverse y`. Unlike `Bundle.Trivialization.inverse_continuousLinearMapAt_comp_apply`,
`A` need not be given as an isomorphism: both sides are `0` when `A` is not invertible. -/
theorem inverse_continuousLinearMapAt_comp_apply' (e : Trivialization F (π F E)) [e.IsLinear R]
    {b : B} (hb : b ∈ e.baseSet) (A : G →L[R] E b) (y : E b) :
    (e.continuousLinearMapAt R b ∘L A).inverse (e.continuousLinearMapAt R b y) = A.inverse y :=
  (e.isInvertible_continuousLinearMapAt hb).inverse_comp_apply_of_left.trans
    (congrArg A.inverse ((e.isInvertible_continuousLinearMapAt hb).inverse_apply_self y))

/-- For a linear trivialization `e`, a point `b` of its base set and an isomorphism
`A : G ≃ E b`, the inverse of `e_b ∘ A : G → F` sends the reading `e_b y` of a point `y` of the
fibre to `A⁻¹ y`. This is `Bundle.Trivialization.inverse_continuousLinearMapAt_comp_apply'` for
an isomorphism. -/
theorem inverse_continuousLinearMapAt_comp_apply (e : Trivialization F (π F E)) [e.IsLinear R]
    {b : B} (hb : b ∈ e.baseSet) (A : G ≃L[R] E b) (y : E b) :
    (e.continuousLinearMapAt R b ∘L (A : G →L[R] E b)).inverse (e.continuousLinearMapAt R b y) =
      A.symm y := by
  rw [e.inverse_continuousLinearMapAt_comp_apply' hb, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe]

end Normed

end Bundle.Trivialization

section ContinuousAt

open Bundle Filter

variable {R X B F : Type*} {E : B → Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
  [NormedSpace R F] [TopologicalSpace X] [TopologicalSpace B] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle R F E]

/-- If a map `f` into the total space of a vector bundle is continuous at `x₀`, then its fibre
coordinate, read by the linear map at `(f x).proj` of the trivialization at `(f x₀).proj`, is
continuous at `x₀`. -/
theorem ContinuousAt.continuousLinearMapAt_trivializationAt {f : X → TotalSpace F E} {x₀ : X}
    (hf : ContinuousAt f x₀) :
    ContinuousAt (fun x ↦ (trivializationAt F E (f x₀).proj).continuousLinearMapAt R
      (f x).proj (f x).snd) x₀ := by
  have h := (FiberBundle.continuousAt_totalSpace _ _).1 hf
  refine h.2.congr ?_
  filter_upwards [h.1.preimage_mem_nhds ((trivializationAt F E (f x₀).proj).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with x hx
  exact ((trivializationAt F E (f x₀).proj).continuousLinearMapAt_apply_of_mem (R := R) hx _).symm

end ContinuousAt

end
