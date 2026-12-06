/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Forms of a given type

For a continuous real-linear endomorphism `J` of `V`, the complex-valued `k`-forms on `V` of type
`(p,q)` for `J` (Tau Ceti's `ContinuousAlternatingMap.IsOfType`) form a closed subset of
`V [⋀^Fin k]→L[ℝ] F` (`ContinuousAlternatingMap.isClosed_setOf_isOfType`): the defining equation
`J.alternatingDerivation ω = ((p - q) * I) • ω` is, at each family of vectors, an equation
between continuous functions of `ω`.

For a complex basis `b` of a finite-dimensional complex normed space `E`, the file also defines
the constant real `1`-form `Module.Basis.conjCoordForm b k`, `v ↦ conj (b.coord k (v 0))`, the
conjugate of the `k`-th coordinate functional of `b`, and shows that it has type `(0,1)` for
multiplication by `i` (`Module.Basis.isOfType_conjCoordForm`). It is the analogue on `E`, for one
index, of Tau Ceti's `ContinuousAlternatingMap.conjCoordForm` on `ι → ℂ`, and of its lemma
`ContinuousAlternatingMap.isOfType_conjCoordForm`.

Finally, a form of type `(0,k)` for multiplication by `i` on `E` vanishes as soon as it vanishes on
every increasing family of vectors of a complex basis of `E`
(`ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_basis_orderEmbOfFin`). This is Tau
Ceti's `ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_orderEmbOfFin`, stated there for
the coordinate vectors of `ι → ℂ`, carried to `E` along the coordinate map of the basis.

Such a form is also the sum of its values on families of vectors of a finite complex basis `b`,
weighted by conjugated coordinates
(`ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul_basis`). The proof is that of Tau
Ceti's `ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul`, written for the coordinate
vectors of `ι → ℂ`, carried out for a basis of `E`. Hence these values bound the form: there is
`C`, depending only on `b` and `k`, with `‖α v‖ ≤ C * (∑ f, ‖α (b ∘ f)‖) * ∏ a, ‖v a‖`
(`ContinuousAlternatingMap.IsOfType.exists_norm_apply_le_sum_norm_apply_basis`).
-/
public section

open Complex Function

namespace ContinuousAlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] [T2Space F]

/-- The complex-valued `k`-forms of type `(p,q)` for `J` form a closed set. -/
theorem isClosed_setOf_isOfType (J : V →L[ℝ] V) (k p q : ℕ) :
    IsClosed {ω : V [⋀^Fin k]→L[ℝ] F | ω.IsOfType J p q} := by
  by_cases hpq : p + q = k
  · have h : {ω : V [⋀^Fin k]→L[ℝ] F | ω.IsOfType J p q} =
        ⋂ v : Fin k → V, {ω | ∑ i, ω (update v i (J (v i))) = (((p : ℂ) - q) * I) • ω v} := by
      ext ω
      simp [isOfType_iff, hpq, ContinuousAlternatingMap.ext_iff,
        ContinuousLinearMap.alternatingDerivation_apply]
    rw [h]
    exact isClosed_iInter fun v ↦ isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ continuous_eval_const _)
      ((continuous_eval_const v).const_smul _)
  · convert isClosed_empty using 1
    exact Set.eq_empty_of_forall_notMem fun ω h ↦ hpq h.add_eq

end ContinuousAlternatingMap

namespace Module.Basis

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
  (b : Module.Basis ι ℂ E) (k : ι)

/-- The constant real `1`-form `v ↦ conj (b.coord k v)` on `E`, the conjugate of the `k`-th
coordinate functional of the complex basis `b`: the analogue on `E`, for one index, of Tau Ceti's
`ContinuousAlternatingMap.conjCoordForm` on `ι → ℂ`. -/
noncomputable def conjCoordForm : E [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
    (conjCLE.toContinuousLinearMap ∘L
      (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ)

/-- The value of `b.conjCoordForm k` on `v` is the conjugate of the `k`-th coordinate of `v 0`
for `b`. -/
@[simp]
theorem conjCoordForm_apply (v : Fin 1 → E) : b.conjCoordForm k v = conj (b.coord k (v 0)) :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ E ℂ (0 : Fin 1) _ v

/-- The form `b.conjCoordForm k` has type `(0,1)` for multiplication by `i` on `E`. -/
theorem isOfType_conjCoordForm :
    (b.conjCoordForm k).IsOfType (I • ContinuousLinearMap.id ℝ E) 0 1 := by
  rw [ContinuousAlternatingMap.isOfType_zero_one_iff]
  intro v
  simp

end Module.Basis

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [LinearOrder ι]
  [Finite ι] {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] {k : ℕ}

/-- A form of type `(0,k)` for multiplication by `i` on a complex normed space `E` vanishes as
soon as it vanishes on every increasing family `(v j₁, …, v j_k)`, `j₁ < ⋯ < j_k`, of vectors of a
complex basis `v` of `E`. -/
theorem IsOfType.eq_zero_of_forall_apply_basis_orderEmbOfFin (v : Module.Basis ι ℂ E)
    {ω : E [⋀^Fin k]→L[ℝ] F} (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ E) 0 k)
    (h₀ : ∀ (s : Finset ι) (hs : s.card = k), ω (fun a ↦ v (s.orderEmbOfFin hs a)) = 0) :
    ω = 0 := by
  cases nonempty_fintype ι
  classical
  -- The inverse of the coordinate map of `v`, as a continuous real-linear map.
  let e : (ι → ℂ) →L[ℝ] E :=
    (v.equivFun.symm.toContinuousLinearEquiv : (ι → ℂ) →L[ℂ] E).restrictScalars ℝ
  have he (w : ι → ℂ) : e w = v.equivFun.symm w := by simp [e]
  have hω : (ω.compContinuousLinearMap e).IsOfType
      (I • ContinuousLinearMap.id ℝ (ι → ℂ)) 0 k :=
    h.compContinuousLinearMap fun w ↦ by
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, he, map_smul]
  have h0 := hω.eq_zero_of_forall_apply_orderEmbOfFin fun s hs ↦ by
    rw [compContinuousLinearMap_apply]
    convert h₀ s hs using 2
    funext a
    simp [he]
  ext u
  have hu : u = e ∘ fun a ↦ v.equivFun (u a) := by
    ext a : 1
    simp [he]
  rw [hu]
  exact congrArg (· fun a ↦ v.equivFun (u a)) h0

end ContinuousAlternatingMap

namespace ContinuousAlternatingMap

open scoped ComplexConjugate

section Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι] {k : ℕ}

/-- A form of type `(0,k)` for multiplication by `i` on a complex vector space with a finite
complex basis `b` is determined by its values on families of vectors of `b`: its value on `v` is
the sum, over all families `f` of indices, of its value on `b ∘ f`, weighted by the product of
the conjugates of the coordinates `b.repr (v a) (f a)`. -/
theorem IsOfType.apply_eq_sum_prod_conj_smul_basis {F : Type*} [AddCommGroup F] [Module ℂ F]
    [Module ℝ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (b : Module.Basis ι ℂ E)
    {α : E [⋀^Fin k]→L[ℝ] F} (h : α.IsOfType (I • ContinuousLinearMap.id ℝ E) 0 k)
    (v : Fin k → E) :
    α v = ∑ f : Fin k → ι, (∏ a, conj (b.repr (v a) (f a))) • α fun a ↦ b (f a) := by
  have hv : v = fun a ↦ ∑ j, b.repr (v a) j • b j := by
    ext a : 1
    exact (b.sum_repr (v a)).symm
  calc α v = α fun a ↦ ∑ j, b.repr (v a) j • b j := congrArg α hv
    _ = ∑ f : Fin k → ι, α fun a ↦ b.repr (v a) (f a) • b (f a) :=
      α.toMultilinearMap.map_sum _
    _ = _ := Finset.sum_congr rfl fun f _ ↦ h.map_smul_univ_conj _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A form of type `(0,k)` for multiplication by `i` on a complex normed space `E` with a finite
complex basis `b` is bounded by its values on the families of vectors of `b`: there is a constant
`C`, depending only on `b` and `k`, such that `‖α v‖ ≤ C * (∑ f, ‖α (b ∘ f)‖) * ∏ a, ‖v a‖` for
every such form `α` and all vectors `v a`. -/
theorem IsOfType.exists_norm_apply_le_sum_norm_apply_basis (b : Module.Basis ι ℂ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : E [⋀^Fin k]→L[ℝ] F,
      α.IsOfType (I • ContinuousLinearMap.id ℝ E) 0 k → ∀ v : Fin k → E,
        ‖α v‖ ≤ C * (∑ f : Fin k → ι, ‖α (fun a ↦ b (f a))‖) * ∏ a, ‖v a‖ := by
  classical
  have : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  -- The coordinate map of `b`, as a continuous linear map, bounds every coordinate.
  let L : E →L[ℂ] ι → ℂ := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hL (w : E) (j : ι) : ‖b.repr w j‖ ≤ ‖L‖ * ‖w‖ :=
    (norm_le_pi_norm (L w) j).trans (L.le_opNorm w)
  refine ⟨‖L‖ ^ k, by positivity, fun α h v ↦ ?_⟩
  rw [h.apply_eq_sum_prod_conj_smul_basis b, mul_assoc, mul_comm (∑ f : Fin k → ι, _),
    ← mul_assoc, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
  rw [norm_smul, norm_prod]
  gcongr
  calc ∏ a, ‖conj (b.repr (v a) (f a))‖ ≤ ∏ a, ‖L‖ * ‖v a‖ := by
        gcongr with a
        rw [Complex.norm_conj]
        exact hL _ _
    _ = ‖L‖ ^ k * ∏ a, ‖v a‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Basis

end ContinuousAlternatingMap
