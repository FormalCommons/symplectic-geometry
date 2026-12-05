/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType
import SymplecticGeometry.Algebra.BigOperators.Pairs
import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm
import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Forms of type `(0,2)` in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
smooth Riemannian metric, `b` a complex basis of `E` indexed by a finite linear order `ι`, and
`p` a point of `M`. Write `φ = extChartAt 𝓘(ℝ, E) p`, `U = SymplecticGeometry.unitaryCoframeDomain
E p`, `ω j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` for the cut-off unitary frame of
`(0,1)`-forms, and, at a point `z` of `φ '' U`, `Xⱼ` for the tangent vector at `φ.symm z` that the
differential of `φ.symm` gives to the vector
`∑ m, SymplecticGeometry.unitaryCoframeDualCoeffAt b p j m z • b m` of `E`.
The vectors `Xⱼ` are dual to the forms `ω k` at `φ.symm z`
(`SymplecticGeometry.unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt`).

This file is the degree-two analogue of the expansion and Parseval's identity of
`Dbar/UnitaryCoframe.lean`. At `x = φ.symm z`, the vectors `Xⱼ` are a complex basis of the
tangent space, since the conjugates of the `ω k x` are complex linear functionals dual to them.
A complex `2`-form of type `(0,2)` is conjugate linear in each argument, so it is determined by
its values on the pairs `(Xⱼ, Xₖ)`, `j < k`
(`ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_basis_orderEmbOfFin`). The wedges
`ω j x ∧ ω k x`, taken for the multiplication of `ℂ` (Tau Ceti's
`ContinuousAlternatingMap.wedgeMul`), have type `(0,2)` and take the value `1` on `(Xⱼ, Xₖ)` and
`0` on the other increasing pairs; so every form `α` of type `(0,2)` at `x` is
`∑ j < k, α (Xⱼ, Xₖ) • ω j x ∧ ω k x`. These wedges are orthonormal for the Hermitian Gram product
(`SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul_of_orthonormal`), which gives
Parseval's identity `|α|² = ∑ j < k, ‖α (Xⱼ, Xₖ)‖²`.

## Main results

* `SymplecticGeometry.unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual`: the
  value of `ω k` on `Xⱼ` is `1` if `k = j` and `0` otherwise.
* `SymplecticGeometry.wedgeMul_unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual`
  and its special case `..._of_lt`: the values of `ω j ∧ ω k` on the pairs `(Xₗ, Xₘ)`.
* `SymplecticGeometry.isOfType_unitaryCoframeCutoffForm_val`: the value of `ω j` at a point has
  type `(0,1)` for multiplication by `i` on `E`.
* `SymplecticGeometry.linearIndependent_mfderivWithin_unitaryCoframeDual`: the `Xⱼ` are complex
  linearly independent.
* `SymplecticGeometry.eq_sum_wedgeMul_unitaryCoframeCutoffForm`: the expansion of a `(0,2)`-form
  in the wedges `ω j ∧ ω k`, `j < k`.
* `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_apply_unitaryCoframeDual`: Parseval's
  identity for `(0,2)`-forms.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

open WithHermitianGram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (b : Module.Basis ι ℂ E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LinearOrder ι]
  [LocallyFiniteOrderBot ι] [IsManifold 𝓘(ℂ, E) ∞ M]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable [T2Space M] [Fintype ι]

/-- At a point `φ.symm z`, `z ∈ φ '' U`, the `k`-th form of the cut-off unitary frame takes the
vector `Xⱼ` given by the dual coefficients to `1` if `k = j` and to `0` otherwise. -/
theorem unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k : ι) :
    (unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z)
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
          (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E)] = if k = j then 1 else 0 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E) p).source := by
    rw [extChartAt_source]
    exact unitaryCoframeDomain_subset_source p hx
  have hxU : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p x) ∈
      closure (unitaryCoframeDomain E p) := by
    rw [(extChartAt 𝓘(ℝ, E) p).left_inv hxs]
    exact subset_closure hx
  rw [unitaryCoframeCutoffForm_apply_of_mem_closure b p hxU]
  exact unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt b p
    ((extChartAt 𝓘(ℝ, E) p).map_source hxs) j k

/-- At a point `φ.symm z`, `z ∈ φ '' U`, the wedge `ω j ∧ ω k` of two forms of the cut-off
unitary frame takes the pair `(Xₗ, Xₘ)` of dual vectors to `δⱼₗ δₖₘ - δⱼₘ δₖₗ`. -/
theorem wedgeMul_unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k l m : ι) :
    ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z)).wedgeMul
        ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ n, unitaryCoframeDualCoeffAt b p l n z • b n : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ n, unitaryCoframeDualCoeffAt b p m n z • b n : E)] =
      (if j = l ∧ k = m then 1 else 0) - (if j = m ∧ k = l then 1 else 0) := by
  rw [ContinuousAlternatingMap.wedgeMul_apply_one_one]
  simp only [unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual b p hz]
  split_ifs <;> simp_all

/-- At a point `φ.symm z`, `z ∈ φ '' U`, for `j < k` and `l < m`, the wedge `ω j ∧ ω k` of two
forms of the cut-off unitary frame takes the pair `(Xₗ, Xₘ)` of dual vectors to `1` if
`(j, k) = (l, m)` and to `0` otherwise. -/
theorem wedgeMul_unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual_of_lt {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) {j k l m : ι} (hjk : j < k)
    (hlm : l < m) :
    ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z)).wedgeMul
        ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ n, unitaryCoframeDualCoeffAt b p l n z • b n : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ n, unitaryCoframeDualCoeffAt b p m n z • b n : E)] =
      if j = l ∧ k = m then 1 else 0 := by
  have h : ¬(j = m ∧ k = l) := fun h ↦ lt_asymm (h.1 ▸ h.2 ▸ hjk) hlm
  rw [wedgeMul_unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual b p hz]
  simp [h]

omit [Fintype ι] in
/-- At every point `x`, the value of a form of the cut-off unitary frame has type `(0,1)` for
multiplication by `i` on the tangent space at `x`, which is `E`. -/
theorem isOfType_unitaryCoframeCutoffForm_val (j : ι) (x : M) :
    ((unitaryCoframeCutoffForm b p j).val x).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) 0 1 := by
  have h := (isOfType_unitaryCoframeCutoffForm b p j).apply x
  rwa [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at h

/-- At a point `φ.symm z`, `z ∈ φ '' U`, the vectors `Xⱼ` of `E` given by the dual coefficients
are complex linearly independent. -/
theorem linearIndependent_mfderivWithin_unitaryCoframeDual {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) :
    LinearIndependent (M := E) ℂ (fun j ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
        (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E) : ι → E) := by
  -- The conjugates of the forms `ω k` are complex linear, and dual to the `Xⱼ`.
  let α (k : ι) : E [⋀^Fin 1]→L[ℝ] ℂ :=
    (unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z)
  let ev (k : ι) : Module.Dual ℂ E :=
    { toFun w := conj (α k ![w])
      map_add' v w := by
        rw [ContinuousAlternatingMap.vecCons_add, map_add]
      map_smul' c w := by
        have h : α k ![c • w] = conj c • α k ![w] :=
          ContinuousAlternatingMap.IsOfType.map_smul_conj (U := E) (α := α k)
            (isOfType_unitaryCoframeCutoffForm_val b p k _) c w
        rw [h, smul_eq_mul, map_mul, Complex.conj_conj, RingHom.id_apply, smul_eq_mul] }
  have hev (k j : ι) : ev k (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) z (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E)) =
        if k = j then 1 else 0 := by
    refine (congrArg conj
      (unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual b p hz j k)).trans ?_
    split_ifs <;> simp
  exact .of_pairwise_dual_eq_zero_one _ ev (fun k j hkj ↦ (hev k j).trans (by simp [hkj]))
    fun k ↦ (hev k k).trans (by simp)

/-- **Expansion of a `(0,2)`-form in the unitary coframe.** At a point `x = φ.symm z`,
`z ∈ φ '' U`, every complex `2`-form `α` at `x` of type `(0,2)` for the complex structure of `M`
is `∑ j < k, α (Xⱼ, Xₖ) • ω j x ∧ ω k x`, where `ω` is the cut-off unitary frame, `Xⱼ` the dual
vectors, and the wedge is taken for the multiplication of `ℂ`. -/
theorem eq_sum_wedgeMul_unitaryCoframeCutoffForm {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p)
    {α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin 2]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
      ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 2) :
    α = ∑ j, ∑ k with j < k,
      α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ m, unitaryCoframeDualCoeffAt b p k m z • b m : E)] •
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z)).wedgeMul
          ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  -- Work with forms on `E`, which is the tangent space at `φ.symm z` and is a complex space.
  set X : ι → E := fun j ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (range 𝓘(ℝ, E)) z (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E)
  let A : E [⋀^Fin 2]→L[ℝ] ℂ := α
  let W (j k : ι) : E [⋀^Fin 2]→L[ℝ] ℂ :=
    ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z)).wedgeMul
      ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm z))
  suffices h : A - ∑ j, ∑ k with j < k, A ![X j, X k] • W j k = 0 from sub_eq_zero.1 h
  have hA : A.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 2 := by
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hα
    exact hα
  have hW (j k : ι) : (W j k).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 2 := by
    simp only [W, ContinuousAlternatingMap.wedgeMul_def]
    exact (isOfType_unitaryCoframeCutoffForm_val b p j _).pairedWedge
      (fun c a b ↦ smul_mul_assoc c a b) (fun c a b ↦ mul_smul_comm c a b)
      (isOfType_unitaryCoframeCutoffForm_val b p k _)
  have hWv {j k l m : ι} (hjk : j < k) (hlm : l < m) :
      W j k ![X l, X m] = if j = l ∧ k = m then 1 else 0 :=
    wedgeMul_unitaryCoframeCutoffForm_apply_mfderivWithin_unitaryCoframeDual_of_lt b p hz hjk hlm
  -- The `Xⱼ` are a complex basis of `E`.
  have hli := linearIndependent_mfderivWithin_unitaryCoframeDual b p hz
  let bX : Module.Basis ι ℂ E := .mk hli
    (hli.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm).ge
  refine ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_basis_orderEmbOfFin bX
    (hA.sub (ContinuousAlternatingMap.IsOfType.sum rfl fun j _ ↦
      ContinuousAlternatingMap.IsOfType.sum rfl fun k _ ↦ (hW j k).smul (A ![X j, X k])))
    fun s hs ↦ ?_
  set l := s.orderEmbOfFin hs 0
  set m := s.orderEmbOfFin hs 1
  have hlm : l < m := (s.orderEmbOfFin hs).strictMono (by decide)
  have hv : (fun a ↦ bX (s.orderEmbOfFin hs a)) = ![X l, X m] := by
    ext a : 1
    fin_cases a <;> exact Module.Basis.mk_apply _ _ _
  rw [hv, ContinuousAlternatingMap.sub_apply, sub_eq_zero, ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single m]
  · simp [hWv hlm hlm]
  · intro k hk hkm
    simp [hWv (Finset.mem_filter.1 hk).2 hlm, hkm]
  · intro hm
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ m, hlm⟩) hm
  · intro j _ hjl
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [hWv (Finset.mem_filter.1 hk).2 hlm, hjl]
  · exact fun h ↦ absurd (Finset.mem_univ l) h

/-- **Parseval's identity for `(0,2)`-forms** in the unitary coframe: at a point `x = φ.symm z`,
`z ∈ φ '' U`, the squared norm, for the Hermitian Gram product, of a complex `2`-form `α` at `x`
of type `(0,2)` for the complex structure of `M` is `∑ j < k, ‖α (Xⱼ, Xₖ)‖ ^ 2`, the `Xⱼ` being
the vectors dual to the cut-off unitary frame. -/
theorem norm_toWithHermitianGram_sq_eq_sum_apply_unitaryCoframeDual {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p)
    {α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin 2]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
      ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 2) :
    ‖toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z) α‖ ^ 2 =
      ∑ j, ∑ k with j < k,
        ‖α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ m, unitaryCoframeDualCoeffAt b p j m z • b m : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ m, unitaryCoframeDualCoeffAt b p k m z • b m : E)]‖ ^ 2 := by
  have hxU : (extChartAt 𝓘(ℝ, E) p).symm z ∈ unitaryCoframeDomain E p := by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [(extChartAt 𝓘(ℝ, E) p).left_inv (by
      rw [extChartAt_source]; exact unitaryCoframeDomain_subset_source p hy)]
    exact hy
  set x := (extChartAt 𝓘(ℝ, E) p).symm z
  -- The wedges `ω j ∧ ω k`, `j < k`, are orthonormal.
  have hω (i j : ι) : complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
      ((unitaryCoframeCutoffForm b p i).val x) ((unitaryCoframeCutoffForm b p j).val x) =
        if i = j then 1 else 0 := by
    rw [← inner_toWithHermitianGram]
    exact orthonormal_iff_ite.1 (orthonormal_unitaryCoframeCutoffForm b p hxU) i j
  have hON : Orthonormal ℂ fun q : {q : ι × ι // q.1 < q.2} ↦
      toWithHermitianGram 𝓘(ℝ, E) M 2 x (((unitaryCoframeCutoffForm b p q.val.1).val x).wedgeMul
        ((unitaryCoframeCutoffForm b p q.val.2).val x)) :=
    orthonormal_iff_ite.2 fun q q' ↦ by
      rw [inner_toWithHermitianGram]
      exact complexAlternatingFormInner_wedgeMul_wedgeMul_of_orthonormal hω q q'
  conv_lhs => rw [eq_sum_wedgeMul_unitaryCoframeCutoffForm b p hz hα]
  rw [Finset.sum_sum_filter_lt_eq_sum_subtype, Finset.sum_sum_filter_lt_eq_sum_subtype, map_sum]
  simp only [map_smul]
  exact hON.orthogonalFamily.norm_sum _ Finset.univ

end SymplecticGeometry
