/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Divisor
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.EssBoundary

/-!
# Thickening data of Floer trajectories

This file defines the thickening data of the implicit atlas on the moduli spaces of Floer
trajectories over the `n`-simplex in a symplectic manifold `(M, ω)` ([Pardon2016],
Definition 10.3.1), the elements of the index set `A^HF(Δⁿ)`.

A datum `α : SymplecticGeometry.Floer.ThickeningDatum ω n` consists of

* a compact set `divisor` in `M × S¹ × Δⁿ` that has a chart of one of the two local models at
  each of its points (`SymplecticGeometry.Floer.IsDivisorModel`, in `Trajectory/Divisor.lean`);
* a number `r ≥ 1` of extra marks;
* a chart `chart : SymplecticGeometry.CurveChart 0 2 r` of genus-zero curves with two ordered and
  `r` auxiliary marks, which is global and has the symmetric group: an isomorphism `permEquiv`
  of its group with `Equiv.Perm (Fin r)` through which each `fibreIso γ b` permutes the auxiliary
  marks, and a surjective classifying map. Then the classifying map induces a bijection from the
  orbits of the base onto the stable curves (`ThickeningDatum.bijective_classifyQuotient`), so
  the chart is a smooth model of the universal curve with its action of the symmetric group;
* a finite-dimensional real normed space `E` with a representation `ρ` of `Equiv.Perm (Fin r)`;
* a linear map `perturbation` from `E` into the perturbation forms of the chart
  (`SymplecticGeometry.CurveChart.perturbationForms`: smooth, vanishing near the nodes and the
  marks), equivariant for `ρ` read through `permEquiv`.

The essential boundary of a datum, `ThickeningDatum.essBoundary`, is that of its divisor; it is
closed (`ThickeningDatum.isClosed_essBoundary`) and is the closure of the points of the boundary
of the divisor over the interior of the simplex (`ThickeningDatum.essBoundary_eq_closure`).

The identification of a marked curve with a curve of the chart of a datum is unique once it keeps
the label of each auxiliary mark. This is proved for any chart `c` of curves with an injective
homomorphism `p` from its group to the permutations of the auxiliary marks such that each
`c.fibreIso γ b` permutes them by `p γ`, as `permEquiv` and `perm_fibreIso` give for a datum `α`
(take `p := α.permEquiv.toMonoidHom`):

* `CurveChart.eq_one_of_perm_eq_refl`: an automorphism of a curve of the chart that fixes each
  auxiliary mark is the identity;
* `CurveChart.eq_of_perm_eq_refl`: an arrow from the curve over `b` to the curve over `b'` that
  fixes each auxiliary mark forces `b = b'`;
* `CurveChart.auxiliaryIso_eq_of_perm_eq` and `CurveChart.sigma_mk_eq_of_perm_eq`: two
  isomorphisms from a marked curve onto curves of the chart that permute the auxiliary marks alike
  lie over the same point and are equal.

These follow from `CurveChart.isIsomorphic_fibre_iff` and `CurveChart.bijective_fibreIso`, with
`CurveChart.perm_stabilizerToAut`. For every chart, `CurveChart.fibreIso_one_comp_eqToHom` says
that the arrow of the unit of the group is the identity.

The universal curve of the library's stable curves has no smooth structure, so a datum carries
its own chart, as the thickening data of stable maps (`SymplecticGeometry.StableMap.Datum`) do;
the perturbations are all real linear maps on the tangent spaces of the fibres, and only their
antilinear parts for an almost complex structure enter the thickened equation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.1.
-/

public noncomputable section

open scoped Manifold

namespace SymplecticGeometry.CurveChart

open CategoryTheory TauCeti.NodalGluing
open scoped ContDiff

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The arrow of the unit of the group is the identity**: `fibreIso 1 b`, followed by the
transport along `1 • b = b`, is the identity arrow of the curve over `b`. -/
@[simp]
theorem fibreIso_one_comp_eqToHom (b : c.B) :
    c.fibreIso 1 b ≫ eqToHom (congrArg c.fibre (one_smul c.Γ b)) = 𝟙 (c.fibre b) := by
  have h := c.stabilizerToAut_def b 1
  rw [map_one, AuxiliaryAut.one_def, ← AuxiliaryMarkedCurve.id_def] at h
  simp only [OneMemClass.coe_one] at h
  exact h.symm

/-- The automorphism `stabilizerToAut b γ` permutes the auxiliary marks as `fibreIso γ b`
does. -/
@[simp]
theorem perm_stabilizerToAut (b : c.B) (γ : MulAction.stabilizer c.Γ b) :
    (c.stabilizerToAut b γ).perm = (c.fibreIso γ b).perm := by
  rw [stabilizerToAut_def, AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.perm_trans,
    AuxiliaryMarkedCurve.perm_eqToHom, Equiv.trans_refl]

variable {c} (p : c.Γ →* Equiv.Perm (Fin r)) (hp : Function.Injective p)
  (hperm : ∀ γ b, (c.fibreIso γ b).perm = p γ)
include hp hperm

/-- **An automorphism of a curve of the chart that fixes each auxiliary mark is the identity**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_one_of_perm_eq_refl {b : c.B} {e : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking}
    (he : e.perm = Equiv.refl _) : e = 1 := by
  obtain ⟨σ, rfl⟩ := (c.bijective_stabilizerToAut b).2 e
  rw [perm_stabilizerToAut, hperm, ← Equiv.Perm.one_def, ← map_one p] at he
  rw [show σ = 1 from Subtype.ext (hp he), map_one]

/-- **An arrow between curves of the chart that fixes each auxiliary mark lies over one point**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_of_perm_eq_refl {b b' : c.B} (f : c.fibre b ⟶ c.fibre b')
    (hf : f.perm = Equiv.refl _) : b = b' := by
  obtain ⟨γ, hγ⟩ := (c.isIsomorphic_fibre_iff b b').mp ⟨asIso f⟩
  obtain ⟨σ, hσ⟩ := (c.bijective_stabilizerToAut b).2
    (f ≫ inv (c.fibreIso γ b ≫ eqToHom (congrArg c.fibre hγ)) : c.fibre b ⟶ c.fibre b)
  have h := congrArg AuxiliaryIso.perm hσ
  rw [perm_stabilizerToAut, hperm, AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.perm_trans, hf,
    ← Groupoid.inv_eq_inv, AuxiliaryMarkedCurve.inv_def, AuxiliaryIso.perm_symm,
    AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.perm_trans, AuxiliaryMarkedCurve.perm_eqToHom,
    hperm, Equiv.trans_refl, Equiv.refl_trans, ← Equiv.Perm.inv_def, ← map_inv] at h
  have hb : γ⁻¹ • b = b := hp h ▸ MulAction.mem_stabilizer_iff.mp σ.property
  exact (inv_smul_eq_iff.mp hb).trans hγ

/-- **Two isomorphisms onto a curve of the chart that permute the auxiliary marks alike are
equal**, when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem auxiliaryIso_eq_of_perm_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} {φ φ' : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    (h : φ.perm = φ'.perm) : φ = φ' := by
  have h₁ : (φ.symm.trans φ' : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking) = 1 :=
    eq_one_of_perm_eq_refl p hp hperm (by
      rw [AuxiliaryIso.perm_trans, AuxiliaryIso.perm_symm, h, Equiv.symm_trans_self])
  rw [AuxiliaryAut.one_def] at h₁
  rw [← AuxiliaryIso.trans_refl φ, ← h₁, ← AuxiliaryIso.trans_assoc, AuxiliaryIso.self_trans_symm,
    AuxiliaryIso.refl_trans]

/-- **A marked curve determines the point of the chart and the isomorphism onto its curve**: two
pairs of a point `b` of the base and an isomorphism from a marked curve onto the curve over `b`
are equal if the two isomorphisms permute the auxiliary marks alike, when each arrow
`fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective homomorphism `p` from the
group of the chart to the permutations of the auxiliary marks. -/
theorem sigma_mk_eq_of_perm_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b b' : c.B} {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    {φ' : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b').marking} (h : φ.perm = φ'.perm) :
    (⟨b, φ⟩ : Σ b, AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) = ⟨b', φ'⟩ := by
  obtain rfl : b = b' := eq_of_perm_eq_refl p hp hperm (φ.symm.trans φ' : c.fibre b ⟶ c.fibre b')
    (by rw [AuxiliaryIso.perm_trans, AuxiliaryIso.perm_symm, h, Equiv.symm_trans_self])
  rw [auxiliaryIso_eq_of_perm_eq p hp hperm h]

end SymplecticGeometry.CurveChart

namespace SymplecticGeometry.Floer

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F F}
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I (⊤ : ℕ∞) M]

/-- **A thickening datum of Floer trajectories** over the `n`-simplex in `(M, ω)`, an element of
`A^HF(Δⁿ)` ([Pardon2016], Definition 10.3.1):

* a compact set `divisor` in `M × S¹ × Δⁿ` with a chart of one of the two local models at each
  of its points (`IsDivisorModel`);
* a number `r ≥ 1` of extra marks;
* a chart `chart` of genus-zero curves with two ordered and `r` auxiliary marks, with an
  isomorphism `permEquiv` of its group with the symmetric group `Equiv.Perm (Fin r)` through which
  each `fibreIso γ b` permutes the auxiliary marks, and with a surjective classifying map;
* a finite-dimensional real normed space `E` with a representation `ρ` of `Equiv.Perm (Fin r)`;
* a linear map `perturbation` from `E` into the perturbation forms of the chart, equivariant for
  `ρ` through `permEquiv`.

Pardon's perturbations are sections over the universal curve, antilinear for an almost complex
structure of `M`. Here they live on a smooth chart chosen by the datum, and are all real linear
maps from the tangent spaces of the fibres to `TM`; only their antilinear parts enter the
thickened equation.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the
thickening data. -/
structure ThickeningDatum (ω : TauCeti.SmoothTwoForm I M) (n : ℕ) where
  /-- The divisor of the datum, in `M × S¹ × Δⁿ`. -/
  divisor : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))
  /-- The divisor is compact. -/
  isCompact_divisor : IsCompact divisor
  /-- The divisor has a chart of one of the two local models at each of its points. -/
  isDivisorModel_divisor : IsDivisorModel I divisor
  /-- The number of extra marks, the points where a trajectory meets the divisor. -/
  r : ℕ
  /-- There is at least one extra mark. -/
  one_le_r : 1 ≤ r
  /-- The chart of genus-zero curves with two ordered and `r` auxiliary marks. -/
  chart : CurveChart 0 2 r
  /-- The group of the chart is the symmetric group on the auxiliary marks. -/
  permEquiv : chart.Γ ≃* Equiv.Perm (Fin r)
  /-- An element of the group of the chart permutes the auxiliary marks by its image under
  `permEquiv`. -/
  perm_fibreIso : ∀ γ b, (chart.fibreIso γ b).perm = permEquiv γ
  /-- Every stable curve with `2 + r` marks is the curve over a point of the chart. -/
  surjective_classify : Function.Surjective chart.classify
  /-- The obstruction space. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The representation of the symmetric group on the obstruction space. -/
  ρ : Representation ℝ (Equiv.Perm (Fin r)) E
  /-- The perturbation that a vector of the obstruction space defines. -/
  perturbation : E →ₗ[ℝ] chart.perturbationForms I M
  /-- The perturbation is equivariant, for `ρ` read through `permEquiv`. -/
  isEquivariant_perturbation : chart.IsEquivariant (ρ.comp permEquiv.toMonoidHom)
    ((chart.perturbationForms I M).subtype ∘ₗ perturbation)

namespace ThickeningDatum

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

variable {ω : TauCeti.SmoothTwoForm I M} {n : ℕ} (α : ThickeningDatum ω n)

variable [T2Space M] in
/-- The divisor of a datum is closed. -/
theorem isClosed_divisor : IsClosed α.divisor :=
  α.isCompact_divisor.isClosed

/-- **The classifying map of the chart of a datum induces a bijection** from the orbits of its
base under its group onto the stable curves of genus zero with `2 + r` marks. -/
theorem bijective_classifyQuotient : Function.Bijective α.chart.classifyQuotient :=
  ⟨α.chart.injective_classifyQuotient, by
    rw [← Set.range_eq_univ, CurveChart.range_classifyQuotient, Set.range_eq_univ]
    exact α.surjective_classify⟩

/-- The perturbation of a vector of the obstruction space is smooth. -/
theorem perturbation_mem_smoothRelativeForms (e : α.E) :
    (α.perturbation e : α.chart.family.RelativeForms I M) ∈
      α.chart.family.smoothRelativeForms I M :=
  (CurveChart.mem_perturbationForms_iff.mp (α.perturbation e).property).1

/-- The perturbation of a vector of the obstruction space vanishes near the nodes and the marks
of the fibres of the chart. -/
theorem perturbation_mem_relativeFormsVanishingNear (e : α.E) :
    (α.perturbation e : α.chart.family.RelativeForms I M) ∈
      α.chart.family.relativeFormsVanishingNear I M (α.chart.family.nodes ∪ α.chart.markSet) :=
  (CurveChart.mem_perturbationForms_iff.mp (α.perturbation e).property).2

/-- **The pullback of the perturbation is invariant under the group of the chart**: for `γ` in
the group of the chart, the pullback of the perturbation of `α.ρ (α.permEquiv γ) e` along `φ`
followed by the isomorphism `α.chart.fibreIso γ b` from the fibre over `b` to the fibre over
`γ • b` is the pullback of the perturbation of `e` along `φ`. -/
@[simp]
theorem pullback_perturbation_trans_fibreIso {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
    {d : TauCeti.NodalGluing.FlagPairData ι Flag X} (γ : α.chart.Γ) (e : α.E)
    {m : TauCeti.NodalGluing.Marking d (Fin 2 ⊕ Fin α.r)} {b : α.chart.B}
    (φ : TauCeti.NodalGluing.AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b).marking)
    (u : (Σ i, X i) → M) (z : Σ i, X i) :
    α.chart.pullback (α.perturbation (α.ρ (α.permEquiv γ) e)).val
        (φ.trans (α.chart.fibreIso γ b)) u z =
      α.chart.pullback (α.perturbation e).val φ u z := by
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, MonoidHom.coe_comp,
    Function.comp_apply, MulEquiv.coe_toMonoidHom] using
    α.isEquivariant_perturbation.pullback_trans_fibreIso γ e φ u z

/-- **The essential boundary of a datum**: that of its divisor (`Floer.essBoundary`), the points
of the divisor with a chart of the second local model. -/
def essBoundary : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) :=
  Floer.essBoundary I α.divisor

theorem essBoundary_def : α.essBoundary = Floer.essBoundary I α.divisor :=
  (rfl)

/-- The essential boundary of a datum lies in its divisor. -/
theorem essBoundary_subset : α.essBoundary ⊆ α.divisor := by
  rw [essBoundary_def]
  exact Floer.essBoundary_subset I α.divisor

variable [T2Space M] in
/-- The essential boundary of a datum is closed. -/
theorem isClosed_essBoundary : IsClosed α.essBoundary := by
  rw [essBoundary_def]
  exact Floer.isClosed_essBoundary α.isDivisorModel_divisor α.isClosed_divisor

variable [T2Space M] in
/-- **The essential boundary of a datum is the closure** of the points of the boundary of its
divisor (`Floer.divisorBoundary`) that lie over the interior of the simplex. -/
theorem essBoundary_eq_closure :
    α.essBoundary = closure {p ∈ divisorBoundary I α.divisor |
      (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n))} := by
  rw [essBoundary_def]
  exact Floer.essBoundary_eq_closure α.isDivisorModel_divisor α.isClosed_divisor

end ThickeningDatum

end SymplecticGeometry.Floer

end
