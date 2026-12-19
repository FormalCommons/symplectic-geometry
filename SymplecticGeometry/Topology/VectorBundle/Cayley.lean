/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Coordinates
public import SymplecticGeometry.Geometry.Symplectic.Cayley.Domain
public import TauCeti.Algebra.Ring.CayleyChart
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# The Cayley path in the endomorphism bundle of a vector bundle

Let `V` be a real vector bundle with model fibre `F`. For endomorphisms `A`, `B` of a fibre, Tau
Ceti's Cayley path `TauCeti.cayleyPathFormula b A B = A (1 + b C)(1 - b C)⁻¹`, with
`C = TauCeti.cayleyFormula A B`, needs both `1 - A B` and `1 - b C` to be units. Tau Ceti shows
that, for a complete `F`, along a `Cⁿ` base map and for `Cⁿ` families `A`, `B` and coefficient
`b`, it is `Cⁿ` as a map into the endomorphism bundle at each point where both are units
(`ContMDiffAt.cayleyPathFormula_hom_bundle`). This file describes where that holds for the whole
segment of coefficients `[0, 1]`.

For a family `A` of reference endomorphisms indexed by the points of the endomorphism bundle,
`Bundle.cayleyPathDomain F V A` is the set of points `q` such that the Cayley path from `A q` to
`q` is defined for every coefficient in `[0, 1]`, read in the preferred trivialization at the base
point of `q`. It does not depend on the trivialization
(`Bundle.mem_cayleyPathDomain_iff_of_mem_baseSet`), gives the two units that Tau Ceti's
smoothness lemma asks for (`Bundle.isUnit_of_mem_cayleyPathDomain`), is open where `A` is
continuous, for a complete `F` (`Bundle.isOpen_cayleyPathDomain`), and contains the points where
`A q` is compatible with, and `q` tamed by, a linear symplectic form on the fibre
(`TauCeti.SymplecticForm.Compatible.mem_cayleyPathDomain`).

Reading an endomorphism of a fibre in a trivialization commutes with Tau Ceti's Cayley coordinate
`TauCeti.cayleyCoord` and Cayley parametrization `TauCeti.cayleyParam`
(`ContinuousLinearMap.inCoordinates_cayleyCoord`, `ContinuousLinearMap.inCoordinates_cayleyParam`),
as Tau Ceti's `ContinuousLinearMap.inCoordinates_cayleyPathFormula` shows for the Cayley path: on
the base set, reading in coordinates is conjugation by a linear isomorphism, and both maps commute
with it (`TauCeti.map_cayleyCoord`, `TauCeti.map_cayleyParam`).

## Main definitions and results

* `Bundle.cayleyPathDomain`, with `Bundle.mem_cayleyPathDomain_iff`,
  `Bundle.mem_cayleyPathDomain_iff_of_mem_baseSet`, `Bundle.isUnit_of_mem_cayleyPathDomain`,
  `Bundle.isOpen_cayleyPathDomain` and `TauCeti.SymplecticForm.Compatible.mem_cayleyPathDomain`.
* `ContinuousLinearMap.inCoordinates_cayleyCoord`, `ContinuousLinearMap.inCoordinates_cayleyParam`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 2.5.13 and Proposition 2.6.4
-/

public section

noncomputable section

open Bundle Set Topology TauCeti SymplecticGeometry

namespace Bundle

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (F V) in
/-- The points `q` of the endomorphism bundle of `V` such that the Cayley path from the reference
endomorphism `A q` to `q` is defined for every coefficient `b ∈ [0, 1]`: read in the preferred
trivialization at the base point of `q`, the triple `(b, A q, q)` lies in the domain
`SymplecticGeometry.cayleyDomain` of the Cayley path in `F →L[ℝ] F`. -/
def cayleyPathDomain
    (A : ∀ q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x), V q.proj →L[ℝ] V q.proj) :
    Set (TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x)) :=
  {q | ∀ b ∈ Icc (0 : ℝ) 1,
    (b, (VectorBundle.continuousLinearEquivAt ℝ F V q.proj).conjContinuousAlgEquiv (A q),
      (VectorBundle.continuousLinearEquivAt ℝ F V q.proj).conjContinuousAlgEquiv q.snd) ∈
      cayleyDomain (F →L[ℝ] F)}

variable {A : ∀ q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x), V q.proj →L[ℝ] V q.proj}
  {q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x)}

theorem mem_cayleyPathDomain_iff :
    q ∈ cayleyPathDomain F V A ↔ ∀ b ∈ Icc (0 : ℝ) 1,
      (b, (VectorBundle.continuousLinearEquivAt ℝ F V q.proj).conjContinuousAlgEquiv (A q),
        (VectorBundle.continuousLinearEquivAt ℝ F V q.proj).conjContinuousAlgEquiv q.snd) ∈
        cayleyDomain (F →L[ℝ] F) :=
  Iff.rfl

/-- A point `q` of the endomorphism bundle lies in the domain of the Cayley path exactly when the
triples `(b, A q, q)` for `b ∈ [0, 1]` lie in the domain of the Cayley path in the fibre ring. -/
theorem mem_cayleyPathDomain_iff_forall_mem_cayleyDomain :
    q ∈ cayleyPathDomain F V A ↔
      ∀ b ∈ Icc (0 : ℝ) 1, (b, A q, q.snd) ∈ cayleyDomain (V q.proj →L[ℝ] V q.proj) := by
  simp only [mem_cayleyPathDomain_iff, map_mem_cayleyDomain_iff]

/-- The domain of the Cayley path may be read through any linear trivialization whose base set
contains the base point: two such readings differ by an algebra automorphism of `F →L[ℝ] F`. -/
theorem mem_cayleyPathDomain_iff_of_mem_baseSet (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    (hq : q.proj ∈ e.baseSet) :
    q ∈ cayleyPathDomain F V A ↔ ∀ b ∈ Icc (0 : ℝ) 1,
      (b, (e.continuousLinearEquivAt ℝ q.proj hq).conjContinuousAlgEquiv (A q),
        (e.continuousLinearEquivAt ℝ q.proj hq).conjContinuousAlgEquiv q.snd) ∈
        cayleyDomain (F →L[ℝ] F) := by
  simp only [mem_cayleyPathDomain_iff_forall_mem_cayleyDomain, map_mem_cayleyDomain_iff]

/-- At a point `q` of the domain of the Cayley path, both denominators of the Cayley path from
`A q` to `q` are units in the fibre ring, for every coefficient `b ∈ [0, 1]`. -/
theorem isUnit_of_mem_cayleyPathDomain (hq : q ∈ cayleyPathDomain F V A) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 - A q * q.snd) ∧ IsUnit (1 - b • cayleyFormula (A q) q.snd) :=
  mem_cayleyDomain.1 (mem_cayleyPathDomain_iff_forall_mem_cayleyDomain.1 hq b hb)

/-- On an open set `U` of the endomorphism bundle on which the reference endomorphisms form a
continuous map into the endomorphism bundle, the points of the domain of the Cayley path form an
open set. -/
theorem isOpen_cayleyPathDomain [CompleteSpace F]
    {U : Set (TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x))} (hU : IsOpen U)
    (hA : ContinuousOn
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) q.proj (A q)) U) :
    IsOpen (U ∩ cayleyPathDomain F V A) := by
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ ↦ ?_
  -- Read both the reference and the point in the preferred trivialization at `q₀.proj`.
  let x₀ := q₀.proj
  let e := trivializationAt F V x₀
  let coord : ∀ q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x),
      (V q.proj →L[ℝ] V q.proj) → F →L[ℝ] F :=
    fun q C ↦ ContinuousLinearMap.inCoordinates F V F V x₀ q.proj x₀ q.proj C
  have hcA : ContinuousAt (fun q ↦ coord q (A q)) q₀ :=
    ((continuousAt_hom_bundle _ _).1 ((hA q₀ hq₀.1).continuousAt (hU.mem_nhds hq₀.1))).2
  have hcB : ContinuousAt (fun q ↦ coord q q.snd) q₀ :=
    ((continuousAt_hom_bundle _ (fun q ↦ q)).1 continuousAt_id).2
  have hbase : {q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x) | q.proj ∈ e.baseSet} ∈
      𝓝 q₀ :=
    (FiberBundle.continuous_proj _ _).continuousAt.eventually_mem_baseSet_trivializationAt F V
  -- In this trivialization, membership is an open condition on the pair of readings.
  have hmem {q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x)} (hq : q.proj ∈ e.baseSet) :
      q ∈ cayleyPathDomain F V A ↔
        (coord q (A q), coord q q.snd) ∈
          {p : (F →L[ℝ] F) × (F →L[ℝ] F) | ∀ b ∈ Icc (0 : ℝ) 1,
            (b, p.1, p.2) ∈ cayleyDomain (F →L[ℝ] F)} := by
    simp only [coord, ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hq]
    exact mem_cayleyPathDomain_iff_of_mem_baseSet e hq
  have hW := (hcA.prodMk hcB).preimage_mem_nhds
    ((isOpen_setOfPred_forall_Icc_mem_cayleyDomain (F →L[ℝ] F)).mem_nhds
      ((hmem (mem_baseSet_trivializationAt F V x₀)).1 hq₀.2))
  filter_upwards [hU.mem_nhds hq₀.1, hbase, hW] with q hqU hqe hqW
  exact ⟨hqU, (hmem hqe).2 hqW⟩

end Bundle

namespace TauCeti.SymplecticForm

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {A : ∀ q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x), V q.proj →L[ℝ] V q.proj}
  {q : TotalSpace (F →L[ℝ] F) (fun x ↦ V x →L[ℝ] V x)}
  {ω : SymplecticForm (V q.proj)} {J₀ J : AlmostComplexStructure (V q.proj)}

/-- A point `q` of the endomorphism bundle lies in the domain of the Cayley path from `A q` if,
for some symplectic form `ω` on the fibre, `A q` represents an `ω`-compatible and `q` an
`ω`-tame complex structure. -/
theorem Compatible.mem_cayleyPathDomain (h₀ : ω.Compatible J₀) (h : ω.Tames J)
    (hA : (A q).toLinearMap = J₀.toLinearMap) (hB : q.snd.toLinearMap = J.toLinearMap) :
    q ∈ Bundle.cayleyPathDomain F V A :=
  Bundle.mem_cayleyPathDomain_iff_forall_mem_cayleyDomain.2 fun _ hb ↦
    h₀.mem_cayleyDomain_of_continuousLinearEquiv h
      (VectorBundle.continuousLinearEquivAt ℝ F V q.proj) hA hB
      (abs_le.2 ⟨by linarith [hb.1], hb.2⟩)

end TauCeti.SymplecticForm

namespace ContinuousLinearMap

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {b₀ b : M}

/-- On the base set of the trivialization at `b₀`, reading endomorphisms of the fibre at `b` in
coordinates commutes with the Cayley coordinate `(A - B)(A + B)⁻¹`. -/
theorem inCoordinates_cayleyCoord (hb : b ∈ (trivializationAt F V b₀).baseSet)
    (A B : V b →L[ℝ] V b) :
    inCoordinates F V F V b₀ b b₀ b (cayleyCoord A B) =
      cayleyCoord (inCoordinates F V F V b₀ b b₀ b A) (inCoordinates F V F V b₀ b b₀ b B) := by
  simp only [inCoordinates_eq_conjContinuousAlgEquiv hb, TauCeti.map_cayleyCoord]

/-- On the base set of the trivialization at `b₀`, reading endomorphisms of the fibre at `b` in
coordinates commutes with the Cayley parametrization `(1 + η)⁻¹ A (1 + η)`. -/
theorem inCoordinates_cayleyParam (hb : b ∈ (trivializationAt F V b₀).baseSet)
    (A η : V b →L[ℝ] V b) :
    inCoordinates F V F V b₀ b b₀ b (cayleyParam A η) =
      cayleyParam (inCoordinates F V F V b₀ b b₀ b A) (inCoordinates F V F V b₀ b b₀ b η) := by
  simp only [inCoordinates_eq_conjContinuousAlgEquiv hb, TauCeti.map_cayleyParam]

end ContinuousLinearMap

end
