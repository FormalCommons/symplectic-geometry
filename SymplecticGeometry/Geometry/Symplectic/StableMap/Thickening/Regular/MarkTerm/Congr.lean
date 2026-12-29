/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic

/-!
# Congruence of the mark term and of the perturbation term

The mark corrections, the motion of the extra marks, the mark terms and the perturbation term of
the regular locus of a thickened map (`Thickening/Regular/MarkTerm/Basic.lean`) are built from its
smooth nodal map, its structure `Jfam x.p` and its presentations, and from nothing else: not from
its family of structures, its parameter, its vectors or the other data of its set of data. This
file states that, for two thickened maps `x` and `x'` over possibly different families and sets
of data, which constructions such as the restriction to a subset of the data
(`ThickenedMap.restrict`) or the passage from the constant family at a parameter to the family
(`ThickenedMap.toFamily`) relate. The presentations, the unfoldings and the terms live in types
that depend on the curve, so they are compared as heterogeneous equalities. The first three terms
are defined as functions of the smooth nodal map, the structure, a presentation and an unfolding
(`SmoothNodalMap.markCorrection`, `SmoothNodalMap.markDirection`, `SmoothNodalMap.markTerm`), so
each congruence is a congruence of these functions.

* `SymplecticGeometry.StableMap.ThickenedMap.markCorrection_congr`: two thickened maps with the
  same smooth nodal map and the same presentation at a datum `a` of both have the same mark
  corrections at `a`.
* `SymplecticGeometry.StableMap.ThickenedMap.markDirection_congr`: the same for the motion of the
  extra marks.
* `SymplecticGeometry.StableMap.ThickenedMap.markTerm_congr`: if moreover the structures agree
  and the unfoldings at `a` agree, the mark terms at `a` agree.
* `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation_congr`: for the same set of data,
  two thickened maps with the same smooth nodal map, structure and presentations have the same
  perturbation term of the regular locus, for the same unfoldings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

open TauCeti

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P P' : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {Jfam' : P' → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A A' : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}

section Datum

variable {x' : ThickenedMap Jfam' β A'}

/-- **The mark corrections depend only on the map and the presentation**: if two thickened maps
`x` and `x'` have the same smooth nodal map and the same presentation at a datum `a` of both of
their sets of data, they have the same mark corrections at `a`. -/
theorem markCorrection_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩) :
    x.markCorrection ⟨a, ha⟩ = x'.markCorrection ⟨a, ha'⟩ := by
  rw [markCorrection_def, markCorrection_def]
  -- `congr 1` closes the goals for the map and the presentation by the hypotheses; the proofs of
  -- transversality and of the marks lying on the divisor are left, equal by proof irrelevance.
  congr 1 <;> exact proof_irrel_heq _ _

variable [FiniteDimensional ℝ F]

/-- **The motion of the extra marks depends only on the map and the presentation**: if two
thickened maps `x` and `x'` have the same smooth nodal map and the same presentation at a datum `a`
of both of their sets of data, the extra marks of `a` move in the same way for both. -/
theorem markDirection_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩) :
    x.markDirection ⟨a, ha⟩ = x'.markDirection ⟨a, ha'⟩ := by
  rw [markDirection_def, markDirection_def]
  -- As in `markCorrection_congr`.
  congr 1 <;> exact proof_irrel_heq _ _

/-- **The mark terms depend only on the map, the structure, the presentation and the unfolding**:
if two thickened maps `x` and `x'` have the same smooth nodal map and the same structure, and the
same presentation at a datum `a` of both of their sets of data, then for unfoldings `w` and `w'`
that agree at `a`, the mark terms of `a` are the same for both. -/
theorem markTerm_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    (hJ : Jfam x.p = Jfam' x'.p) {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩)
    {w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b}
    {w' : ∀ α : A', α.val.chart.Unfolding (x'.presentation α).b} (hw : w ⟨a, ha⟩ ≍ w' ⟨a, ha'⟩) :
    x.markTerm w ⟨a, ha⟩ ≍ x'.markTerm w' ⟨a, ha'⟩ := by
  rw [markTerm_eq, markTerm_eq]
  -- As in `markCorrection_congr`, with the structures and the unfoldings also closed by the
  -- hypotheses.
  congr 1 <;> exact proof_irrel_heq _ _

end Datum

/-- **The perturbation term of the regular locus depends only on the map, the structure and the
presentations**: if two thickened maps `x` and `x'` for the same set of data `A` have the same
smooth nodal map, the same structure and the same presentations, then for unfoldings `w` and `w'`
that agree at every datum, their perturbation terms are the same. -/
theorem regPerturbation_congr [FiniteDimensional ℝ F] [T2Space M] {x' : ThickenedMap Jfam' β A}
    (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap) (hJ : Jfam x.p = Jfam' x'.p)
    (hπ : ∀ α, x.presentation α ≍ x'.presentation α)
    {w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b}
    {w' : ∀ α : A, α.val.chart.Unfolding (x'.presentation α).b} (hw : ∀ α, w α ≍ w' α) :
    x.regPerturbation w ≍ x'.regPerturbation w' := by
  have hm (α : A) := markTerm_congr hf hJ α.property α.property (hπ α) (hw α)
  obtain ⟨⟨f, p, e, π, hd⟩, ht, hr⟩ := x
  obtain ⟨⟨f', p', e', π', hd'⟩, ht', hr'⟩ := x'
  obtain rfl : f = f' := hf
  obtain rfl : π = π' := funext fun α ↦ eq_of_heq (hπ α)
  obtain rfl : w = w' := funext fun α ↦ eq_of_heq (hw α)
  dsimp only at hJ
  -- Perturbation terms for equal structures are compared by their values.
  have key {J J' : SmoothAlmostComplexStructure I M} (hJ : J = J')
      {η : Perturbation f.curve.X ((α : A) → α.val.E) J}
      {η' : Perturbation f.curve.X ((α : A) → α.val.E) J'} (h : η.toFun = η'.toFun) : η ≍ η' := by
    subst hJ
    exact heq_of_eq (Perturbation.ext h)
  refine key hJ (funext fun u ↦ funext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [regPerturbation_toFun_apply, add_apply]
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply, markPerturbation_toFun_apply,
    markPerturbation_toFun_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun α _ ↦ ?_)
  · dsimp only
    rw [hJ]
  · rw [eq_of_heq (hm α)]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
