/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.AtParam
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegLocus

/-!
# The regular locus at one parameter of a family

For a family `Jfam : P → SmoothAlmostComplexStructure I M` and a parameter `p : P`, the map
`SymplecticGeometry.StableMap.thickenedToFamily A p` identifies the thickened space of the
constant family `fun _ : PUnit ↦ Jfam p` with the fibre over `p` of the thickened space of `Jfam`
(`StableMap/Thickening/AtParam.lean`). This file shows that it identifies the regular loci
([Pardon2016], Definition 9.2.5) as well.

A thickened map `x` of the constant family and its image `ThickenedMap.toFamily p x` have the
same curve, map, vectors and presentations, and their perturbation terms
`ThickenedMap.regPerturbation` are stated for the same structure `Jfam p`, so the two are regular
for the same unfoldings; one has a trivial automorphism group exactly when the other has
(`ThickenedMap.subsingleton_aut_toFamily_iff`), since
`ThickenedMap.toFamilyFunctor` is fully faithful.

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.toFamily_regPerturbation`: the perturbation term of
  `toFamily p x` is that of `x`, through the same statement for the motion of the extra marks
  (`ThickenedMap.toFamily_markDirection`, `ThickenedMap.toFamily_markCorrection`).
* `SymplecticGeometry.StableMap.thickenedToFamily_mem_regLocus_iff`: a point of the thickened
  space of the constant family lies in its regular locus exactly when its image lies in the regular
  locus of the family.
* `SymplecticGeometry.StableMap.preimage_thickenedToFamily_regLocus`: the same, as an equality of
  sets.
* `SymplecticGeometry.StableMap.image_thickenedToFamily_regLocus`: the image of the regular locus
  of the constant family is the part of the regular locus of the family over `p`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5.
-/

public section

open scoped Manifold ContDiff

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} [FiniteDimensional ℝ F] [T2Space M] {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

variable (p : P)

namespace ThickenedMap

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- The correction of an extra mark of `toFamily p x` is that of `x`: both invert the same
transversality isomorphism. -/
@[simp]
theorem toFamily_markCorrection (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) (α : A)
    (k : Fin α.val.r) : (toFamily p x).markCorrection α k = x.markCorrection α k :=
  LinearMap.ext fun v ↦ ((toFamily p x).markCorrection_apply α k v).trans
    (x.markCorrection_apply α k v).symm

omit [T2Space M] in
/-- The motion of the extra marks of `toFamily p x` is that of `x`. -/
@[simp]
theorem toFamily_markDirection (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) (α : A)
    (ys : Fin α.val.r → M) : (toFamily p x).markDirection α ys = x.markDirection α ys := by
  funext k
  rw [markDirection_apply_eq_markDirectionL, markDirection_apply_eq_markDirectionL,
    markDirectionL_apply, markDirectionL_apply, toFamily_markCorrection]
  -- Both sides are the same expression in the map and presentations of `x`, which are those of
  -- `toFamily p x` (`toFamily_u`, `toFamily_presentation`); the presentations occur in the type of
  -- the differential, so `rw` cannot rewrite them.
  rfl

/-- **The perturbation term of the regular locus at a parameter**: for a thickened map `x` of the
constant family at `p` and unfoldings `w` at its points `(x.presentation α).b`, the perturbation
term of `toFamily p x` is that of `x`. Both are stated for the structure `Jfam p`, and the frozen
and mark terms are built from the same curve, map, vectors and presentations. -/
theorem toFamily_regPerturbation (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A)
    (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) :
    (toFamily p x).regPerturbation w = x.regPerturbation w := by
  refine Perturbation.ext (funext fun u ↦ funext fun z ↦ ContinuousLinearMap.ext fun e ↦ ?_)
  refine (congrArg (· e) ((toFamily p x).regPerturbation_toFun_apply w u z)).trans
    (Eq.trans ?_ (congrArg (· e) (x.regPerturbation_toFun_apply w u z)).symm)
  simp only [add_apply]
  refine congrArg₂ (· + ·) (((toFamily p x).frozenPerturbation_toFun_apply u z e).trans
    (Eq.trans ?_ (x.frozenPerturbation_toFun_apply u z e).symm))
    (((toFamily p x).markPerturbation_toFun_apply w u z e).trans
    (Eq.trans ?_ (x.markPerturbation_toFun_apply w u z e).symm))
  -- In both remaining goals the two sides are the same expression in the curve, structure and
  -- presentations of `x`, which are those of `toFamily p x` (`toFamily_curve`, `toFamily_p`,
  -- `toFamily_presentation`); these occur in the types of the terms, so `rw` cannot rewrite them.
  · rfl
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    refine ((toFamily p x).markTerm_apply w α z _ _ _).trans
      (Eq.trans ?_ (x.markTerm_apply w α z _ _ _).symm)
    rw [toFamily_markDirection]
    rfl

end ThickenedMap

/-- **The map at a parameter preserves the regular locus**: a point of the thickened space of the
constant family at `p` lies in its regular locus exactly when its image under
`thickenedToFamily A p` lies in the regular locus of `Jfam`. -/
theorem thickenedToFamily_mem_regLocus_iff (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    thickenedToFamily A p c ∈ regLocus Jfam β A ↔ c ∈ regLocus (fun _ : PUnit ↦ Jfam p) β A := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickenedToFamily_mk, mk_mem_regLocus_iff, mk_mem_regLocus_iff]
  refine and_congr (ThickenedMap.subsingleton_aut_toFamily_iff p x) (exists_congr fun w ↦ ?_)
  -- The curve, map and vectors of `toFamily p x` are those of `x` (`ThickenedMap.toFamily_curve`,
  -- `toFamily_u`, `toFamily_e`), and its perturbation term is that of `x`
  -- (`ThickenedMap.toFamily_regPerturbation`). The curve and the presentations occur in the types
  -- of the perturbation term and of `w`, so `rw` cannot rewrite them.
  exact Iff.of_eq (congrArg (fun η ↦ IsRegularAt x.curve.data η x.u x.e)
    (ThickenedMap.toFamily_regPerturbation p x w))

/-- The regular locus of the constant family at `p` is the preimage under `thickenedToFamily A p`
of the regular locus of `Jfam`. -/
theorem preimage_thickenedToFamily_regLocus :
    thickenedToFamily A p ⁻¹' regLocus Jfam β A =
      regLocus (g := g) (n := n) (fun _ : PUnit ↦ Jfam p) β A :=
  Set.ext (thickenedToFamily_mem_regLocus_iff p)

/-- **The regular locus at a parameter is the fibre of the regular locus**: the image under
`thickenedToFamily A p` of the regular locus of the constant family at `p` is the set of points of
the regular locus of `Jfam` with parameter `p`. -/
theorem image_thickenedToFamily_regLocus :
    thickenedToFamily A p '' regLocus (g := g) (n := n) (fun _ : PUnit ↦ Jfam p) β A =
      regLocus Jfam β A ∩ thickened.param A ⁻¹' {p} := by
  rw [← preimage_thickenedToFamily_regLocus, Set.image_preimage_eq_inter_range,
    range_thickenedToFamily]

end StableMap

end SymplecticGeometry

end
