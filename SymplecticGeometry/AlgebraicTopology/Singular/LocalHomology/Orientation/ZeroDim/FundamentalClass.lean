/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift

/-!
# The fundamental class of a finite set of signed points

Let `M` be a compact space modelled on a zero-dimensional real normed space `E`; it is discrete,
hence finite. A sign `s x = ±1` at every point gives Tau Ceti's homological orientation
`TauCeti.HomologicalOrientation.ofUnits hE s`. Its fundamental class is the signed sum of the
point classes, `[M] = ∑ₓ s x • [x]` in `H₀(M; ℤ)`
(`TauCeti.HomologicalOrientation.fundamentalClass_ofUnits`): the image of the right side in the
local homology at `y` is `s y` times the class of `y`, since the class of every other point
vanishes there, and the fundamental class is the unique class with these images. A map
`f : M → X` sends it to `f_*[M] = ∑ₓ s x • [f x]`
(`TauCeti.HomologicalOrientation.mapFundamentalClass_ofUnits`).

Pairing with this image is then the signed sum of the values at the image points: for a
degree-zero class `c` on `X` with values in any abelian group, `⟨c, f_*[M]⟩ = ∑ₓ s x • c(f x)`,
where `c(y)` is the Kronecker pairing of `c` with the class of `y`
(`TauCeti.HomologicalOrientation.evalFundamentalClass_ofUnits`). The unit class
`1 ∈ H⁰(M; ℤ)` has the value `1` at every point
(`TauCeti.singularHomology₀Section_singularKronecker_integralCohomologyOne_apply`), so it pairs
with `[M]` to the sum of the signs, and to the number of points `Nat.card M` when every sign is
`+1`.

A smooth orientation `o` of a zero-dimensional manifold gives the homological orientation
`o.toHomologicalOrientationOfZeroDim`, which is `ofUnits` of the sign of the tangent orientation
at each point (`TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits`), so
the formulas above apply to it after a rewrite; for instance, when `o` is positive at every point
the unit class pairs to `Nat.card M`. Together these extend Tau Ceti's
`TauCeti.Manifold.Orientation.fundamentalClass_toHomologicalOrientationOfZeroDim_of_subsingleton`
from one point to finitely many.

## Main results

* `TauCeti.HomologicalOrientation.fundamentalClass_ofUnits`: `[M] = ∑ₓ s x • [x]`.
* `TauCeti.HomologicalOrientation.mapFundamentalClass_ofUnits`: `f_*[M] = ∑ₓ s x • [f x]`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_ofUnits`:
  `⟨c, f_*[M]⟩ = ∑ₓ s x • c(f x)` for a degree-zero class `c`, and
  `TauCeti.HomologicalOrientation.evalFundamentalClass_ofUnits_id`: `⟨c, [M]⟩ = ∑ₓ s x • c(x)`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_ofUnits_integralCohomologyOne`:
  `⟨1, [M]⟩ = ∑ₓ s x`, and
  `TauCeti.HomologicalOrientation.evalFundamentalClass_ofUnits_one_eq_card`:
  `⟨1, [M]⟩ = Nat.card M` when every sign is `+1`.
* `TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits`: the homological
  orientation of a smooth orientation is given by its signs.
* `TauCeti.Manifold.Orientation.evalFundamentalClass_toHomologicalOrientationOfZeroDim_eq_card`:
  `⟨1, [M]⟩ = Nat.card M` for a smooth orientation that is positive at every point.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M] {X : Type} [TopologicalSpace X]

/-- **The fundamental class of a finite set of signed points.** For a compact space `M` modelled
on a zero-dimensional space, the fundamental class of the homological orientation given by signs
`s x = ±1` is `∑ₓ s x • [x]`, the signed sum of the classes of the points in `H₀(M; ℤ)`. -/
theorem fundamentalClass_ofUnits [Fintype M] (hE : finrank ℝ E = 0) (s : M → ℤˣ) :
    (ofUnits hE s).fundamentalClass hE =
      ∑ x, (s x : ℤ) • singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of M) x 1 := by
  symm
  apply eq_fundamentalClass
  intro y
  rw [coe_ofUnits_apply]
  -- `singularHomology₀Section` lands in `singularHomologyFunctor`, which is by definition the
  -- homology of the singular chain complex, the source of `singularHomologyToLocalHomology`;
  -- `refine` sees through this, where `rw [map_sum]` does not.
  refine (map_sum (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) y 0) _ _).trans
    ((Finset.sum_eq_single y (fun x _ hx ↦ ?_) (by simp)).trans ?_)
  · refine (map_zsmul _ _ _).trans ?_
    rw [singularHomologyToLocalHomology_singularHomology₀Section,
      localHomologyPointClass_eq_zero_of_notMem _ (Set.mem_singleton_iff.not.2 hx)]
    exact zsmul_zero _
  · refine (map_zsmul _ _ _).trans ?_
    rw [singularHomologyToLocalHomology_singularHomology₀Section]

/-- **The image of the fundamental class of signed points.** For the homological orientation of
a compact zero-dimensional `M` given by signs `s x = ±1` and a map `f : M → X`, the image of the
fundamental class is `f_*[M] = ∑ₓ s x • [f x]` in `H₀(X; ℤ)`. -/
theorem mapFundamentalClass_ofUnits [Fintype M] (hE : finrank ℝ E = 0) (s : M → ℤˣ)
    (f : C(M, X)) :
    (ofUnits hE s).mapFundamentalClass hE f =
      ∑ x, (s x : ℤ) • singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of X) (f x) 1 := by
  rw [mapFundamentalClass_def, fundamentalClass_ofUnits, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_zsmul]
  exact congrArg _ (ConcreteCategory.congr_hom
    (singularHomology₀Section_naturality (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom f) x) 1)

/-- **The pairing with the image of the fundamental class of signed points.** For the homological
orientation of a compact zero-dimensional `M` given by signs `s x = ±1` and a map `f : M → X`,
the pairing of a degree-zero class `c` on `X`, with values in any abelian group `V`, with
`f_*[M]` is `∑ₓ s x • c(f x)`, where `c(y)` is the Kronecker pairing of `c` with the class of
the point `y`. -/
theorem evalFundamentalClass_ofUnits [Fintype M] (hE : finrank ℝ E = 0) (s : M → ℤˣ)
    (V : ModuleCat.{0} ℤ) (f : C(M, X))
    (c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V 0) :
    (ofUnits hE s).evalFundamentalClass hE V f c =
      ∑ x, (s x : ℤ) • (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of X) (f x) ≫ (TopCat.of X).singularKronecker ℤ 0 c).hom 1 := by
  rw [evalFundamentalClass_apply, mapFundamentalClass_ofUnits, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **The pairing with the fundamental class of signed points.** For the homological orientation
of a compact zero-dimensional `M` given by signs `s x = ±1`, the pairing of a degree-zero class
`c`, with values in any abelian group `V`, with the fundamental class is `∑ₓ s x • c(x)`, where
`c(x)` is the Kronecker pairing of `c` with the class of the point `x`. -/
theorem evalFundamentalClass_ofUnits_id [Fintype M] (hE : finrank ℝ E = 0) (s : M → ℤˣ)
    (V : ModuleCat.{0} ℤ)
    (c : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V 0) :
    (ofUnits hE s).evalFundamentalClass hE V (ContinuousMap.id M) c =
      ∑ x, (s x : ℤ) • (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of M) x ≫ (TopCat.of M).singularKronecker ℤ 0 c).hom 1 :=
  evalFundamentalClass_ofUnits hE s V (ContinuousMap.id M) c

/-- **The unit class pairs to the sum of the signs.** For the homological orientation of a
compact zero-dimensional `M` given by signs `s x = ±1`, `⟨1, [M]⟩ = ∑ₓ s x`. -/
theorem evalFundamentalClass_ofUnits_integralCohomologyOne [Fintype M]
    (hE : finrank ℝ E = 0) (s : M → ℤˣ) :
    (ofUnits hE s).evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M)
        (TopCat.of M).integralCohomologyOne = ∑ x, (s x : ℤ) := by
  rw [evalFundamentalClass_ofUnits_id]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [singularHomology₀Section_singularKronecker_integralCohomologyOne_apply, smul_eq_mul, mul_one]

/-- **The unit class counts the points.** For the homological orientation of a compact
zero-dimensional `M` with every sign `+1`, `⟨1, [M]⟩ = Nat.card M`. -/
theorem evalFundamentalClass_ofUnits_one_eq_card (hE : finrank ℝ E = 0) :
    (ofUnits hE (1 : M → ℤˣ)).evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M)
        (TopCat.of M).integralCohomologyOne = Nat.card M := by
  have : Subsingleton E := finrank_zero_iff.1 hE
  have : DiscreteTopology M := ChartedSpace.discreteTopology (H := E) M
  have : Fintype M := have := finite_of_compact_of_discrete (X := M); Fintype.ofFinite M
  rw [evalFundamentalClass_ofUnits_integralCohomologyOne]
  simp

end HomologicalOrientation

namespace Manifold.Orientation

variable {M E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace E M]

open Classical in
/-- The homological orientation of a zero-dimensional smooth orientation `o` is the one given by
the signs of `o`: `+1` at the points where the tangent orientation is the positive one, `-1`
elsewhere. -/
theorem toHomologicalOrientationOfZeroDim_eq_ofUnits (o : Manifold.Orientation I M (Fin 0)) :
    o.toHomologicalOrientationOfZeroDim = HomologicalOrientation.ofUnits o.finrank_eq_zero
      fun x ↦ if o.orientationAt x = positiveOrientation then 1 else -1 := by
  refine HomologicalOrientation.ext fun x ↦ Subtype.ext ?_
  rw [toHomologicalOrientationOfZeroDim_apply, localOrientationOfZeroDim_coe,
    HomologicalOrientation.coe_ofUnits_apply]
  split_ifs <;> simp

open Classical in
/-- **The unit class counts the points of a positively oriented finite set.** For a compact
zero-dimensional manifold with a smooth orientation `o` that is the positive one at every point,
the unit class `1 ∈ H⁰(M; ℤ)` pairs to `Nat.card M` with the fundamental class. -/
theorem evalFundamentalClass_toHomologicalOrientationOfZeroDim_eq_card
    [CompactSpace M] (o : Manifold.Orientation I M (Fin 0))
    (ho : ∀ x, o.orientationAt x = positiveOrientation) :
    o.toHomologicalOrientationOfZeroDim.evalFundamentalClass o.finrank_eq_zero
        (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) (TopCat.of M).integralCohomologyOne =
      Nat.card M := by
  have hs : (fun x ↦ if o.orientationAt x = positiveOrientation then 1 else -1 : M → ℤˣ) = 1 :=
    funext fun x ↦ by simp [ho x]
  rw [toHomologicalOrientationOfZeroDim_eq_ofUnits o, hs,
    HomologicalOrientation.evalFundamentalClass_ofUnits_one_eq_card]

end Manifold.Orientation

end TauCeti

end
