/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Circle.Orbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Orbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Gysin
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.ThomCocycle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Euler class of the Borel line bundle near an orbit

Let `Circle` act continuously on a Hausdorff space `X`, and let `x : X` be a point whose
stabilizer has order (`Nat.card`) a unit of the commutative ring `R`. The Borel construction of the
orbit $O$ of `x` has no singular cohomology with coefficients in `R` in degree $2$
(`circleBorel.subsingleton_singularCohomology_succ_orbit`). So for a circle pair `P` with an
equivariant map `f : P ⟶ (O, ∅)`, the Euler class of the Borel line bundle of `P`, taken of the
class of the Thom cocycle `circleBorel.thomCocycle R P`, vanishes: it is the pull-back along
`f` of that of the orbit (`circleBorel.singularCohomologyMap_eulerClass_thomCocycle`), which lies
in that cohomology group (`circleBorel.eulerClass_thomCocycle_eq_zero_of_hom_orbit`).

When `X` is moreover locally compact and the stabilizer is finite, the orbit has an invariant
compact neighbourhood `K` with an equivariant retraction onto it
(`exists_equivariant_retraction_orbit`), so the Euler class of the circle pair $(K, \emptyset)$
vanishes (`circleBorel.eulerClass_eq_zero_near_orbit`), for every such ring `R`.

The Euler class is the one that the Gysin map of the exact sequence of the equivariant chains caps
with (`circleChains.gysin_eq_capEulerClass`). So, for such a pair, the map
`CochainComplex.mappingCone.inr` of that sequence is zero on homology in negative cochain degrees
(`circleChains.homologyMap_inr_eq_zero_of_hom_orbit`), and the transfer to $E(Y)$ that follows it
in the sequence is injective there (`circleChains.mono_homologyMap_triangle_mor₃_of_hom_orbit`):
in those degrees the long exact sequence breaks into short exact ones.

## Main results

* `SymplecticGeometry.circleBorel.eulerClass_thomCocycle_eq_zero_of_hom_orbit`: the Euler class
  vanishes for a circle pair with an equivariant map to the orbit.
* `SymplecticGeometry.circleBorel.eulerClass_eq_zero_near_orbit`: it vanishes on an invariant
  compact neighbourhood of the orbit.
* `SymplecticGeometry.circleChains.homologyMap_inr_eq_zero_of_hom_orbit` and
  `SymplecticGeometry.circleChains.mono_homologyMap_triangle_mor₃_of_hom_orbit`: the Gysin map
  vanishes, and the transfer to $E(Y)$ is injective on homology, for such a pair.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Lemma 8.1.3][Pardon2016]
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Module MulAction Set Topology TauCeti

namespace SymplecticGeometry

namespace circleBorel

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- **The Euler class vanishes over an orbit.** Let `Circle` act continuously on a Hausdorff space
`X`, and let `x : X` be a point whose stabilizer has order (`Nat.card`) a unit of the commutative
ring `R`. For a circle pair `P` with an equivariant map `f` to the circle pair $(O, \emptyset)$ of
the orbit $O$ of `x`, the Euler class `TauCeti.eulerClass` of the Borel line bundle of `P`, taken
of the class of the Thom cocycle `thomCocycle R P`, is zero. -/
theorem eulerClass_thomCocycle_eq_zero_of_hom_orbit [T2Space X] (x : X) (R : Type u) [CommRing R]
    (h : IsUnit (Nat.card (stabilizer Circle x) : R)) {P : CirclePair.{u}}
    (f : P ⟶ CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _) :
    eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ) (lineBundle P) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _ (thomCocycle R P)) = 0 := by
  have hs := subsingleton_singularCohomology_succ_orbit x R R h 1
  have hd : 1 + 1 = finrank ℝ (ULift.{u} ℂ) := by simp
  rw [hd, baseSpace_def] at hs
  rw [← singularCohomologyMap_eulerClass_thomCocycle R f,
    Subsingleton.elim (eulerClass _ _ _ _ _ _ _) 0, map_zero]

/-- **The Euler class vanishes near an orbit.** Let `Circle` act continuously on a locally compact
Hausdorff space `X`, and let `p : X` have a finite stabilizer. Then the orbit of `p` has an
invariant compact neighbourhood `K` such that, for every commutative ring `R` in which the order of
the stabilizer is a unit, the Euler class `TauCeti.eulerClass` of the Borel line bundle of the
circle pair $(K, \emptyset)$, taken of the class of the Thom cocycle `thomCocycle R`, is zero.
This is a step of the proof of [Pardon2016], Lemma 8.1.3: `K` is a neighbourhood with an
equivariant retraction onto the orbit (`exists_equivariant_retraction_orbit`). -/
theorem eulerClass_eq_zero_near_orbit [LocallyCompactSpace X] [T2Space X] (p : X)
    [Finite (stabilizer Circle p)] :
    ∃ K : SubMulAction Circle X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ (orbit Circle p) ∧
      ∀ (R : Type u) [CommRing R], IsUnit (Nat.card (stabilizer Circle p) : R) →
        eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ)
          (lineBundle (CirclePair.of (TopCat.of K) ∅ fun _ ↦ mapsTo_empty _ _)) _
          ((TopPair.singularCochainComplex (thomPair (ULift.{u} ℂ)
            (lineBundle (CirclePair.of (TopCat.of K) ∅ fun _ ↦ mapsTo_empty _ _)))
              (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _
                (thomCocycle R (CirclePair.of (TopCat.of K) ∅ fun _ ↦ mapsTo_empty _ _))) = 0 := by
  obtain ⟨K, hK, hOK, r, hr, -⟩ := exists_equivariant_retraction_orbit p
  exact ⟨K, hK, hOK, fun R _ h ↦ eulerClass_thomCocycle_eq_zero_of_hom_orbit p R h
    (CirclePair.ofHom (TopCat.ofHom r) hr (mapsTo_empty _ _))⟩

end circleBorel

namespace circleChains

open HomologicalComplex CochainComplex circleBorel

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] (x : X) (R : Type u) [CommRing R] (h : IsUnit (Nat.card (stabilizer Circle x) : R))
  {P : CirclePair.{u}}

include h in
/-- **The Gysin map vanishes over an orbit.** Let `Circle` act continuously on a Hausdorff space
`X`, and let `x : X` be a point whose stabilizer has order (`Nat.card`) a unit of the commutative
ring `R`. For a circle pair `P` with an equivariant map `f` to the circle pair $(O, \emptyset)$ of
the orbit $O$ of `x`, the map `inr` of the exact sequence of the equivariant chains, from the
homology of the Borel chains to that of `(circleChains R).obj P`, is zero in every cochain degree
$-(j+1)$: through `homologyIso`, it is the Gysin map
$H_{j+2}(B(Y), B(Y'); R) \to H_j(B(Y), B(Y'); R)$, the cap product with the Euler class
(`gysin_eq_capEulerClass`), which vanishes (`eulerClass_thomCocycle_eq_zero_of_hom_orbit`). -/
theorem homologyMap_inr_eq_zero_of_hom_orbit
    (f : P ⟶ CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _) (j : ℕ) :
    homologyMap (inr R P) (-((j : ℤ) + 1)) = 0 := by
  have hg := gysin_eq_capEulerClass R P j
  rw [eulerClass_thomCocycle_eq_zero_of_hom_orbit x R h f] at hg
  -- The zero class lies in the cohomology of the Borel base written as `TopCat.of` of the orbit
  -- space, the cap product takes it in that of `(base.obj P).fst`; the two agree only after
  -- unfolding `base`, so `rw` cannot match the cap product of zero.
  erw [LinearMap.map_zero] at hg
  simpa using hg

include h in
/-- **The transfer to $E(Y)$ is injective over an orbit.** Under the hypotheses of
`homologyMap_inr_eq_zero_of_hom_orbit`, the transfer to $E(Y)$ (the third map of the mapping cone
triangle of the Borel chain map), from the homology of `(circleChains R).obj P` in cochain degree
$-(j+1)$, which is $H^{S^1}_j(Y, Y')$, to $H_{j+1}(E(Y), E(Y'); R)$, is injective: the map before
it in the exact sequence (`exact_transfer`) is zero. -/
theorem mono_homologyMap_triangle_mor₃_of_hom_orbit
    (f : P ⟶ CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _) (j : ℕ) :
    Mono (homologyMap (mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ (-((j : ℤ) + 1))) := by
  have h0 := homologyMap_inr_eq_zero_of_hom_orbit x R h f j
  rw [inr_def] at h0
  exact (exact_transfer R P _).mono_g h0

end circleChains

end SymplecticGeometry

end
