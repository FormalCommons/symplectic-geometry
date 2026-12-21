/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoveringDimension
public import SymplecticGeometry.GroupTheory.GroupAction.Orbit
public import SymplecticGeometry.Topology.Category.CirclePair.EmptySubspace
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Orbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Gysin
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.ThomCocycle
public import TauCeti.Topology.Algebra.ConstMulAction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Topology.Circle.Orbit
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Projection
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Excision

/-!
# The Euler class of the Borel line bundle and equivariant homology near an orbit

Let `Circle` act continuously on a Hausdorff space `X`, and let `x : X` be a point whose
stabilizer has order (`Nat.card`) a unit of the commutative ring `R`. The Borel construction of the
orbit $O$ of `x` has no singular cohomology with coefficients in `R` in degree $2$
(`circleBorel.subsingleton_singularCohomology_succ_orbit`). Let `P` be a circle pair with pair
$(Y, Y')$ and `f : (Y, ∅) ⟶ (O, ∅)` an equivariant map, where $(Y, \emptyset)$ is
`CirclePair.fstPair P`. Then the Euler class of the Borel line bundle of `P`, taken of the class of
the Thom cocycle `circleBorel.thomCocycle R P`, vanishes, whatever $Y'$
(`circleBorel.eulerClass_thomCocycle_eq_zero_of_hom_orbit`). The Euler class is natural
(`circleBorel.singularCohomologyMap_eulerClass_thomCocycle`). So that of $(Y, \emptyset)$ is the
pull-back along `f` of a class in that zero group. It is also the pull-back of that of `P` along
the map of `CirclePair.fstPairHom P : (Y, ∅) ⟶ P` on Borel constructions, which is a
homeomorphism.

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

Since the projection $E(Y) \to Y$ is a quasi-isomorphism of pairs
(`circleChains.quasiIso_chainsFunctor_map_proj`), these short exact sequences compare the
equivariant homology $H^{S^1}_j(Y, Y')$, the homology of `(circleChains R).obj P` in cochain degree
$-(j+1)$, with the singular homology of $(Y, Y')$ itself. The transfer `circleChains.transfer` is
injective on $H^{S^1}_j(Y, Y')$ (`circleChains.mono_homologyMap_transfer_app_of_hom_orbit`), so
$H^{S^1}_j(Y, Y')$ is zero when $H_{j+1}(Y, Y'; R)$ is
(`circleChains.isZero_homology_of_hom_orbit_of_isZero_singularHomology_succ`). It is also zero when
$H_j(Y, Y'; R)$ is (`circleChains.isZero_homology_of_hom_orbit_of_isZero_singularHomology`), since
it is $H_j(B(Y), B(Y'); R)$, a quotient of $H_j(E(Y), E(Y'); R)$. And when
$H^{S^1}_{j+1}(Y, Y')$ is zero, the transfer is an isomorphism from $H^{S^1}_j(Y, Y')$ onto
$H_{j+1}(Y, Y'; R)$ (`circleChains.isIso_homologyMap_transfer_app_of_hom_orbit`).

For a topological manifold `M` of dimension $m$ without boundary, these give the equivariant
local homology at the orbit $O$ of a point `p` with a finite stabilizer whose order is a unit of
`R` (`circleChains_localHomology_orbit`). Excision for the equivariant chains
(`circleChains.isIso_homologyMap_map_subMulAction`) and for singular homology
(`CirclePair.isIso_singularHomologyMap_forget_map_subMulAction`) carries $(M, M \setminus O)$ to
$(K, K \setminus O)$, where `K` is an invariant compact neighbourhood with an equivariant
retraction onto $O$, to which the results above apply. The local homology
$H_\bullet(M, M \setminus O; R)$ lives in degrees $m - 1$ and $m$, since $O$ is homeomorphic to
the circle (`isZero_localHomology_of_homeomorph_circle`). So $H^{S^1}_j(M, M \setminus O)$
vanishes unless $j + 1 = m$, and the transfer is an isomorphism onto $H_{j+1}(M, M \setminus O; R)$
for $j + 2 \ne m$; the transfer is natural (`circleChains.transfer_naturality`), so this passes
from $(K, K \setminus O)$ to $(M, M \setminus O)$. In degree $m - 1$, duality
(`localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`) identifies
$H_m(M, M \setminus O; R)$ with $\check H^0$ of the orientation sheaf on the orbit
(`circleChainsOrbitIsoCechCohomology`).

## Main results

* `SymplecticGeometry.circleBorel.eulerClass_thomCocycle_eq_zero_of_hom_orbit`: the Euler class
  vanishes for a circle pair whose ambient space has an equivariant map to the orbit.
* `SymplecticGeometry.circleBorel.eulerClass_eq_zero_near_orbit`: it vanishes on an invariant
  compact neighbourhood of the orbit.
* `SymplecticGeometry.circleChains.homologyMap_inr_eq_zero_of_hom_orbit` and
  `SymplecticGeometry.circleChains.mono_homologyMap_triangle_mor₃_of_hom_orbit`: the Gysin map
  vanishes, and the transfer to $E(Y)$ is injective on homology, for such a pair.
* `SymplecticGeometry.circleChains.isZero_homology_of_hom_orbit_of_isZero_singularHomology_succ`,
  `SymplecticGeometry.circleChains.isZero_homology_of_hom_orbit_of_isZero_singularHomology` and
  `SymplecticGeometry.circleChains.isIso_homologyMap_transfer_app_of_hom_orbit`: for such a pair,
  the equivariant homology vanishes with the homology of the pair, in the same degree or one degree
  up, and the transfer is an isomorphism on homology where the equivariant homology one degree up
  vanishes.
* `SymplecticGeometry.circleChains_localHomology_orbit` and
  `SymplecticGeometry.circleChainsOrbitIsoCechCohomology`: the equivariant local homology of a
  manifold at an orbit vanishes outside degree $m - 1$, and the transfer identifies it there with
  $\check H^0$ of the orbit with coefficients in the orientation sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proofs of Lemmas 8.1.3 and
  8.1.4][Pardon2016]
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
ring `R`. Let `P` be a circle pair with pair $(Y, Y')$, and `f` an equivariant map from the circle
pair $(Y, \emptyset)$ (`CirclePair.fstPair P`) to the circle pair $(O, \emptyset)$ of the orbit
$O$ of `x`. Then the Euler class `TauCeti.eulerClass` of the Borel line bundle of `P`, taken of the
class of the Thom cocycle `thomCocycle R P`, is zero, whatever the subspace $Y'$. -/
theorem eulerClass_thomCocycle_eq_zero_of_hom_orbit [T2Space X] (x : X) (R : Type u) [CommRing R]
    (h : IsUnit (Nat.card (stabilizer Circle x) : R)) {P : CirclePair.{u}}
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) :
    eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ) (lineBundle P) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _ (thomCocycle R P)) = 0 := by
  have hs := subsingleton_singularCohomology_succ_orbit x R R h 1
  have hd : 1 + 1 = finrank ℝ (ULift.{u} ℂ) := by simp
  rw [hd, baseSpace_def] at hs
  -- The Euler class of `(Y, ∅)` is zero: it is pulled back along `f` from a zero group.
  have h₀ := singularCohomologyMap_eulerClass_thomCocycle R f
  rw [Subsingleton.elim (eulerClass _ _ _ _ _ _ _) 0, map_zero,
    ← singularCohomologyMap_eulerClass_thomCocycle R (CirclePair.fstPairHom P)] at h₀
  -- It is the pull-back of that of `P` along a homeomorphism of Borel constructions.
  have : IsIso (TopCat.ofHom (orbitSpaceMap (CirclePair.fstPairHom P))) := by
    rw [← baseSpaceMap_def]
    -- Instance search does not find `isIso_baseSpaceMap` here, so its argument is given.
    exact isIso_baseSpaceMap (f := CirclePair.fstPairHom P)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance (h₀.symm.trans (map_zero _).symm)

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
          (lineBundle (CirclePair.ofSpace (TopCat.of K))) _
          ((TopPair.singularCochainComplex (thomPair (ULift.{u} ℂ)
            (lineBundle (CirclePair.ofSpace (TopCat.of K))))
              (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _
                (thomCocycle R (CirclePair.ofSpace (TopCat.of K)))) = 0 := by
  obtain ⟨K, hK, hOK, r, hr, -⟩ := exists_equivariant_retraction_orbit p
  exact ⟨K, hK, hOK, fun R _ h ↦ eulerClass_thomCocycle_eq_zero_of_hom_orbit p R h
    (CirclePair.fstPairHom _ ≫ CirclePair.ofSpaceHom (TopCat.ofHom r) hr)⟩

end circleBorel

namespace circleChains

open HomologicalComplex CochainComplex Limits circleBorel
open scoped CategoryTheory.Prod

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] (x : X) (R : Type u) [CommRing R] (h : IsUnit (Nat.card (stabilizer Circle x) : R))
  {P : CirclePair.{u}}

include h in
/-- **The Gysin map vanishes over an orbit.** Let `Circle` act continuously on a Hausdorff space
`X`, and let `x : X` be a point whose stabilizer has order (`Nat.card`) a unit of the commutative
ring `R`. Let `P` be a circle pair with pair $(Y, Y')$, and `f` an equivariant map from the circle
pair $(Y, \emptyset)$ (`CirclePair.fstPair P`) to the circle pair $(O, \emptyset)$ of the orbit
$O$ of `x`, whatever the subspace $Y'$. Then the map `inr` of the exact sequence of the
equivariant chains, from the homology of the Borel chains to that of `(circleChains R).obj P`, is
zero in every cochain degree $-(j+1)$: through `homologyIso`, it is the Gysin map
$H_{j+2}(B(Y), B(Y'); R) \to H_j(B(Y), B(Y'); R)$, the cap product with the Euler class
(`gysin_eq_capEulerClass`), which vanishes (`eulerClass_thomCocycle_eq_zero_of_hom_orbit`). -/
theorem homologyMap_inr_eq_zero_of_hom_orbit
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ) :
    homologyMap (inr R P) (-((j : ℤ) + 1)) = 0 :=
  homologyMap_inr_eq_zero_of_eulerClass_eq_zero R P j
    (eulerClass_thomCocycle_eq_zero_of_hom_orbit x R h f)

include h in
/-- **The transfer to $E(Y)$ is injective over an orbit.** Under the hypotheses of
`homologyMap_inr_eq_zero_of_hom_orbit`, the transfer to $E(Y)$ (the third map of the mapping cone
triangle of the Borel chain map), from the homology of `(circleChains R).obj P` in cochain degree
$-(j+1)$, which is $H^{S^1}_j(Y, Y')$, to $H_{j+1}(E(Y), E(Y'); R)$, is injective: the map before
it in the exact sequence (`exact_transfer`) is zero. -/
theorem mono_homologyMap_triangle_mor₃_of_hom_orbit
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ) :
    Mono (homologyMap (mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ (-((j : ℤ) + 1))) :=
  mono_homologyMap_triangle_mor₃_of_eulerClass_eq_zero R P j
    (eulerClass_thomCocycle_eq_zero_of_hom_orbit x R h f)

include h in
/-- **The transfer is injective over an orbit.** Under the hypotheses of
`homologyMap_inr_eq_zero_of_hom_orbit`, the transfer `circleChains.transfer` is injective on
homology in cochain degree $-(j+1)$, from $H^{S^1}_j(Y, Y')$ to $H_{j+1}(Y, Y'; R)$: it is the
transfer to $E(Y)$, which is injective there (`mono_homologyMap_triangle_mor₃_of_hom_orbit`),
followed by the map that the projection $E(Y) \to Y$ induces, an isomorphism on homology
(`quasiIso_chainsFunctor_map_proj`). -/
theorem mono_homologyMap_transfer_app_of_hom_orbit
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ) :
    Mono (homologyMap ((transfer R).app P) (-((j : ℤ) + 1))) := by
  have hm := mono_homologyMap_triangle_mor₃_of_hom_orbit x R h f j
  have := quasiIso_chainsFunctor_map_proj 1 (ModuleCat.of R R) P
  have : IsIso (homologyMap (((chainsFunctor (ModuleCat.{u} R) 1).map
      (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (proj.app P)))⟦(1 : ℤ)⟧')
        (-((j : ℤ) + 1))) := inferInstance
  rw [homologyMap_transfer_app]
  -- `hm` is stated for the homology of the mapping cone, and the first map of the composite out
  -- of that of `(circleChains R).obj P`, which is that cone by definition, so instance search
  -- does not match them.
  exact @mono_comp _ _ _ _ _ _ hm _ _

include h in
/-- **Over an orbit, equivariant homology vanishes with the homology of the pair one degree up.**
Under the hypotheses of `homologyMap_inr_eq_zero_of_hom_orbit`, if $H_{j+1}(Y, Y'; R) = 0$, then
the homology of `(circleChains R).obj P` in cochain degree $-(j+1)$, which is
$H^{S^1}_j(Y, Y')$, is zero: the transfer maps it injectively into $H_{j+1}(Y, Y'; R)$
(`mono_homologyMap_transfer_app_of_hom_orbit`). -/
theorem isZero_homology_of_hom_orbit_of_isZero_singularHomology_succ
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ)
    (hY : IsZero ((CirclePair.forget.obj P).singularHomology (ModuleCat.of R R) (j + 1))) :
    IsZero (((circleChains R).obj P).homology (-((j : ℤ) + 1))) := by
  have := mono_homologyMap_transfer_app_of_hom_orbit x R h f j
  exact IsZero.of_mono (homologyMap ((transfer R).app P) _)
    (isZero_homology_shift_chainsFunctor_obj _ _ j hY)

include h in
/-- **Over an orbit, equivariant homology vanishes with the homology of the pair in the same
degree.** Under the hypotheses of `homologyMap_inr_eq_zero_of_hom_orbit`, if
$H_j(Y, Y'; R) = 0$, then the homology of `(circleChains R).obj P` in cochain degree $-(j+1)$,
which is $H^{S^1}_j(Y, Y')$, is zero. By `homologyIso` it is $H_j(B(Y), B(Y'); R)$, onto which
$\pi_*$ maps $H_j(E(Y), E(Y'); R) \cong H_j(Y, Y'; R)$ (`exact_borelChainMap`): the next map
`inr` of the exact sequence vanishes, by `homologyMap_inr_eq_zero_of_hom_orbit` for $j \ge 2$
and because its target is zero (`isZero_homology_obj`) for $j \le 1$. -/
theorem isZero_homology_of_hom_orbit_of_isZero_singularHomology
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ)
    (hY : IsZero ((CirclePair.forget.obj P).singularHomology (ModuleCat.of R R) j)) :
    IsZero (((circleChains R).obj P).homology (-((j : ℤ) + 1))) := by
  have hg : homologyMap (mappingCone.inr
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))) (1 - j) = 0 := by
    rcases Nat.lt_or_ge j 2 with hj | hj
    · exact (isZero_homology_obj R P (by omega)).eq_of_tgt _ _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hi : (1 : ℤ) - ((i + 2 : ℕ) : ℤ) = -((i : ℤ) + 1) := by push_cast; ring
      rw [hi, ← inr_def]
      exact homologyMap_inr_eq_zero_of_hom_orbit x R h f i
  have := (exact_borelChainMap R P (1 - j)).epi_f hg
  have := quasiIso_chainsFunctor_map_proj 1 (ModuleCat.of R R) P
  -- $H_j(E(Y), E(Y'); R)$ is zero, since the projection to $Y$ is a quasi-isomorphism.
  have hE : IsZero (((chainsFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R, CirclePair.forget.obj (total.obj P))).homology (1 - j)) :=
    (asIso (homologyMap ((chainsFunctor (ModuleCat.{u} R) 1).map
      (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (proj.app P))) (1 - j)) ≪≫
      chainsFunctorHomologyIso 1 _ _ j rfl).isZero_iff.2 hY
  have hB := (chainsFunctorHomologyIso 1 _ _ j rfl).isZero_iff.1
    (IsZero.of_epi (homologyMap ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))
      (1 - j)) hE)
  refine ((homologyIso R j).app P).isZero_iff.2 ?_
  rwa [Functor.comp_obj, TopPair.singularHomologyFunctor_obj]

include h in
/-- **Over an orbit, the transfer is an isomorphism on homology** when the equivariant homology
one degree up vanishes. Under the hypotheses of `homologyMap_inr_eq_zero_of_hom_orbit`, if the
homology of `(circleChains R).obj P` in cochain degree $-(j+2)$, which is
$H^{S^1}_{j+1}(Y, Y')$, is zero, then the transfer `circleChains.transfer` is an isomorphism on
homology in cochain degree $-(j+1)$, from $H^{S^1}_j(Y, Y')$ onto the homology of the shifted
chains there, which is $H_{j+1}(Y, Y'; R)$. The transfer to $E(Y)$ is injective there
(`mono_homologyMap_triangle_mor₃_of_hom_orbit`), and onto, since the next map $\pi_*$ of the
exact sequence (`exact_transfer_borelChainMap`) lands in $H_{j+1}(B(Y), B(Y'); R)$, which is
$H^{S^1}_{j+1}(Y, Y')$ by `homologyIso`. -/
theorem isIso_homologyMap_transfer_app_of_hom_orbit
    (f : CirclePair.fstPair P ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle x))) (j : ℕ)
    (hP : IsZero (((circleChains R).obj P).homology (-((j : ℤ) + 2)))) :
    IsIso (homologyMap ((transfer R).app P) (-((j : ℤ) + 1))) := by
  have hB : IsZero ((base.obj P).singularHomology (ModuleCat.of R R) (j + 1)) := by
    have e := (homologyIso R (j + 1)).app P
    rw [Functor.comp_obj, Functor.comp_obj, TopPair.singularHomologyFunctor_obj,
      show -(((j + 1 : ℕ) : ℤ) + 1) = -((j : ℤ) + 2) by push_cast; ring] at e
    exact e.isZero_iff.1 hP
  have := mono_homologyMap_triangle_mor₃_of_hom_orbit x R h f j
  have := (exact_transfer_borelChainMap R P (-((j : ℤ) + 1))).epi_f
    ((isZero_homology_shift_chainsFunctor_obj _ _ j hB).eq_of_tgt _ _)
  have hi : IsIso (homologyMap (mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ (-((j : ℤ) + 1))) :=
    isIso_of_mono_of_epi _
  have := quasiIso_chainsFunctor_map_proj 1 (ModuleCat.of R R) P
  have : IsIso (homologyMap (((chainsFunctor (ModuleCat.{u} R) 1).map
      (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (proj.app P)))⟦(1 : ℤ)⟧')
        (-((j : ℤ) + 1))) := inferInstance
  rw [homologyMap_transfer_app]
  -- As in `mono_homologyMap_transfer_app_of_hom_orbit`: `hi` is stated for the homology of the
  -- mapping cone, which is that of `(circleChains R).obj P` by definition.
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi _

end circleChains

section LocalHomology

open HomologicalComplex CochainComplex Limits circleChains
open scoped CategoryTheory.Prod

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [MulAction Circle M]
  [ContinuousSMul Circle M] {m : ℕ} (hm : Module.finrank ℝ E = m) (p : M)
  [Finite (stabilizer Circle p)] (R : Type u) [CommRing R]
  (h : IsUnit (Nat.card (stabilizer Circle p) : R))

include hm h in
/-- **Equivariant local homology at an orbit.** Let `Circle` act continuously on a topological
manifold `M` without boundary, charted on a real normed space of finite dimension `m`, and let
`p : M` have a finite stabilizer whose order is a unit of the commutative ring `R`. Let `O` be the
orbit of `p` and `P` the circle pair $(M, M \setminus O)$. Then the equivariant local homology
$H^{S^1}_j(M, M \setminus O)$, the homology of `(circleChains R).obj P` in cochain degree
$-(j+1)$, vanishes unless $j + 1 = m$, and the transfer `circleChains.transfer` is an isomorphism
from it onto $H_{j+1}(M, M \setminus O; R)$ whenever $j + 2 \ne m$, in particular for
$j + 1 = m$. In degree $j = m - 2$ the transfer goes from the zero group to
$H_{m-1}(M, M \setminus O; R)$, which need not vanish.

The vanishing is that of [Pardon2016], Lemma 8.1.4, where Pardon asks the action to be almost free
near `p` and here only the stabilizer of `p` is finite. For the remaining group, Pardon's lemma
gives an isomorphism onto $H^1(O; \mathfrak o_M)$, through the map
$\pi_* : H_{m-1}(M, M \setminus O) \to H^{S^1}_{m-1}(M, M \setminus O)$, which the library does not
state. The library instead uses the transfer ($\pi^!$) onto $H_m(M, M \setminus O; R)$ and duality
in degree $m$ (`circleChainsOrbitIsoCechCohomology`); `ERRATA.md` records the difference. -/
theorem circleChains_localHomology_orbit :
    (∀ j : ℕ, j + 1 ≠ m → IsZero (((circleChains R).obj (CirclePair.of (TopCat.of M)
      (orbit Circle p)ᶜ (fun g ↦ mapsTo_smul_compl_orbit p g))).homology (-((j : ℤ) + 1)))) ∧
    ∀ j : ℕ, j + 2 ≠ m → IsIso (homologyMap ((transfer R).app (CirclePair.of (TopCat.of M)
      (orbit Circle p)ᶜ (fun g ↦ mapsTo_smul_compl_orbit p g))) (-((j : ℤ) + 1))) := by
  have := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, -, hOK, r, hr, -⟩ := exists_equivariant_retraction_orbit p
  let B : SubMulAction Circle M := ⟨(orbit Circle p)ᶜ, fun g _ hx ↦ mapsTo_smul_compl_orbit p g hx⟩
  have hcov : interior (K : Set M) ∪ interior (B : Set M) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ orbit Circle p
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hOK hy)
    · exact Or.inr (interior_maximal subset_rfl
        (TauCeti.isCompact_orbit p).isClosed.isOpen_compl hy)
  -- The inclusion of circle pairs `(K, K ∖ O) ⟶ (M, M ∖ O)`.
  let ι := CirclePair.ofHom (X := TopCat.of K) (Y := TopCat.of M)
    (S := Subtype.val ⁻¹' (B : Set M)) (T := (B : Set M)) (hS := fun g _ hx ↦ B.smul_mem g hx)
    (hT := fun g _ hx ↦ B.smul_mem g hx) (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
  have hc (n : ℤ) : IsIso (homologyMap ((circleChains R).map ι) n) :=
    isIso_homologyMap_map_subMulAction R K B hcov n
  have hs (n : ℕ) : IsIso (TopPair.singularHomologyMap (CirclePair.forget.map ι)
      (ModuleCat.of R R) n) :=
    CirclePair.isIso_singularHomologyMap_forget_map_subMulAction _ K B hcov n
  -- The equivariant map from `(K, ∅)` to the orbit.
  let f : CirclePair.fstPair (CirclePair.of (TopCat.of K) (Subtype.val ⁻¹' (B : Set M))
      fun g _ hx ↦ B.smul_mem g hx) ⟶ CirclePair.ofSpace (TopCat.of (orbit Circle p)) :=
    (CirclePair.fstPairOfIsoOfSpace _ _ _).hom ≫ CirclePair.ofSpaceHom (TopCat.ofHom r) hr
  have hK (n : ℕ) (hn₁ : n + 1 ≠ m) (hn : n ≠ m) : IsZero ((CirclePair.forget.obj
      (CirclePair.of (TopCat.of K) (Subtype.val ⁻¹' (B : Set M))
        fun g _ hx ↦ B.smul_mem g hx)).singularHomology (ModuleCat.of R R) n) :=
    (asIso (TopPair.singularHomologyMap (CirclePair.forget.map ι) (ModuleCat.of R R)
      n)).isZero_iff.2
      (isZero_localHomology_of_homeomorph_circle R hm (Circle.orbitHomeomorph p).symm hn₁ hn)
  have hzK (j : ℕ) (hj : j + 1 ≠ m) : IsZero (((circleChains R).obj
      (CirclePair.of (TopCat.of K) (Subtype.val ⁻¹' (B : Set M))
        fun g _ hx ↦ B.smul_mem g hx)).homology (-((j : ℤ) + 1))) := by
    by_cases hj₂ : j + 2 = m
    · exact isZero_homology_of_hom_orbit_of_isZero_singularHomology p R h f j
        (hK j hj (by omega))
    · exact isZero_homology_of_hom_orbit_of_isZero_singularHomology_succ p R h f j
        (hK (j + 1) (by omega) hj)
  refine ⟨fun j hj ↦ (asIso (homologyMap ((circleChains R).map ι) _)).isZero_iff.1 (hzK j hj),
    fun j hj ↦ ?_⟩
  have hT := isIso_homologyMap_transfer_app_of_hom_orbit p R h f j (by
    have := hzK (j + 1) (by omega)
    rwa [show -(((j + 1 : ℕ) : ℤ) + 1) = -((j : ℤ) + 2) by push_cast; ring] at this)
  have := quasiIso_chainsFunctor_map_of_isIso_singularHomologyMap 1 (ModuleCat.of R R)
    (CirclePair.forget.map ι) hs
  have hsq := congrArg (fun φ ↦ homologyMap φ (-((j : ℤ) + 1))) (transfer_naturality R ι)
  simp only [homologyMap_comp] at hsq
  have : IsIso (homologyMap ((circleChains R).map ι) (-((j : ℤ) + 1)) ≫
      homologyMap ((transfer R).app _) (-((j : ℤ) + 1))) := by
    rw [hsq]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 this

/-- **The equivariant local homology at an orbit in degree $m - 1$ is $\check H^0$ of the orbit
with coefficients in the orientation sheaf.** Under the hypotheses of
`circleChains_localHomology_orbit`, for $j + 1 = m$, the isomorphism from
$H^{S^1}_j(M, M \setminus O)$, the homology of `(circleChains R).obj P` in cochain degree
$-(j+1)$, onto the Čech cohomology in degree `0` of the sheaf `onePointOrientationSheaf E O R`
on `OnePoint O`: the transfer `circleChains.transfer`, an isomorphism onto
$H_m(M, M \setminus O; R)$ (`circleChains_localHomology_orbit`), followed by duality
(`localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`).

[Pardon2016], Lemma 8.1.4, identifies this group instead with $H^1(O; \mathfrak o_M)$, through
$\pi_*$ from $H_{m-1}(M, M \setminus O)$; the two targets are isomorphic, but the library reaches
its target through the transfer and duality in degree $m$, and `ERRATA.md` records the
difference. -/
def circleChainsOrbitIsoCechCohomology {j : ℕ} (hj : j + 1 = m) :
    ((circleChains R).obj (CirclePair.of (TopCat.of M) (orbit Circle p)ᶜ
      (fun g ↦ mapsTo_smul_compl_orbit p g))).homology (-((j : ℤ) + 1)) ≅
      (TauCeti.Topology.cechCohomology (TopCat.of (OnePoint (orbit Circle p)))
        (ModuleCat.{u} R) 0).obj
        (onePointOrientationSheaf E (orbit Circle p) R).presheaf :=
  have := (circleChains_localHomology_orbit hm p R h).2 j (by omega)
  asIso (homologyMap ((transfer R).app _) (-((j : ℤ) + 1))) ≪≫
    ((homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).shiftIso 1
      (-((j : ℤ) + 1)) (-(j : ℤ)) (by ring)).app _ ≪≫
    chainsFunctorHomologyIso 1 (ModuleCat.of R R) _ (j + 1) (by push_cast; ring) ≪≫
    localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology R hm
      (TauCeti.isCompact_orbit p).isClosed (by omega : j + 1 + 0 = m)

/-- The isomorphism `circleChainsOrbitIsoCechCohomology` is the map that the transfer induces on
homology, followed by the identification of the homology of the shifted chains with
$H_m(M, M \setminus O; R)$ and by duality. -/
lemma circleChainsOrbitIsoCechCohomology_hom {j : ℕ} (hj : j + 1 = m) :
    (circleChainsOrbitIsoCechCohomology hm p R h hj).hom =
      homologyMap ((transfer R).app (CirclePair.of (TopCat.of M) (orbit Circle p)ᶜ
        (fun g ↦ mapsTo_smul_compl_orbit p g))) (-((j : ℤ) + 1)) ≫
        (((homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).shiftIso 1
          (-((j : ℤ) + 1)) (-(j : ℤ)) (by ring)).app _ ≪≫
        chainsFunctorHomologyIso 1 (ModuleCat.of R R) _ (j + 1) (by push_cast; ring) ≪≫
        localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology R hm
          (TauCeti.isCompact_orbit p).isClosed (by omega : j + 1 + 0 = m)).hom :=
  (rfl)

end LocalHomology

end SymplecticGeometry

end
