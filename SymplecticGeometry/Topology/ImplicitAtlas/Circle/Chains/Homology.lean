/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.QuasiIso
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ShortExact
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd.FromTauCeti
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic

/-!
# The homology of the equivariant chains of a circle pair

For a commutative ring `R` and a circle pair `P` with pair $(Y, Y')$, the cohomology of the cone
`(circleChains R).obj P` in cochain degree $-(j+1)$ is the singular homology
$H_j(B(Y), B(Y'); R)$ of the pair of Borel constructions, naturally in equivariant maps of circle
pairs (`SymplecticGeometry.circleChains.homologyIso`), and it vanishes in cochain degrees
$\ge 0$ (`SymplecticGeometry.circleChains.isZero_homology_obj`).

The comparison map `circleChains.thomComparison R` of `Circle/Chains/Comparison.lean` is a
quasi-isomorphism at every circle pair (`SymplecticGeometry.circleChains.quasiIso_thomComparison`).
For a pair with empty subspace this is `circleChains.quasiIso_thomComparison_app` of
`Circle/Chains/QuasiIso.lean`. In general, the equivariant maps of circle pairs
$(Y', \emptyset) \to (Y, \emptyset) \to (Y, Y')$ give short exact sequences of the cones and of
the chains of the orbit pairs (`Circle/Chains/ShortExact.lean`), the comparison map is a morphism
between them by naturality, and Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃`, the
five lemma applied to the two long exact sequences of homology, gives the third component from
the first two, which have empty subspaces.

The target `circleChains.baseChains R` places $C_j(B(Y), B(Y'); R)$ in cochain degree $-(j+1)$
by two extensions by zero, so its homology there is $H_j(B(Y), B(Y'); R)$ (Tau Ceti's
`ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso`, twice), and it has no
nonzero object in cochain degrees $\ge 0$.

## Main results

* `SymplecticGeometry.circleChains.quasiIso_thomComparison`: the comparison map is a
  quasi-isomorphism at every circle pair.
* `SymplecticGeometry.circleChains.homologyIso`: the natural isomorphism between the cohomology
  of `circleChains R` in degree $-(j+1)$ and $H_j(B(Y), B(Y'); R)$.
* `SymplecticGeometry.circleChains.isZero_homology_obj`: the vanishing in degrees
  $\ge 0$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  of pairs through the Borel construction).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Module HomologicalComplex

namespace SymplecticGeometry

open CirclePair circleBorel

namespace circleChains

variable (R : Type u) [CommRing R]

/-- The comparison map, as a morphism from the short exact sequence of the cones of
$(Y', \emptyset) \to (Y, \emptyset) \to (Y, Y')$ to that of the chains of the orbit pairs. -/
private def thomComparisonShortComplexMap (P : CirclePair.{u}) :
    ShortComplex.mk _ _ (circleChains_map_sndPairHom_comp_map_fstPairHom R P) ⟶
      ShortComplex.mk _ _ (baseChains_map_sndPairHom_comp_map_fstPairHom R P) where
  τ₁ := (thomComparison R).app (sndPair P)
  τ₂ := (thomComparison R).app (fstPair P)
  τ₃ := (thomComparison R).app P
  comm₁₂ := ((thomComparison R).naturality (sndPairHom P)).symm
  comm₂₃ := ((thomComparison R).naturality (fstPairHom P)).symm

/-- **The comparison map is a quasi-isomorphism** at every circle pair: from the case of an empty
subspace by the five lemma. -/
theorem quasiIso_thomComparison (P : CirclePair.{u}) : QuasiIso ((thomComparison R).app P) :=
  HomologySequence.quasiIso_τ₃ (thomComparisonShortComplexMap R P)
    (shortExact_circleChains_map_sndPairHom_map_fstPairHom R P)
    (shortExact_baseChains_map_sndPairHom_map_fstPairHom R P)
    (quasiIso_thomComparison_app R (sndPair P)) (quasiIso_thomComparison_app R (fstPair P))

/-- The cohomology of `baseChains R` in degree $-(j+1)$ is the relative singular homology of the
orbit pair in degree $j$. -/
def baseChainsHomologyIso (j : ℕ) :
    baseChains R ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-((j : ℤ) + 1)) ≅
      base ⋙ TopPair.singularHomologyFunctor (ModuleCat.of R R) j :=
  Functor.isoWhiskerLeft (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R) ⋙
        (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))).extendFunctor _)
      ((ComplexShape.embeddingUpIntLE 1).extendFunctorCompHomologyFunctorIso _
        (j := j + finrank ℝ (ULift.{u} ℂ)) (by
          simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk']
          ring)) ≪≫
    Functor.isoWhiskerLeft (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))
      (ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso
        (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))) _
        (ComplexShape.embeddingDownNatAdd_f _ j)) ≪≫
    Functor.isoWhiskerLeft base
      (eqToIso (TopPair.singularHomologyFunctor_eq_chainComplexFunctor (ModuleCat.of R R) j).symm)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of `baseChainsHomologyIso` at a circle pair: the homology isomorphism of the
extension along `embeddingUpIntLE 1`, then that of the extension along `embeddingDownNatAdd`, then
the identification of the homology of the singular chain complex with singular homology. -/
theorem baseChainsHomologyIso_hom_app (j : ℕ) (P : CirclePair.{u}) :
    Eq (α := (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extend (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))).extend
            (ComplexShape.embeddingUpIntLE 1)).homology (-((j : ℤ) + 1)) ⟶
        (TopPair.singularHomologyFunctor (ModuleCat.of R R) j).obj (base.obj P))
      ((baseChainsHomologyIso R j).hom.app P)
      ((((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extend
            (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))).extendHomologyIso
          (ComplexShape.embeddingUpIntLE 1) (j := j + finrank ℝ (ULift.{u} ℂ)) (by
            simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk']
            ring)).hom ≫
        ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendHomologyIso
            (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))
            (ComplexShape.embeddingDownNatAdd_f _ j)).hom ≫
        eqToHom (Functor.congr_obj
          (TopPair.singularHomologyFunctor_eq_chainComplexFunctor (ModuleCat.of R R) j).symm
          (base.obj P))) := by
  -- `erw` and the closing `rfl`: the terms here reach `IsRightCancelAdd ℤ` for `ComplexShape.up ℤ`
  -- by different instance paths, which agree only after unfolding instances, so `rw` and `simp`
  -- do not match `Iso.trans_hom` or the two sides of the final equation.
  erw [baseChainsHomologyIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app,
    ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso_hom_app, Functor.comp_obj,
    ComplexShape.Embedding.extendFunctor_obj]
  rfl

/-- **The homology of the equivariant chains of a circle pair.** For a commutative ring `R` and a
circle pair with pair $(Y, Y')$, the cohomology of the cone `(circleChains R).obj P` in cochain
degree $-(j+1)$ is the singular homology $H_j(B(Y), B(Y'); R)$ of the pair of Borel
constructions, naturally in equivariant maps of circle pairs. It is induced by the comparison map
`thomComparison R`, through the Thom isomorphism of the Borel line bundle.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the equivariant chains
compute the equivariant homology, for pairs. -/
def homologyIso (j : ℕ) :
    circleChains R ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-((j : ℤ) + 1)) ≅
      base ⋙ TopPair.singularHomologyFunctor (ModuleCat.of R R) j :=
  have : IsIso (Functor.whiskerRight (thomComparison R)
      (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-((j : ℤ) + 1)))) := by
    have (P : CirclePair.{u}) : IsIso ((Functor.whiskerRight (thomComparison R)
        (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-((j : ℤ) + 1)))).app P) := by
      have := quasiIso_thomComparison R P
      rw [Functor.whiskerRight_app, homologyFunctor_map]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  asIso (Functor.whiskerRight (thomComparison R) _) ≪≫ baseChainsHomologyIso R j

/-- `homologyIso` is the map induced on cohomology by the comparison map `thomComparison R`,
followed by `baseChainsHomologyIso`. -/
theorem homologyIso_hom_app (j : ℕ) (P : CirclePair.{u}) :
    (homologyIso R j).hom.app P =
      homologyMap ((thomComparison R).app P) (-((j : ℤ) + 1)) ≫
        (baseChainsHomologyIso R j).hom.app P := by
  rw [homologyIso, Iso.trans_hom, NatTrans.comp_app, asIso_hom, Functor.whiskerRight_app,
    homologyFunctor_map]

/-- `baseChains R` has no nonzero object in cochain degrees $\ge 0$. -/
private theorem isZero_baseChains_obj_X (P : CirclePair.{u}) {n : ℤ} (hn : 0 ≤ n) :
    IsZero (((baseChains R).obj P).X n) := by
  rw [baseChains_obj]
  by_cases h : ∃ k, (ComplexShape.embeddingUpIntLE 1).f k = n
  · obtain ⟨k, rfl⟩ := h
    refine (extendXIso _ _ rfl).isZero_iff.2 (isZero_extend_embeddingDownNatAdd_X _ ?_)
    simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk'] at hn ⊢
    omega
  · exact isZero_extend_X _ _ _ fun k hk ↦ h ⟨k, hk⟩

/-- **The equivariant chains have no homology in nonnegative cochain degrees**: for a circle pair
`P`, the cohomology of `(circleChains R).obj P` vanishes in every cochain degree $n \ge 0$, that
is, in negative equivariant chain degrees. -/
theorem isZero_homology_obj (P : CirclePair.{u}) {n : ℤ} (hn : 0 ≤ n) :
    IsZero (((circleChains R).obj P).homology n) := by
  have := quasiIso_thomComparison R P
  refine (asIso (homologyMap ((thomComparison R).app P) n)).isZero_iff.2 ?_
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_baseChains_obj_X R P hn)

end circleChains

end SymplecticGeometry

end
