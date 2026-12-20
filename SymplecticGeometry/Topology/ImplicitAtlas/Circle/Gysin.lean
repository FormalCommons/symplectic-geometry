/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
public import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Homology
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.ThomCocycle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Projection
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The exact sequence of the equivariant chains, the Gysin map, and the trivial action

For a circle pair `P` with pair $(Y, Y')$, the equivariant chains `circleChains R` are the mapping
cone of the map $\pi_* : C_\bullet(E(Y), E(Y')) \to C_\bullet(B(Y), B(Y'))$ of relative singular
chains that the Borel projection induces (`circleChains.borelChainMap`). So their homology sits in
the long exact sequence of a mapping cone (`CochainComplex.mappingCone.homology_exact₁`,
`homology_exact₂`, `homology_exact₃`). Since chain degree $m$ sits in cochain degree $1 - m$,
its terms in cochain degree $-j$ are $H_{j+1}(E(Y), E(Y'))$, $H_{j+1}(B(Y), B(Y'))$, the
homology of `circleChains R`, which is $H^{S^1}_{j-1}(Y, Y')$, and, for the chains shifted by
one, $H_j(E(Y), E(Y'))$ and $H_j(B(Y), B(Y'))$. The maps
are $\pi_*$, the map `CochainComplex.mappingCone.inr` into the cone, and the third map of the
mapping cone triangle (`CochainComplex.mappingCone.triangle`), the transfer to $E(Y)$: the
transfer `circleChains.transfer` is this map followed by the map that the projection
$E(Y) \to Y$ induces (`circleChains.bifunctorTransfer_app`). The sequence is stated through
$H_\bullet(E(Y), E(Y'))$, not through $H_\bullet(Y, Y')$:

* `circleChains.exact_borelChainMap`: exactness at $H_\bullet(B(Y), B(Y'))$;
* `circleChains.exact_transfer`: exactness at the homology of `circleChains R`;
* `circleChains.exact_transfer_borelChainMap`: exactness at $H_\bullet(E(Y), E(Y'))$.

Through `circleChains.homologyIso`, which identifies the homology of `circleChains R` in cochain
degree $-(j+1)$ with $H_j(B(Y), B(Y'))$, the map into the cone becomes a map
$H_{j+2}(B(Y), B(Y')) \to H_j(B(Y), B(Y'))$, the Gysin map. For a commutative ring `R` it is
the cap product with the Euler class `TauCeti.eulerClass` of the Borel line bundle $L_Y$, with
sign `+1` (`circleChains.gysin_eq_capEulerClass`). Here the Euler class is that of the class of
`circleBorel.thomCocycle`, which `homologyIso` also uses. That class is the Thom class over `R` of
the complex orientation (`circleBorel.homologyπ_thomCocycle`), so this Euler class is the image
over `R` of Tau Ceti's integral Euler class `TauCeti.complexEulerClass` of $L_Y$, its first Chern
class $c_1(L_Y)$ (`circleBorel.eulerClass_thomCocycle`); the Gysin map is the cap product with it
(`circleChains.gysin_eq_capComplexEulerClass`). On the chains of the orbit pair the comparison
map behind `homologyIso` is the zero section followed by capping with the Thom cocycle, which is
this cap product on homology
(`circleChains.homologyMap_map_lineBundleZeroSection_comp_thomCapMap_comp_extendHomologyIso_hom`).

When `Circle` acts trivially on `P`, the transfer is zero on homology
(`circleChains.transfer_homology_eq_zero_of_trivial`), as Pardon states in [Pardon2016],
Lemma 8.1.2. The projection $E(Y) = Y \times ES^1 \to Y$ is then constant on orbits, so it factors
through $\pi : E(Y) \to B(Y)$ (`circleBorel.baseProj`), and the transfer factors through the
transfer to $E(Y)$ followed by $\pi_*$, which is zero on homology
(`CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_homologyMap_shift_map`).

## Main results

* `SymplecticGeometry.circleChains.exact_borelChainMap`,
  `SymplecticGeometry.circleChains.exact_transfer`,
  `SymplecticGeometry.circleChains.exact_transfer_borelChainMap`: the long exact sequence of the
  homology of the equivariant chains.
* `SymplecticGeometry.circleChains.gysin_eq_capEulerClass`: the Gysin map is the cap product with
  the Euler class of the Borel line bundle, taken of the class of `circleBorel.thomCocycle`, and
  `SymplecticGeometry.circleChains.gysin_eq_capComplexEulerClass`: the same, with that class
  written as the image over `R` of `TauCeti.complexEulerClass`.
* `SymplecticGeometry.circleChains.homologyMap_inr_eq_zero_of_eulerClass_eq_zero` and
  `SymplecticGeometry.circleChains.mono_homologyMap_triangle_mor₃_of_eulerClass_eq_zero`: when
  that Euler class vanishes, the Gysin map is zero and the transfer to $E(Y)$ is injective on
  homology.
* `SymplecticGeometry.circleChains.transfer_homology_eq_zero_of_trivial`: the transfer vanishes
  on homology for a trivial action.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Euler class, as the Thom class restricted to the zero section), §14
  (the top Chern class of a complex bundle as its Euler class).
-/

public noncomputable section

universe u

namespace SymplecticGeometry

open CategoryTheory CirclePair
open scoped CategoryTheory.Prod

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable {P : CirclePair.{u}} (h : ∀ g : Circle, act P g = 𝟙 _)

/-- For a circle pair on which `Circle` acts trivially, the map $B(Y) \to Y$ through which the
projection $E(Y) \to Y$ factors. -/
def baseSpaceProj (h : ∀ g : Circle, act P g = 𝟙 _) : baseSpace P ⟶ (forget.obj P).fst :=
  TopCat.ofHom ⟨TauCeti.MulAction.orbitRelQuotientLift Prod.fst
      (fun g x ↦ by rw [smul_fst, h]; simp),
    TauCeti.continuous_orbitRelQuotientLift_iff.2 continuous_fst⟩

@[simp]
lemma baseSpaceProj_quotientMap (x : totalSpace P) :
    baseSpaceProj h (quotientMap P x) = x.1 := by
  rw [quotientMap_apply]
  -- `baseSpaceProj h` is the orbit descent of `Prod.fst` once `TopCat.ofHom` is unfolded.
  exact TauCeti.MulAction.orbitRelQuotientLift_mk x

include h in
private lemma mapsTo_baseSpaceProj :
    Set.MapsTo (baseSpaceProj h) (baseSubset P) (Set.range (forget.obj P).map) := by
  intro b hb
  rw [baseSubset_def] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  rw [baseSpaceProj_quotientMap]
  exact (mem_totalSubset_iff x).1 hx

/-- For a circle pair on which `Circle` acts trivially, the map of pairs
$(B(Y), B(Y')) \to (Y, Y')$ through which the projection $E(Y) \to Y$ factors. -/
def baseProj (h : ∀ g : Circle, act P g = 𝟙 _) : base.obj P ⟶ forget.obj P :=
  TopPair.ofSubsetMap (baseSpaceProj h) (mapsTo_baseSpaceProj h) ≫
    (TopPair.isoOfSubsetRange (forget.obj P)).inv

@[simp]
lemma baseProj_fst_apply (b : (base.obj P).fst) :
    TopPair.Hom.fst (baseProj h) b = baseSpaceProj h b :=
  (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans (TopPair.ofSubsetMap_fst_apply _ _ b)

/-- For a trivial action, the projection $E(Y) \to Y$ is the Borel projection
$\pi : E(Y) \to B(Y)$ followed by `baseProj`. -/
lemma app_comp_baseProj : circleBorel.app P ≫ baseProj h = forget.map (proj.app P) := by
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, baseProj_fst_apply, app_fst_apply, proj_app_fst_apply,
    -- `x` is a point of `((total ⋙ forget).obj P).fst`, which is $E(Y)$ by definition.
    baseSpaceProj_quotientMap h (x : totalSpace P)]

end circleBorel

namespace circleChains

open CochainComplex HomologicalComplex Limits

variable (R : Type u) [Ring R] (P : CirclePair.{u})

/-- **Exactness at the base** of the exact sequence of the equivariant chains: in cochain degree
`n = -j`, the sequence $H_{j+1}(E(Y), E(Y')) \to H_{j+1}(B(Y), B(Y')) \to
H^{S^1}_{j-1}(Y, Y')$, by $\pi_*$ and the map into the cone `circleChains R`, is exact. -/
theorem exact_borelChainMap (n : ℤ) :
    (ShortComplex.mk _ _ (mappingCone.homologyMap_comp_homologyMap_inr
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) n)).Exact :=
  mappingCone.homology_exact₂ _ n

/-- **Exactness at the equivariant chains**: in cochain degree `n = -j`, the sequence
$H_{j+1}(B(Y), B(Y')) \to H^{S^1}_{j-1}(Y, Y') \to H_j(E(Y), E(Y'))$, by the map into the cone
`circleChains R` and the transfer to $E(Y)$ (the third map of the mapping cone triangle, which
`circleChains.transfer` follows by the projection to $Y$), is exact. -/
theorem exact_transfer (n : ℤ) :
    (ShortComplex.mk _ _ (mappingCone.homologyMap_inr_comp_homologyMap_triangle_mor₃
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) n)).Exact :=
  mappingCone.homology_exact₃ _ n

/-- **Exactness at the total space** of the exact sequence of the equivariant chains: in cochain
degree `n = -j`, the sequence $H^{S^1}_{j-1}(Y, Y') \to H_j(E(Y), E(Y')) \to H_j(B(Y), B(Y'))$,
by the transfer to $E(Y)$ (the third map of the mapping cone triangle) and $\pi_*$, is exact. -/
theorem exact_transfer_borelChainMap (n : ℤ) :
    (ShortComplex.mk _ _ (mappingCone.homologyMap_triangle_mor₃_comp_homologyMap_shift_map
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) n)).Exact :=
  mappingCone.homology_exact₁ _ n

/-- On homology, the transfer is the transfer to $E(Y)$ (the third map of the mapping cone
triangle of the Borel chain map) followed by the map that the projection $E(Y) \to Y$ induces. -/
lemma homologyMap_transfer_app (n : ℤ) :
    homologyMap ((transfer R).app P) n =
      homologyMap (mappingCone.triangle
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ n ≫
      homologyMap (((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (circleBorel.proj.app P)))⟦(1 : ℤ)⟧') n := by
  rw [transfer_app, homologyMap_comp, triangleMor₃_def]
  -- `circleChains.triangleMor₃` writes its source as `(circleChains R).obj P`, and the mapping
  -- cone triangle as the cone, which is that object by definition; the two sides differ only in
  -- how the first map on homology writes this object.
  rfl

/-- **The transfer vanishes for a trivial action.** If `Circle` acts trivially on the circle pair
`P`, then the transfer $\pi^! : H^{S^1}_{j-1}(Y, Y') \to H_j(Y, Y')$ (`circleChains.transfer`) is
zero on homology, in every degree. This is the vanishing of [Pardon2016], Lemma 8.1.2, for the
chain model `circleChains R`. -/
theorem transfer_homology_eq_zero_of_trivial (h : ∀ g : Circle, act P g = 𝟙 _) (n : ℤ) :
    homologyMap ((transfer R).app P) n = 0 := by
  have hφ : (chainsFunctor (ModuleCat.{u} R) 1).map
      (𝟙 (ModuleCat.of R R) ×ₘ forget.map (circleBorel.proj.app P)) =
      (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ≫
        (chainsFunctor (ModuleCat.{u} R) 1).map
          (𝟙 (ModuleCat.of R R) ×ₘ circleBorel.baseProj h) := by
    rw [borelChainMap_app, ← Functor.map_comp, ← circleBorel.app_comp_baseProj h]
    simp only [prod_comp, Category.id_comp]
  rw [homologyMap_transfer_app, hφ, Functor.map_comp, homologyMap_comp,
    mappingCone.homologyMap_triangle_mor₃_comp_homologyMap_shift_map_assoc]
  -- The zero on the left is a map out of the homology of the mapping cone, the one on the right
  -- a map out of the homology of `(circleChains R).obj P`, which is that cone by definition.
  exact zero_comp

end circleChains

namespace circleChains

open HomologicalComplex Limits

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [CategoryWithHomology C]

/-- The homology of `chainsFunctor C N` at a coefficient object `M` and a pair `Q`, in cochain
degree `k = N - n`, is the relative singular homology of `Q` in degree `n` with coefficients in
`M`: the homology isomorphism of the extension along `ComplexShape.embeddingUpIntLE N`, followed
by `TopPair.singularChainComplexFunctorHomologyIso`. -/
def chainsFunctorHomologyIso (N : ℤ) (M : C) (Q : TopPair.{u}) (n : ℕ) {k : ℤ}
    (hk : N - n = k) :
    ((chainsFunctor C N).obj (M, Q)).homology k ≅ Q.singularHomology M n :=
  (((TopPair.singularChainComplexFunctor C).obj M).obj Q).extendHomologyIso
      (ComplexShape.embeddingUpIntLE N) (j := n) hk ≪≫
    TopPair.singularChainComplexFunctorHomologyIso Q M n

/-- `chainsFunctorHomologyIso` is the homology isomorphism of the extension followed by
`TopPair.singularChainComplexFunctorHomologyIso`. -/
lemma chainsFunctorHomologyIso_hom (N : ℤ) (M : C) (Q : TopPair.{u}) (n : ℕ) {k : ℤ}
    (hk : N - n = k) :
    (chainsFunctorHomologyIso N M Q n hk).hom =
      ((((TopPair.singularChainComplexFunctor C).obj M).obj Q).extendHomologyIso
        (ComplexShape.embeddingUpIntLE N) (j := n) hk).hom ≫
        (TopPair.singularChainComplexFunctorHomologyIso Q M n).hom :=
  (rfl)

/-- The homology of the chains `chainsFunctor C 1` at `M` and `Q`, shifted by one, in cochain
degree $-(j+1)$, vanishes when the relative singular homology $H_{j+1}(Q; M)$ does: it is that
homology. -/
lemma isZero_homology_shift_chainsFunctor_obj (M : C) (Q : TopPair.{u}) (j : ℕ)
    (hQ : IsZero (Q.singularHomology M (j + 1))) :
    IsZero ((((chainsFunctor C 1).obj (M, Q))⟦(1 : ℤ)⟧).homology (-((j : ℤ) + 1))) :=
  (((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 _ _ rfl).app _ ≪≫
    chainsFunctorHomologyIso 1 M Q (j + 1) (by push_cast; ring)).isZero_iff.2 hQ

/-- **The projection $E(Y) \to Y$ is a quasi-isomorphism on the chains `chainsFunctor C N`**: the
map from the chains of $(E(Y), E(Y'))$ to those of $(Y, Y')$ that the Borel projection
`circleBorel.proj` induces is an isomorphism on homology in every degree
(`circleBorel.quasiIso_singularChainComplexMap_proj`). -/
theorem quasiIso_chainsFunctor_map_proj (N : ℤ) (M : C) (P : CirclePair.{u}) :
    QuasiIso ((chainsFunctor C N).map (𝟙 M ×ₘ forget.map (circleBorel.proj.app P))) := by
  have := circleBorel.quasiIso_singularChainComplexMap_proj P M
  rw [chainsFunctor_map_id_prod, TopPair.singularChainComplexFunctor_obj_map]
  infer_instance

end circleChains

namespace circleChains

open HomologicalComplex Module MonoidalCategory TauCeti circleBorel

variable (R : Type u) [CommRing R]

/-- **The Gysin map is the cap product with the Euler class.** For a commutative ring `R`, a circle
pair `P` with pair $(Y, Y')$ and `j : ℕ`, take the map `inr` of the exact sequence of the
equivariant chains on homology in cochain degree $-(j+1)$, from the homology of the chains of the
Borel pair there, which is $H_{j+2}(B(Y), B(Y'); R)$, to that of the cone `(circleChains R).obj P`,
and follow it by `circleChains.homologyIso R j` to $H_j(B(Y), B(Y'); R)$. The result is the cap
product `TopPair.absoluteSingularCap` with the Euler class `TauCeti.eulerClass` of the Borel line
bundle $L_Y$, taken of the class of its Thom cocycle `circleBorel.thomCocycle R P`, in
$H^2(B(Y); R)$ and carried to the cohomology of `(base.obj P).fst` along
`circleBorel.base_obj_fst`. That class of `circleBorel.thomCocycle`, which `homologyIso` also
uses, is the Thom class over `R` of the complex orientation (`circleBorel.homologyπ_thomCocycle`),
so this Euler class is the image over `R` of `TauCeti.complexEulerClass`
(`gysin_eq_capComplexEulerClass`). The sign is `+1`: Mathlib's `CochainComplex.mappingCone.inr`
has none, and the sign `(-1)^(2 j)` of the cap is
`1`. On the left, the homology of the extended chains is
identified with $H_{j+2}(B(Y), B(Y'); R)$ by `extendHomologyIso` along
`ComplexShape.embeddingUpIntLE 1` and `TopPair.singularChainComplexFunctorHomologyIso`; on the
right, the target of `homologyIso` by `TopPair.singularHomologyFunctor_obj`. -/
theorem gysin_eq_capEulerClass (P : CirclePair.{u}) (j : ℕ) :
    homologyMap (inr R P) (-((j : ℤ) + 1)) ≫ (homologyIso R j).hom.app P ≫
        eqToHom (TopPair.singularHomologyFunctor_obj (P := base.obj P) (ModuleCat.of R R) j) =
      (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendHomologyIso (ComplexShape.embeddingUpIntLE 1)
            (j := j + finrank ℝ (ULift.{u} ℂ)) (by simp; ring)).hom ≫
        (TopPair.singularChainComplexFunctorHomologyIso (base.obj P) (ModuleCat.of R R)
          (j + finrank ℝ (ULift.{u} ℂ))).hom) ≫
        (base.obj P).absoluteSingularCap R (λ_ (ModuleCat.of R R)).inv
          (λ_ (ModuleCat.of R R)).hom (finrank ℝ (ULift.{u} ℂ)) j (j + finrank ℝ (ULift.{u} ℂ))
          (add_comm _ _)
          (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (M := ModuleCat.of R R)
            (eqToHom (base_obj_fst P)) _
            (eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ)
              (lineBundle P) _
              (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
                (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _
                  (thomCocycle R P)))) := by
  have hA : homologyMap (inr R P) (-((j : ℤ) + 1)) ≫ (homologyIso R j).hom.app P =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendHomologyIso (ComplexShape.embeddingUpIntLE 1)
            (j := j + finrank ℝ (ULift.{u} ℂ)) (by simp; ring)).hom ≫
        homologyMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P)
            (j + finrank ℝ (ULift.{u} ℂ)) ≫
        ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendHomologyIso
            (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))
            (ComplexShape.embeddingDownNatAdd_f _ j)).hom ≫
        eqToHom (Functor.congr_obj
          (TopPair.singularHomologyFunctor_eq_chainComplexFunctor (ModuleCat.of R R) j).symm
          (base.obj P)) := by
    rw [homologyIso_hom_app, ← homologyMap_comp_assoc, inr_thomComparison_app,
      baseChainsHomologyIso_hom_app, thomComparisonInr_def]
    exact extendHomologyIso_hom_naturality_assoc _ _ _ _
  rw [reassoc_of% hA, reassoc_of%
    homologyMap_map_lineBundleZeroSection_comp_thomCapMap_comp_extendHomologyIso_hom
      R P j _ (add_comm _ _), Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← homologyFunctor_map, eqToHom_map, ← homologyFunctor_map, eqToHom_map,
    TopPair.singularChainComplexFunctorHomologyIso_hom, eqToHom_trans, eqToHom_trans]
  -- The last `eqToHom` goes from the homology of `(base.obj P).singularChainComplex` to
  -- `(base.obj P).singularHomology`, which is that homology by definition, so it is the identity.
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _))

/-- **The Gysin map is the cap product with the Euler class of the complex line bundle.** The
form of `gysin_eq_capEulerClass` with the canonical Euler class: for a commutative ring `R`, a
circle pair `P` and `j : ℕ`, the Gysin map $H_{j+2}(B(Y), B(Y'); R) \to H_j(B(Y), B(Y'); R)$ is
the cap product `TopPair.absoluteSingularCap` with the image over `R`
(`TopCat.singularCohomologyIntCast`) of Tau Ceti's integral Euler class
`TauCeti.complexEulerClass` of the Borel line bundle $L_Y$ as a complex line bundle, which is
$c_1(L_Y)$ as Milnor and Stasheff define it (§14), read in degree `finrank ℝ (ULift ℂ) = 2` and
carried to the cohomology of
`(base.obj P).fst` along `circleBorel.base_obj_fst`. The sign is `+1`. -/
theorem gysin_eq_capComplexEulerClass (P : CirclePair.{u}) (j : ℕ) :
    homologyMap (inr R P) (-((j : ℤ) + 1)) ≫ (homologyIso R j).hom.app P ≫
        eqToHom (TopPair.singularHomologyFunctor_obj (P := base.obj P) (ModuleCat.of R R) j) =
      (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendHomologyIso (ComplexShape.embeddingUpIntLE 1)
            (j := j + finrank ℝ (ULift.{u} ℂ)) (by simp; ring)).hom ≫
        (TopPair.singularChainComplexFunctorHomologyIso (base.obj P) (ModuleCat.of R R)
          (j + finrank ℝ (ULift.{u} ℂ))).hom) ≫
        (base.obj P).absoluteSingularCap R (λ_ (ModuleCat.of R R)).inv
          (λ_ (ModuleCat.of R R)).hom (finrank ℝ (ULift.{u} ℂ)) j (j + finrank ℝ (ULift.{u} ℂ))
          (add_comm _ _)
          (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (M := ModuleCat.of R R)
            (eqToHom (base_obj_fst P)) _
            ((by simp : 2 * 0 + 2 = finrank ℝ (ULift.{u} ℂ)) ▸
              (TopCat.singularCohomologyIntCast R
                (TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))) (2 * 0 + 2)
                (complexEulerClass (ULift.{u} ℂ) (lineBundle P) (by simp)) :
                (TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))).singularCohomology
                  (ModuleCat.of R R) R (ModuleCat.of R R) (2 * 0 + 2)))) := by
  rw [← eulerClass_thomCocycle]
  exact gysin_eq_capEulerClass R P j

/-- **The Gysin map vanishes with the Euler class.** For a commutative ring `R`, a circle pair `P`
and `j : ℕ`, if the Euler class `TauCeti.eulerClass` of the Borel line bundle of `P`, taken of the
class of the Thom cocycle `circleBorel.thomCocycle R P`, is zero, then the map `inr` of the exact
sequence of the equivariant chains is zero on homology in cochain degree $-(j+1)$: through
`homologyIso` it is the cap product with that class (`gysin_eq_capEulerClass`). -/
theorem homologyMap_inr_eq_zero_of_eulerClass_eq_zero (P : CirclePair.{u}) (j : ℕ)
    (he : eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ) (lineBundle P) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _ (thomCocycle R P)) = 0) :
    homologyMap (inr R P) (-((j : ℤ) + 1)) = 0 := by
  have hg := gysin_eq_capEulerClass R P j
  rw [he, map_zero, map_zero] at hg
  simpa using hg

/-- **The transfer to $E(Y)$ is injective when the Euler class vanishes.** Under the hypotheses of
`homologyMap_inr_eq_zero_of_eulerClass_eq_zero`, the transfer to $E(Y)$ (the third map of the
mapping cone triangle of the Borel chain map), from the homology of `(circleChains R).obj P` in
cochain degree $-(j+1)$ to $H_{j+1}(E(Y), E(Y'); R)$, is a monomorphism: the map before it in the
exact sequence (`exact_transfer`) is zero. -/
theorem mono_homologyMap_triangle_mor₃_of_eulerClass_eq_zero (P : CirclePair.{u}) (j : ℕ)
    (he : eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) (ULift.{u} ℂ) (lineBundle P) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ _ (thomCocycle R P)) = 0) :
    Mono (homologyMap (CochainComplex.mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ (-((j : ℤ) + 1))) := by
  have h0 := homologyMap_inr_eq_zero_of_eulerClass_eq_zero R P j he
  rw [inr_def] at h0
  exact (exact_transfer R P _).mono_g h0

end circleChains

end SymplecticGeometry

end
