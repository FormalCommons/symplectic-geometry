/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# The exact sequence of the equivariant chains, and the trivial action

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
* `SymplecticGeometry.circleChains.transfer_homology_eq_zero_of_trivial`: the transfer vanishes
  on homology for a trivial action.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

universe u

namespace SymplecticGeometry

open CategoryTheory CirclePair

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable {P : CirclePair.{u}} (h : ∀ g : Circle, act P g = 𝟙 _)

include h in
/-- For a trivial action, the projection $E(Y) \to Y$ is invariant. -/
private lemma fst_smul_of_trivial (g : Circle) (x : totalSpace P) : (g • x).1 = x.1 := by
  rw [smul_fst, h]
  simp

/-- For a circle pair on which `Circle` acts trivially, the map $B(Y) \to Y$ through which the
projection $E(Y) \to Y$ factors. -/
def baseSpaceProj (h : ∀ g : Circle, act P g = 𝟙 _) : baseSpace P ⟶ (forget.obj P).fst :=
  TopCat.ofHom ⟨fun b ↦ Quotient.liftOn' b Prod.fst fun _ _ ⟨g, hg⟩ ↦
      hg ▸ fst_smul_of_trivial h g _,
    continuous_quot_lift _ continuous_fst⟩

lemma baseSpaceProj_quotientMap (x : totalSpace P) :
    baseSpaceProj h (quotientMap P x) = x.1 := by
  rw [quotientMap_apply]
  rfl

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

lemma baseProj_fst_apply (b : (base.obj P).fst) :
    TopPair.Hom.fst (baseProj h) b = baseSpaceProj h b :=
  (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans (TopPair.ofSubsetMap_fst_apply _ _ b)

/-- For a trivial action, the projection $E(Y) \to Y$ is the Borel projection
$\pi : E(Y) \to B(Y)$ followed by `baseProj`. -/
lemma app_comp_baseProj : circleBorel.app P ≫ baseProj h = forget.map (proj.app P) := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, app_fst]
  ext x
  -- The points of `(base.obj P).fst` and of `baseSpace P` agree only after unfolding `base`, so
  -- `rw` cannot rewrite the composite; `exact` checks the steps up to unfolding.
  exact (baseProj_fst_apply h _).trans
    ((baseSpaceProj_quotientMap h x).trans (proj_app_fst_apply x).symm)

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

/-- **The transfer vanishes for a trivial action.** If `Circle` acts trivially on the circle pair
`P`, then the transfer $\pi^! : H^{S^1}_{j-1}(Y, Y') \to H_j(Y, Y')$ (`circleChains.transfer`) is
zero on homology, in every degree. This is the vanishing of [Pardon2016], Lemma 8.1.2, for the
chain model `circleChains R`. -/
theorem transfer_homology_eq_zero_of_trivial (h : ∀ g : Circle, act P g = 𝟙 _) (n : ℤ) :
    homologyMap ((transfer R).app P) n = 0 := by
  set φ := (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) with hφ_def
  have hφ : (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 (ModuleCat.of R R), forget.map (circleBorel.proj.app P)) :
        (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) =
      φ ≫ (chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 (ModuleCat.of R R), circleBorel.baseProj h) :
          (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
    rw [hφ_def, borelChainMap_app, ← Functor.map_comp, ← circleBorel.app_comp_baseProj h]
    simp only [prod_comp, Category.id_comp]
  have key : (transfer R).app P = ((mappingCone.triangle φ).mor₃ ≫ φ⟦(1 : ℤ)⟧') ≫
      ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 (ModuleCat.of R R), circleBorel.baseProj h) :
          (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)))⟦(1 : ℤ)⟧' := by
    rw [transfer_app, bifunctorTransfer_app, hφ, Functor.map_comp, Category.assoc]
  -- `rw [key]` fails here: the source and target of `key`'s right side are those of the transfer
  -- only up to unfolding, so the goal after the rewrite would not typecheck.
  refine (congrArg (fun f ↦ homologyMap f n) key).trans ((homologyMap_comp _ _ n).trans ?_)
  exact (congrArg (· ≫ _) ((homologyMap_comp _ _ n).trans
    (mappingCone.homologyMap_triangle_mor₃_comp_homologyMap_shift_map φ n))).trans zero_comp

end circleChains

end SymplecticGeometry

end
