/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.InteriorUnion
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TameBoundarySubset
import Mathlib.Topology.Sheaves.Stalks

/-!
# The orientation sheaf as the cohomology sheaf of the relative cone at `N = ∂M`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, charted on `EuclideanHalfSpace (n + 1)`,
`k` a ring, and `I : ModelWithCorners ℝ E H` a model with `[ChartedSpace H M]`,
`finrank ℝ E = n + 1` and `I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M`. Such a model is
`𝓡∂ (n + 1)` itself, or the half-space model `f.halfSpaceModelWithCorners hf` of a space charted
on `{x | 0 ≤ f x}`, read in `EuclideanHalfSpace (n + 1)` through
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`
(`ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace`).

Take for `N` the whole boundary `(𝓡∂ (n + 1)).boundary M`, a tame boundary subset
(`SymplecticGeometry.isTameBoundarySubset_boundary`), and write `𝒢` for the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k)` of the cohomology in degree `0` of the cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`. The comparison map
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf : 𝒢 ⟶ orientationSheaf k M I`
is an isomorphism on the stalks at the points of the interior `M°` and of the interior of `N` in
`∂M` (`SymplecticGeometry.isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
For `N = ∂M` these points are all of `M`
(`ModelWithCorners.interiorUnionInteriorOpens_boundary`), so the comparison map is an isomorphism
of sheaves (Mathlib's `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`), and its inverse is
`SymplecticGeometry.orientationSheafRelativeConeIso : orientationSheaf k M I ≅ 𝒢`.

Its inverse restricts on `M°` to `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`
(`SymplecticGeometry.sheafRestrict_map_orientationSheafRelativeConeIso_inv`), and its stalk maps
are the inverses of those of the comparison map
(`SymplecticGeometry.stalkFunctor_map_orientationSheafRelativeConeIso_hom`).

At a point `x` of the interior, read in `H_(n+1)(M, M ∖ x)` through
`SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`, the germ of the image of a section is
the germ of the section in `H_(n+1)(M°, M° ∖ x)` followed by the map that the inclusion `M° → M`
induces (`SymplecticGeometry.orientationSheafRelativeConeIso_hom_app_comp_germ`). The proof
compares both sides on the image of the comparison map, the unit of the adjunction between
restriction to `M°` and pushforward followed by `relativeConeHomologyZeroSheafRestrictIso`, whose
components on compact sets are given by
`SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict` and
`SymplecticGeometry.relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap`.

## Main results

* `SymplecticGeometry.isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary`: at
  `N = ∂M`, the comparison map is an isomorphism.
* `SymplecticGeometry.orientationSheafRelativeConeIso`: the orientation sheaf of `M` is the
  cohomology sheaf of the relative cone at `N = ∂M`.
* `SymplecticGeometry.orientationSheafRelativeConeIso_hom_app_comp_germ`: its germs at points of
  the interior, read in `H_(n+1)(M, M ∖ x)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6: Definition A.6.2 and Lemma A.6.4
  (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **At `N = ∂M`, the comparison map is an isomorphism.** For a Hausdorff `(n + 1)`-manifold with
boundary `M`, a ring `k` and a model `I` on a space of dimension `n + 1` that gives `M` the
interior of `𝓡∂ (n + 1)`, the comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`
from the cohomology sheaf of the relative cone at `N = ∂M` to `orientationSheaf k M I` is an
isomorphism of sheaves. -/
theorem isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    IsIso (relativeConeHomologyZeroSheafToOrientationSheaf k hE
      ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
      (isTameBoundarySubset_boundary (n := n) M)) := by
  have (x : M) := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
    (isTameBoundarySubset_boundary (n := n) M)
    (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- **The orientation sheaf is the cohomology sheaf of the relative cone at `N = ∂M`.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a ring `k` and a model `I` on a space of
dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, the orientation sheaf
`orientationSheaf k M I` is isomorphic to `relativeConeHomologyZeroSheaf (ModuleCat.of k k)` for
the tame boundary subset `N = ∂M`. The isomorphism is the inverse of the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`
(`isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary`). -/
def orientationSheafRelativeConeIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    orientationSheaf k M I ≅
      relativeConeHomologyZeroSheaf (ModuleCat.of k k) (isTameBoundarySubset_boundary (n := n) M) :=
  haveI := isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary k hE hI
  (asIso (relativeConeHomologyZeroSheafToOrientationSheaf k hE
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    (isTameBoundarySubset_boundary (n := n) M))).symm

/-- The inverse of `orientationSheafRelativeConeIso` is the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf` at `N = ∂M`. -/
@[simp]
lemma orientationSheafRelativeConeIso_inv (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    (orientationSheafRelativeConeIso k hE hI).inv =
      relativeConeHomologyZeroSheafToOrientationSheaf k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M) :=
  (rfl)

/-- **On the interior, `orientationSheafRelativeConeIso` is the isomorphism on `M°`.** The
restriction to the interior `I.interiorOpens M` of the inverse of
`orientationSheafRelativeConeIso` is `relativeConeHomologyZeroSheafRestrictIso`. -/
theorem sheafRestrict_map_orientationSheafRelativeConeIso_inv (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        (orientationSheafRelativeConeIso k hE hI).inv =
      (relativeConeHomologyZeroSheafRestrictIso k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M)).hom := by
  rw [orientationSheafRelativeConeIso_inv]
  exact sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE _ _

/-- **The stalk maps of `orientationSheafRelativeConeIso`.** At every point `x` of `M`, the map on
stalks of `orientationSheafRelativeConeIso` is the inverse of that of the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`, which is an isomorphism at `x`
(`isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`). -/
theorem stalkFunctor_map_orientationSheafRelativeConeIso_hom (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (x : M) :
    haveI := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
      (isTameBoundarySubset_boundary (n := n) M)
      (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
        (orientationSheafRelativeConeIso k hE hI).hom.hom =
      inv ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hE
          ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
          (isTameBoundarySubset_boundary (n := n) M)).hom) := by
  have := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
    (isTameBoundarySubset_boundary (n := n) M)
    (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← orientationSheafRelativeConeIso_inv k hE hI, ← Functor.map_comp,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]
  exact CategoryTheory.Functor.map_id _ _


/-- **`orientationSheafRelativeConeIso` at a point of the interior.** Let `x` be a point of the
interior `M°` and `s` a section of `orientationSheaf k M I` over an open `U ∋ x`. Send `s` by
`orientationSheafRelativeConeIso` to a section of the cohomology sheaf of the relative cone at
`N = ∂M`, and read its germ at `x` in `H_(n+1)(M, M ∖ x)`: the stalk is the cohomology in degree
`0` of the cone at `{x}` (`relativeConeHomologyZeroSheafStalkIso`), which is
`H_(n+1)(M, M ∖ x)` since `{x}` misses `∂M` (`relativeConeHomologyZeroIsoOfDisjoint`). The result
is the germ of `s` at `x`, read in `H_(n+1)(M°, M° ∖ x)` (`orientationSheafInteriorStalkIso`) and
sent to `H_(n+1)(M, M ∖ x)` by the map that the inclusion `M° → M` induces, as in
`orientationSheafRelBoundaryStalkIso_hom`. -/
theorem orientationSheafRelativeConeIso_hom_app_comp_germ (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (U : Opens M) (x : I.interior M)
    (hx : x.val ∈ U) :
    (orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) ≫
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M)).presheaf.germ U x.val hx ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M) x.val).hom ≫
        (relativeConeHomologyZeroIsoOfDisjoint (ModuleCat.of k k) n
          (disjoint_singleton_interior
            ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
            x)).hom =
      (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafInteriorStalkIso k M I x).hom ≫
        eqToHom (by rw [hE]) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) ⟨Subtype.val, continuous_subtypeVal⟩
          (S := {x}) (T := {x.val})
          (by
            rw [ContinuousMap.coe_mk, ← Set.image_singleton, Subtype.val_injective.preimage_image])
          (n + 1) := by
  have hN := isTameBoundarySubset_boundary (n := n) M
  have hNI := hN.subset_boundary_of_interiorOpens_eq hI
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  let V : Opens (I.interiorOpens M : Opens (TopCat.of M)) :=
    (Opens.map (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj U
  let L : Compacts (I.interiorOpens M : Opens (TopCat.of M)) := {x}
  have hL : (L : Set (I.interiorOpens M)) ⊆ V := Set.singleton_subset_iff.2 hx
  have h1 := relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict k hE hNI hN V L hL
  have h2 := relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap
    (ModuleCat.of k k) hNI hN L
  have hVU : (Opens.isOpenEmbedding (X := TopCat.of M) (I.interiorOpens M)).isOpenMap.functor.obj V
      ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  rw [germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    germ_orientationSheafInteriorStalkIso_hom_assoc]
  -- it suffices to compare the two sides on the image of the comparison map, the inverse of the
  -- isomorphism; that map is the unit of `sheafRestrictPushforwardAdjunction` followed by the
  -- pushforward of `relativeConeHomologyZeroSheafRestrictIso`
  refine (cancel_epi ((orientationSheafRelativeConeIso k hE hI).inv.hom.app (op U))).1 ?_
  rw [← NatTrans.comp_app_assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, Category.id_comp]
  simp only [orientationSheafRelativeConeIso_inv,
    relativeConeHomologyZeroSheafToOrientationSheaf_def,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- `erw`: the goal mentions sections over opens of `TopCat.of M°` and of
  -- `TopCat.of (interiorOpens M)`, which agree only by unfolding `interiorOpens`, so `rw` cannot
  -- abstract its subterms
  erw [Adjunction.homEquiv_unit]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  -- `erw`, for the same reason: the unit and the pushforward on sections
  erw [Opens.sheafRestrictPushforwardAdjunction_unit_app_hom_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app']
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  have hX : (eqToHom (orientationSheaf_def k M I).symm).hom.app (op U) ≫
      eqToHom (congrArg (fun P ↦ P.obj (op U)) (orientationSheaf_presheaf k M I)) ≫
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL := by
    rw [ObjectProperty.eqToHom_hom, eqToHom_app, eqToHom_trans_assoc]
    -- the composite `eqToHom` relates the sections of the pushforward of the sheaf of the
    -- orientation K-sheaf of `M°` over `U` with those of its presheaf over `V`, which agree by
    -- definition
    exact Category.id_comp _
  -- the computation on `M°`: the component on `{x}` of the image of a section of the cone sheaf
  -- over `V` under `relativeConeHomologyZeroSheafRestrictIso`
  rw [← hX] at h1
  have h1' := whisker_eq ((relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN).obj.map
    (homOfLE hVU).op) (h1 =≫ (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op
      ({x} : Compacts (TopCat.of (I.interior M)))))
      (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (I.interior M) E)) ≫
      eqToHom (by rw [hE]; rfl) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) ⟨Subtype.val, continuous_subtypeVal⟩
          (S := {x}) (T := {x.val})
          (by
            rw [ContinuousMap.coe_mk, ← Set.image_singleton, Subtype.val_injective.preimage_image])
          (n + 1)))
  have hY : ∀ (F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M))
      (hF : F = (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN)),
      F.obj.map (homOfLE hVU).op ≫
        ((I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map (eqToHom hF)).hom.app
          (op V) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict
          ((IsOpenMap.functor (f := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(I.interiorOpens M, M)))
            (I.interiorOpens M : Opens (TopCat.of M)).isOpenEmbedding'.isOpenMap).obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) =
      eqToHom (by rw [hF]; rfl) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U
          (L.map _ continuous_subtypeVal) ((Set.image_mono hL).trans hVU) := by
    rintro _ rfl
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom,
      NatTrans.id_app]
    exact (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.toPresheaf_map_kRestrict
      (homOfLE hVU) _ _
  have hZ := hY _ (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN) =≫
    ((relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN).hom.hom.app (op L) ≫
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op
        ({x} : Compacts (TopCat.of (I.interior M)))))
        (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (I.interior M) E)) ≫
      eqToHom (by rw [hE]; rfl) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) ⟨Subtype.val, continuous_subtypeVal⟩
          (S := {x}) (T := {x.val})
          (by
            rw [ContinuousMap.coe_mk, ← Set.image_singleton, Subtype.val_injective.preimage_image])
          (n + 1))
  -- `h1'` and `hZ` meet the goal and each other only up to the association of composites and to
  -- `V = (Opens.map _).obj (unop (op U))`, which the two `rfl` goals check: `simp` and `rw`
  -- cannot reassociate them, for the reason above
  refine Eq.trans ?_ ((hZ.symm.trans ?_).trans (h1'.symm.trans ?_))
  rotate_left
  · rfl
  · rfl
  -- the comparison at the compact set `{x}` of `M°`, seen as `{x}` in `M`, by
  -- `relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap`
  have core : ∀ (L₁ : Compacts (TopCat.of M)) (_ : L.map _ continuous_subtypeVal = L₁)
      (h₁ : (L₁ : Set M) ⊆ U) (h₀ : ((L.map _ continuous_subtypeVal : Compacts (TopCat.of M)) :
        Set M) ⊆ U)
      (hd : Disjoint ((𝓡∂ (n + 1)).boundary M) (Compacts.coeOrderHom (TopCat.of M) L₁))
      (hT : (⟨Subtype.val, continuous_subtypeVal⟩ : C(I.interiorOpens M, M)) ⁻¹' (L₁ : Set M) ⊆
        (L : Set (I.interiorOpens M)))
      {A B : ModuleCat.{w} k}
      (e₁ : (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) (I.interiorOpens M) (n + 1)).obj
        (op L) = A) (e₂ : A = B)
      (e₃ : B = TauCeti.localHomology (ModuleCat.of k k) (L : Set (I.interiorOpens M)) (n + 1)),
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U L₁ h₁ ≫
        eqToHom (congrArg (fun P ↦ P.obj (op L₁))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroIsoOfDisjoint (ModuleCat.of k k) n hd).hom =
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U _ h₀ ≫
        ((relativeConeHomologyZeroKPresheafPullbackIso (ModuleCat.of k k) hNI hN).hom.app (op L) ≫
          eqToHom e₁) ≫ eqToHom e₂ ≫ eqToHom e₃ ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) ⟨Subtype.val, continuous_subtypeVal⟩
          (T := (L₁ : Set M)) hT (n + 1) := by
    rintro _ rfl h₁ h₀ hd hT A B e₁ e₂ e₃
    subst e₃ e₂
    rw [← h2]
    -- `erw`: the two `eqToHom`s compose to an identity only up to unfolding the pullback of
    -- K-presheaves along `M° → M`
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- the remaining `eqToHom e₁` identifies the local homology K-presheaf of `M°` at `{x}` with
    -- `H_(n+1)(M°, M° ∖ x)`, which agree by definition
    rfl
  simp only [relativeConeHomologyZeroKSheafPullbackIso_hom_hom, NatTrans.comp_app, eqToHom_app,
    Category.assoc]
  exact whisker_eq _ (core {x.val} (Compacts.ext (Set.image_singleton)) _ _ _ _ _ _ _)
end SymplecticGeometry

end
