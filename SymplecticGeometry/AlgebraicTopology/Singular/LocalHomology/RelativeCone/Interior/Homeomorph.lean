/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Disjoint

/-!
# The comparison map of the relative cone commutes with transport along homeomorphisms

Let `M` and `M'` be Hausdorff `(n + 1)`-manifolds with boundary, with tame boundary subsets `N`
and `N'`, models `I` of `M` and `I'` of `M'` on spaces `E` and `E'` of dimension `n + 1` with
`N ⊆ I.boundary M` and `N' ⊆ I'.boundary M'`, and let `φ : M ≃ₜ M'` be a homeomorphism with
`φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`. This file shows that the comparison maps
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf` from the cohomology sheaf of
the relative cone to the orientation sheaf, of `M` and of `M'`, commute with the transports along
`φ`: `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` for the cones
and `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the orientation
sheaves.

* `SymplecticGeometry.homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp`:
  at a compact set `K ⊆ M'` disjoint from `N'` whose preimage `φ⁻¹(K)` is disjoint from `N`, the
  map on `H⁰` of the transport of the relative cones, read in local homology at both ends
  (`SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`), is the map
  `H_(m+1)(M, M ∖ φ⁻¹(K)) ⟶ H_(m+1)(M', M' ∖ K)` of `φ`. This is
  `SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint_hom_naturality` for the map of
  relative cones that `φ` induces, with the cone of `(M, N)` at `φ⁻¹(K)` read as the value at `K`
  of the cone along `K ↦ φ⁻¹(K)`
  (`SymplecticGeometry.homologyMap_eqToHom_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom`).
* `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp`:
  at a point `p ∉ N`, the germ at `φ p` of a transported section, read in `H_(n+1)(M', M' ∖ φ p)`,
  is the germ of the section at `p`, read in `H_(n+1)(M, M ∖ p)`, followed by the map of local
  homology of `φ`. It follows from the components lemma
  `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`
  and the lemma above. It is the counterpart for cones of
  the germ lemma `orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph`: the
  naturality itself. As for
  `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph`, whose
  proof this one follows, both sides are morphisms into the orientation sheaf of `M'`, so they are
  compared on the stalks at the interior points `y` of `M'`
  (`SymplecticGeometry.orientationSheaf_hom_ext`), read in local homology. There, by
  `SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ` on both
  manifolds, both sides send the germ at `y` of a section to the image under the map of local
  homology of `φ` of its germ at `φ⁻¹(y)`: on one side by the germ lemma above, on the other by the
  computation of the stalk isomorphism
  `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` at interior points in local
  homology.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 and Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti Module
open scoped Manifold

universe w v u

namespace SymplecticGeometry

section KPresheaf

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (m : ℕ)
  {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] {N : Set M} {N' : Set M'}

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, and a compact set
`K ⊆ M'` disjoint from `N'` whose preimage `φ⁻¹(K)` is disjoint from `N`, the map on `H⁰` of the
component at `K` of `relativeConeKPresheafOfPushforwardIsoOfHomeomorph`, from the cone of `(M, N)`
at `φ⁻¹(K)` to that of `(M', N')` at `K`, read in local homology at both ends
(`relativeConeHomologyZeroIsoOfDisjoint`), is the map
`H_(m+1)(M, M ∖ φ⁻¹(K)) ⟶ H_(m+1)(M', M' ∖ K)` of `φ`. -/
theorem homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp
    (φ : M ≃ₜ M') (hN : MapsTo φ N N') (hN' : MapsTo φ.symm N' N) {K : Compacts M'}
    (hK : Disjoint N' (Compacts.coeOrderHom (TopCat.of M') K))
    (hK' : Disjoint N (Compacts.coeOrderHom (TopCat.of M)
      (Compacts.properPreimage φ.isProperMap K))) :
    homologyMap ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph R (m + 1) φ hN hN').hom.app
        (op K)) 0 ≫ (relativeConeHomologyZeroIsoOfDisjoint R m hK).hom =
      (relativeConeHomologyZeroIsoOfDisjoint R m hK').hom ≫
        localHomologyMap R φ.toContinuousMap
          (S := (Compacts.properPreimage φ.isProperMap K : Set M)) (T := (K : Set M'))
          Subset.rfl (m + 1) := by
  have hZ : Compacts.coeOrderHom (TopCat.of M) (Compacts.properPreimage φ.isProperMap K) =
      ((Compacts.coeOrderHom (TopCat.of M)).comp
        (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap)) K :=
    -- the value at `K` of the composite of the two monotone maps, by definition
    rfl
  -- the component at `K` of the identification `pushforward_obj_relativeConeKPresheafOf` is the
  -- identification of the cone of `(M, N)` at `φ⁻¹(K)` with the value at `K` of the cone along
  -- `K ↦ φ⁻¹(K)`
  have he : (eqToHom (pushforward_obj_relativeConeKPresheafOf R (m + 1)
      (Compacts.coeOrderHom (TopCat.of M)) (Y' := TopCat.of M') φ.toContinuousMap
      φ.isProperMap)).app (op K) =
        eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R (m + 1) (N := N) (Y := TopCat.of M')
          (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
          (Z' := Compacts.coeOrderHom (TopCat.of M)) (K := op K)
          (K' := op (Compacts.properPreimage φ.isProperMap K)) hZ.symm) :=
    eqToHom_app _ _
  rw [relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom, NatTrans.comp_app, he,
    relativeConeHomologyZeroIsoOfDisjoint_def, relativeConeHomologyZeroIsoOfDisjoint_def]
  -- the cohomology of the cone of `(M, N)` at `φ⁻¹(K)` is also that of the value at `K` of the
  -- cone along `K ↦ φ⁻¹(K)`, and `rw` does not see through this, so the steps are joined by
  -- `Eq.trans`
  refine (eq_whisker (homologyMap_comp _ _ _) _).trans ((Category.assoc _ _ _).trans ?_)
  refine (whisker_eq _ (relativeConeKPresheafOfHomologyIsoOfDisjoint_hom_naturality R (m + 1)
    φ.toContinuousMap hN (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
      (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
    (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) hK' hK (m + 1) (i := 0)
    (by simp))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (eq_whisker (homologyMap_eqToHom_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom
    R (m + 1) (Y := TopCat.of M) (Z := Compacts.coeOrderHom (TopCat.of M))
    (L := Compacts.properPreimage φ.isProperMap K) (Y' := TopCat.of M')
    (Z' := (Compacts.coeOrderHom (TopCat.of M)).comp
      (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap)) (L' := K)
    hZ hK' hK' _ (m + 1) (i := 0) (by simp)) _).trans ?_
  have key : ∀ (S : Set M) (hS : Compacts.coeOrderHom (TopCat.of M)
      (Compacts.properPreimage φ.isProperMap K) = S) (h : φ ⁻¹' K ⊆ S),
      eqToHom (congrArg (localHomology R · (m + 1)) hS) ≫
        localHomologyMap R φ.toContinuousMap h (m + 1) =
      localHomologyMap R φ.toContinuousMap
        (S := (Compacts.properPreimage φ.isProperMap K : Set M)) (T := (K : Set M')) Subset.rfl
        (m + 1) := by
    rintro _ rfl _
    -- `exact`: the sets `Compacts.coeOrderHom _ (φ⁻¹(K))` and `φ⁻¹(K)` agree by unfolding
    exact Category.id_comp _
  exact (Category.assoc _ _ _).trans (whisker_eq _ (key _ hZ _))

end KPresheaf

section Orientation

variable {n : ℕ} {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] {N : Set M} {N' : Set M'}

section Stalk

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N`, `N'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, a point `p ∉ N` of `M` and an
open `W ∋ φ p` of `M'`, the germ at `φ p` of the image under
`relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` of a section over `φ⁻¹(W)`, read in
`H_(n+1)(M', M' ∖ φ p)` (`relativeConeHomologyZeroSheafStalkIso` and
`relativeConeHomologyZeroIsoOfNotMem`, as `φ p ∉ N'`), is the germ of the section at `p`, read in
`H_(n+1)(M, M ∖ p)` in the same way, followed by the map of local homology that `φ` induces. -/
theorem relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (φ : M ≃ₜ M')
    (hφN : MapsTo φ N N') (hφN' : MapsTo φ.symm N' N) (W : Opens M') {p : M} (hp : p ∉ N)
    (hW : φ p ∈ W) :
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom.app
          (op W) ≫
        (relativeConeHomologyZeroSheaf S hN').presheaf.germ W (φ p) hW ≫
        (relativeConeHomologyZeroSheafStalkIso S hN' (φ p)).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem S n
          (fun h ↦ hp (by simpa using hφN' h) : φ p ∉ N')).hom =
      (relativeConeHomologyZeroSheaf S hN).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W) p
          (Opens.mem_map.2 hW) ≫
        (relativeConeHomologyZeroSheafStalkIso S hN p).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem S n hp).hom ≫
        localHomologyMap S φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) (n + 1) := by
  have hL : (({p} : Compacts M) : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W := by
    rintro _ rfl
    exact hW
  have hKL : Compacts.properPreimage φ.isProperMap {φ p} ≤ {p} := fun x hx ↦
    φ.injective (Set.mem_singleton_iff.1 hx)
  rw [germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict_assoc
      S φ hN hN' hφN hφN' W {φ p} _ {p} hL hKL]
  simp only [eqToHom_trans_assoc]
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ ?_))
  have hset : ∀ (A : Set M) (B : Set M') (hA : A = {p}) (hB : B = {φ p}) (h : φ ⁻¹' B ⊆ A),
      localHomologyMap S φ.toContinuousMap h (n + 1) ≫
        eqToHom (congrArg (fun s ↦ localHomology S s (n + 1)) hB) =
      eqToHom (congrArg (fun s ↦ localHomology S s (n + 1)) hA) ≫
        localHomologyMap S φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) (n + 1) := by
    rintro _ _ rfl rfl _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hK : Disjoint N' (Compacts.coeOrderHom (TopCat.of M') {φ p}) := by
    rw [Compacts.coeOrderHom_singleton, disjoint_singleton_right]
    exact fun h ↦ hp (by simpa using hφN' h)
  have hpL : Disjoint N (Compacts.coeOrderHom (TopCat.of M) {p}) := by
    rwa [Compacts.coeOrderHom_singleton, disjoint_singleton_right]
  rw [relativeConeHomologyZeroIsoOfNotMem_hom, relativeConeHomologyZeroIsoOfNotMem_hom,
    Category.assoc (relativeConeHomologyZeroIsoOfDisjoint _ _ _).hom,
    ← hset _ _ (Compacts.coeOrderHom_singleton p) (Compacts.coeOrderHom_singleton (φ p))
      fun _ hx ↦ hKL hx]
  -- the map of relative cones of `φ`, restricted from `{p}` to `φ⁻¹{φ p}` and read in local
  -- homology, is the map of local homology of `φ`
  have hA : homologyMap ((relativeConeKPresheafOf S N
        (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map (homOfLE hKL).op) 0 ≫
      homologyMap ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1)
        φ hφN hφN').hom.app (op {φ p})) 0 ≫
      (relativeConeHomologyZeroIsoOfDisjoint S n hK).hom =
    (relativeConeHomologyZeroIsoOfDisjoint S n hpL).hom ≫
      localHomologyMap S φ.toContinuousMap
        (S := (({p} : Compacts M) : Set M)) (T := (({φ p} : Compacts M') : Set M'))
        (fun _ hx ↦ hKL hx) (n + 1) := by
    -- the composites meet at the cohomology of the cone of `(M, N)` at `φ⁻¹{φ p}`, spelled as a
    -- value of the pushforward on one side and of the cone itself on the other, so `rw` does
    -- not see them and the steps are joined by `Eq.trans`
    exact (whisker_eq _ (homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp
        S n φ hφN hφN' hK
        (hpL.mono_right ((Compacts.coeOrderHom (TopCat.of M)).monotone hKL)))).trans
      ((reassoc_of% (relativeConeHomologyZeroIsoOfDisjoint_hom_naturality S n hKL hpL)) _ |>.trans
        (whisker_eq _ (localHomologyRestriction_comp_localHomologyMap _ _ _ _ _)))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (eq_whisker hA _)
  exact (whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end Stalk

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' M']
  (k : Type w) [Ring k]

/-- **Naturality of `relativeConeHomologyZeroSheafToOrientationSheaf` for a homeomorphism.** Let
`M`, `M'` be Hausdorff `(n + 1)`-manifolds with boundary with tame boundary subsets `N`, `N'`, and
models `I`, `I'` on spaces of dimension `n + 1` with `N ⊆ I.boundary M` and
`N' ⊆ I'.boundary M'`. For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the
transport `relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` of the cohomology sheaves of
the relative cones followed by the comparison map of `M'` is the pushforward along
`(TopCat.isoOfHomeo φ).hom` of the comparison map of `M` followed by the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` of the orientation sheaves. -/
@[reassoc]
theorem relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph
    (hE : finrank ℝ E = n + 1) (hE' : finrank ℝ E' = n + 1) (hNI : N ⊆ I.boundary M)
    (hNI' : N' ⊆ I'.boundary M') (hN : IsTameBoundarySubset n N)
    (hN' : IsTameBoundarySubset n N') (φ : M ≃ₜ M') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph (ModuleCat.of k k) φ hN hN' hφN
        hφN').hom ≫ relativeConeHomologyZeroSheafToOrientationSheaf k hE' hNI' hN' =
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).map
          (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN) ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I I' (hE.trans hE'.symm)
          φ).hom := by
  refine orientationSheaf_hom_ext k M' I' ?_
  rintro ⟨q, hqI⟩
  obtain ⟨p, rfl⟩ : ∃ p : M, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
  have hpI : p ∈ I.interior M := by
    simpa using φ.symm.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I' I
      (hE'.trans hE.symm) hqI
  rw [← cancel_mono ((orientationSheafStalkIsoOfMemInterior k M' I' ⟨φ p, hqI⟩).hom ≫
    eqToHom (congrArg (localHomology (ModuleCat.of k k) ({φ p} : Set M')) hE'))]
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ k hE' hNI' hN' W
      ⟨φ p, hqI⟩ hW,
    ← germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_assoc k I I' (hE.trans hE'.symm) φ W
      p hW]
  have hfin :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I I' (hE.trans hE'.symm) φ ⟨p, hpI⟩ (φ p) rfl hqI
  rw [eqToHom_refl, Category.id_comp] at hfin
  rw [reassoc_of% hfin]
  have hdeg : ∀ (a b c : ℕ) (hab : a = b) (hbc : b = c),
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p} : Set M)) hab) ≫
        localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) b ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({φ p} : Set M')) hbc) =
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p} : Set M)) (hab.trans hbc)) ≫
        localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) c := by
    rintro a _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hdeg _ _ _ (hE.trans hE'.symm) hE']
  -- both sides are now the germ at `p` of the section, read in local homology, followed by the
  -- map of local homology of `φ`
  refine Eq.trans ?_ ((reassoc_of%
    (relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ k hE hNI hN
      ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W)
      ⟨p, hpI⟩ hW)) _).symm
  exact relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp (ModuleCat.of k k)
    hN hN' φ hφN hφN' W (I.notMem_of_mem_interior_of_subset_boundary hpI hNI) hW

end Orientation

end SymplecticGeometry

end
