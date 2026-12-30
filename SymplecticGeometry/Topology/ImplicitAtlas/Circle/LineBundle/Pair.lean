/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.ThomCocycle

/-!
# The pair of the Borel line bundle

For a circle pair `P` with pair $(Y, Y')$, the Borel line bundle $L_Y$ over $B(Y)$
(`SymplecticGeometry.circleBorel.lineBundle P`) restricts over $B(Y')$ to a subspace of its total
space, the vectors whose base point lies in `SymplecticGeometry.circleBorel.baseSubset P`
(`SymplecticGeometry.circleBorel.lineBundleSubset P`). This file makes the pair of the total space
and this subspace a functor `SymplecticGeometry.circleBorel.lineBundlePair` from circle pairs to
topological pairs, whose maps are the maps of Borel line bundles
`SymplecticGeometry.circleBorel.lineBundleMap f`, taken as the maps of Thom pairs
`SymplecticGeometry.circleBorel.thomPairMap f` on total spaces: these lie over `baseSpaceMap f`,
so they keep the subspaces, and the functor laws are `thomPairMap_id` and `thomPairMap_comp`.

It relates this pair to the Borel pairs of `Circle/Chains/Borel/Basic.lean` by three natural maps of
pairs:

* the zero section `SymplecticGeometry.circleBorel.lineBundleZeroSection`, from
  `SymplecticGeometry.circleBorel.base`, the map of pairs of Tau Ceti's `TauCeti.zeroSectionHom`;
  it is natural since the maps of line bundles are linear on fibres, by Tau Ceti's
  `TauCeti.zeroSectionHom_comp_thomPairMapOfFiberwise_fst`;
* the bundle projection `SymplecticGeometry.circleBorel.lineBundleProj`, to `circleBorel.base`,
  the map of pairs of Tau Ceti's `TauCeti.thomPairProj`; it is natural by Tau Ceti's
  `TauCeti.thomPairMapOfFiberwise_fst_comp_thomPairProj`;
* the inclusion `SymplecticGeometry.circleBorel.sphereBundleIncl` of $E(Y)$ as the unit circle
  bundle of $L_Y$, from `circleBorel.total ⋙ CirclePair.forget`, through
  `SymplecticGeometry.circleBorel.sphereBundleHomeomorph`; it is natural by
  `SymplecticGeometry.circleBorel.lineBundleMap_sphereBundleHomeomorph`.

The zero section followed by the projection is the identity of `circleBorel.base`
(`SymplecticGeometry.circleBorel.lineBundleZeroSection_comp_lineBundleProj`, from Tau Ceti's
`TauCeti.zeroSectionHom_comp_thomPairProj`), and the inclusion of the circle bundle followed by
the projection is the Borel quotient map `SymplecticGeometry.circleBorel`
(`SymplecticGeometry.circleBorel.sphereBundleIncl_comp_lineBundleProj`).

## Main definitions

* `SymplecticGeometry.circleBorel.lineBundlePair`: the functor
  $P \mapsto (L_Y, L_Y|_{B(Y')})$ from circle pairs to topological pairs.
* `SymplecticGeometry.circleBorel.lineBundleZeroSection`,
  `SymplecticGeometry.circleBorel.lineBundleProj`,
  `SymplecticGeometry.circleBorel.sphereBundleIncl`: the zero section, the projection and the
  inclusion of the unit circle bundle, as natural maps of pairs.
* `SymplecticGeometry.circleBorel.lineBundlePairToThomPair`: when the subspace $Y'$ is empty, the
  identity of $L_Y$ as a map of pairs from $(L_Y, \emptyset)$ to Tau Ceti's Thom pair
  (`SymplecticGeometry.circleBorel.lineBundleSubset_eq_empty`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the disc and sphere bundles of a vector bundle).
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{u}) {Q : CirclePair.{u}}

/-- The restriction of the Borel line bundle of `P` to $B(Y')$: the vectors of
`lineBundle P` whose base point lies in `baseSubset P`. -/
def lineBundleSubset : Set (TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P))) :=
  TotalSpace.proj ⁻¹' baseSubset P

-- So that simp can use it, the membership is stated in `Set (TotalSpace _ _)` rather than in the
-- type of `lineBundleSubset P`, whose `(TopCat.of _).carrier` simp reduces in the goal but not
-- when it indexes a lemma.
variable {P} in
@[simp]
theorem mem_lineBundleSubset_iff {v : TotalSpace (ULift.{u} ℂ) (lineBundle P)} :
    Membership.mem (γ := Set (TotalSpace (ULift.{u} ℂ) (lineBundle P))) (lineBundleSubset P) v ↔
      v.proj ∈ baseSubset P :=
  Iff.rfl

/-- When the subspace $Y'$ of `P` is empty, so is the part of the Borel line bundle over
$B(Y')$. -/
theorem lineBundleSubset_eq_empty [IsEmpty (CirclePair.forget.obj P).snd] :
    lineBundleSubset P = ∅ := by
  rw [lineBundleSubset, baseSubset_eq_empty]
  exact Set.preimage_empty

variable {P}

/-- The map of Thom pairs of Borel line bundles keeps the restrictions over $B(Y')$ and
$B(Z')$. -/
theorem mapsTo_thomPairMap_fst (f : P ⟶ Q) :
    Set.MapsTo (TopPair.Hom.fst (thomPairMap f)) (lineBundleSubset P) (lineBundleSubset Q) :=
  fun v hv ↦ by
    rw [thomPairMap_fst_apply, mem_lineBundleSubset_iff, proj_lineBundleMap, coe_orbitSpaceMap]
    exact mapsTo_baseSpaceMap f hv

end circleBorel

open circleBorel in
/-- **The pair of the Borel line bundle**: a circle pair `P` with pair $(Y, Y')$ goes to the pair
of the total space of `circleBorel.lineBundle P` and its part over $B(Y')$, and an equivariant
map of pairs `f` to the map of pairs given on total spaces by `circleBorel.thomPairMap f`, that
is by `circleBorel.lineBundleMap f`. -/
-- Exposed so that other files can type `lineBundlePair.obj P` as
-- `TopPair.ofSubset (lineBundleSubset P)`, as `circleBorel.base` is.
@[expose]
def circleBorel.lineBundlePair : CirclePair.{u} ⥤ TopPair.{u} where
  obj P := TopPair.ofSubset (lineBundleSubset P)
  map f := TopPair.ofSubsetMap (TopPair.Hom.fst (thomPairMap f)) (mapsTo_thomPairMap_fst f)
  map_id P := TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ by
    rw [TopPair.ofSubsetMap_fst_apply, thomPairMap_id, TopPair.Hom.fst_id, TopCat.id_app,
      TopPair.Hom.fst_id, TopCat.id_app])
  map_comp f f' := TopPair.hom_ext_of_fst _ <| by
    rw [TopPair.ofSubsetMap_fst, thomPairMap_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{u}) {Q : CirclePair.{u}}

theorem lineBundlePair_obj : lineBundlePair.obj P = TopPair.ofSubset (lineBundleSubset P) :=
  (rfl)

/-- An equation between vectors of the Borel line bundle of `P`, read in the ambient space of
`lineBundlePair.obj P`, is one in its total space. As a `simp` lemma it retypes such an equation,
so that `simp` closes it once its two sides agree, as `circleBorel.base_obj_fst_eq_iff` does for
the Borel pairs. -/
@[simp]
theorem lineBundlePair_obj_fst_eq_iff (v w : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :
    Eq (α := (lineBundlePair.obj P).fst) v w ↔ v = w :=
  Iff.rfl

/-- When the subspace $Y'$ of `P` is empty, so is the subspace of its Borel line bundle pair. -/
instance isEmpty_lineBundlePair_obj_snd [IsEmpty (CirclePair.forget.obj P).snd] :
    IsEmpty (lineBundlePair.obj P).snd := by
  rw [lineBundlePair_obj]
  exact Set.isEmpty_coe_sort.2 (lineBundleSubset_eq_empty P)

variable {P}

theorem lineBundlePair_map (f : P ⟶ Q) :
    lineBundlePair.map f =
      TopPair.ofSubsetMap (TopPair.Hom.fst (thomPairMap f)) (mapsTo_thomPairMap_fst f) :=
  (rfl)

/-- On total spaces, the map of pairs of Borel line bundles is that of the Thom pairs. -/
theorem lineBundlePair_map_fst (f : P ⟶ Q) :
    TopPair.Hom.fst (lineBundlePair.map f) = TopPair.Hom.fst (thomPairMap f) :=
  TopPair.ofSubsetMap_fst _ _

/-- On total spaces, the map of pairs of Borel line bundles is `lineBundleMap f`. -/
@[simp]
theorem lineBundlePair_map_fst_apply (f : P ⟶ Q) (v : (lineBundlePair.obj P).fst) :
    Eq (α := TotalSpace (ULift.{u} ℂ) (lineBundle Q)) (TopPair.Hom.fst (lineBundlePair.map f) v)
      (lineBundleMap f v) :=
  (ConcreteCategory.congr_hom (lineBundlePair_map_fst f) v).trans (thomPairMap_fst_apply f v)

/-! ### The zero section -/

/-- **The zero section of the Borel line bundle**, as a natural map of pairs from the Borel pair
$(B(Y), B(Y'))$ to the pair of the line bundle: Tau Ceti's `TauCeti.zeroSectionHom` of
`lineBundle P`, which sends $B(Y')$ into the part of the bundle over it. -/
def lineBundleZeroSection : base.{u} ⟶ lineBundlePair.{u} where
  app P := TopPair.ofSubsetMap (zeroSectionHom (ULift.{u} ℂ) (lineBundle P)) fun b hb ↦ by
    rw [zeroSectionHom_apply, mem_lineBundleSubset_iff, zeroSection_proj]
    exact hb
  naturality P Q f := by
    rw [base_map, lineBundlePair_map]
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ ?_
    rw [thomPairMap_def, baseSpaceMap_def]
    exact Eq.symm (zeroSectionHom_comp_thomPairMapOfFiberwise_fst _)

variable (P) in
/-- On total spaces, the zero section of the Borel line bundle is Tau Ceti's `zeroSectionHom`. -/
theorem lineBundleZeroSection_app_fst :
    TopPair.Hom.fst (lineBundleZeroSection.app P) = zeroSectionHom (ULift.{u} ℂ) (lineBundle P) :=
  TopPair.ofSubsetMap_fst _ _

/-- The zero section sends a point `b` of $B(Y)$ to the zero vector of the fibre over `b`. -/
@[simp]
theorem lineBundleZeroSection_app_fst_apply (b : (base.obj P).fst) :
    Eq (α := TotalSpace (ULift.{u} ℂ) (lineBundle P))
      (TopPair.Hom.fst (lineBundleZeroSection.app P) b)
      (zeroSection (ULift.{u} ℂ) (lineBundle P) b) :=
  (ConcreteCategory.congr_hom (lineBundleZeroSection_app_fst P) b).trans
    (zeroSectionHom_apply (ULift.{u} ℂ) (lineBundle P) b)

/-! ### The projection -/

/-- **The projection of the Borel line bundle**, as a natural map of pairs from the pair of the
line bundle to the Borel pair $(B(Y), B(Y'))$: Tau Ceti's `TauCeti.thomPairProj` of
`lineBundle P`, which sends the part of the bundle over $B(Y')$ into $B(Y')$. -/
def lineBundleProj : lineBundlePair.{u} ⟶ base.{u} where
  app P := TopPair.ofSubsetMap (Y := baseSpace P) (thomPairProj (ULift.{u} ℂ) (lineBundle P))
    fun v hv ↦ Set.mem_of_eq_of_mem (thomPairProj_apply (ULift.{u} ℂ) (lineBundle P) v)
      (mem_lineBundleSubset_iff.1 hv)
  naturality P Q f := by
    rw [base_map, lineBundlePair_map]
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ ?_
    rw [thomPairMap_def, baseSpaceMap_def]
    exact thomPairMapOfFiberwise_fst_comp_thomPairProj _

variable (P) in
/-- On total spaces, the projection of the Borel line bundle is Tau Ceti's `thomPairProj`. -/
theorem lineBundleProj_app_fst :
    TopPair.Hom.fst (lineBundleProj.app P) = thomPairProj (ULift.{u} ℂ) (lineBundle P) :=
  TopPair.ofSubsetMap_fst _ _

/-- The projection sends a vector of the Borel line bundle to its base point. -/
@[simp]
theorem lineBundleProj_app_fst_apply (v : (lineBundlePair.obj P).fst) :
    Eq (α := MulAction.orbitRel.Quotient Circle (totalSpace P))
      (TopPair.Hom.fst (lineBundleProj.app P) v) v.proj :=
  (ConcreteCategory.congr_hom (lineBundleProj_app_fst P) v).trans (thomPairProj_apply _ _ v)

/-! ### The map to the Thom pair when the subspace is empty -/

variable (P) in
/-- **The pair of the Borel line bundle in the Thom pair**, when the subspace $Y'$ of `P` is
empty: the identity of the total space of $L_Y$ is a map of pairs from $(L_Y, \emptyset)$ to
Tau Ceti's Thom pair $(L_Y, L_Y \setminus 0)$ (`TauCeti.thomPair`). -/
def lineBundlePairToThomPair [IsEmpty (CirclePair.forget.obj P).snd] :
    lineBundlePair.obj P ⟶ thomPair (ULift.{u} ℂ) (lineBundle P) :=
  TopPair.ofSubsetMap (𝟙 _) (by rw [lineBundleSubset_eq_empty]; exact Set.mapsTo_empty _ _)

-- Not `@[simp]`: `simp` would rewrite this map to `𝟙 _` inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp` and `Category.comp_id` then no longer
-- apply.
variable (P) in
/-- On total spaces, `lineBundlePairToThomPair P` is the identity. -/
theorem lineBundlePairToThomPair_fst [IsEmpty (CirclePair.forget.obj P).snd] :
    Eq (α := TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P)) ⟶
      TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P)))
      (TopPair.Hom.fst (lineBundlePairToThomPair P)) (𝟙 _) :=
  TopPair.ofSubsetMap_fst _ _

variable (P) in
/-- On points, `lineBundlePairToThomPair P` is the identity. -/
theorem lineBundlePairToThomPair_fst_apply [IsEmpty (CirclePair.forget.obj P).snd]
    (x : (lineBundlePair.obj P).fst) :
    TopPair.Hom.fst (lineBundlePairToThomPair P) x = x :=
  ConcreteCategory.congr_hom (lineBundlePairToThomPair_fst P) x

variable (P) in
/-- On singular chains with coefficients in `M`, the map of total spaces of
`lineBundlePairToThomPair P` induces the identity. -/
theorem chainComplexMap_lineBundlePairToThomPair_fst {C : Type*} [Category C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] (M : C)
    [IsEmpty (CirclePair.forget.obj P).snd] :
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundlePairToThomPair P))) M =
      𝟙 _ := by
  rw [lineBundlePairToThomPair_fst]
  exact (congrArg (SSet.chainComplexMap · _) (TopCat.toSSet.map_id _)).trans
    (SSet.chainComplexMap_id _ _)

/-- **The zero section followed by the projection is the identity** of the Borel pair
$(B(Y), B(Y'))$. -/
@[reassoc (attr := simp)]
theorem lineBundleZeroSection_comp_lineBundleProj :
    lineBundleZeroSection.{u} ≫ lineBundleProj.{u} = 𝟙 base.{u} := by
  ext P : 2
  refine TopPair.hom_ext_of_fst _ ?_
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, NatTrans.id_app, TopPair.Hom.fst_id,
    lineBundleZeroSection_app_fst, lineBundleProj_app_fst]
  exact zeroSectionHom_comp_thomPairProj (ULift.{u} ℂ) (lineBundle P)

/-! ### The unit circle bundle -/

variable (P) in
/-- The inclusion of $E(Y)$ as the unit circle bundle of `lineBundle P`, `x ↦ [x, 1]`, as a
morphism of topological spaces. -/
def sphereBundleInclHom : totalSpace P ⟶ TopCat.of (TotalSpace (ULift.{u} ℂ) (lineBundle P)) :=
  TopCat.ofHom ⟨fun x ↦ sphereBundleHomeomorph P x,
    continuous_subtypeVal.comp (sphereBundleHomeomorph P).continuous⟩

-- So that simp can use it, the map is applied as a `C(totalSpace P, TotalSpace _ _)` rather than
-- in the type of `sphereBundleInclHom P`, whose `(TopCat.of _).carrier` simp reduces in the goal
-- but not when it indexes a lemma.
@[simp]
theorem sphereBundleInclHom_apply (x : totalSpace P) :
    DFunLike.coe (F := C(totalSpace P, TotalSpace (ULift.{u} ℂ) (lineBundle P)))
      (sphereBundleInclHom P).hom x = sphereBundleHomeomorph P x :=
  (rfl)

variable (P) in
/-- The inclusion of the unit circle bundle sends $E(Y')$ into the part of the line bundle over
$B(Y')$. -/
theorem mapsTo_sphereBundleInclHom :
    Set.MapsTo (sphereBundleInclHom P) (totalSubset P) (lineBundleSubset P) := fun x hx ↦ by
  rw [mem_lineBundleSubset_iff, sphereBundleInclHom_apply, proj_sphereBundleHomeomorph]
  exact (quotientMap_mem_baseSubset_iff P).2 hx

/-- **The inclusion of the unit circle bundle**, as a natural map of pairs from the pair
$(E(Y), E(Y'))$ of `circleBorel.total` to the pair of the Borel line bundle: the map
`x ↦ sphereBundleHomeomorph P x`, which identifies $E(Y)$ with the unit circle bundle of
`lineBundle P`. -/
def sphereBundleIncl : total.{u} ⋙ CirclePair.forget ⟶ lineBundlePair.{u} where
  app P := TopPair.ofSubsetMap (sphereBundleInclHom P) (mapsTo_sphereBundleInclHom P)
  naturality P Q f := by
    rw [Functor.comp_map, forget_map_total, lineBundlePair_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (TopCat.ext fun x ↦ by
      rw [TopCat.comp_app, TopCat.comp_app, sphereBundleInclHom_apply, sphereBundleInclHom_apply,
        thomPairMap_fst_apply, lineBundleMap_sphereBundleHomeomorph])

variable (P) in
/-- On total spaces, the inclusion of the unit circle bundle is `sphereBundleInclHom P`. -/
theorem sphereBundleIncl_app_fst :
    TopPair.Hom.fst (sphereBundleIncl.app P) = sphereBundleInclHom P :=
  TopPair.ofSubsetMap_fst _ _

/- Not `@[simp]`: the source of `sphereBundleIncl.app P` is `(total ⋙ forget).obj P`, which
`simp` rewrites in the types of the left side, as for `circleBorel.app_fst_apply`. -/
/-- The inclusion of the unit circle bundle sends `x` to `sphereBundleHomeomorph P x`, the class
`[x, 1]`. -/
theorem sphereBundleIncl_app_fst_apply (x : ((total ⋙ CirclePair.forget).obj P).fst) :
    TopPair.Hom.fst (sphereBundleIncl.app P) x =
      (sphereBundleHomeomorph P x : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :=
  (ConcreteCategory.congr_hom (sphereBundleIncl_app_fst P) x).trans (sphereBundleInclHom_apply x)

/-- **The inclusion of the unit circle bundle followed by the projection is the Borel quotient
map** $\pi : (E(Y), E(Y')) \to (B(Y), B(Y'))$. -/
@[reassoc]
theorem sphereBundleIncl_comp_lineBundleProj :
    sphereBundleIncl.{u} ≫ lineBundleProj.{u} = circleBorel.{u} := by
  ext P : 2
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, TopCat.comp_app, app_fst_apply,
    lineBundleProj_app_fst_apply, sphereBundleIncl_app_fst_apply]
  exact proj_sphereBundleHomeomorph x

end circleBorel

end SymplecticGeometry

end
