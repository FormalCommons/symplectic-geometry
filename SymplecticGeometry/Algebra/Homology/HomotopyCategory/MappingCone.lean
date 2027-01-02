/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Mapping cones: coproducts, limits, and maps of mapping cone functors

Let `C` be a preadditive category with binary biproducts, `φ j : X j ⟶ Y j` a family of maps of
cochain complexes indexed by `J`, `cX` and `cY` colimit cofans of the families `X` and `Y`, and
`g : cX.pt ⟶ cY.pt` a map that is compatible with the `φ j` and the injections. Then the mapping
cone of `g`, with the maps `mappingCone (φ j) ⟶ mappingCone g` that the commutative squares
induce, is a coproduct of the mapping cones of the `φ j`:

* `CochainComplex.mappingCone.cofan`: the cofan with point `mappingCone g`;
* `CochainComplex.mappingCone.isColimitCofanMkXOfIsColimit`: its terms of a given degree form a
  colimit cofan when the terms of the relevant degrees of `cX` and `cY` do;
* `CochainComplex.mappingCone.isColimitCofan`: it is a colimit cofan, when `C` has coproducts of
  shape `J`;
* `CochainComplex.mappingCone.coproductIso`: the resulting isomorphism from any colimit cofan of
  the `mappingCone (φ j)` to `mappingCone g`, with its compatibility with the injections, with
  `mappingCone.inr` and with the third map of `mappingCone.triangle`.

The proof is degreewise: in each degree, the mapping cone is a binary biproduct of a term of the
source and a term of the target, and evaluation in a degree preserves coproducts
(`HomologicalComplex.isColimitOfEval`). The components of `mappingCone.map` on the two
summands are Tau Ceti's `CochainComplex.mappingCone.inl_v_map_f` and `inr_f_map_f`.

Mapping cones also commute with limits, of any shape that `C` has: for a natural transformation
`φ : F ⟶ G` of functors with values in cochain complexes, limit cones `cF` and `cG` over `F` and
`G`, and a map `g : cF.pt ⟶ cG.pt` compatible with `φ` and the projections, the mapping cone of
`g`, with the maps `mappingCone g ⟶ mappingCone (φ.app X)` that the commutative squares induce
(`CochainComplex.mappingCone.cone`), is a limit of the mapping cone functor of `φ`
(`CochainComplex.mappingCone.isLimitCone`). The proof is the dual of the one for coproducts,
degree by degree (`CochainComplex.mappingCone.isLimitMapConeEvalConeOfIsLimit`). For the limits
themselves this gives `CochainComplex.mappingCone.limMapIso φ`, from the mapping cone of
`limMap φ` to the limit of the mapping cone functor of `φ`, natural in commutative squares
(`CochainComplex.mappingCone.map_limMap_limMapIso_hom`).

The map of mapping cones induced by a commutative square is a monomorphism in a degree when
its two vertical maps are monomorphisms in the relevant degrees
(`CochainComplex.mappingCone.mono_map_f`), as Tau Ceti's `CochainComplex.mappingCone.isIso_map_f`
says for isomorphisms. It is additive in the square (`CochainComplex.mappingCone.map_add`), which
completes Tau Ceti's `CochainComplex.mappingCone.map_sub` and `map_zsmul`; its proof is that of
`map_sub`. Two composites of maps of mapping cones along commutative squares agree when the
composites of their vertical maps do (`CochainComplex.mappingCone.map_comp_map`), which
generalizes Tau Ceti's `CochainComplex.mappingCone.map_comp_map_id_id`; its proof is that of
`map_comp_map_id_id`. Along equal squares the maps agree through `eqToHom` of the equal cones
(`CochainComplex.mappingCone.map_congr`).

The file also makes Tau Ceti's mapping cone functor `CategoryTheory.NatTrans.mappingConeFunctor τ`
of a natural transformation `τ : F ⟶ G`, with values in cochain complexes, functorial in
commutative squares of natural transformations:

* `CategoryTheory.NatTrans.mappingConeFunctorMap`: for a commutative square `τ ≫ β = α ≫ τ'`,
  the natural transformation `mappingConeFunctor τ ⟶ mappingConeFunctor τ'` given at each object
  by `mappingCone.map`, compatible with identities and with vertical composition of squares
  (`CategoryTheory.NatTrans.mappingConeFunctorMap_id`, `mappingConeFunctorMap_comp`), and
  additive in the square (`CategoryTheory.NatTrans.mappingConeFunctorMap_add`,
  `mappingConeFunctorMap_zsmul`). Tau Ceti
  builds its special case `α = 𝟙` by hand, as a local definition in the proof of
  `TauCeti.CategoryTheory.isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor`.
* `CategoryTheory.NatTrans.mappingConeFunctorRetract`: a retract `τ → τ'` in the category of
  arrows of functors induces a retract of mapping cone functors, whose section and retraction are
  the maps of mapping cone functors of the two squares.

Precomposed with a functor `H`, the mapping cone functor of `τ` is that of the whiskered
transformation `H ◁ τ` (`CategoryTheory.NatTrans.comp_mappingConeFunctor`); whiskered by `H`, the
map of mapping cone functors of a square and the inclusion of the target in the mapping cone
functor are those of the whiskered data
(`CategoryTheory.NatTrans.whiskerLeft_mappingConeFunctorMap`, `whiskerLeft_mappingConeInr`).
That inclusion, `CategoryTheory.NatTrans.mappingConeInr τ : G ⟶ mappingConeFunctor τ`, is the
first map of Tau Ceti's `CategoryTheory.NatTrans.mappingConeInrShortComplex`
(`CategoryTheory.NatTrans.mappingConeInrShortComplex_f_eq`), typed with source `G` and target
`mappingConeFunctor τ` rather than the objects of the short complex, so that its commutation
with the map of mapping cone functors is a simp lemma
(`CategoryTheory.NatTrans.mappingConeInr_comp_mappingConeFunctorMap`). It also commutes with the
second maps of the two short complexes, the negative first projections onto the shifted sources
(Mathlib's `mor₃`)
(`CategoryTheory.NatTrans.mappingConeFunctorMap_comp_mappingConeInrShortComplex_g`), by
Mathlib's `CochainComplex.mappingCone.triangleMap` at each object. Tau Ceti's comparison
`CategoryTheory.NatTrans.mappingConeFunctorCompMapHomologicalComplexIso` of the mapping cone
functor with an additive functor applied termwise is natural in commutative squares
(`CategoryTheory.NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_map`),
by Tau Ceti's `CochainComplex.mappingCone.mapHomologicalComplexIso_hom_map` at each object, and in
the additive functor
(`CategoryTheory.NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_naturality`), by Tau
Ceti's `CochainComplex.mappingCone.mapHomologicalComplexIso_hom_naturality`.

An isomorphism of arrows of functors induces an isomorphism of their mapping cone functors
(`CategoryTheory.NatTrans.mappingConeFunctorMapIso`). For a natural transformation `τ : A ⟶ B` of
functors `D' ⥤ D ⥤ CochainComplex C ℤ`, the mapping cone functors of its components form a
functor on `D'` (`CategoryTheory.NatTrans.mappingConeFunctorFunctor`), and the mapping cones of
the maps of limits `limMap (τ.app K)` are the limits of these mapping cone functors, naturally in
`K` (`CategoryTheory.NatTrans.mappingConeFunctorWhiskerRightLimIso`).

The values of the mapping cone functor of `τ : F ⟶ G` are strictly supported in degrees `≤ N`
when those of `F` and `G` are
(`CategoryTheory.NatTrans.isStrictlyLE_mappingConeFunctor_obj`), by Tau Ceti's
`CochainComplex.isStrictlyLE_mappingCone`.

In each degree, the third map of the standard triangle `mappingCone φ ⟶ K⟦1⟧` is `-fst φ`
(`CochainComplex.mappingCone.triangle_mor₃_f_shiftFunctorObjXIso_hom`).

When the source of `φ` is zero, so that `inr φ` is an isomorphism (Tau Ceti's
`CochainComplex.mappingCone.isIso_inr_of_isZero`), its inverse is `desc φ 0 (𝟙 _)`
(`CochainComplex.mappingCone.inv_inr_of_isZero`).

In an abelian category, on cohomology:

* the third map of the triangle is natural for the map of mapping cones induced by a commutative
  square (`CochainComplex.mappingCone.homologyMap_map_comp_triangle_mor₃`, from the third square
  of Mathlib's `CochainComplex.mappingCone.triangleMap`);
* for maps out of complexes extended along an embedding `e` with `e n = 1`, two maps of mapping
  cones followed by the third map of the triangle, read on `H_n` of the unextended complex through
  Mathlib's `HomologicalComplex.extendHomologyIso`, are the third map of the triangle of the source
  followed by `H_n` of the composite of the first components
  (`CochainComplex.mappingCone`'s
  `homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom`);
* for a short exact sequence `S`, the third map of the triangle of the mapping cone of `S.f` is the
  connecting morphism of `S` after `descShortComplex S`
  (`CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_shiftIso_hom`). It restates Mathlib's
  `CochainComplex.mappingCone.homologySequenceδ_triangleh` outside the homotopy category, by the
  steps of Tau Ceti's `CochainComplex.mappingCone.shiftMap_mappingConeCompTriangle_mor₃`.
* the cohomology of `K`, `L` and `mappingCone φ` forms a long exact sequence. Exactness at
  `H^n(L)`, of `H^n(K) ⟶ H^n(L) ⟶ H^n(mappingCone φ)` by `φ` and `inr φ`
  (`CochainComplex.mappingCone.homology_exact₂`), is Tau Ceti's
  `HomologicalComplex.homotopyCofiber.exact_homologyMap_homologyMap_inr`, read through Mathlib's
  definition of `mappingCone φ` as `homotopyCofiber φ`; so is the vanishing of the composite
  (`CochainComplex.mappingCone.homologyMap_comp_homologyMap_inr`). The two sequences that
  involve the third map of the triangle are `H^n(L) ⟶ H^n(mappingCone φ) ⟶ H^n(K⟦1⟧)` (by
  `inr φ` and the third map, `CochainComplex.mappingCone.homology_exact₃`) and
  `H^n(mappingCone φ) ⟶ H^n(K⟦1⟧) ⟶ H^n(L⟦1⟧)` (by the third map and `φ⟦1⟧'`,
  `CochainComplex.mappingCone.homology_exact₁`). The latter comes from Mathlib's
  `CochainComplex.homologyMap_exact₂_of_distTriang`, applied to the second rotation of
  `triangle φ`, which is distinguished in the standard derived category
  (`HasDerivedCategory.standard`; this is
  `DerivedCategory.mappingCone_triangle_rotate_rotate_distinguished`), as in Tau Ceti's
  `TopCat.KPresheaf.isPullback_homologyMap`.
  The former is the exactness of the degreewise split short exact sequence
  `CochainComplex.mappingCone.triangleRotateShortComplex φ`, as in Tau Ceti's
  `CochainComplex.exactAt_mappingCone`.

The third map of the triangle also commutes on cohomology with a functor `F` to an abelian
category that preserves homology, through the comparison of `F` of a mapping cone with the
mapping cone of the image
(`CochainComplex.mappingCone.map_homologyMap_triangle_mor₃_comp_shiftIso_hom_app`); the source
category need only be preadditive, with binary biproducts and homology. On chains this is
Mathlib's `CochainComplex.mappingCone.map_δ`; on cohomology it also uses the commutation of `F`
with the shift sequence,
`CochainComplex.map_shiftIso_hom_app_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`.
-/

public section

open CategoryTheory Limits

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {J : Type*} {X Y : J → CochainComplex C ℤ} (φ : ∀ j, X j ⟶ Y j)
  {cX : Cofan X} {cY : Cofan Y} (g : cX.pt ⟶ cY.pt) (hg : ∀ j, φ j ≫ cY.inj j = cX.inj j ≫ g)

/-- The cofan of the mapping cones of a family of maps `φ j : X j ⟶ Y j` with point the mapping
cone of a map `g : cX.pt ⟶ cY.pt` between the points of cofans of `X` and `Y` that is
compatible with the `φ j`; its injections are the maps of mapping cones `mappingCone.map`
induced by the commutative squares. -/
@[expose] noncomputable def cofan : Cofan (fun j ↦ mappingCone (φ j)) :=
  Cofan.mk (mappingCone g) (fun j ↦ map (φ j) g (cX.inj j) (cY.inj j) (hg j))

@[simp]
lemma cofan_pt : (cofan φ g hg).pt = mappingCone g := rfl

@[simp]
lemma cofan_inj (j : J) : (cofan φ g hg).inj j = map (φ j) g (cX.inj j) (cY.inj j) (hg j) := rfl

variable {φ g hg} in
/-- In each degree `n`, the cofan of the terms of degree `n` of the mapping cones of the `φ j`
with point the term of degree `n` of `mappingCone g` is a colimit cofan, when the cofans of the
terms of degree `n + 1` of the `X j` and of degree `n` of the `Y j` are. -/
noncomputable def isColimitCofanMkXOfIsColimit (n m : ℤ) (hnm : n + 1 = m)
    (hX : IsColimit (Cofan.mk (cX.pt.X m) fun j ↦ (cX.inj j).f m))
    (hY : IsColimit (Cofan.mk (cY.pt.X n) fun j ↦ (cY.inj j).f n)) :
    IsColimit (Cofan.mk ((mappingCone g).X n) fun j ↦
      (map (φ j) g (cX.inj j) (cY.inj j) (hg j)).f n) :=
  Cofan.IsColimit.mk _
    (fun s ↦ (fst g).val.v n m hnm ≫
        Cofan.IsColimit.desc hX (fun j ↦ (inl (φ j)).v m n (by omega) ≫ s.inj j) +
      (snd g).v n n (add_zero n) ≫ Cofan.IsColimit.desc hY (fun j ↦ (inr (φ j)).f n ≫ s.inj j))
    (fun s j ↦ by
      have hX' := Cofan.IsColimit.fac hX (fun j ↦ (inl (φ j)).v m n (by omega) ≫ s.inj j) j
      have hY' := Cofan.IsColimit.fac hY (fun j ↦ (inr (φ j)).f n ≫ s.inj j) j
      simp only [cofan_mk_inj] at hX' hY'
      refine ext_from (φ j) m n hnm ?_ ?_
      · simp [hX']
      · simp [hY'])
    (fun s m' hm' ↦ by
      have hX' := Cofan.IsColimit.fac hX (fun j ↦ (inl (φ j)).v m n (by omega) ≫ s.inj j)
      have hY' := Cofan.IsColimit.fac hY (fun j ↦ (inr (φ j)).f n ≫ s.inj j)
      simp only [cofan_mk_inj] at hX' hY' hm'
      refine ext_from g m n hnm ?_ ?_
      · refine Cofan.IsColimit.hom_ext hX _ _ fun j ↦ ?_
        simp only [cofan_mk_inj, ← inl_v_map_f_assoc (φ j) g (cX.inj j) (cY.inj j) (hg j), hm' j]
        simp [hX']
      · refine Cofan.IsColimit.hom_ext hY _ _ fun j ↦ ?_
        simp only [cofan_mk_inj, ← inr_f_map_f_assoc (φ j) g (cX.inj j) (cY.inj j) (hg j), hm' j]
        simp [hY'])

variable [HasCoproductsOfShape J C]

variable {g} in
/-- Mapping cones commute with coproducts: for colimit cofans `cX` and `cY` of families of
cochain complexes `X` and `Y`, maps `φ j : X j ⟶ Y j` and a map `g : cX.pt ⟶ cY.pt` with
`φ j ≫ cY.inj j = cX.inj j ≫ g` for every `j`, the mapping cone of `g`, with the maps
`mappingCone.map (φ j) g (cX.inj j) (cY.inj j)`, is a coproduct of the mapping cones of the
`φ j`. -/
noncomputable def isColimitCofan (hX : IsColimit cX) (hY : IsColimit cY) :
    IsColimit (cofan φ g hg) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval C _ n) _ _).symm
      (isColimitCofanMkXOfIsColimit (hg := hg) n (n + 1) rfl
        (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval C _ (n + 1)) _ _ hX)
        (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval C _ n) _ _ hY))

variable {g} (hX : IsColimit cX) (hY : IsColimit cY) {c : Cofan (fun j ↦ mappingCone (φ j))}
  (hc : IsColimit c)

/-- The isomorphism from a coproduct of the mapping cones of the `φ j : X j ⟶ Y j` to the
mapping cone of a map `g : cX.pt ⟶ cY.pt` between coproducts of the `X j` and of the `Y j` that
is compatible with the `φ j`. -/
noncomputable def coproductIso : c.pt ≅ mappingCone g :=
  hc.coconePointUniqueUpToIso (isColimitCofan φ hg hX hY)

@[reassoc (attr := simp)]
lemma inj_coproductIso_hom (j : J) :
    c.inj j ≫ (coproductIso φ hg hX hY hc).hom = map (φ j) g (cX.inj j) (cY.inj j) (hg j) :=
  hc.comp_coconePointUniqueUpToIso_hom (isColimitCofan φ hg hX hY) ⟨j⟩

@[reassoc (attr := simp)]
lemma map_coproductIso_inv (j : J) :
    map (φ j) g (cX.inj j) (cY.inj j) (hg j) ≫ (coproductIso φ hg hX hY hc).inv = c.inj j := by
  rw [← inj_coproductIso_hom φ hg hX hY hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Under `coproductIso`, the inclusion `mappingCone.inr g` restricts on the `j`-th summand to
the inclusion `mappingCone.inr (φ j)` followed by the injection of the coproduct. -/
@[reassoc (attr := simp)]
lemma inj_inr_coproductIso_inv (j : J) :
    cY.inj j ≫ inr g ≫ (coproductIso φ hg hX hY hc).inv = inr (φ j) ≫ c.inj j := by
  rw [← map_coproductIso_inv φ hg hX hY hc j, ← Category.assoc, ← Category.assoc]
  congr 1
  simpa using ((triangleMap _ _ _ _ (hg j)).comm₂).symm

/-- Under `coproductIso`, the third map of the triangle of `g` restricts on the `j`-th summand
to the third map of the triangle of `φ j` followed by the shift of the injection of `X j`. -/
@[reassoc]
lemma inj_coproductIso_hom_triangle_mor₃ (j : J) :
    c.inj j ≫ (coproductIso φ hg hX hY hc).hom ≫ (triangle g).mor₃ =
      (triangle (φ j)).mor₃ ≫ (cX.inj j)⟦(1 : ℤ)⟧' := by
  rw [inj_coproductIso_hom_assoc]
  simpa using ((triangleMap _ _ _ _ (hg j)).comm₃).symm

section Mono

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The map of mapping cones induced by a commutative square is a monomorphism in degree `p` when
the vertical maps are monomorphisms in degrees `p + 1` (on the sources) and `p` (on the
targets). -/
lemma mono_map_f (p q : ℤ) (hpq : p + 1 = q) [Mono (a.f q)] [Mono (b.f p)] :
    Mono ((map φ₁ φ₂ a b comm).f p) := by
  refine Preadditive.mono_of_cancel_zero _ fun g hg ↦ ext_to φ₁ p q hpq ?_ ?_
  · rw [zero_comp, ← cancel_mono (a.f q), Category.assoc, ← map_f_fst_v φ₁ φ₂ a b comm,
      reassoc_of% hg, zero_comp, zero_comp]
  · rw [zero_comp, ← cancel_mono (b.f p), Category.assoc, ← map_f_snd_v φ₁ φ₂ a b comm,
      reassoc_of% hg, zero_comp, zero_comp]

end Mono

section Additive

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The map of mapping cones is additive in the commutative square: the sum of two squares
between the same horizontal maps induces the sum of their maps. -/
protected lemma map_add (a' : K₁ ⟶ K₂) (b' : L₁ ⟶ L₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    map φ₁ φ₂ (a + a') (b + b') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])
      = map φ₁ φ₂ a b comm + map φ₁ φ₂ a' b' comm' := by
  ext n
  apply ext_from φ₁ (n + 1) n rfl <;> simp [Preadditive.comp_add]

end Additive

section Comp

variable {K₁ L₁ K₂ L₂ K₁' L₁' K₂' L₂' : CochainComplex C ℤ} {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂}
  {ψ₁ : K₁' ⟶ L₁'} {ψ₂ : K₂' ⟶ L₂'}

/-- Given commutative squares from `φ₁` to `φ₂`, from `φ₂` to `ψ₂`, from `φ₁` to `ψ₁` and from
`ψ₁` to `ψ₂`, whose two composites from `φ₁` to `ψ₂` have equal vertical maps, the two
composites of the induced maps of mapping cones are equal. Tau Ceti's
`CochainComplex.mappingCone.map_comp_map_id_id` is the case where the squares from `φ₁` to `ψ₁`
and from `φ₂` to `ψ₂` have identities as vertical maps. -/
@[reassoc]
lemma map_comp_map {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} (comm : φ₁ ≫ b = a ≫ φ₂) {e₂ : K₂ ⟶ K₂'}
    {f₂ : L₂ ⟶ L₂'} (comm₂ : φ₂ ≫ f₂ = e₂ ≫ ψ₂) {e₁ : K₁ ⟶ K₁'} {f₁ : L₁ ⟶ L₁'}
    (comm₁ : φ₁ ≫ f₁ = e₁ ≫ ψ₁) {a' : K₁' ⟶ K₂'} {b' : L₁' ⟶ L₂'} (comm' : ψ₁ ≫ b' = a' ≫ ψ₂)
    (ha : a ≫ e₂ = e₁ ≫ a') (hb : b ≫ f₂ = f₁ ≫ b') :
    map φ₁ φ₂ a b comm ≫ map φ₂ ψ₂ e₂ f₂ comm₂ = map φ₁ ψ₁ e₁ f₁ comm₁ ≫ map ψ₁ ψ₂ a' b' comm' := by
  rw [← map_comp, ← map_comp]
  congr 1

/-- The map of mapping cones along a commutative square is, through `eqToHom` of the equal
cones, the map along the square with equal horizontal and vertical maps. -/
lemma map_congr {φ₁' : K₁ ⟶ L₁} {φ₂' : K₂ ⟶ L₂} {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂}
    (h₁ : φ₁ = φ₁') (h₂ : φ₂ = φ₂') (ha : a = a') (hb : b = b') (comm : φ₁ ≫ b = a ≫ φ₂) :
    map φ₁ φ₂ a b comm =
      eqToHom (by rw [h₁]) ≫ map φ₁' φ₂' a' b' (by subst h₁ h₂ ha hb; exact comm) ≫
        eqToHom (by rw [h₂]) := by
  subst h₁ h₂ ha hb
  simp

end Comp

section Triangle

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- In components, the third morphism `mappingCone φ ⟶ K⟦1⟧` of the standard triangle is
`-fst φ`. -/
@[reassoc]
lemma triangle_mor₃_f_shiftFunctorObjXIso_hom (p q : ℤ) (hpq : p + 1 = q) :
    (triangle φ).mor₃.f p ≫ (K.shiftFunctorObjXIso 1 p q (by lia)).hom =
      -(fst φ).val.v p q hpq := by
  apply ext_from φ q p hpq <;> simp

/-- If the source of `φ : K ⟶ L` is zero, the inverse of the isomorphism
`inr φ : L ⟶ mappingCone φ` is the map `mappingCone φ ⟶ L` that is zero on `K⟦1⟧` and the
identity on `L`. -/
lemma inv_inr_of_isZero (hK : IsZero K) [IsIso (inr φ)] :
    inv (inr φ) = desc φ 0 (𝟙 L) (by rw [hK.eq_of_src φ 0]; simp) :=
  IsIso.inv_eq_of_hom_inv_id (inr_desc _ _ _ _)

end Triangle

end CochainComplex.mappingCone

/-! ### Cohomology of the third morphism of the triangle -/

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]

section Map

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- In cohomology, the third morphism `mappingCone φ ⟶ K⟦1⟧` of the standard triangle is natural
for the map of mapping cones induced by a commutative square: read in `H^n₁` of the source through
`H^n₀(K⟦1⟧) ≅ H^n₁(K)`, `n₁ = 1 + n₀`, it commutes with `mappingCone.map φ₁ φ₂ a b comm` on
`H^n₀` of the cones and with the map that `a` induces on `H^n₁`. -/
@[reassoc]
lemma homologyMap_map_comp_triangle_mor₃ (n₀ n₁ : ℤ) (h : 1 + n₀ = n₁) :
    HomologicalComplex.homologyMap (map φ₁ φ₂ a b comm) n₀ ≫
        HomologicalComplex.homologyMap (triangle φ₂).mor₃ n₀ ≫
          ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁ h).hom.app
            K₂ =
      HomologicalComplex.homologyMap (triangle φ₁).mor₃ n₀ ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁ h).hom.app
            K₁ ≫
          HomologicalComplex.homologyMap a n₁ := by
  have c₃ := (triangleMap φ₁ φ₂ a b comm).comm₃
  rw [triangleMap_hom₃, triangleMap_hom₁] at c₃
  rw [← HomologicalComplex.homologyMap_comp_assoc, ← c₃, HomologicalComplex.homologyMap_comp,
    Category.assoc]
  exact congrArg (CategoryStruct.comp _)
    (((HomologicalComplex.homologyFunctor C _ 0).shiftIso 1 n₀ n₁ h).hom.naturality a)

end Map

section Extend

/-- **Two maps of mapping cones and the third map of the triangle, for extended complexes.** Let
`e` be an embedding of the complex shape `c` into `ComplexShape.up ℤ` with `e n = 1`,
`i : L.extend e ⟶ X₂` and `i' : M.extend e ⟶ X₂'`, and let two commutative squares give maps of
mapping cones `cone i ⟶ cone j ⟶ cone i'` whose first components compose to the extension of
`a₀ : L ⟶ M`. Then on `H⁰` the two maps of cones followed by the third map of the triangle of
`i'`, the identification of `H⁰` of a shift with `H¹` and `H¹(M.extend e) ≅ H_n(M)`, are the
third map of the triangle of `i`, the same identifications for `L`, and `H_n(a₀)`. -/
@[reassoc]
theorem homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom {ι : Type*}
    {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] {n : ι}
    (h1 : e.f n = 1) {L M : HomologicalComplex C c} {X₂ W₁ W₂ X₂' : CochainComplex C ℤ}
    (i : L.extend e ⟶ X₂) (j : W₁ ⟶ W₂) (i' : M.extend e ⟶ X₂') (a : L.extend e ⟶ W₁)
    (b : X₂ ⟶ W₂) (comm : i ≫ b = a ≫ j) (a' : W₁ ⟶ M.extend e) (b' : W₂ ⟶ X₂')
    (comm' : j ≫ b' = a' ≫ i') (a₀ : L ⟶ M) (ha : a ≫ a' = HomologicalComplex.extendMap a₀ e) :
    HomologicalComplex.homologyMap (map i j a b comm) 0 ≫
        HomologicalComplex.homologyMap (map j i' a' b' comm') 0 ≫
        HomologicalComplex.homologyMap (triangle i').mor₃ 0 ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 0 1
          (add_zero 1)).hom.app (M.extend e) ≫
        (M.extendHomologyIso e h1).hom =
      HomologicalComplex.homologyMap (triangle i).mor₃ 0 ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 0 1
          (add_zero 1)).hom.app (L.extend e) ≫
        (L.extendHomologyIso e h1).hom ≫ HomologicalComplex.homologyMap a₀ n := by
  rw [← HomologicalComplex.homologyMap_comp_assoc, ← map_comp, map_congr rfl rfl ha rfl,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    homologyMap_map_comp_triangle_mor₃_assoc _ _ _ _ _ 0 1 (add_zero 1),
    HomologicalComplex.extendHomologyIso_hom_naturality]

end Extend

variable {S : ShortComplex (CochainComplex C ℤ)}

/-- For a short exact sequence `S` of cochain complexes, the third morphism of the triangle of the
mapping cone of `S.f`, in cohomology, is the connecting morphism of `S` precomposed with the
quasi-isomorphism `descShortComplex S` from the mapping cone to `S.X₃`. -/
lemma homologyMap_triangle_mor₃_comp_shiftIso_hom (hS : S.ShortExact) (n₀ n₁ : ℤ)
    (h : 1 + n₀ = n₁) :
    HomologicalComplex.homologyMap (triangle S.f).mor₃ n₀ ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁ h).hom.app
          S.X₁ =
      HomologicalComplex.homologyMap (descShortComplex S) n₀ ≫ hS.δ n₀ n₁ (by simp; lia) := by
  have hb := homologySequenceδ_triangleh hS n₀ n₁ (by lia)
  rw [homologySequenceδ_quotient_mapTriangle_obj] at hb
  have h₁ := (Iso.cancel_iso_hom_left
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app
      (mappingCone S.f)) _ _).1 hb
  exact (Iso.cancel_iso_inv_right _ _
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app S.X₁)).1
      (h₁.trans (Category.assoc _ _ _).symm)


/-! ### The long exact sequence of cohomology of a mapping cone -/

section HomologySequence

open Pretriangulated

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- On cohomology, `φ` followed by `inr φ` is zero. -/
@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_inr (n : ℤ) :
    HomologicalComplex.homologyMap φ n ≫ HomologicalComplex.homologyMap (inr φ) n = 0 :=
  -- Mathlib defines `mappingCone φ` as `homotopyCofiber φ` and `inr φ` as
  -- `homotopyCofiber.inr φ`, and states no lemma equating them, so Tau Ceti's lemma on the
  -- homotopy cofiber applies as it is
  HomologicalComplex.homotopyCofiber.homologyMap_comp_homologyMap_inr φ
    (fun j ↦ ⟨j - 1, by simp⟩) n

/-- **Exactness at the target** of the long exact sequence of a mapping cone: in each degree,
`H^n(K) ⟶ H^n(L) ⟶ H^n(mappingCone φ)`, by `φ` and `inr φ`, is exact. -/
theorem homology_exact₂ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ n)).Exact :=
  -- as above, the mapping cone is by definition the homotopy cofiber
  HomologicalComplex.homotopyCofiber.exact_homologyMap_homologyMap_inr φ
    (fun j ↦ ⟨j - 1, by simp⟩) n

/-- On cohomology, `inr φ` followed by the third map of the triangle is zero. -/
@[reassoc (attr := simp)]
lemma homologyMap_inr_comp_homologyMap_triangle_mor₃ (n : ℤ) :
    HomologicalComplex.homologyMap (inr φ) n ≫
      HomologicalComplex.homologyMap (triangle φ).mor₃ n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, inr_triangleδ, HomologicalComplex.homologyMap_zero]

/-- The image in the derived category of the second rotation of the triangle of `φ` is
distinguished. -/
lemma _root_.DerivedCategory.mappingCone_triangle_rotate_rotate_distinguished
    [HasDerivedCategory C] :
    DerivedCategory.Q.mapTriangle.obj (triangle φ).rotate.rotate ∈ distTriang _ :=
  isomorphic_distinguished _ (rot_of_distTriang _
    (rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished φ))) _
    ((rotate _).mapIso (DerivedCategory.Q.mapTriangleRotateIso.app _) ≪≫
      DerivedCategory.Q.mapTriangleRotateIso.app _).symm

/-- On cohomology, the third map of the triangle of `φ` followed by `φ⟦1⟧'` is zero. -/
@[reassoc (attr := simp)]
lemma homologyMap_triangle_mor₃_comp_homologyMap_shift_map (n : ℤ) :
    HomologicalComplex.homologyMap (triangle φ).mor₃ n ≫
      HomologicalComplex.homologyMap (φ⟦(1 : ℤ)⟧') n = 0 := by
  let := HasDerivedCategory.standard C
  have := homologyMap_comp_eq_zero_of_distTriang _
    (DerivedCategory.mappingCone_triangle_rotate_rotate_distinguished φ) n
  simpa [HomologicalComplex.homologyMap_neg] using this

/-- **Exactness at the cone** of the long exact sequence of a mapping cone: in each degree,
`H^n(L) ⟶ H^n(mappingCone φ) ⟶ H^n(K⟦1⟧)`, by `inr φ` and the third map of the triangle, is
exact. -/
theorem homology_exact₃ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_homologyMap_triangle_mor₃ φ n)).Exact :=
  (HomologicalComplex.shortExact_of_degreewise_shortExact (triangleRotateShortComplex φ)
    fun i ↦ (triangleRotateShortComplexSplitting φ i).shortExact).homology_exact₂ n

/-- **Exactness at the shifted source** of the long exact sequence of a mapping cone: in each
degree, `H^n(mappingCone φ) ⟶ H^n(K⟦1⟧) ⟶ H^n(L⟦1⟧)`, by the third map of the triangle and
`φ⟦1⟧'`, is exact. -/
theorem homology_exact₁ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_triangle_mor₃_comp_homologyMap_shift_map φ n)).Exact := by
  let := HasDerivedCategory.standard C
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (homologyMap_exact₂_of_distTriang _
      (DerivedCategory.mappingCone_triangle_rotate_rotate_distinguished φ) n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    { hom := -𝟙 _, inv := -𝟙 _ } (by simp) (by simp [HomologicalComplex.homologyMap_neg])

end HomologySequence
end CochainComplex.mappingCone

/-! ### The third morphism of the triangle under a functor -/

namespace CochainComplex.mappingCone

section MapFunctor

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [CategoryWithHomology C] {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [F.PreservesHomology]
  {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L')
  (a : (F.mapHomologicalComplex _).obj K ⟶ K') (b : (F.mapHomologicalComplex _).obj L ⟶ L')
  (comm : (F.mapHomologicalComplex _).map φ ≫ b = a ≫ φ')

/-- In cohomology, the third morphism `mappingCone φ ⟶ K⟦1⟧` of the standard triangle, read in
`H^n₁(K)` through `H^n₀(K⟦1⟧) ≅ H^n₁(K)`, commutes with a functor `F` that preserves homology and
with maps of complexes out of the images under `F`: for a commutative square
`F φ ≫ b = a ≫ φ'`, `F` of that map followed by `a` on `H^n₁` agrees, through the comparisons
`F.mapHomologicalComplexCompHomologyFunctorIso`, with the comparison
`mapHomologicalComplexIso φ F` of `F (mappingCone φ)` with `mappingCone (F φ)`, the map of
mapping cones induced by the square, and the third morphism of the triangle of `φ'`. -/
@[reassoc]
lemma map_homologyMap_triangle_mor₃_comp_shiftIso_hom_app (n₀ n₁ : ℤ) (h : 1 + n₀ = n₁) :
    F.map (HomologicalComplex.homologyMap (triangle φ).mor₃ n₀ ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁ h).hom.app
          K) ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) n₁).inv.app K ≫
          HomologicalComplex.homologyMap a n₁ =
      (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) n₀).inv.app
          (mappingCone φ) ≫
        HomologicalComplex.homologyMap ((mapHomologicalComplexIso φ F).hom ≫
          map ((F.mapHomologicalComplex _).map φ) φ' a b comm) n₀ ≫
        HomologicalComplex.homologyMap (triangle φ').mor₃ n₀ ≫
          ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁ h).hom.app
            K' := by
  have hθ := (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) n₀).inv.naturality
    (triangle φ).mor₃
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, triangle_obj₁,
    triangle_obj₃] at hθ
  rw [Functor.map_comp, Category.assoc,
    map_shiftIso_hom_app_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    reassoc_of% hθ, ← HomologicalComplex.homologyMap_comp_assoc, map_δ,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc,
    Category.assoc, homologyMap_map_comp_triangle_mor₃]

end MapFunctor

end CochainComplex.mappingCone

namespace CategoryTheory.NatTrans

open CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] {F G F' G' : D ⥤ CochainComplex C ℤ} {τ : F ⟶ G} {τ' : F' ⟶ G'}
  (α : F ⟶ F') (β : G ⟶ G') (comm : τ ≫ β = α ≫ τ')

-- The body is exposed so that, at each object, the component is definitionally the map of mapping
-- cones `mappingCone.map`, as for Tau Ceti's `mappingConeFunctor`.
/-- The natural transformation of mapping cone functors induced by a commutative square
`τ ≫ β = α ≫ τ'` of natural transformations: at `X`, the map of mapping cones
`mappingCone.map` induced by the square at `X`. -/
@[expose]
noncomputable def mappingConeFunctorMap : mappingConeFunctor τ ⟶ mappingConeFunctor τ' where
  app X := mappingCone.map (τ.app X) (τ'.app X) (α.app X) (β.app X)
    (by simpa using congr_app comm X)
  naturality X Y f := by
    refine mappingCone.map_comp_map (τ.naturality f).symm _ _ (τ'.naturality f).symm ?_ ?_ <;>
      simp

/-- At each object, `mappingConeFunctorMap α β comm` is the map of mapping cones induced by the
square at that object. -/
@[simp]
lemma mappingConeFunctorMap_app (X : D) :
    (mappingConeFunctorMap α β comm).app X =
      mappingCone.map (τ.app X) (τ'.app X) (α.app X) (β.app X)
        (by simpa using congr_app comm X) :=
  (rfl)

/-- The map of mapping cone functors induced by the square with identities as vertical maps is
the identity. -/
@[simp]
lemma mappingConeFunctorMap_id (comm : τ ≫ 𝟙 G = 𝟙 F ≫ τ) :
    mappingConeFunctorMap (𝟙 F) (𝟙 G) comm = 𝟙 (mappingConeFunctor τ) := by
  ext X : 2
  simp only [mappingConeFunctorMap_app, NatTrans.id_app]
  exact mappingCone.map_id _

/-- The map of mapping cone functors induced by the vertical composite of two commutative squares
is the composite of the maps that they induce. -/
@[reassoc]
lemma mappingConeFunctorMap_comp {F'' G'' : D ⥤ CochainComplex C ℤ} {τ'' : F'' ⟶ G''}
    (α' : F' ⟶ F'') (β' : G' ⟶ G'') (comm' : τ' ≫ β' = α' ≫ τ'') :
    mappingConeFunctorMap (α ≫ α') (β ≫ β') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      mappingConeFunctorMap α β comm ≫ mappingConeFunctorMap α' β' comm' := by
  ext X : 2
  simp only [mappingConeFunctorMap_app, NatTrans.comp_app]
  exact mappingCone.map_comp ..

/-- The map of mapping cone functors is additive in the commutative square: the sum of two
squares between `τ` and `τ'` induces the sum of their maps. -/
lemma mappingConeFunctorMap_add (α' : F ⟶ F') (β' : G ⟶ G') (comm' : τ ≫ β' = α' ≫ τ') :
    mappingConeFunctorMap (α + α') (β + β')
        (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']) =
      mappingConeFunctorMap α β comm + mappingConeFunctorMap α' β' comm' := by
  ext X : 2
  simp only [mappingConeFunctorMap_app, NatTrans.app_add]
  exact CochainComplex.mappingCone.map_add ..

/-- The map of mapping cone functors commutes with integer multiples of the commutative square. -/
lemma mappingConeFunctorMap_zsmul (m : ℤ) :
    mappingConeFunctorMap (m • α) (m • β)
        (by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, comm]) =
      m • mappingConeFunctorMap α β comm := by
  ext X : 2
  simp only [mappingConeFunctorMap_app, NatTrans.app_zsmul]
  exact CochainComplex.mappingCone.map_zsmul ..

/-- **Mapping cones of a retract.** If `τ : F ⟶ G` is a retract of `τ' : F' ⟶ G'` in the category
of arrows, the mapping cone functor of `τ` is a retract of that of `τ'`: the section and the
retraction are the maps of mapping cone functors (`mappingConeFunctorMap`) induced by the two
commutative squares of the retract. -/
noncomputable def mappingConeFunctorRetract (h : RetractArrow τ τ') :
    Retract (mappingConeFunctor τ) (mappingConeFunctor τ') where
  i := mappingConeFunctorMap h.i.left h.i.right h.i_w.symm
  r := mappingConeFunctorMap h.r.left h.r.right h.r_w.symm
  retract := by
    rw [← mappingConeFunctorMap_comp]
    simp only [RetractArrow.retract_left, RetractArrow.retract_right, mappingConeFunctorMap_id]

/-- The section of the retract of mapping cone functors is the map of mapping cone functors of
the square of the section of `h`. -/
@[simp]
lemma mappingConeFunctorRetract_i (h : RetractArrow τ τ') :
    (mappingConeFunctorRetract h).i = mappingConeFunctorMap h.i.left h.i.right h.i_w.symm :=
  (rfl)

/-- The retraction of the retract of mapping cone functors is the map of mapping cone functors of
the square of the retraction of `h`. -/
@[simp]
lemma mappingConeFunctorRetract_r (h : RetractArrow τ τ') :
    (mappingConeFunctorRetract h).r = mappingConeFunctorMap h.r.left h.r.right h.r_w.symm :=
  (rfl)

/-- The mapping cone functor of `τ : F ⟶ G`, precomposed with a functor `H : E ⥤ D`, is the
mapping cone functor of the whiskered transformation `H ◁ τ : H ⋙ F ⟶ H ⋙ G`. -/
lemma comp_mappingConeFunctor {E : Type*} [Category* E] (H : E ⥤ D) (τ : F ⟶ G) :
    H ⋙ mappingConeFunctor τ = mappingConeFunctor (Functor.whiskerLeft H τ) :=
  (rfl)

/-- The map of mapping cone functors induced by a commutative square `τ ≫ β = α ≫ τ'`, whiskered
by a functor `H : E ⥤ D`, is the map induced by the whiskered square
`H ◁ τ ≫ H ◁ β = H ◁ α ≫ H ◁ τ'`, between the mapping cone functors of `H ◁ τ` and `H ◁ τ'`
(`comp_mappingConeFunctor`). -/
lemma whiskerLeft_mappingConeFunctorMap {E : Type*} [Category* E] (H : E ⥤ D) :
    Functor.whiskerLeft H (mappingConeFunctorMap α β comm) =
      mappingConeFunctorMap (τ := Functor.whiskerLeft H τ) (τ' := Functor.whiskerLeft H τ')
        (Functor.whiskerLeft H α) (Functor.whiskerLeft H β)
        (by rw [← Functor.whiskerLeft_comp, comm, Functor.whiskerLeft_comp]) :=
  (rfl)

/-- The inclusion `G ⟶ mappingConeFunctor τ` of the target of `τ : F ⟶ G` in its mapping cone
functor: at `X`, the inclusion `mappingCone.inr (τ.app X)`. It is the first map of Tau Ceti's
`mappingConeInrShortComplex τ` (`mappingConeInrShortComplex_f_eq`), with its source and target
stated as `G` and `mappingConeFunctor τ`. -/
@[expose]
noncomputable def mappingConeInr (τ : F ⟶ G) : G ⟶ mappingConeFunctor τ :=
  (mappingConeInrShortComplex τ).f

/-- At each object, `mappingConeInr τ` is the inclusion of the target in the mapping cone. -/
@[simp]
lemma mappingConeInr_app (τ : F ⟶ G) (X : D) :
    (mappingConeInr τ).app X = mappingCone.inr (τ.app X) :=
  (rfl)

/-- The first map of Tau Ceti's `mappingConeInrShortComplex τ` is `mappingConeInr τ`. -/
-- Not a simp lemma: the type of the left side is stated through the objects of the short
-- complex, which are `G` and `mappingConeFunctor τ` only after unfolding, and rewriting with it
-- would leave them in the composites around it, where `simp` cannot use lemmas about
-- `mappingConeInr τ`.
lemma mappingConeInrShortComplex_f_eq (τ : F ⟶ G) :
    (mappingConeInrShortComplex τ).f = mappingConeInr τ :=
  (rfl)

/-- The inclusion `mappingConeInr τ : G ⟶ mappingConeFunctor τ`, whiskered by a functor
`H : E ⥤ D`, is the inclusion of `H ⋙ G` in the mapping cone functor of `H ◁ τ`
(`comp_mappingConeFunctor`). -/
lemma whiskerLeft_mappingConeInr {E : Type*} [Category* E] (H : E ⥤ D) (τ : F ⟶ G) :
    Functor.whiskerLeft H (mappingConeInr τ) = mappingConeInr (Functor.whiskerLeft H τ) :=
  (rfl)

/-- The map of mapping cone functors induced by a commutative square `τ ≫ β = α ≫ τ'` commutes
with the inclusions `mappingConeInr τ` and `mappingConeInr τ'` of the targets: their composites
are `β` followed by the inclusion of `G'`. -/
@[reassoc (attr := simp)]
lemma mappingConeInr_comp_mappingConeFunctorMap :
    mappingConeInr τ ≫ mappingConeFunctorMap α β comm = β ≫ mappingConeInr τ' := by
  -- In each degree the statement is Tau Ceti's `mappingCone.inr_f_map_f`. It is applied by
  -- `exact`: the components `mappingConeInr_app` and `mappingConeFunctorMap_app` have the target
  -- `(mappingConeFunctor τ).obj X`, which is `mappingCone (τ.app X)` only after unfolding, so
  -- rewriting with them leaves composites that are type-correct only up to that unfolding.
  ext X p
  exact mappingCone.inr_f_map_f (τ.app X) (τ'.app X) (α.app X) (β.app X)
    (by simpa using congr_app comm X) p

/-- The map of mapping cone functors induced by a commutative square `τ ≫ β = α ≫ τ'` commutes
with the negative first projections of the mapping cones onto the shifted sources (Mathlib's
`mor₃`), the second maps of Tau Ceti's `mappingConeInrShortComplex τ` and
`mappingConeInrShortComplex τ'`: their composites are the negative first projection of the mapping
cone of `τ` followed by `α⟦1⟧`. -/
@[reassoc]
lemma mappingConeFunctorMap_comp_mappingConeInrShortComplex_g :
    mappingConeFunctorMap α β comm ≫ (mappingConeInrShortComplex τ').g =
      (mappingConeInrShortComplex τ).g ≫ Functor.whiskerRight α (shiftFunctor _ (1 : ℤ)) := by
  -- At each object the statement is `comm₃` of Mathlib's `mappingCone.triangleMap`, applied by
  -- `exact` for the reason given in `mappingConeInr_comp_mappingConeFunctorMap`.
  ext X : 2
  exact ((mappingCone.triangleMap (τ.app X) (τ'.app X) (α.app X) (β.app X)
    (by simpa using congr_app comm X)).comm₃).symm

/-- Tau Ceti's comparison `mappingConeFunctorCompMapHomologicalComplexIso`, which commutes the
mapping cone functor with an additive functor `H` applied termwise, is natural in commutative
squares: it takes the map of mapping cone functors of a square `τ ≫ β = α ≫ τ'`, mapped by `H`, to
the map of mapping cone functors of the square mapped by `H`. -/
@[reassoc]
lemma mappingConeFunctorCompMapHomologicalComplexIso_hom_map
    {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E] (H : C ⥤ E) [H.Additive] :
    Functor.whiskerRight (mappingConeFunctorMap α β comm) (H.mapHomologicalComplex _) ≫
        (τ'.mappingConeFunctorCompMapHomologicalComplexIso H).hom =
      (τ.mappingConeFunctorCompMapHomologicalComplexIso H).hom ≫
        mappingConeFunctorMap (Functor.whiskerRight α _) (Functor.whiskerRight β _)
          (by rw [← Functor.whiskerRight_comp, comm, Functor.whiskerRight_comp]) := by
  ext X : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    mappingConeFunctorCompMapHomologicalComplexIso_hom_app,
    mappingConeFunctorCompMapHomologicalComplexIso_hom_app]
  exact mappingCone.mapHomologicalComplexIso_hom_map (F := H) (τ.app X) (τ'.app X) (α.app X)
    (β.app X) (by simpa using congr_app comm X)

omit α β comm in
/-- Tau Ceti's comparison `mappingConeFunctorCompMapHomologicalComplexIso` is natural in the
additive functor: for `γ : H ⟶ H'`, applying `γ` termwise to the mapping cone functor of `τ`
corresponds to the map of mapping cone functors induced by `γ` applied termwise to the source and
the target of `τ`. -/
@[reassoc]
lemma mappingConeFunctorCompMapHomologicalComplexIso_hom_naturality
    {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E] {H H' : C ⥤ E}
    [H.Additive] [H'.Additive] (γ : H ⟶ H') :
    Functor.whiskerLeft τ.mappingConeFunctor (NatTrans.mapHomologicalComplex γ _) ≫
        (τ.mappingConeFunctorCompMapHomologicalComplexIso H').hom =
      (τ.mappingConeFunctorCompMapHomologicalComplexIso H).hom ≫
        mappingConeFunctorMap (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex γ _))
          (Functor.whiskerLeft G (NatTrans.mapHomologicalComplex γ _))
          (by
            ext X : 2
            simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
            exact (NatTrans.mapHomologicalComplex γ _).naturality (τ.app X)) := by
  ext X : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    mappingConeFunctorCompMapHomologicalComplexIso_hom_app,
    mappingConeFunctorCompMapHomologicalComplexIso_hom_app]
  exact mappingCone.mapHomologicalComplexIso_hom_naturality (τ.app X) γ

/-- The values of the mapping cone functor of `τ : F ⟶ G` are strictly supported in degrees `≤ N`
when those of `F` and `G` are. -/
instance isStrictlyLE_mappingConeFunctor_obj (N : ℤ) [∀ X, (F.obj X).IsStrictlyLE N]
    [∀ X, (G.obj X).IsStrictlyLE N] (X : D) :
    ((mappingConeFunctor τ).obj X).IsStrictlyLE N :=
  isStrictlyLE_mappingCone (τ.app X) N N N

end CategoryTheory.NatTrans

/-! ### Limits -/

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] {F G : D ⥤ CochainComplex C ℤ} (φ : F ⟶ G)
  {cF : Cone F} {cG : Cone G} (g : cF.pt ⟶ cG.pt)
  (hg : ∀ X, g ≫ cG.π.app X = cF.π.app X ≫ φ.app X)

/-- The cone over the mapping cone functor of a natural transformation `φ : F ⟶ G` with point the
mapping cone of a map `g : cF.pt ⟶ cG.pt` between the points of cones over `F` and `G` that is
compatible with `φ`; its projections are the maps of mapping cones `mappingCone.map` induced by
the commutative squares. -/
@[expose] noncomputable def cone : Cone (NatTrans.mappingConeFunctor φ) where
  pt := mappingCone g
  π :=
    { app X := map g (φ.app X) (cF.π.app X) (cG.π.app X) (hg X)
      naturality X Y f := by
        refine (Category.id_comp _).trans
          (Eq.trans ?_ (map_comp (comm' := (φ.naturality f).symm) ..))
        congr 1 <;> simp }

@[simp]
lemma cone_pt : (cone φ g hg).pt = mappingCone g := rfl

@[simp]
lemma cone_π_app (X : D) :
    (cone φ g hg).π.app X = map g (φ.app X) (cF.π.app X) (cG.π.app X) (hg X) := rfl

variable {φ g hg} in
/-- In each degree `n`, the cone of the terms of degree `n` of the mapping cones of the `φ.app X`
with point the term of degree `n` of `mappingCone g` is a limit cone, when the cones of the terms
of degree `n + 1` of `F` and of degree `n` of `G` are. -/
noncomputable def isLimitMapConeEvalConeOfIsLimit (n m : ℤ) (hnm : n + 1 = m)
    (hF : IsLimit ((HomologicalComplex.eval C _ m).mapCone cF))
    (hG : IsLimit ((HomologicalComplex.eval C _ n).mapCone cG)) :
    IsLimit ((HomologicalComplex.eval C _ n).mapCone (cone φ g hg)) := by
  -- The projections of a cone `s` over the terms of degree `n`, and their compatibility with the
  -- maps of the diagram, stated with the mapping cones as types: in `s`, the terms are those of
  -- the values of `NatTrans.mappingConeFunctor φ`, which are mapping cones only after unfolding.
  let p (s : Cone (NatTrans.mappingConeFunctor φ ⋙ HomologicalComplex.eval C _ n)) (X : D) :
      s.pt ⟶ (mappingCone (φ.app X)).X n := s.π.app X
  have hp (s : Cone (NatTrans.mappingConeFunctor φ ⋙ HomologicalComplex.eval C _ n)) {X Y : D}
      (f : X ⟶ Y) :
      p s X ≫ (map (φ.app X) (φ.app Y) (F.map f) (G.map f) (φ.naturality f).symm).f n = p s Y :=
    s.w f
  -- the first and the second components of a cone over the terms of degree `n`
  let sF (s : Cone (NatTrans.mappingConeFunctor φ ⋙ HomologicalComplex.eval C _ n)) :
      Cone (F ⋙ HomologicalComplex.eval C _ m) :=
    { pt := s.pt
      π :=
        { app X := p s X ≫ (fst (φ.app X)).val.v n m hnm
          naturality X Y f := by simp [← hp s f] } }
  let sG (s : Cone (NatTrans.mappingConeFunctor φ ⋙ HomologicalComplex.eval C _ n)) :
      Cone (G ⋙ HomologicalComplex.eval C _ n) :=
    { pt := s.pt
      π :=
        { app X := p s X ≫ (snd (φ.app X)).v n n (add_zero n)
          naturality X Y f := by simp [← hp s f] } }
  have hF' (s) (X : D) :
      hF.lift (sF s) ≫ (cF.π.app X).f m = p s X ≫ (fst (φ.app X)).val.v n m hnm :=
    hF.fac (sF s) X
  have hG' (s) (X : D) :
      hG.lift (sG s) ≫ (cG.π.app X).f n = p s X ≫ (snd (φ.app X)).v n n (add_zero n) :=
    hG.fac (sG s) X
  exact
    { lift s := hF.lift (sF s) ≫ (inl g).v m n (by lia) + hG.lift (sG s) ≫ (inr g).f n
      fac s X := by
        -- the projection of the cone is the map of mapping cones in degree `n`
        change _ ≫ (map g (φ.app X) (cF.π.app X) (cG.π.app X) (hg X)).f n = p s X
        refine ext_to (φ.app X) n m hnm ?_ ?_
        · simp [hF']
        · simp [hG']
      uniq s f hf := by
        -- the projections of the cone are the maps of mapping cones in degree `n`, and `f` is
        -- stated as a map to the term of the mapping cone of `g`
        suffices h : ∀ f' : s.pt ⟶ (mappingCone g).X n,
            (∀ X, f' ≫ (map g (φ.app X) (cF.π.app X) (cG.π.app X) (hg X)).f n = p s X) →
              f' = hF.lift (sF s) ≫ (inl g).v m n (by lia) + hG.lift (sG s) ≫ (inr g).f n from
          h f hf
        intro f' hf'
        refine ext_to g n m hnm ?_ ?_
        · refine hF.hom_ext fun X ↦ ?_
          change _ ≫ (cF.π.app X).f m = _ ≫ (cF.π.app X).f m
          rw [Category.assoc, Category.assoc, ← map_f_fst_v g (φ.app X) _ _ (hg X),
            reassoc_of% (hf' X)]
          simp [hF']
        · refine hG.hom_ext fun X ↦ ?_
          change _ ≫ (cG.π.app X).f n = _ ≫ (cG.π.app X).f n
          rw [Category.assoc, Category.assoc, ← map_f_snd_v g (φ.app X) _ _ (hg X),
            reassoc_of% (hf' X)]
          simp [hG'] }

variable [HasLimitsOfShape D C]

variable {g} in
/-- **Mapping cones commute with limits**: for limit cones `cF` and `cG` over functors `F` and `G`
with values in cochain complexes, a natural transformation `φ : F ⟶ G` and a map
`g : cF.pt ⟶ cG.pt` with `g ≫ cG.π.app X = cF.π.app X ≫ φ.app X` for every `X`, the mapping cone
of `g`, with the maps `mappingCone.map g (φ.app X) (cF.π.app X) (cG.π.app X)`, is a limit of the
mapping cone functor of `φ`. -/
noncomputable def isLimitCone (hF : IsLimit cF) (hG : IsLimit cG) : IsLimit (cone φ g hg) :=
  HomologicalComplex.isLimitOfEval _ _ fun n ↦
    isLimitMapConeEvalConeOfIsLimit n (n + 1) rfl
      (isLimitOfPreserves (HomologicalComplex.eval C _ (n + 1)) hF)
      (isLimitOfPreserves (HomologicalComplex.eval C _ n) hG)

/-- The isomorphism from the mapping cone of the map of limits `limMap φ` induced by a natural
transformation `φ : F ⟶ G` to the limit of the mapping cone functor of `φ`. -/
noncomputable def limMapIso : mappingCone (limMap φ) ≅ limit (NatTrans.mappingConeFunctor φ) :=
  (isLimitCone φ (limMap_π φ) (limit.isLimit F) (limit.isLimit G)).conePointUniqueUpToIso
    (limit.isLimit _)

/-- Followed by the projection to the mapping cone of `φ.app X`, `limMapIso φ` is the map of
mapping cones induced by the projections of the limits of `F` and `G` to their values at `X`. -/
@[reassoc (attr := simp)]
lemma limMapIso_hom_π (X : D) :
    (limMapIso φ).hom ≫ limit.π (NatTrans.mappingConeFunctor φ) X =
      map (limMap φ) (φ.app X) (limit.π F X) (limit.π G X) (limMap_π φ X) :=
  (isLimitCone φ (limMap_π φ) (limit.isLimit F) (limit.isLimit G)).conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) X

/-- `limMapIso` is natural in commutative squares `φ ≫ β = α ≫ φ'`: it takes the map of mapping
cones induced by `limMap α` and `limMap β` to the map of limits of the map of mapping cone
functors `NatTrans.mappingConeFunctorMap α β comm`. -/
@[reassoc]
lemma map_limMap_limMapIso_hom {F' G' : D ⥤ CochainComplex C ℤ} {φ' : F' ⟶ G'} (α : F ⟶ F')
    (β : G ⟶ G') (comm : φ ≫ β = α ≫ φ') :
    map (limMap φ) (limMap φ') (limMap α) (limMap β)
        (limit.hom_ext fun X ↦ by
          simp only [Category.assoc, limMap_π, limMap_π_assoc, ← NatTrans.comp_app, comm]) ≫
        (limMapIso φ').hom =
      (limMapIso φ).hom ≫ limMap (NatTrans.mappingConeFunctorMap α β comm) := by
  refine limit.hom_ext fun X ↦ ?_
  rw [Category.assoc, limMapIso_hom_π, Category.assoc, limMap_π, limMapIso_hom_π_assoc,
    NatTrans.mappingConeFunctorMap_app]
  exact map_comp_map _ _ _ _ (by simp) (by simp)

end CochainComplex.mappingCone


namespace CategoryTheory.NatTrans

open CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D D' : Type*} [Category* D] [Category* D']

section MapIso

variable {F G F' G' : D' ⥤ CochainComplex C ℤ} {τ : F ⟶ G} {τ' : F' ⟶ G'} (eF : F ≅ F')
  (eG : G ≅ G') (comm : τ ≫ eG.hom = eF.hom ≫ τ')

/-- The isomorphism of mapping cone functors induced by an isomorphism of arrows of functors
`τ ≅ τ'`, given by isomorphisms `eF : F ≅ F'` and `eG : G ≅ G'` with
`τ ≫ eG.hom = eF.hom ≫ τ'`: the maps of mapping cone functors of the two squares. -/
@[expose, simps]
noncomputable def mappingConeFunctorMapIso :
    mappingConeFunctor τ ≅ mappingConeFunctor τ' where
  hom := mappingConeFunctorMap eF.hom eG.hom comm
  inv := mappingConeFunctorMap eF.inv eG.inv (by
    rw [← cancel_epi eF.hom, eF.hom_inv_id_assoc, ← reassoc_of% comm, eG.hom_inv_id,
      Category.comp_id])
  hom_inv_id := by
    rw [← mappingConeFunctorMap_comp]
    simp only [Iso.hom_inv_id, mappingConeFunctorMap_id]
  inv_hom_id := by
    rw [← mappingConeFunctorMap_comp]
    simp only [Iso.inv_hom_id, mappingConeFunctorMap_id]

end MapIso

variable {A B : D' ⥤ D ⥤ CochainComplex C ℤ} (τ : A ⟶ B)

/-- The mapping cone functors of the components of a natural transformation `τ : A ⟶ B` of
functors `D' ⥤ D ⥤ CochainComplex C ℤ`, as a functor on `D'`: its value at `K` is the mapping
cone functor of `τ.app K`, and its maps are the maps of mapping cone functors induced by the
naturality squares of `τ`. -/
@[expose, simps]
noncomputable def mappingConeFunctorFunctor : D' ⥤ D ⥤ CochainComplex C ℤ where
  obj K := mappingConeFunctor (τ.app K)
  map h := mappingConeFunctorMap (A.map h) (B.map h) (τ.naturality h).symm
  map_id K := by simp only [Functor.map_id, mappingConeFunctorMap_id]
  map_comp f g := by
    simp only [Functor.map_comp]
    exact mappingConeFunctorMap_comp ..

variable [HasLimitsOfShape D C]

/-- **Mapping cones commute with limits, naturally**: for a natural transformation
`τ : A ⟶ B` of functors `D' ⥤ D ⥤ CochainComplex C ℤ`, the mapping cones of the maps of limits
`limMap (τ.app K)` are the limits of the mapping cone functors of the `τ.app K`, naturally
in `K` (`CochainComplex.mappingCone.limMapIso`). -/
-- The body is exposed so that its components are definitionally `limMapIso`, which lets a composite
-- of natural isomorphisms through it be computed at an object by unfolding.
@[expose]
noncomputable def mappingConeFunctorWhiskerRightLimIso :
    mappingConeFunctor (Functor.whiskerRight τ lim) ≅ mappingConeFunctorFunctor τ ⋙ lim :=
  NatIso.ofComponents (fun K ↦ mappingCone.limMapIso (τ.app K))
    (fun h ↦ mappingCone.map_limMap_limMapIso_hom _ (A.map h) (B.map h) (τ.naturality h).symm)

/-- The component of `mappingConeFunctorWhiskerRightLimIso τ` at `K` is
`CochainComplex.mappingCone.limMapIso (τ.app K)`. -/
lemma mappingConeFunctorWhiskerRightLimIso_hom_app (K : D') :
    (mappingConeFunctorWhiskerRightLimIso τ).hom.app K = (mappingCone.limMapIso (τ.app K)).hom :=
  (rfl)

end CategoryTheory.NatTrans

end
