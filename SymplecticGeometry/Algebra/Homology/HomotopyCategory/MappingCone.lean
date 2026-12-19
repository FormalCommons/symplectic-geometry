/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Mapping cones: coproducts, and maps of mapping cone functors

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

It also shows that Mathlib's `CochainComplex.mappingCone.mapHomologicalComplexIso`, which compares
the image of a mapping cone by an additive functor with the mapping cone of the image, is natural
for commutative squares (`CochainComplex.mappingCone.map_map_comp_mapHomologicalComplexIso_hom`);
its proof follows that of Tau Ceti's
`CochainComplex.mappingCone.mapHomologicalComplexIso_hom_naturality`, the naturality in the
functor.

The proof is degreewise: in each degree, the mapping cone is a binary biproduct of a term of the
source and a term of the target, and evaluation in a degree preserves coproducts
(`HomologicalComplex.isColimitOfEval`). The components of `mappingCone.map` on the two
summands are Tau Ceti's `CochainComplex.mappingCone.inl_v_map_f` and `inr_f_map_f`.

The map of mapping cones induced by a commutative square is a monomorphism in a degree when
its two vertical maps are monomorphisms in the relevant degrees
(`CochainComplex.mappingCone.mono_map_f`), as Tau Ceti's `CochainComplex.mappingCone.isIso_map_f`
says for isomorphisms.

The file also makes Tau Ceti's mapping cone functor `CategoryTheory.NatTrans.mappingConeFunctor τ`
of a natural transformation `τ : F ⟶ G`, with values in cochain complexes, functorial in
commutative squares of natural transformations:

* `CategoryTheory.NatTrans.mappingConeFunctorMap`: for a commutative square `τ ≫ β = α ≫ τ'`,
  the natural transformation `mappingConeFunctor τ ⟶ mappingConeFunctor τ'` given at each object
  by `mappingCone.map`, compatible with identities and with vertical composition of squares
  (`CategoryTheory.NatTrans.mappingConeFunctorMap_id`, `mappingConeFunctorMap_comp`). Tau Ceti
  builds its special case `α = 𝟙` by hand, as a local definition in the proof of
  `TauCeti.CategoryTheory.isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor`.

Precomposed with a functor `H`, the mapping cone functor of `τ` is that of the whiskered
transformation `H ◁ τ` (`CategoryTheory.NatTrans.comp_mappingConeFunctor`).

Its values are strictly supported in degrees `≤ N` when those of `F` and `G` are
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
* for a short exact sequence `S`, the third map of the triangle of the mapping cone of `S.f` is the
  connecting morphism of `S` after `descShortComplex S`
  (`CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_shiftIso_hom`). It restates Mathlib's
  `CochainComplex.mappingCone.homologySequenceδ_triangleh` outside the homotopy category, by the
  steps of Tau Ceti's `CochainComplex.mappingCone.shiftMap_mappingConeCompTriangle_mor₃`.
* the cohomology of `K`, `L` and `mappingCone φ` forms a long exact sequence: in each degree `n`,
  the sequences `H^n(K) ⟶ H^n(L) ⟶ H^n(mappingCone φ)` (by `φ` and `inr φ`,
  `CochainComplex.mappingCone.homology_exact₂`), `H^n(L) ⟶ H^n(mappingCone φ) ⟶ H^n(K⟦1⟧)` (by
  `inr φ` and the third map of the triangle, `CochainComplex.mappingCone.homology_exact₃`) and
  `H^n(mappingCone φ) ⟶ H^n(K⟦1⟧) ⟶ H^n(L⟦1⟧)` (by the third map of the triangle and `φ⟦1⟧'`,
  `CochainComplex.mappingCone.homology_exact₁`) are exact. These come from Mathlib's
  `Functor.IsHomological` instance for `HomotopyCategory.homologyFunctor`, applied to the
  distinguished triangle `CochainComplex.mappingCone.triangleh φ` and its rotations, and read
  outside the homotopy category through `HomotopyCategory.homologyFunctorFactors`
  (`HomotopyCategory.exact_homologyMap_of_distinguished`).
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

section MapHomologicalComplex

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] (H : C ⥤ D)
  [H.Additive] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The identification `mappingCone.mapHomologicalComplexIso` of the image of a mapping cone by
an additive functor `H` with the mapping cone of the image is natural for commutative squares:
it intertwines the image by `H` of the map of mapping cones with the map of mapping cones of the
images by `H`. -/
@[reassoc]
lemma map_map_comp_mapHomologicalComplexIso_hom :
    (H.mapHomologicalComplex _).map (map φ₁ φ₂ a b comm) ≫ (mapHomologicalComplexIso φ₂ H).hom =
      (mapHomologicalComplexIso φ₁ H).hom ≫
        map _ _ ((H.mapHomologicalComplex _).map a) ((H.mapHomologicalComplex _).map b)
          (by simp only [← Functor.map_comp, comm]) := by
  ext n
  simp only [HomologicalComplex.comp_f, mapHomologicalComplexIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mapHomologicalComplexXIso'_hom, Functor.mapHomologicalComplex_map_f, Preadditive.comp_add,
    ← Functor.map_comp_assoc, map_f_fst_v, map_f_snd_v]
  simp

end MapHomologicalComplex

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

open HomotopyCategory Pretriangulated

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- Exactness on cohomology of two composable maps of cochain complexes whose images in the
homotopy category are, up to isomorphisms, the first two maps of a distinguished triangle. -/
theorem _root_.HomotopyCategory.exact_homologyMap_of_distinguished
    {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (T : Triangle (HomotopyCategory C (ComplexShape.up ℤ))) (hT : T ∈ distTriang _)
    (e₁ : T.obj₁ ≅ (quotient _ _).obj X) (e₂ : T.obj₂ ≅ (quotient _ _).obj Y)
    (e₃ : T.obj₃ ≅ (quotient _ _).obj Z)
    (h₁ : T.mor₁ ≫ e₂.hom = e₁.hom ≫ (quotient _ _).map f)
    (h₂ : T.mor₂ ≫ e₃.hom = e₂.hom ≫ (quotient _ _).map g) (n : ℤ) (w) :
    (ShortComplex.mk (HomologicalComplex.homologyMap f n) (HomologicalComplex.homologyMap g n)
      w).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    ((homologyFunctor C (ComplexShape.up ℤ) n).map_distinguished_exact T hT)
  refine ShortComplex.isoMk
    ((homologyFunctor C _ n).mapIso e₁ ≪≫ (homologyFunctorFactors C _ n).app X)
    ((homologyFunctor C _ n).mapIso e₂ ≪≫ (homologyFunctorFactors C _ n).app Y)
    ((homologyFunctor C _ n).mapIso e₃ ≪≫ (homologyFunctorFactors C _ n).app Z) ?_ ?_
  · have := (homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality f
    dsimp at this ⊢
    rw [Category.assoc, ← this, ← Functor.map_comp_assoc, ← h₁, Functor.map_comp_assoc]
  · have := (homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality g
    dsimp at this ⊢
    rw [Category.assoc, ← this, ← Functor.map_comp_assoc, ← h₂, Functor.map_comp_assoc]

/-- On cohomology, `φ` followed by `inr φ` is zero. -/
@[reassoc]
lemma homologyMap_comp_homologyMap_inr (n : ℤ) :
    HomologicalComplex.homologyMap φ n ≫ HomologicalComplex.homologyMap (inr φ) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, (inrCompHomotopy φ).homologyMap_eq,
    HomologicalComplex.homologyMap_zero]

/-- On cohomology, `inr φ` followed by the third map of the triangle is zero. -/
@[reassoc]
lemma homologyMap_inr_comp_homologyMap_triangle_mor₃ (n : ℤ) :
    HomologicalComplex.homologyMap (inr φ) n ≫
      HomologicalComplex.homologyMap (triangle φ).mor₃ n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, inr_triangleδ, HomologicalComplex.homologyMap_zero]

/-- The third map of the triangle of `φ`, followed by `φ⟦1⟧'`, is zero in the homotopy
category. -/
lemma quotient_map_triangle_mor₃_comp_shift_map :
    (quotient C (ComplexShape.up ℤ)).map ((triangle φ).mor₃ ≫ φ⟦(1 : ℤ)⟧') = 0 := by
  have h := comp_distTriang_mor_zero₃₁ _ (mappingCone_triangleh_distinguished φ)
  have e := ((quotient C (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.naturality φ
  dsimp at h e
  rw [Functor.map_comp,
    ← cancel_mono (((quotient C (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.app L),
    Category.assoc, e, zero_comp]
  simpa using h

/-- On cohomology, the third map of the triangle of `φ` followed by `φ⟦1⟧'` is zero. -/
@[reassoc]
lemma homologyMap_triangle_mor₃_comp_homologyMap_shift_map (n : ℤ) :
    HomologicalComplex.homologyMap (triangle φ).mor₃ n ≫
      HomologicalComplex.homologyMap (φ⟦(1 : ℤ)⟧') n = 0 := by
  obtain ⟨h⟩ := (quotient_map_eq_zero_iff _).1 (quotient_map_triangle_mor₃_comp_shift_map φ)
  rw [← HomologicalComplex.homologyMap_comp, h.homologyMap_eq, HomologicalComplex.homologyMap_zero]

/-- **Exactness at the target** of the long exact sequence of a mapping cone: in each degree,
`H^n(K) ⟶ H^n(L) ⟶ H^n(mappingCone φ)`, by `φ` and `inr φ`, is exact. -/
theorem homology_exact₂ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ n)).Exact :=
  HomotopyCategory.exact_homologyMap_of_distinguished _ (mappingCone_triangleh_distinguished φ)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) n _

/-- **Exactness at the cone** of the long exact sequence of a mapping cone: in each degree,
`H^n(L) ⟶ H^n(mappingCone φ) ⟶ H^n(K⟦1⟧)`, by `inr φ` and the third map of the triangle, is
exact. -/
theorem homology_exact₃ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_homologyMap_triangle_mor₃ φ n)).Exact :=
  HomotopyCategory.exact_homologyMap_of_distinguished _
    (rot_of_distTriang _ (mappingCone_triangleh_distinguished φ))
    (Iso.refl _) (Iso.refl _) (((quotient C _).commShiftIso (1 : ℤ)).app K).symm (by simp)
    (by simp) n _

/-- **Exactness at the shifted source** of the long exact sequence of a mapping cone: in each
degree, `H^n(mappingCone φ) ⟶ H^n(K⟦1⟧) ⟶ H^n(L⟦1⟧)`, by the third map of the triangle and
`φ⟦1⟧'`, is exact. -/
theorem homology_exact₁ (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_triangle_mor₃_comp_homologyMap_shift_map φ n)).Exact := by
  have h := HomotopyCategory.exact_homologyMap_of_distinguished (f := (triangle φ).mor₃)
    (g := -φ⟦(1 : ℤ)⟧') _
    (rot_of_distTriang _ (rot_of_distTriang _ (mappingCone_triangleh_distinguished φ)))
    (Iso.refl _) (((quotient C _).commShiftIso (1 : ℤ)).app K).symm
    (((quotient C _).commShiftIso (1 : ℤ)).app L).symm (by simp) (by
      have := ((quotient C (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).inv.naturality φ
      dsimp at this ⊢
      rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, this]) n (by
      rw [HomologicalComplex.homologyMap_neg, Preadditive.comp_neg,
        homologyMap_triangle_mor₃_comp_homologyMap_shift_map, neg_zero])
  refine (ShortComplex.exact_iff_of_iso ?_).1 h
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    { hom := -𝟙 _, inv := -𝟙 _ } (by simp) (by simp [HomologicalComplex.homologyMap_neg])

end HomologySequence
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
    refine Eq.trans (mappingCone.map_comp (comm := (τ.naturality f).symm) ..).symm
      (Eq.trans ?_ (mappingCone.map_comp (comm' := (τ'.naturality f).symm) ..))
    congr 1 <;> simp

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

/-- The mapping cone functor of `τ : F ⟶ G`, precomposed with a functor `H : E ⥤ D`, is the
mapping cone functor of the whiskered transformation `H ◁ τ : H ⋙ F ⟶ H ⋙ G`. -/
lemma comp_mappingConeFunctor {E : Type*} [Category* E] (H : E ⥤ D) (τ : F ⟶ G) :
    H ⋙ mappingConeFunctor τ = mappingConeFunctor (Functor.whiskerLeft H τ) :=
  (rfl)

/-- The values of the mapping cone functor of `τ : F ⟶ G` are strictly supported in degrees `≤ N`
when those of `F` and `G` are. -/
instance isStrictlyLE_mappingConeFunctor_obj (N : ℤ) [∀ X, (F.obj X).IsStrictlyLE N]
    [∀ X, (G.obj X).IsStrictlyLE N] (X : D) :
    ((mappingConeFunctor τ).obj X).IsStrictlyLE N :=
  isStrictlyLE_mappingCone (τ.app X) N N N

end CategoryTheory.NatTrans

end
