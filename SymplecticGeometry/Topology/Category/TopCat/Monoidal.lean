/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.Data.Set.Function

/-!
# Fibre retractions of a product with a discrete factor in `TopCat`

For a discrete space `ι`, a space `X`, a point `x₀ : X` and `i : ι`, the map
`TopCat.prodFiberRetraction ι x₀ i : ι ⊗ X ⟶ X` is the identity on the fibre over `i` and sends
every other fibre to `x₀`. It is a left inverse of Tau Ceti's fibre inclusion
`TopCat.prodFiberInclusion ι X i` (`TopCat.prodFiberInclusion_comp_prodFiberRetraction`), and
composed with the inclusion of any other fibre it is the constant map at `x₀`
(`TopCat.prodFiberInclusion_comp_prodFiberRetraction_of_ne`).

For spaces `X` and `Y`, `TopCat.prodHomeomorphTensorObj X Y` is the identity of `X × Y`, read as
a homeomorphism onto the carrier of `TopCat.of X ⊗ TopCat.of Y`. The two types agree only after
unfolding, so a map into `X × Y` composed with a morphism out of `TopCat.of X ⊗ TopCat.of Y`
goes through it, and `TopCat.prodFiberRetraction_prodHomeomorphTensorObj` evaluates the
retraction there. The same homeomorphism gives the isomorphism
`TopCat.tensorObjIsoProd X Y : TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)`, for maps of
spaces between the two. It is natural: it turns `TopCat.ofHom f ⊗ₘ TopCat.ofHom g` into the
product map `f.prodMap g` (`TopCat.tensorObjIsoProd_hom_comp_ofHom_prodMap`). For points
`x : X` and `y : Y`, it carries `(X ∖ {x}) × Y ∪ X × (Y ∖ {y})` into the complement of `(x, y)`,
and its inverse carries that complement back
(`TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl`,
`TopCat.mapsTo_compl_singleton_preimage_fst_compl_union_preimage_snd_compl`); more generally,
for sets `S ⊆ X` and `T ⊆ Y` it carries `(X ∖ S) × Y ∪ X × (Y ∖ T)` into the complement of
`S × T`, and its inverse carries that complement back
(`TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod`,
`TopCat.mapsTo_compl_prod_preimage_fst_compl_union_preimage_snd_compl`), and with a further
set `B ⊆ Y`, `(X ∖ S) × Y ∪ X × ((Y ∖ T) ∪ B)` into `(X × Y ∖ S × T) ∪ X × B`
(`TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod`). The homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)` carries the complement of `((x, y), z)` into that of `(x, (y, z))`
(`TopCat.mapsTo_prodAssoc_compl_singleton`), and under `TopCat.tensorObjIsoProd` it is the
associator of `TopCat` (`TopCat.tensorObjIsoProd_hom_whiskerRight_comp_ofHom_prodAssoc`).

For a space `F` with a point `0`, `TopCat.zeroSectionProd F Y : TopCat.of Y ⟶ TopCat.of (F × Y)`
is the zero section `y ↦ (0, y)`; it is injective (`TopCat.injective_zeroSectionProd`) and sends
a set `K` onto `{0} × K` (`TopCat.image_zeroSectionProd`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe w

namespace TopCat

variable (ι : TopCat.{w}) [DiscreteTopology ι] {X : TopCat.{w}}

open Classical in
/-- For a discrete space `ι`, a point `x₀ : X` and `i : ι`, the retraction of `ι ⊗ X` onto the
fibre over `i`: it sends `(i, x)` to `x`, and `(j, x)` to `x₀` for `j ≠ i`. -/
def prodFiberRetraction (x₀ : X) (i : ι) : ι ⊗ X ⟶ X :=
  ofHom ⟨fun p ↦ if p.1 = i then p.2 else x₀,
    continuous_prod_of_discrete_left.2 fun j ↦ by
      by_cases h : j = i <;> simp only [h, ↓reduceIte] <;> fun_prop⟩

lemma prodFiberRetraction_apply [DecidableEq ι] (x₀ : X) (i : ι) (p : ↑(ι ⊗ X)) :
    prodFiberRetraction ι x₀ i p = if p.1 = i then p.2 else x₀ := by
  -- the definition uses the classical decidability instance, which may differ from the given one
  rw [show prodFiberRetraction ι x₀ i p = @ite _ (p.1 = i) (Classical.dec _) p.2 x₀ from rfl]
  congr

/-! The two evaluation lemmas below write out the coercion to a function so that they can mark the
codomain `↑X` of the continuous map, and the point, with `no_index`. Before rewriting, `simp`
reduces a carrier `↑(TopCat.of Y)` to `Y`, while the index of a simp lemma keeps a carrier such as
`↑X` or `↑ι` as a projection, which does not match `Y`. Without `no_index`, these lemmas would
not fire when `ι` or `X` is of the form `TopCat.of _`, as it is in every use. -/

/-- The retraction onto the fibre over `i` is the identity on that fibre. -/
@[simp]
lemma prodFiberRetraction_apply_self (x₀ : X) (i : ι) (x : X) :
    DFunLike.coe (F := no_index C(↑(ι ⊗ X), X)) (α := ↑(ι ⊗ X))
      (ConcreteCategory.hom (prodFiberRetraction ι x₀ i)) (no_index ((i, x) : ↑(ι ⊗ X))) = x := by
  classical
  exact (prodFiberRetraction_apply ι x₀ i _).trans (by simp)

/-- The retraction onto the fibre over `i` sends every other fibre to the base point. -/
@[simp]
lemma prodFiberRetraction_apply_of_ne (x₀ : X) {i j : ι} (h : j ≠ i) (x : X) :
    DFunLike.coe (F := no_index C(↑(ι ⊗ X), X)) (α := ↑(ι ⊗ X))
      (ConcreteCategory.hom (prodFiberRetraction ι x₀ i)) (no_index ((j, x) : ↑(ι ⊗ X))) =
      x₀ := by
  classical
  exact (prodFiberRetraction_apply ι x₀ i _).trans (by simp [h])

example {α Y : Type w} [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace Y] (y₀ : Y)
    {i j : α} (h : j ≠ i) (y : Y) :
    prodFiberRetraction (of α) (X := of Y) y₀ i (i, y) = y ∧
      prodFiberRetraction (of α) (X := of Y) y₀ i (j, y) = y₀ := by
  simp [h]

/-- The retraction onto the fibre over `i` is a left inverse of the inclusion of that fibre. -/
@[reassoc (attr := simp)]
lemma prodFiberInclusion_comp_prodFiberRetraction (x₀ : X) (i : ι) :
    prodFiberInclusion ι X i ≫ prodFiberRetraction ι x₀ i = 𝟙 X := by
  ext x
  simp

/-- The inclusion of the fibre over `j`, followed by the retraction onto another fibre, is the
constant map at the base point. -/
lemma prodFiberInclusion_comp_prodFiberRetraction_of_ne (x₀ : X) {i j : ι} (h : j ≠ i) :
    prodFiberInclusion ι X j ≫ prodFiberRetraction ι x₀ i = TopCat.const x₀ := by
  ext x
  simp [h]

/-- For spaces `X` and `Y`, the identity of `X × Y` as a homeomorphism onto the carrier of the
monoidal product `TopCat.of X ⊗ TopCat.of Y`. -/
def prodHomeomorphTensorObj (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    X × Y ≃ₜ ↑(TopCat.of X ⊗ TopCat.of Y) :=
  Homeomorph.refl _

@[simp]
lemma fst_prodHomeomorphTensorObj (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]
    (p : X × Y) : (prodHomeomorphTensorObj X Y p).1 = p.1 :=
  (rfl)

@[simp]
lemma snd_prodHomeomorphTensorObj (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]
    (p : X × Y) : (prodHomeomorphTensorObj X Y p).2 = p.2 :=
  (rfl)

@[simp]
lemma prodHomeomorphTensorObj_symm_apply (X Y : Type w) [TopologicalSpace X]
    [TopologicalSpace Y] (p : ↑(TopCat.of X ⊗ TopCat.of Y)) :
    (prodHomeomorphTensorObj X Y).symm p = (p.1, p.2) :=
  (rfl)

/-- For spaces `X` and `Y`, the monoidal product `TopCat.of X ⊗ TopCat.of Y` is isomorphic to
`TopCat.of (X × Y)`, by the identity of `X × Y`. -/
def tensorObjIsoProd (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y) :=
  isoOfHomeo (prodHomeomorphTensorObj X Y).symm

lemma tensorObjIsoProd_def (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    tensorObjIsoProd X Y = isoOfHomeo (prodHomeomorphTensorObj X Y).symm :=
  (rfl)

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` is the identity of
`TopCat.of (X × Y)`, since `TopCat.of X ⊗ TopCat.of Y` unfolds to `TopCat.of (X × Y)`. -/
lemma tensorObjIsoProd_hom_eq_id (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    (tensorObjIsoProd X Y).hom = 𝟙 (TopCat.of (X × Y)) :=
  (rfl)

/-- The inverse of the isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` is the identity
of `TopCat.of X ⊗ TopCat.of Y`, since `TopCat.of X ⊗ TopCat.of Y` unfolds to `TopCat.of (X × Y)`. -/
lemma tensorObjIsoProd_inv_eq_id (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    (tensorObjIsoProd X Y).inv = 𝟙 (TopCat.of X ⊗ TopCat.of Y) :=
  (rfl)

/-! The two evaluation lemmas below write out the coercion to a function so that they can write
the carrier of `TopCat.of (X × Y)` as `X × Y`, the form `simp` reduces it to in goals, and mark
the type of continuous maps with `no_index`. -/

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` sends `p` to `(p.1, p.2)`. -/
@[simp]
lemma tensorObjIsoProd_hom_apply (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]
    (p : ↑(TopCat.of X ⊗ TopCat.of Y)) :
    DFunLike.coe (F := no_index C(↑(TopCat.of X ⊗ TopCat.of Y), X × Y))
      (tensorObjIsoProd X Y).hom.hom p = (p.1, p.2) := by
  simp [tensorObjIsoProd_def]

/-- The inverse of `TopCat.tensorObjIsoProd X Y` is `TopCat.prodHomeomorphTensorObj X Y`. -/
@[simp]
lemma tensorObjIsoProd_inv_apply (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]
    (p : X × Y) :
    DFunLike.coe (F := no_index C(X × Y, ↑(TopCat.of X ⊗ TopCat.of Y)))
      (tensorObjIsoProd X Y).inv.hom p = prodHomeomorphTensorObj X Y p := by
  simp [tensorObjIsoProd_def]

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` carries
`(X ∖ S) × Y ∪ X × (Y ∖ T)` into the complement of `S × T`. -/
theorem mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T : Set Y) :
    Set.MapsTo (tensorObjIsoProd X Y).hom
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' (Sᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' (Tᶜ : Set (TopCat.of Y)))
      ((S ×ˢ T)ᶜ : Set (TopCat.of (X × Y))) := by
  rintro p (hz | hz) h <;> simp only [Set.mem_prod, tensorObjIsoProd_hom_apply] at h
  · exact hz h.1
  · exact hz h.2

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` carries
`(X ∖ S) × Y ∪ X × ((Y ∖ T) ∪ B)` into `(X × Y ∖ S × T) ∪ X × B`. -/
theorem mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T B : Set Y) :
    Set.MapsTo (tensorObjIsoProd X Y).hom
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' (Sᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' (Tᶜ ∪ B : Set (TopCat.of Y)))
      ((S ×ˢ T)ᶜ ∪ Prod.snd ⁻¹' B : Set (TopCat.of (X × Y))) := by
  rintro p (hz | hz | hz) <;> simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_prod,
    Set.mem_preimage, tensorObjIsoProd_hom_apply]
  · exact .inl fun h ↦ hz h.1
  · exact .inl fun h ↦ hz h.2
  · exact .inr hz

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` carries
`(X ∖ {x}) × Y ∪ X × (Y ∖ {y})` into the complement of `(x, y)`. -/
theorem mapsTo_preimage_fst_compl_union_preimage_snd_compl {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) :
    Set.MapsTo (tensorObjIsoProd X Y).hom
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y)))
      ({(x, y)}ᶜ : Set (TopCat.of (X × Y))) := by
  simpa only [Set.singleton_prod_singleton] using
    mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod ({x} : Set X) ({y} : Set Y)

/-- The inverse of `TopCat.tensorObjIsoProd X Y` carries the complement of `S × T` into
`(X ∖ S) × Y ∪ X × (Y ∖ T)`: the converse of
`TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod`. -/
theorem mapsTo_compl_prod_preimage_fst_compl_union_preimage_snd_compl {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T : Set Y) :
    Set.MapsTo (tensorObjIsoProd X Y).inv ((S ×ˢ T)ᶜ : Set (TopCat.of (X × Y)))
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' (Sᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' (Tᶜ : Set (TopCat.of Y))) := by
  rw [tensorObjIsoProd_inv_eq_id]
  rintro ⟨a, b⟩ hv
  exact not_and_or.1 hv

/-- The inverse of `TopCat.tensorObjIsoProd X Y` carries the complement of `(x, y)` into
`(X ∖ {x}) × Y ∪ X × (Y ∖ {y})`: the converse of
`TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl`. -/
theorem mapsTo_compl_singleton_preimage_fst_compl_union_preimage_snd_compl {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    Set.MapsTo (tensorObjIsoProd X Y).inv ({(x, y)}ᶜ : Set (TopCat.of (X × Y)))
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y))) := by
  simpa only [Set.singleton_prod_singleton] using
    mapsTo_compl_prod_preimage_fst_compl_union_preimage_snd_compl ({x} : Set X) ({y} : Set Y)

/-- The associativity homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` carries the complement of
`((x, y), z)` into the complement of `(x, (y, z))`. -/
theorem mapsTo_prodAssoc_compl_singleton {X Y Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (x : X) (y : Y) (z : Z) :
    Set.MapsTo (TopCat.ofHom (Homeomorph.prodAssoc X Y Z).toContinuousMap)
      ({((x, y), z)}ᶜ : Set (TopCat.of ((X × Y) × Z)))
      ({(x, (y, z))}ᶜ : Set (TopCat.of (X × (Y × Z)))) :=
  (Homeomorph.prodAssoc X Y Z).injective.mapsTo_compl_singleton _

/-- The isomorphisms `TopCat.tensorObjIsoProd` are compatible with the associators: the
associator of `TopCat` corresponds to the homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)`. -/
@[reassoc]
theorem tensorObjIsoProd_hom_whiskerRight_comp_ofHom_prodAssoc (X Y Z : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    (tensorObjIsoProd X Y).hom ▷ of Z ≫ (tensorObjIsoProd (X × Y) Z).hom ≫
        ofHom (Homeomorph.prodAssoc X Y Z).toContinuousMap =
      (α_ (of X) (of Y) (of Z)).hom ≫ of X ◁ (tensorObjIsoProd Y Z).hom ≫
        (tensorObjIsoProd X (Y × Z)).hom := by
  -- Both sides send `((a, b), c)` to `(a, (b, c))`; the associator of `TopCat` unfolds to that
  -- of the product, which is why the remaining goals close by `rfl`.
  ext p <;> simp [tensorObjIsoProd_hom_apply] <;> rfl

/-- The isomorphism `TopCat.of X ⊗ TopCat.of Y ≅ TopCat.of (X × Y)` is natural: it turns the
monoidal product `TopCat.ofHom f ⊗ₘ TopCat.ofHom g` into the product map `f.prodMap g`. -/
@[reassoc]
lemma tensorObjIsoProd_hom_comp_ofHom_prodMap {X Y X' Y' : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X, X'))
    (g : C(Y, Y')) :
    (tensorObjIsoProd X Y).hom ≫ ofHom (f.prodMap g) =
      (ofHom f ⊗ₘ ofHom g) ≫ (tensorObjIsoProd X' Y').hom := by
  ext p <;> simp only [ConcreteCategory.comp_apply, tensorObjIsoProd_hom_apply] <;> simp

/-- The retraction onto the fibre over `i`, evaluated at a point of `ι × X`.

The retraction is read as a map in `C(↑(TopCat.of ι ⊗ TopCat.of X), X)`, with codomain `X` and not
`↑(TopCat.of X)`: this is how the coercion appears in goals, so `simp` can use the lemma there. -/
@[simp]
lemma prodFiberRetraction_prodHomeomorphTensorObj (ι : Type w) [TopologicalSpace ι]
    [DiscreteTopology ι] [DecidableEq ι] {X : Type w} [TopologicalSpace X] (x₀ : X) (i : ι)
    (p : ι × X) :
    DFunLike.coe (F := C(↑(TopCat.of ι ⊗ TopCat.of X), X))
        (prodFiberRetraction (TopCat.of ι) (X := TopCat.of X) x₀ i).hom
        (prodHomeomorphTensorObj ι X p) =
      if p.1 = i then p.2 else x₀ := by
  rw [prodFiberRetraction_apply, fst_prodHomeomorphTensorObj, snd_prodHomeomorphTensorObj]

/-- The **zero section** `y ↦ (0, y)` of the product `F × Y`, as a morphism of `TopCat`. -/
@[expose] def zeroSectionProd (F Y : Type w) [Zero F] [TopologicalSpace F] [TopologicalSpace Y] :
    TopCat.of Y ⟶ TopCat.of (F × Y) :=
  ofHom ((ContinuousMap.const Y (0 : F)).prodMk (ContinuousMap.id Y))

lemma zeroSectionProd_def (F Y : Type w) [Zero F] [TopologicalSpace F] [TopologicalSpace Y] :
    zeroSectionProd F Y = ofHom ((ContinuousMap.const Y (0 : F)).prodMk (ContinuousMap.id Y)) :=
  (rfl)

/-- The continuous map underlying the zero section is `y ↦ (0, y)`, written with
`ContinuousMap.prodMk`. -/
@[simp]
theorem hom_zeroSectionProd (F Y : Type w) [Zero F] [TopologicalSpace F] [TopologicalSpace Y] :
    (zeroSectionProd F Y).hom = (ContinuousMap.const Y (0 : F)).prodMk (ContinuousMap.id Y) := by
  rw [zeroSectionProd_def, hom_ofHom]

/-- The zero section sends `y` to `(0, y)`. -/
theorem zeroSectionProd_apply {F Y : Type w} [Zero F] [TopologicalSpace F] [TopologicalSpace Y]
    (y : Y) : zeroSectionProd F Y y = ((0 : F), y) :=
  (rfl)

/-- The zero section is injective. -/
theorem injective_zeroSectionProd (F Y : Type w) [Zero F] [TopologicalSpace F]
    [TopologicalSpace Y] : Function.Injective (zeroSectionProd F Y) :=
  Prod.mk_right_injective (0 : F)

/-- The image of a set `K` under the zero section is `{0} × K`. -/
theorem image_zeroSectionProd (F : Type w) {Y : Type w} [Zero F] [TopologicalSpace F]
    [TopologicalSpace Y] (K : Set Y) : zeroSectionProd F Y '' K = {(0 : F)} ×ˢ K := by
  rw [Set.singleton_prod]
  exact Set.image_congr fun y _ ↦ zeroSectionProd_apply y

end TopCat

end
