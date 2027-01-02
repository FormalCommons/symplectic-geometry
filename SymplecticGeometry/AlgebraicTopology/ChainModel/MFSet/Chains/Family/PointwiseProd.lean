/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Map
public import SymplecticGeometry.Logic.Basic

/-!
# The pointwise product of two families over an MF-set

For two families `F` and `G` over the same MF-set `Y`, the family
`SymplecticGeometry.MFSet.Family.prod F G` has over an index `i` the pairs of an element of
`F.obj i` and one of `G.obj i`, restricted to the faces componentwise. Its two projections are
morphisms of families, and a pair of morphisms into `F` and `G` is a morphism into the product.
This is unlike `SymplecticGeometry/AlgebraicTopology/ChainModel/MFSet/Chains/Family/Prod.lean`,
which pairs families over two MF-sets into a family over their product MF-set.

A generator of the product carries an element of each family over one index. Pairing a family
`F` over the MF-set of singular simplices with the family of maps from the cells to a space lets
a linear map out of the chains of the product read both at once.

## Main definitions

* `SymplecticGeometry.MFSet.Family.prod`: the pointwise product of two families.
* `SymplecticGeometry.MFSet.Family.prodFst`, `SymplecticGeometry.MFSet.Family.prodSnd`: its
  projections.
* `SymplecticGeometry.MFSet.Family.prodLift`: the morphism into the product given by two
  morphisms.

## Main results

* `SymplecticGeometry.MFSet.Family.prod_hom_ext`: a morphism into the pointwise product is
  determined by its composites with the two projections.
* `SymplecticGeometry.MFSet.Family.comp_prodLift`: composing with the morphism given by two
  morphisms composes each of them.
-/

public section

namespace SymplecticGeometry.MFSet.Family

universe u v v' v'' v'''

variable {Y : MFSet.{u}} (F : Family.{u, v} Y) (G : Family.{u, v'} Y)

/-- The **pointwise product** of two families `F` and `G` over an MF-set `Y`: over an index `i`,
the pairs of an element of `F.obj i` and an element of `G.obj i`, with the restrictions of `F`
and of `G` on the two components.

It is exposed and reducible, as `SymplecticGeometry.MFSet.cellMapFamily` is, so that its types
are seen as products of types and its elements as pairs. -/
@[expose, reducible]
def prod : Family.{u, max v v'} Y where
  obj i := F.obj i × G.obj i
  res i t x := (F.res i t x.1, G.res i t x.2)
  cast_res_top i x := Prod.ext
    ((Prod.fst_cast (Y.faceIdx_top i) _).trans (F.cast_res_top i x.1))
    ((Prod.snd_cast (Y.faceIdx_top i) _).trans (G.cast_res_top i x.2))
  cast_res_res i s t x := Prod.ext
    ((Prod.fst_cast (Y.faceIdx_faceIdx i s t) _).trans (F.cast_res_res i s t x.1))
    ((Prod.snd_cast (Y.faceIdx_faceIdx i s t) _).trans (G.cast_res_res i s t x.2))

/-- The type of the pointwise product over an index is the product of the types of the two
families over that index. -/
theorem prod_obj (i : Y.ι) : (F.prod G).obj i = (F.obj i × G.obj i) :=
  (rfl)

/-- The restriction of the pointwise product is the restriction of each component. -/
@[simp]
theorem prod_res (i : Y.ι) (t : (Y.cell i).Idx) (x : (F.prod G).obj i) :
    (F.prod G).res i t x = ((F.res i t x.1, G.res i t x.2) : F.obj _ × G.obj _) :=
  (rfl)

/-- The **first projection** of the pointwise product, a morphism of families. -/
def prodFst : (F.prod G).Hom F where
  app _ x := x.1
  app_res _ _ _ := rfl

/-- The **second projection** of the pointwise product, a morphism of families. -/
def prodSnd : (F.prod G).Hom G where
  app _ x := x.2
  app_res _ _ _ := rfl

/-- The first projection sends a pair to its first component. -/
@[simp]
theorem prodFst_app (i : Y.ι) (x : (F.prod G).obj i) : (prodFst F G).app i x = x.1 :=
  (rfl)

/-- The second projection sends a pair to its second component. -/
@[simp]
theorem prodSnd_app (i : Y.ι) (x : (F.prod G).obj i) : (prodSnd F G).app i x = x.2 :=
  (rfl)

variable {F G} {H : Family.{u, v''} Y}

/-- The morphism of families into the pointwise product whose components are two morphisms
`φ : H ⟶ F` and `ψ : H ⟶ G`. -/
def prodLift (φ : H.Hom F) (ψ : H.Hom G) : H.Hom (F.prod G) where
  app i x := ((φ.app i x, ψ.app i x) : F.obj i × G.obj i)
  app_res i t x := Prod.ext (φ.app_res i t x) (ψ.app_res i t x)

/-- The morphism into the pointwise product given by `φ` and `ψ` sends `x` to the pair of its
images. -/
@[simp]
theorem prodLift_app (φ : H.Hom F) (ψ : H.Hom G) (i : Y.ι) (x : H.obj i) :
    (prodLift φ ψ).app i x = (φ.app i x, ψ.app i x) :=
  (rfl)

/-- The first projection after the morphism given by `φ` and `ψ` is `φ`. -/
@[simp]
theorem prodLift_comp_prodFst (φ : H.Hom F) (ψ : H.Hom G) :
    (prodLift φ ψ).comp (prodFst F G) = φ :=
  Hom.ext fun _ _ => by rw [Hom.comp_app, prodFst_app, prodLift_app]

/-- The second projection after the morphism given by `φ` and `ψ` is `ψ`. -/
@[simp]
theorem prodLift_comp_prodSnd (φ : H.Hom F) (ψ : H.Hom G) :
    (prodLift φ ψ).comp (prodSnd F G) = ψ :=
  Hom.ext fun _ _ => by rw [Hom.comp_app, prodSnd_app, prodLift_app]

/-- Two morphisms into the pointwise product are equal when their composites with each of the
two projections are equal. -/
theorem prod_hom_ext {φ ψ : H.Hom (F.prod G)}
    (h₁ : φ.comp (prodFst F G) = ψ.comp (prodFst F G))
    (h₂ : φ.comp (prodSnd F G) = ψ.comp (prodSnd F G)) : φ = ψ :=
  Hom.ext fun i x => Prod.ext
    (by simpa using congrArg (fun χ : H.Hom F => χ.app i x) h₁)
    (by simpa using congrArg (fun χ : H.Hom G => χ.app i x) h₂)

/-- Composing a morphism `χ` with the morphism into the pointwise product given by `φ` and `ψ`
gives the morphism given by the composites of `χ` with `φ` and with `ψ`. -/
@[simp]
theorem comp_prodLift {K : Family.{u, v'''} Y} (χ : K.Hom H) (φ : H.Hom F) (ψ : H.Hom G) :
    χ.comp (prodLift φ ψ) = prodLift (χ.comp φ) (χ.comp ψ) :=
  prod_hom_ext (by simp) (by simp)

end SymplecticGeometry.MFSet.Family

end
