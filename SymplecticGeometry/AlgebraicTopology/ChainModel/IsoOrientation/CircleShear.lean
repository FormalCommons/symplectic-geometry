/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Cell
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.ProdCross
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Shear

/-!
# Transport of product orientations along the shear of `N × S¹`

For a cell `N` and a piecewise-linear map `h : N → S¹` to the model circle, the shear
`SymplecticGeometry.PLCell.circleShear N hh : N × S¹ ⟶ N × S¹`, `(n, u) ↦ (n, h n + u)`, fixes
every stratum. This file shows that transporting orientations along it fixes the product
orientations (`SymplecticGeometry.PLCell.orientationProd`) of every stratum `(s, ⊤)` of
`N × S¹`, the greatest stratum included, and with no hypothesis on `N`: when `N` is a point the
shear is a rotation of the circle.

## Main results

* `SymplecticGeometry.PLCell.orientationEquiv_circleShear_orientationProd_tmul`: the transport
  along `PLCell.circleShear N hh` of the product orientation `z ⊗ w` of `(s, ⊤)` is `z ⊗ w`.
* `SymplecticGeometry.PLCell.orientationEquiv_circleShearProd_orientationProd_tmul`: the transport
  along `PLCell.circleShearProd hh e`, the shear followed by `e` times the identity of the circle,
  of `z ⊗ w` is the product of the transport of `z` along `e` with `w`.
* `SymplecticGeometry.PLCell.orientationEquiv_circleProdShear_orientationProd_tmul`: the shear
  `PLCell.circleProdShear`, `(u, v) ↦ (u + v, v)`, of `S¹ × S¹` fixes the product orientation
  `w ⊗ w'`.

## Proof

The map `h` need not be null-homotopic, so the shear need not be isotopic to the identity, and the
proof goes through singular homology. There, the product orientation `z ⊗ w` is the cross product
of the classes of `z` and `w` in the pairs of the closed strata
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_orientationProd_tmul`), and the
transport along an isomorphism of cells is the map that it induces on these pairs
(`SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`). On the
product of the closed stratum of `s` with the closed stratum of the circle, which is the whole
circle with nothing below it, the shear is `(x, u) ↦ (x, h x + u)`. Its map on relative homology
fixes the cross products with classes of `H₁(S¹)`
(`TopCat.singularHomologyMap_shear_singularHomologyCrossRelPairBilinear`), and the class of `w`
lies in degree `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, where the
  shear of `N × S¹` appears.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set

namespace SymplecticGeometry

namespace PLCell

variable {N : PLCell.{0}} {h : N → AddCircle (1 : ℝ)}
  (hh : N.triangulation.IsPLMap OrderedTriangulation.addCircle h) (s : N.Idx)

/-- The shear `(x, u) ↦ (x, h x + u)` of the product of the closed stratum of `N` at `s` with the
closed stratum of the circle. -/
private def closedStratumShear :
    TopCat.of ↥(N.stratum ⁻¹' Iic s) ⊗ TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤) ⟶
      TopCat.of ↥(N.stratum ⁻¹' Iic s) ⊗ TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤) :=
  TopCat.ofHom ⟨fun p ↦ (p.1, ⟨HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
      (h p.1.val) p.2.val, by simp⟩), by
    have := hh.continuous
    fun_prop⟩

/-- The shear of the product of closed strata is a map of the pair of the stratum `(s, ⊤)`. -/
private theorem mapsTo_closedStratumShear :
    MapsTo (closedStratumShear hh s)
      (fst (TopCat.of ↥(N.stratum ⁻¹' Iic s)) (TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤)) ⁻¹'
          (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s)) ∪
        snd (TopCat.of ↥(N.stratum ⁻¹' Iic s)) (TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤)) ⁻¹'
          (Subtype.val ⁻¹' (circle.stratum ⁻¹' Iio ⊤)))
      (fst (TopCat.of ↥(N.stratum ⁻¹' Iic s)) (TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤)) ⁻¹'
          (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s)) ∪
        snd (TopCat.of ↥(N.stratum ⁻¹' Iic s)) (TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤)) ⁻¹'
          (Subtype.val ⁻¹' (circle.stratum ⁻¹' Iio ⊤))) := by
  rintro p (hp | hp)
  · exact Or.inl hp
  · simp at hp

/-- Read in the product of the closed strata, the map of pairs of the shear at `(s, ⊤)` is
`closedStratumShear`. -/
private theorem prodClosedStratumPairIso_hom_comp_closedStratumPairHom_circleShear
    (hs : (circleShear N hh).idxIso (s, ⊤) = (s, ⊤)) :
    (N.prodClosedStratumPairIso circle s ⊤).hom ≫ (circleShear N hh).closedStratumPairHom hs =
      TopPair.ofSubsetMap (closedStratumShear hh s) (mapsTo_closedStratumShear hh s) ≫
        (N.prodClosedStratumPairIso circle s ⊤).hom := by
  refine TopPair.ofInclusion_hom_ext fun p ↦ ?_
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [Iso.closedStratumPairHom_fst_apply, prodClosedStratumPairIso_hom_fst_apply,
    prodClosedStratumPairIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, circleShear_apply]
  -- Both sides are `(x, h x + u)` for `p = (x, u)`, by the definition of `closedStratumShear`.
  rfl

/-- The map induced by `closedStratumShear` fixes the cross products `a × b` with classes `b` of
degree `1` of the closed stratum of the circle. -/
private theorem singularHomologyMap_closedStratumShear (n : ℕ)
    (a : ((TopPair.ofSubset (X := TopCat.of ↥(N.stratum ⁻¹' Iic s))
      (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s))).singularHomology
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) n : ModuleCat.{0} (ULift.{0} ℤ)))
    (b : ((TopPair.ofSubset (X := TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤))
      (Subtype.val ⁻¹' (circle.stratum ⁻¹' Iio ⊤))).singularHomology
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) 1 : ModuleCat.{0} (ULift.{0} ℤ))) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (closedStratumShear hh s) (mapsTo_closedStratumShear hh s))
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (n + 1)
        (TopCat.singularHomologyCrossRelPairBilinear (ULift.{0} ℤ) _ _ _ _ n 1 (n + 1) rfl a b) =
      TopCat.singularHomologyCrossRelPairBilinear (ULift.{0} ℤ) _ _ _ _ n 1 (n + 1) rfl a b := by
  set X := TopCat.of ↥(N.stratum ⁻¹' Iic s)
  set C := TopCat.of ↥(circle.stratum ⁻¹' Iic ⊤)
  set S := TopCat.of (AddCircle (1 : ℝ))
  -- The closed stratum `C` of the circle is the whole circle, with nothing below it: `ι` and `ι'`
  -- are inverse maps of pairs between `(C, ∅)` and `(S, ∅)`.
  let ι : C ⟶ S := TopCat.ofHom (ContinuousMap.subtypeVal _)
  have hι : MapsTo ι (Subtype.val ⁻¹' (circle.stratum ⁻¹' Iio ⊤)) ∅ := fun _ hx ↦ by simp at hx
  let ι' : S ⟶ C := TopCat.ofHom ⟨fun u ↦ ⟨u, by simp⟩, by fun_prop⟩
  have hι' : MapsTo ι' ∅ (Subtype.val ⁻¹' (circle.stratum ⁻¹' Iio ⊤)) := fun _ hx ↦ hx.elim
  -- The shear `σ` of `X × S`, which fixes `a × ι_* b`.
  let h₀ : X ⟶ S := TopCat.ofHom ⟨fun x ↦ h x.val, by have := hh.continuous; fun_prop⟩
  let σ : X ⊗ S ⟶ X ⊗ S := TopCat.ofHom ⟨fun p ↦ (p.1, h₀ p.1 + p.2), by fun_prop⟩
  have hσA : MapsTo σ (fst X S ⁻¹' (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s)) ∪
      snd X S ⁻¹' (∅ : Set S)) (fst X S ⁻¹' (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s)) ∪
      snd X S ⁻¹' (∅ : Set S)) := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact hp.elim
  -- The points of `X ⊗ S` are the pairs of `X × S`, so `σ` is the shear by definition.
  have key := TopCat.singularHomologyMap_shear_singularHomologyCrossRelPairBilinear X _ 1 h₀ σ
    (fun _ ↦ rfl) hσA n a (TopPair.singularHomologyMap (TopPair.ofSubsetMap ι hι)
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) 1 b)
  -- `(id × ι)_* (a × b) = a × ι_* b`.
  have hA : MapsTo (𝟙 X) (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s))
      (Subtype.val ⁻¹' (N.stratum ⁻¹' Iio s)) := fun _ hx ↦ hx
  have h1 : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) hA)
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) n a = a := by
    rw [TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  have hj := TopCat.singularHomologyCrossRelPairBilinear_naturality (𝟙 X) hA ι hι
    (rfl : n + 1 = n + 1) a b
  rw [h1] at hj
  have hJ := TopCat.mapsTo_tensorHom_preimage_union (𝟙 X) ι hA hι
  have hJ' := TopCat.mapsTo_tensorHom_preimage_union (𝟙 X) ι' hA hι'
  -- `id × ι` has the left inverse `id × ι'`, so its map on homology is injective. The `exact`
  -- below matches the identity of `X ⊗ C` with that of the pair only up to unfolding.
  have hinv : TopPair.ofSubsetMap _ hJ ≫ TopPair.ofSubsetMap _ hJ' = 𝟙 _ := by
    rw [TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (g'' := 𝟙 _) (fun _ hx ↦ hx)
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)]
    exact TopPair.ofSubsetMap_id _
  have inj : Function.Injective (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hJ)
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (n + 1)) :=
    Function.LeftInverse.injective (g := TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hJ')
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (n + 1)) fun x ↦ by
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hinv,
        TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  -- `id × ι` intertwines `closedStratumShear` and `σ`, pointwise by definition.
  have hsq : TopPair.ofSubsetMap (closedStratumShear hh s) (mapsTo_closedStratumShear hh s) ≫
      TopPair.ofSubsetMap _ hJ = TopPair.ofSubsetMap _ hJ ≫ TopPair.ofSubsetMap σ hσA :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  apply inj
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hsq,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, hj, key]

/-- **The shear of `N × S¹` fixes product orientations.** For a piecewise-linear map
`h : N → S¹` to the model circle, a stratum `s` of `N`, and orientations `z` of `s` and `w` of
the circle, the transport along the shear `PLCell.circleShear N hh`, `(n, u) ↦ (n, h n + u)`, of
the product orientation `z ⊗ w` of the stratum `(s, ⊤)` of `N × S¹` (`PLCell.orientationProd`) is
`z ⊗ w`. The map `h` need not be null-homotopic. -/
theorem orientationEquiv_circleShear_orientationProd_tmul
    (hs : (circleShear N hh).idxIso (s, ⊤) = (s, ⊤)) (z : N.orientation s)
    (w : circle.orientation ⊤) :
    (circleShear N hh).orientationEquiv hs (N.orientationProd circle s ⊤ (z ⊗ₜ w)) =
      N.orientationProd circle s ⊤ (z ⊗ₜ w) := by
  apply ((N.prod circle).orientationEquivSingularHomology (s, ⊤)).injective
  rw [Iso.orientationEquivSingularHomology_orientationEquiv _ hs rfl rfl,
    orientationEquivSingularHomology_orientationProd_tmul]
  simp only [TopPair.singularHomologyCongrDegreeIso_refl, Iso.refl_inv, Iso.refl_hom,
    ModuleCat.hom_id, LinearMap.id_apply]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
    ← TopPair.singularHomologyMap_comp,
    prodClosedStratumPairIso_hom_comp_closedStratumPairHom_circleShear,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    TopCat.singularHomologyCrossRelPairLinear_tmul]
  have key := singularHomologyMap_closedStratumShear hh s (N.dim s)
    ((TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of N)
      (preimage_mono (f := N.stratum) Iio_subset_Iic_self)).inv
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (N.dim s)).hom
      (N.orientationEquivSingularHomology s z))
    ((TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of circle)
      (preimage_mono (f := circle.stratum) Iio_subset_Iic_self)).inv
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (circle.dim ⊤)).hom
      (circle.orientationEquivSingularHomology ⊤ w))
  -- `key` is the goal, read through `prodClosedStratumPairIso`, up to unfolding: its degrees are
  -- `N.dim s + 1` and `1` where the goal has `(N.prod circle).dim (s, ⊤)` and `circle.dim ⊤`.
  exact congrArg _ key

variable {N' : PLCell.{0}} in
/-- The transport along `PLCell.circleShearProd hh e`, `(n, u) ↦ (e n, h n + u)`, of the product
orientation `z ⊗ w` of a stratum `(s, ⊤)` of `N × S¹` is the product orientation of the
transport of `z` along `e` and of `w`: the shear fixes `z ⊗ w`
(`PLCell.orientationEquiv_circleShear_orientationProd_tmul`), and `e` times the identity of the
circle transports each factor (`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`). -/
theorem orientationEquiv_circleShearProd_orientationProd_tmul (e : N ⟶ N') {s' : N'.Idx}
    (hs : e.idxIso s = s') (hs' : (circleShearProd hh e).idxIso (s, ⊤) = (s', ⊤))
    (z : N.orientation s) (w : circle.orientation ⊤) :
    (circleShearProd hh e).orientationEquiv hs' (N.orientationProd circle s ⊤ (z ⊗ₜ w)) =
      N'.orientationProd circle s' ⊤ (e.orientationEquiv hs z ⊗ₜ w) := by
  have h₁ : (circleShear N hh).idxIso (s, ⊤) = (s, ⊤) := by
    rw [circleShear_idxIso, OrderIso.refl_apply]
  have h₂ : (Iso.prod e (𝟙 circle)).idxIso (s, ⊤) = (s', ⊤) :=
    (Iso.prod_idxIso_apply_mk e (𝟙 circle) s ⊤).trans (Prod.ext hs (Subsingleton.elim _ _))
  rw [Iso.orientationEquiv_congr (circleShearProd_def hh e) hs'
      (by rw [comp_idxIso, OrderIso.trans_apply, h₁, h₂]),
    Iso.orientationEquiv_comp _ _ h₁ h₂, LinearEquiv.trans_apply,
    orientationEquiv_circleShear_orientationProd_tmul,
    Iso.orientationEquiv_prod_orientationProd_tmul e (𝟙 circle) hs (Subsingleton.elim _ _),
    Iso.orientationEquiv_id, LinearEquiv.refl_apply]


/-- **The shear `(u, v) ↦ (u + v, v)` of `S¹ × S¹` fixes product orientations.** For orientations
`w` and `w'` of the model circle, the transport along `PLCell.circleProdShear` of the product
orientation `w ⊗ w'` of the greatest stratum of `S¹ × S¹` is `w ⊗ w'`: the shear is that of the
second factor by the first (`PLCell.orientationEquiv_circleShear_orientationProd_tmul`),
conjugated by the symmetry, whose two Koszul signs cancel. -/
theorem orientationEquiv_circleProdShear_orientationProd_tmul
    (hs : circleProdShear.idxIso ((⊤, ⊤) : (circle.prod circle).Idx) = (⊤, ⊤))
    (w w' : circle.orientation ⊤) :
    circleProdShear.orientationEquiv hs (circle.orientationProd circle ⊤ ⊤ (w ⊗ₜ w')) =
      circle.orientationProd circle ⊤ ⊤ (w ⊗ₜ w') := by
  have h₁ : (circleShear circle (h := id) (OrderedTriangulation.isPLMap_id _)).idxIso
      ((⊤, ⊤) : (circle.prod circle).Idx) = (⊤, ⊤) := by
    rw [circleShear_idxIso, OrderIso.refl_apply]
  have h₂₃ : (circleShear circle (h := id) (OrderedTriangulation.isPLMap_id _) ≫
      prodComm circle circle).idxIso
      ((⊤, ⊤) : (circle.prod circle).Idx) = (⊤, ⊤) := by
    rw [comp_idxIso, OrderIso.trans_apply, h₁, prodComm_idxIso_apply_mk]
  rw [Iso.orientationEquiv_congr circleProdShear_def hs
      (by rw [comp_idxIso, OrderIso.trans_apply, prodComm_idxIso_apply_mk, h₂₃]),
    Iso.orientationEquiv_comp _ _ (prodComm_idxIso_apply_mk ⊤ ⊤) h₂₃,
    Iso.orientationEquiv_comp _ _ h₁ (prodComm_idxIso_apply_mk ⊤ ⊤), LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, orientationEquiv_prodComm_orientationProd_tmul, map_zsmul, map_zsmul,
    orientationEquiv_circleShear_orientationProd_tmul,
    orientationEquiv_prodComm_orientationProd_tmul,
    smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end PLCell

end SymplecticGeometry
