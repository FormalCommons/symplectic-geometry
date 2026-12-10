/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Sheets
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Sign
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real

/-!
# The cross product of local orientations with the real line, read on the sheets

Let `F` be a real normed space of dimension `m + 1`, `z` a local orientation of `F` at the
origin, and `ι` the local orientation of `ℝ` selected by its standard orientation. This file reads
the cross product `z × ι` (`TauCeti.LocalOrientation.cross`) through the connecting morphism of
`(F × ℝ, (F × ℝ) ∖ {0})` followed by the map to the homology of `(F × ℝ) ∖ {0}` relative to
`(F ∖ {0}) × ℝ`. For `t ≠ 0` let `jₜ` be the sheet `x ↦ (x, t)`
(`SymplecticGeometry.prodSheetPairMap`). Then `z × ι` goes to `(-1) ^ (m + 1) • (j₋₁ z - j₁ z)`
(`TauCeti.LocalOrientation.singularHomologyπ_singularHomologyδ_cross`).

The ordered product `TauCeti.LocalOrientation.prod z ι` goes to `j₋₁ z - j₁ z` under the same map
(`TauCeti.LocalOrientation.singularHomologyπ_singularHomologyδ_prod`, in
`Orientation/Sheets.lean`), and `z × ι` is `(-1) ^ (m + 1)` times it: this is the case `n = 0` of
`TauCeti.LocalOrientation.coe_cross_eq_neg_one_pow_smul` (in `Orientation/Cross/Sign.lean`), which
comes from Tau Ceti's
`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`.

The file also computes the boundary of the local orientation of `ℝ`: it is `[-1] - [1]` in
`H₀(ℝ ∖ {0})` (`TauCeti.singularHomologyδ_localOrientation_real`).

## Implementation notes

The boundary of the local orientation of `ℝ` is read off a path crossing the origin upwards: Tau
Ceti's `TauCeti.cubeRelClass_pathPairHom_singularHomologyComplSingletonIsoOfOrientation_hom`, in
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Orientation/Real.lean`, shows that the oriented
isomorphism sends its class to `-1`, and
`TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ` gives its boundary.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_singularHomologyδ_real` and
  `TauCeti.singularHomologyδ_localOrientation_real`: the boundary of the local orientation of `ℝ`.
* `TauCeti.LocalOrientation.singularHomologyπ_singularHomologyδ_cross`: the cross product read on
  the sheets.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2 (the homology of spheres), Section 3.3 (local orientations) and Section 3.B (the
  cross product).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Section 9.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicTopology Metric
  Module Set

universe v u

namespace TauCeti

section Real

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **The boundary of the local homology generator of the line.** The inverse of the oriented local
homology isomorphism `H₁(ℝ, ℝ ∖ {0}; R) ≅ R` of the identity chart, for the standard orientation
of `ℝ`, followed by the connecting morphism of `(ℝ, ℝ ∖ {0})`, is `[-1] - [1]`, the difference of
the classes of the points `-1` and `1` of `ℝ ∖ {0}`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_inv_singularHomologyδ_real :
    (singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl ℝ) (x := 0)
        (OpenPartialHomeomorph.mem_refl_source _) (Basis.singleton (Fin 1) ℝ).orientation
        (finrank_self ℝ)).inv ≫
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℝ))).singularHomologyδ R 1 0 =
    singularHomology₀Section R (X := TopCat.of ({0}ᶜ : Set ℝ)) ⟨-1, by norm_num⟩ -
      singularHomology₀Section R (X := TopCat.of ({0}ᶜ : Set ℝ)) ⟨1, by norm_num⟩ := by
  -- The straight path from `-1` to `1` crosses the origin upwards. Tau Ceti computes the image of
  -- its class under the oriented isomorphism, and the boundary of that class.
  let γ : C(unitInterval, ℝ) := ⟨fun t ↦ 2 * (t : ℝ) - 1, by fun_prop⟩
  have h₀ : γ 0 < 0 := by norm_num [γ]
  have h₁ : 0 < γ 1 := by norm_num [γ]
  set e := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl ℝ)
    (x := 0) (OpenPartialHomeomorph.mem_refl_source _) (Basis.singleton (Fin 1) ℝ).orientation
    (finrank_self ℝ)
  have hinv : e.inv = -(cubeRelClass R ≫ TopPair.singularHomologyMap
      (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) γ (Set.mem_compl_singleton_iff.2 h₀.ne)
        (Set.mem_compl_singleton_iff.2 h₁.ne')) R 1) := by
    rw [← cancel_mono e.hom, Iso.inv_hom_id, Preadditive.neg_comp, Category.assoc,
      cubeRelClass_pathPairHom_singularHomologyComplSingletonIsoOfOrientation_hom R γ h₀ h₁,
      neg_neg]
  rw [hinv, Preadditive.neg_comp, Category.assoc]
  rw [cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ]
  have hγ₀ : (⟨γ 0, Set.mem_compl_singleton_iff.2 h₀.ne⟩ : ({0}ᶜ : Set ℝ)) = ⟨-1, by norm_num⟩ :=
    Subtype.ext (by norm_num [γ])
  have hγ₁ : (⟨γ 1, Set.mem_compl_singleton_iff.2 h₁.ne'⟩ : ({0}ᶜ : Set ℝ)) = ⟨1, by norm_num⟩ :=
    Subtype.ext (by norm_num [γ])
  rw [hγ₀, hγ₁]
  exact neg_sub _ _

/-- **The boundary of the local orientation of the line.** The connecting morphism of
`(ℝ, ℝ ∖ {0})` sends the local orientation of `ℝ` selected by its standard orientation to the class
`[-1] - [1]` in `H₀(ℝ ∖ {0}; ℤ)`. -/
theorem singularHomologyδ_localOrientation_real :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℝ))).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 0 rfl
      ((Basis.singleton (Fin 1) ℝ).orientation.localOrientation (finrank_self ℝ)).val =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of ({0}ᶜ : Set ℝ))
        ⟨-1, by norm_num⟩ 1 -
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of ({0}ᶜ : Set ℝ))
        ⟨1, by norm_num⟩ 1 := by
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  exact ConcreteCategory.congr_hom
    (singularHomologyComplSingletonIsoOfOrientation_inv_singularHomologyδ_real
      (ModuleCat.of ℤ (ULift.{0} ℤ))) 1

end Real

open SymplecticGeometry

section Prod

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The cross product of a local orientation with that of the line, read on the sheets.** Let
`F` be a real normed space of dimension `m + 1`, `z` a local orientation of `F` at `0`, and `ι`
the local orientation of `ℝ` selected by its standard orientation. The connecting morphism of
`(F × ℝ, (F × ℝ) ∖ {0})`, followed by the map
`Hₘ₊₁((F × ℝ) ∖ {0}) ⟶ Hₘ₊₁((F × ℝ) ∖ {0}, (F ∖ {0}) × ℝ)`, sends the cross product `z × ι` to
`(-1) ^ (m + 1) • (j₋₁ z - j₁ z)`, where `jₜ` is the sheet `x ↦ (x, t)`
(`SymplecticGeometry.prodSheetPairMap`). -/
theorem LocalOrientation.singularHomologyπ_singularHomologyδ_cross {m : ℕ}
    (hF : finrank ℝ F = m + 1) (z : LocalOrientation F 0 (m + 1)) :
    (TopPair.ofSubset (X := TopCat.of ({0}ᶜ : Set (F × ℝ)))
        {x | (x : F × ℝ).1 ≠ 0}).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1)
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (F × ℝ)))).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 2) (m + 1) rfl
        (LocalOrientation.cross (n := 0) (d := m + 1) hF (finrank_self ℝ) rfl z
          ((Basis.singleton (Fin 1) ℝ).orientation.localOrientation (finrank_self ℝ))).val) =
    ((-1 : ℤ) ^ (m + 1)) •
      (TopPair.singularHomologyMap (prodSheetPairMap (F := F) (neg_ne_zero.2 one_ne_zero))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) z.val -
        TopPair.singularHomologyMap (prodSheetPairMap (F := F) one_ne_zero)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) z.val) := by
  rw [LocalOrientation.coe_cross_eq_neg_one_pow_smul, map_zsmul]
  erw [map_zsmul, LocalOrientation.singularHomologyπ_singularHomologyδ_prod]
  rw [zero_add, mul_one]

end Prod

end TauCeti
