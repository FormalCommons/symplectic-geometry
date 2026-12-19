/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Augmentation
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Cofinal

/-!
# The comparison into Čech hypercohomology on an arbitrary space

Tau Ceti's comparison `TauCeti.Topology.cechHypercohomologyAugmentation P n`, from the degree-`n`
cohomology of the value on `⊤` of a presheaf `P` of `ℤ`-indexed cochain complexes to its Čech
hypercohomology over point-neighbourhood covers, is shown in Tau Ceti to be an isomorphism on a
compact space when the total Čech augmentation along every finite open cover is an isomorphism on
degree-`n` cohomology (`TauCeti.Topology.isIso_cechHypercohomologyAugmentation_of_finite`). This
file drops compactness: on any space, the comparison is an isomorphism when the total Čech
augmentation along every point-neighbourhood cover is an isomorphism on degree-`n` cohomology,
that is, when every such cover computes the cohomology of `⊤`; the colimit over these covers then
does too.

## Main results

* `TauCeti.Topology.homologyMap_cechTotalComplexAugmentation_comp_toCechHypercohomology_app`: for
  every `u`-small open cover `U`, the comparison is the total Čech augmentation along `U` followed
  by Tau Ceti's map `TauCeti.Topology.toCechHypercohomology` of `U`.
* `TauCeti.Topology.isIso_cechHypercohomologyAugmentation`: if, for every point-neighbourhood
  cover `W`, the total Čech augmentation of `P` along `W` is an isomorphism in degree-`n`
  cohomology, then so is `cechHypercohomologyAugmentation P n`.

The proof follows that of Tau Ceti's `isIso_cechHypercohomologyAugmentation_of_finite`, with
all point-neighbourhood covers in place of those of finite range, and with
`isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app`, in Tau Ceti's
namespace `TauCeti.CategoryTheory`, in place of its variant for a final subcategory.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite TauCeti.CategoryTheory

universe u u' v'

namespace TauCeti.Topology

variable {X : TopCat.{u}} {A : Type u'} [Category.{v'} A] [Preadditive A]
  [HasZeroObject A] [HasProducts.{u} A] [HasCoproducts.{0} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover X) A]
  (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) (n : ℤ)

/-- **The comparison into Čech hypercohomology is an isomorphism once every cover computes the
cohomology of `⊤`.** On any space `X`, if for every point-neighbourhood cover `W` the total
Čech augmentation of `P` along `W` induces an isomorphism on cohomology in degree `n`, then the
comparison `cechHypercohomologyAugmentation P n` from the degree-`n` cohomology of `P(⊤)` to the
Čech hypercohomology of `P` is an isomorphism. -/
theorem isIso_cechHypercohomologyAugmentation
    (h : ∀ W : PointOpenCover X, IsIso (HomologicalComplex.homologyMap
      (cechTotalComplexAugmentation W.opens isTerminalTop P) n)) :
    IsIso (cechHypercohomologyAugmentation P n) := by
  rw [← homologyMap_cechTotalComplexAugmentation_comp_ι P n default]
  exact isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app
    (E := PointOpenCover.toFormalCoproduct) (hE := fun _ _ h ↦ h) isTerminalTop P default
    fun W _ ↦ h W

/-- **The comparison through one cover.** For a `u`-small open cover `U` of `X`, the comparison
`cechHypercohomologyAugmentation P n` is the map induced on cohomology by the total Čech
augmentation of `P` along `U`, followed by the map `toCechHypercohomology` from the total Čech
cohomology of `U` to the Čech hypercohomology. -/
@[reassoc]
lemma homologyMap_cechTotalComplexAugmentation_comp_toCechHypercohomology_app {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) :
    HomologicalComplex.homologyMap (cechTotalComplexAugmentation U isTerminalTop P) n ≫
        (toCechHypercohomology A n U hU).app P =
      cechHypercohomologyAugmentation P n := by
  obtain ⟨W, ⟨φ⟩⟩ := PointOpenCover.exists_refinement U hU
  rw [← homologyMap_cechTotalComplexAugmentation_comp_ι P n W,
    ← cechTotalComplexAugmentation_refinement W.opens isTerminalTop P φ,
    HomologicalComplex.homologyMap_comp, Category.assoc, ← toCechHypercohomology_opens,
    homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app A n φ hU W.isOpenCover]

end TauCeti.Topology
