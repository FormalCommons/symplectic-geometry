/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The inclusion of `ℂ` in the Riemann sphere and the canonical local orientations

The inclusion `ℂ → OnePoint ℂ` defines, for each `p : ℂ`, a map of pairs
`(ℂ, ℂ ∖ {p}) ⟶ (OnePoint ℂ, OnePoint ℂ ∖ {p})`. This file shows that the map it induces on `H₂`
carries Tau Ceti's canonical local orientation `TauCeti.complexHomologicalOrientation` of `ℂ` at
`p` to that of the Riemann sphere at `p`. Both are read in charts: the chart
`OpenPartialHomeomorph.refl` of `ℂ` and the affine chart `OnePoint.affineChart` of the sphere, in
which the inclusion is the identity, so that Tau Ceti's
`OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart` applies.

The proof adapts Tau Ceti's private lemma
`uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero`
(`TauCeti/Geometry/Manifold/Instances/OnePoint/FundamentalClass.lean`), which treats the point
`p = 0` inside the proof of `TauCeti.uliftIntIso_complexFundamentalClass_eq`.

## Main results

* `TauCeti.singularHomologyMap_ofSubsetMap_coe_complexHomologicalOrientation`: the inclusion
  `ℂ → OnePoint ℂ` carries the canonical local orientation of `ℂ` at `p` to that of the Riemann
  sphere at `p`.
-/

public section

open AlgebraicTopology CategoryTheory OnePoint Set

namespace TauCeti

/-- **The inclusion of `ℂ` in the Riemann sphere preserves the canonical local orientations.** For
`p : ℂ`, the map of pairs `(ℂ, ℂ ∖ {p}) ⟶ (OnePoint ℂ, OnePoint ℂ ∖ {p})` defined by the inclusion
`ℂ → OnePoint ℂ` sends the canonical local orientation of `ℂ` at `p` to that of the Riemann sphere
at `p` in `H₂`. -/
theorem singularHomologyMap_ofSubsetMap_coe_complexHomologicalOrientation (p : ℂ)
    (hm : MapsTo (TopCat.ofHom ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩ :
        TopCat.of ℂ ⟶ TopCat.of (OnePoint ℂ)) ({p}ᶜ : Set ℂ)
      ({(p : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hm)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (complexHomologicalOrientation ℂ p).val =
      (complexHomologicalOrientation (OnePoint ℂ) p).val := by
  rw [complexHomologicalOrientation_apply_of_mem_maximalAtlas (k := 1)
      (StructureGroupoid.id_mem_maximalAtlas _) (OpenPartialHomeomorph.mem_refl_source p),
    complexHomologicalOrientation_apply_of_mem_maximalAtlas (k := 1) affineChart_mem_maximalAtlas
      (by simp [affineChart_source])]
  -- In the affine chart, the inclusion `ℂ → OnePoint ℂ` is the identity.
  have h := OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
    Complex.orientation Complex.finrank_real_complex ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
    (OpenPartialHomeomorph.refl ℂ) affineChart (OpenPartialHomeomorph.mem_refl_source p)
    (by simp [affineChart_source])
    (Filter.Eventually.of_forall fun z ↦ affineChart_coe z) (fun _ h ↦ coe_injective h)
  rw [← localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
    (S := {p}) (T := {(p : OnePoint ℂ)}) (fun _ h ↦ coe_injective h) 2]
  exact h

end TauCeti

end
