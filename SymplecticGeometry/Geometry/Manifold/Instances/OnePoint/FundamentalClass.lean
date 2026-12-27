/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph

/-!
# The inclusion of `ℂ` in the Riemann sphere and the canonical local orientations

The inclusion `ℂ → OnePoint ℂ` defines, for each `p : ℂ`, a map of pairs
`(ℂ, ℂ ∖ {p}) ⟶ (OnePoint ℂ, OnePoint ℂ ∖ {p})`. This file shows that the map it induces on `H₂`
carries Tau Ceti's canonical local orientation `TauCeti.complexHomologicalOrientation` of `ℂ` at
`p` to that of the Riemann sphere at `p`. The inclusion is a local biholomorphism
(`OnePoint.isLocalDiffeomorph_coe`) that sends no other point to `p`, so this is a case of
`IsLocalDiffeomorphAt.singularHomologyMap_ofSubsetMap_complexHomologicalOrientation`.

## Main results

* `TauCeti.singularHomologyMap_ofSubsetMap_coe_complexHomologicalOrientation`: the inclusion
  `ℂ → OnePoint ℂ` carries the canonical local orientation of `ℂ` at `p` to that of the Riemann
  sphere at `p`.
-/

public section

open OnePoint Set

namespace TauCeti

/-- **The inclusion of `ℂ` in the Riemann sphere preserves the canonical local orientations.** For
`p : ℂ`, the map of pairs `(ℂ, ℂ ∖ {p}) ⟶ (OnePoint ℂ, OnePoint ℂ ∖ {p})` defined by the inclusion
`ℂ → OnePoint ℂ` sends the canonical local orientation of `ℂ` at `p` to that of the Riemann sphere
at `p` in `H₂`. -/
theorem singularHomologyMap_ofSubsetMap_coe_complexHomologicalOrientation (p : ℂ)
    (hm : MapsTo (TopCat.ofHom (coeContinuousMap ℂ) : TopCat.of ℂ ⟶ TopCat.of (OnePoint ℂ))
      ({p}ᶜ : Set ℂ) ({(p : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hm)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (complexHomologicalOrientation ℂ p).val =
      (complexHomologicalOrientation (OnePoint ℂ) p).val := by
  have hf := isLocalDiffeomorph_coe (n := 1) p
  rw [← coe_coeContinuousMap] at hf
  exact hf.singularHomologyMap_ofSubsetMap_complexHomologicalOrientation
    (coeContinuousMap_apply p) hm

end TauCeti

end
