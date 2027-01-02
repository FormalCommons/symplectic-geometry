/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Periodization

/-!
# Periodic, locally `Lᵠ` representatives of sections in `Lᵠ` of the strip

Sections over the cylinder `ℝ × S¹` in `Lᵠ` are elements of `Lᵠ` of the strip `ℝ × [0, 1]`
(`TauCeti.StripSobolev.stripMeasure`). Local elliptic regularity needs instead a map on the plane
that is locally `Lᵠ`. This file provides one: the periodic extension of a section.

## Main results

* `TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_memLpLoc_ae_eq`: a section in `Lᵠ`
  of the strip, `q ≥ 1`, agrees almost everywhere on the strip with a strongly measurable map of
  period one in `t` that is locally `Lᵠ` on the plane.
* `TauCeti.CylinderSobolev.locallyIntegrable_of_periodic`: a strongly measurable map of period one
  in `t` that is in `Lᵠ` of the strip, `1 ≤ q < ∞`, is locally integrable on the plane.

## Proof

Tau Ceti's `TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq` gives a strongly
measurable representative of period one in `t`, and
`TauCeti.CylinderSobolev.memLpLoc_univ_of_periodic` shows that such a map, in `Lᵠ` of the strip,
is locally `Lᵠ` on the plane.
-/

public section

open MeasureTheory Set
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

/-- **Periodic, locally `Lᵠ` representatives of sections in `Lᵠ` of the strip.** A section
`η ∈ Lᵠ` of the strip, `1 ≤ q`, agrees almost everywhere on the strip with a strongly measurable
map `g` of period one in `t` that is locally `Lᵠ` on the plane. -/
theorem exists_stronglyMeasurable_periodic_memLpLoc_ae_eq {W : Type*} [NormedAddCommGroup W]
    {q : ℝ≥0} (hq : 1 ≤ q) {η : ℝ × ℝ → W} (hη : MemLp η q stripMeasure) :
    ∃ g : ℝ × ℝ → W, StronglyMeasurable g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      g =ᵐ[stripMeasure] η ∧ MemLpLoc q univ g := by
  obtain ⟨g, hgm, hgper, hgη⟩ := exists_stronglyMeasurable_periodic_ae_eq (hη.toLp η)
  have hgη' : g =ᵐ[stripMeasure] η := hgη.trans hη.coeFn_toLp
  exact ⟨g, hgm, hgper, hgη', memLpLoc_univ_of_periodic hgm hgper hq (hη.ae_eq hgη'.symm)⟩

/-- **Periodic maps in `Lᵠ` of the strip are locally integrable.** A strongly measurable map `g`
of period one in `t` that is in `Lᵠ` of the strip, `1 ≤ q < ∞`, is locally integrable on the
plane. -/
theorem locallyIntegrable_of_periodic {W : Type*} [NormedAddCommGroup W] {g : ℝ × ℝ → W}
    (hg : StronglyMeasurable g) (hper : ∀ s t, g (s, t + 1) = g (s, t)) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hqt : q ≠ ∞) (h : MemLp g q stripMeasure) : LocallyIntegrable g := by
  lift q to ℝ≥0 using hqt
  exact locallyIntegrableOn_univ.1 ((memLpLoc_univ_of_periodic hg hper (by exact_mod_cast hq)
    h).locallyIntegrableOn hq isOpen_univ.isLocallyClosed)

end TauCeti.CylinderSobolev

end
