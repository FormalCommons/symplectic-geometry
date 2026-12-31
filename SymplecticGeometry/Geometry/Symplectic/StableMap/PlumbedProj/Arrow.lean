/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Regluing
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Zero
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.OfHomeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.LocalInverse

/-!
# The arrow from the plumbed curve to the fibre given by a regluing

Let `c` be a chart of genus `0`, `ζ : c.BranchCoordinates b₀` Möbius coordinates at the branches
of the nodes of the curve over `b₀`, and `R : c.Regluing ζ` a regluing. For a parameter `p` of
`R.U` that is also a parameter of the plumbed curve, the regluing gives a homeomorphism
`R.plumbedHomeomorph hU hp` from the glued curve of the plumbed curve `ζ.plumbedCurve p hp` to
the glued curve of the curve over `R.base p`, which keeps the marks
(`CurveChart.Regluing.plumbedHomeomorph_mk_point`). This file shows that it is the map of glued
curves of a unique arrow `R.plumbedArrow hU hp : ζ.plumbedCurve p hp ⟶ c.fibre (R.base p)`, and
that at `p = (0, 0, x)` this arrow, after the arrow `ζ.plumbedCurveZeroIso hx hp` from the curve
over `b₀` with its auxiliary marks at `x` to the plumbed curve, is the arrow `R.iso x hx hU` of
the regluing.

The arrow comes from
`TauCeti.NodalGluing.AuxiliaryIso.existsUnique_gluedCurveHomeomorph_eq_of_eventually`, whose
hypothesis of holomorphy is checked off the flag points of the plumbed tree, near each point `y`:

* a holomorphic local inverse `g` of `ζ.plumbedProj p hp` near `y`, with values in the plumbed
  domain off the nodes that stay
  (`CurveChart.BranchCoordinates.exists_mdifferentiableAt_eventually_plumbedProj_eq`);
* then `R.glueLift p`, holomorphic into the smooth locus there (the field
  `isHolomorphicAt_glueLift`), so that `R.glueLift p ∘ g` is holomorphic
  (`SymplecticGeometry.NodalCurveFamily.IsHolomorphicAt.comp_mdifferentiableAt`) and lies over
  `R.base p` (the fields `incl_glueLift` and `proj_glue`);
* then a holomorphic map into the normalization of the curve over `R.base p` that lifts it
  (`CurveChart.exists_mdifferentiableAt_normalizationLift_eq`).

Through `CurveChart.incl_normalizationLift` and
`CurveChart.Regluing.fibreHomeomorph_plumbedHomeomorph_plumbedProj`, this last map covers the
homeomorphism near `y`. The value at `(0, 0, x)` follows since an arrow out of the curve over
`b₀` is determined by its map of glued curves, and both maps send the class of a point `z` to
the point that `c.fibreHomeomorph` sends to `R.glue (0, 0, x) z`
(`CurveChart.BranchCoordinates.gluedCurveHomeomorph_plumbedCurveZeroIso_mk` and the field
`fibreHomeomorph_iso`). No derivative in `(σ, τ)` is used: a regluing gives `glue` only
continuously in them.

## Main definitions

* `SymplecticGeometry.CurveChart.Regluing.plumbedArrow`: the arrow from the plumbed curve to the
  curve over `R.base p`.

## Main results

* `SymplecticGeometry.CurveChart.Regluing.existsUnique_gluedCurveHomeomorph_eq_plumbedHomeomorph`:
  the homeomorphism given by the regluing is the map of glued curves of a unique arrow.
* `SymplecticGeometry.CurveChart.Regluing.fibreHomeomorph_plumbedArrow_plumbedProj`: read through
  `ζ.plumbedProj p hp` and `c.fibreHomeomorph`, the arrow is `R.glue p`.
* `SymplecticGeometry.CurveChart.Regluing.plumbedCurveZeroIso_comp_plumbedArrow`: at
  `(0, 0, x)`, the arrow after `ζ.plumbedCurveZeroIso hx hp` is `R.iso x hx hU`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.NodalGluing Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

namespace Regluing

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} {ζ : c.BranchCoordinates b₀}
  (R : c.Regluing ζ) {p : ReglueParam c b₀} (hU : p ∈ R.U) (hp : p ∈ ζ.plumbingParameters)

/-- Off the flag points of the plumbed tree, the homeomorphism `R.plumbedHomeomorph hU hp` is
covered near each point by a map of the normalizations that is holomorphic there. -/
private theorem exists_mdifferentiableAt_eventually_mk_eq_plumbedHomeomorph
    {y : Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ}
    (hy : y ∉ flagPointSet (ζ.plumbedTree p hp).data) :
    ∃ φ : (Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ) → Σ i, (c.fibre (R.base p)).X i,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y ∧ ∀ᶠ y' in 𝓝 y,
        Quotient.mk _ (φ y') = R.plumbedHomeomorph hU hp (Quotient.mk _ y') := by
  obtain ⟨g, hg, hev⟩ := ζ.exists_mdifferentiableAt_eventually_plumbedProj_eq p hp hy
  obtain ⟨hgD, hgN, -⟩ := hev.self_of_nhds
  have hf : c.family.IsHolomorphicAt (R.glueLift p ∘ g) y :=
    (R.isHolomorphicAt_glueLift p hU _ hgD hgN).comp_mdifferentiableAt hg
  have hb : ∀ᶠ w in 𝓝 y, c.family.proj (c.family.incl ((R.glueLift p ∘ g) w)) = R.base p :=
    hev.mono fun w hw ↦ by
      rw [Function.comp_apply, R.incl_glueLift p hU _ hw.1 hw.2.1, R.proj_glue p hU _ hw.1]
  obtain ⟨φ, hφ, hφev⟩ := c.exists_mdifferentiableAt_normalizationLift_eq (R.base p) hb hf
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hev, hφev] with w hw hφw
  refine (c.fibreHomeomorph (R.base p)).injective (Subtype.ext ?_)
  rw [← c.incl_normalizationLift _ hφw.1, hφw.2, Function.comp_apply,
    R.incl_glueLift p hU _ hw.1 hw.2.1, ← hw.2.2,
    R.fibreHomeomorph_plumbedHomeomorph_plumbedProj hU hp hw.1]

/-- **The homeomorphism given by a regluing comes from a unique arrow.** For a parameter `p` of
the open set of the regluing `R` that is also a parameter of the plumbed curve, there is a unique
arrow from the plumbed curve `ζ.plumbedCurve p hp` to the curve over `R.base p` whose map of
glued curves is `R.plumbedHomeomorph hU hp`. -/
theorem existsUnique_gluedCurveHomeomorph_eq_plumbedHomeomorph :
    ∃! e : ζ.plumbedCurve p hp ⟶ c.fibre (R.base p),
      e.toIso.gluedCurveHomeomorph = R.plumbedHomeomorph hU hp :=
  -- The instances on the plumbed curve are those of the plumbed tree, found only up to unfolding.
  have : ∀ i, T2Space ((ζ.plumbedCurve p hp).X i) := fun _ ↦
    inferInstanceAs (T2Space (OnePoint ℂ))
  have : Finite (ζ.plumbedCurve p hp).Flag := inferInstanceAs (Finite (ζ.plumbedTree p hp).Flag)
  have : IsManifold 𝓘(ℂ) 1 (Σ i, (ζ.plumbedCurve p hp).X i) :=
    inferInstanceAs (IsManifold 𝓘(ℂ) 1 (Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ))
  AuxiliaryIso.existsUnique_gluedCurveHomeomorph_eq_of_eventually ∞ _
    (R.plumbedHomeomorph_mk_point hU hp) (flagPointSet_finite _).compl_mem_codiscrete
    fun _ hy ↦ R.exists_mdifferentiableAt_eventually_mk_eq_plumbedHomeomorph hU hp hy

/-- **The arrow from the plumbed curve to the fibre given by a regluing.** For a parameter `p` of
the open set of the regluing `R` that is also a parameter of the plumbed curve, the arrow from
the plumbed curve `ζ.plumbedCurve p hp` to the curve over `R.base p` whose map of glued curves
is `R.plumbedHomeomorph hU hp` (`gluedCurveHomeomorph_plumbedArrow`): it sends the class of each
point `z` of the plumbed domain to the point of the fibre `R.glue p z`
(`fibreHomeomorph_plumbedArrow_plumbedProj`). -/
def plumbedArrow : ζ.plumbedCurve p hp ⟶ c.fibre (R.base p) :=
  (R.existsUnique_gluedCurveHomeomorph_eq_plumbedHomeomorph hU hp).exists.choose

/-- The map of glued curves of `R.plumbedArrow hU hp` is `R.plumbedHomeomorph hU hp`. -/
@[simp]
theorem gluedCurveHomeomorph_plumbedArrow :
    (R.plumbedArrow hU hp).toIso.gluedCurveHomeomorph = R.plumbedHomeomorph hU hp :=
  (R.existsUnique_gluedCurveHomeomorph_eq_plumbedHomeomorph hU hp).exists.choose_spec

/-- **The arrow given by a regluing is the regluing.** For a point `z` of the plumbed domain,
`c.fibreHomeomorph (R.base p)` sends the image under the map of glued curves of
`R.plumbedArrow hU hp` of `ζ.plumbedProj p hp z` to `R.glue p z`. -/
theorem fibreHomeomorph_plumbedArrow_plumbedProj {z : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) :
    (c.fibreHomeomorph (R.base p)
        ((R.plumbedArrow hU hp).toIso.gluedCurveHomeomorph (ζ.plumbedProj p hp z)) : c.X) =
      R.glue p z := by
  rw [gluedCurveHomeomorph_plumbedArrow]
  exact R.fibreHomeomorph_plumbedHomeomorph_plumbedProj hU hp hz

/-- **At zero node positions and gluing parameters, the arrow given by a regluing is the arrow of
the regluing.** For a position `x` of the auxiliary marks with `(0, 0, x)` in the open set of the
regluing and a parameter of the plumbed curve, the arrow `ζ.plumbedCurveZeroIso hx hp` from the
curve over `b₀` with its auxiliary marks at `x` to the plumbed curve, followed by
`R.plumbedArrow hU hp`, is the arrow `R.iso x hx hU`. -/
theorem plumbedCurveZeroIso_comp_plumbedArrow {x : Fin r → Σ i, (c.fibre b₀).X i}
    (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions)
    (hU : ((0, 0, x) : ReglueParam c b₀) ∈ R.U)
    (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters) :
    ζ.plumbedCurveZeroIso hx hp ≫ R.plumbedArrow hU hp = R.iso x hx hU := by
  refine AuxiliaryIso.toIso_injective (Iso.gluedCurveHomeomorph_injective
    (c.isStableDomainCurve_fibre b₀).isPrestableDomain.dense_compl_flagPointSet
    (Homeomorph.ext fun w ↦ ?_))
  obtain ⟨z, rfl⟩ := Quotient.exists_rep w
  refine (c.fibreHomeomorph _).injective (Subtype.ext ?_)
  rw [AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.toIso_trans]
  -- The curve over `b₀` with moved auxiliary marks has the components of the curve over `b₀`,
  -- with its charted space instance only up to unfolding, so `rw` cannot match these lemmas.
  erw [Iso.gluedCurveHomeomorph_mk, Iso.trans_apply,
    ← Iso.gluedCurveHomeomorph_mk (R.plumbedArrow hU hp).toIso,
    ← Iso.gluedCurveHomeomorph_mk (ζ.plumbedCurveZeroIso hx hp).toIso,
    ζ.gluedCurveHomeomorph_plumbedCurveZeroIso_mk hx hp]
  rw [R.fibreHomeomorph_plumbedArrow_plumbedProj hU hp (by simp)]
  exact (R.fibreHomeomorph_iso x hx hU z).symm.trans
    (congrArg (fun w ↦ (c.fibreHomeomorph _ w : c.X)) (Iso.gluedCurveHomeomorph_mk _ z).symm)

end Regluing

end CurveChart

end SymplecticGeometry

end
