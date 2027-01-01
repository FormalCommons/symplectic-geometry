/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.EndReadBack

/-!
# The anchored seminorms of the bubble necks and unsmoothed bubble nodes of the glued domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`. The side map
`g.neckSide hr ρ₀ e` reads the glued domain in the coordinates `(s, t)` of the side of `e`, where
the centred coordinate of `e` is `w = ρ₀ e^{-s - 2π i t}` (`Gluing/NeckCoord.lean`), and
`Gluing/NeckReadBack.lean`, `Gluing/EndReadBack.lean` read sections and one-forms there. This file
measures these read-backs with the anchored seminorms of
`Analysis/Sobolev/Cylinder/AnchoredNorm.lean`, for an exponent `r` with `1 ≤ r` and a weight rate
`δ` (in the applications `2 < r < ∞` and `δ = 1 - 2 / r`, independent of the admissible weight of
the main ends).

A section of the glued domain takes values in `E`, and a one-form has values in `E`. Their values
are read in a frame `Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E` on the glued domain: a
section `ξ` is read as the `F`-valued function `z ↦ (Ψ z)⁻¹ (ξ z)`, and a one-form likewise. In
the applications `Ψ` is a trivialization of `TM` near the value of the map at the node, composed
with the map, which is not constant on the neck; so it is a frame along the neck and not a frame
at one point, and the same frame serves both sides of the node.

The side map is defined for every real `s`, so the read-backs cover much more than the piece they
measure, including points where a section need not be differentiable. So, as `x.sobolevDomain`
and `Gluing/CylinderNeckSeminorm.lean` do, a section is measured by a representative: an element
of the space of the anchored seminorm that agrees almost everywhere on the piece with the framed
read-back. The seminorm of a representative depends only on the section, as the lemmas below
show: two continuous maps that agree almost everywhere on the piece agree on all of it, and so do
their derivatives almost everywhere (`SymplecticGeometry.anchoredNeckENorm_congr_ae`,
`SymplecticGeometry.anchoredNodeENorm_congr_ae`).

* For a node with `g.nodeParam e.1 ≠ 0`, the neck is `s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`.
  A section is measured by the anchored neck seminorm `SymplecticGeometry.anchoredNeckSeminorm` of
  an element of `SymplecticGeometry.anchoredNeckSpace` that agrees almost everywhere on the neck
  with its framed read-back; for `0 < L` it depends only on the section
  (`GluingParam.anchoredNeckSeminorm_eq_of_neckFrameSection`). A one-form contributes the weighted
  neck seminorm `SymplecticGeometry.neckFormSeminorm` of its framed read-back
  (`GluingParam.bubbleNeckFormSeminorm`). Read from the other side, the neck is the same, with
  `(s, t)` replaced by `(L - s, -t - θ / 2π)` for the argument `θ` of the gluing parameter
  (`GluingParam.neckSide_eq_neckSide_rev`); these seminorms are stated from one side.
* For a node with `g.nodeParam e.1 = 0`, each side is an end `s ∈ [0, ∞)`. A section is measured
  by the anchored node seminorm `SymplecticGeometry.anchoredNodeSeminorm` of a triple of
  `SymplecticGeometry.anchoredNodeSpace` whose anchor is the framed value at the node point
  `GluingParam.endNode`, counted once, and whose two maps agree almost everywhere on the end with
  the framed read-backs to the ends of `e` and of its reverse `(e.1, !e.2)`. It depends only on
  the section (`GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection`), and, at a node that is
  not a break, not on the choice of the branch
  (`GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection_rev`). A one-form contributes the sum
  of the weighted end seminorms `SymplecticGeometry.endFormSeminorm` of its framed read-backs on
  the two ends (`GluingParam.bubbleNodeFormSeminorm`), which is the same for both branches
  (`GluingParam.bubbleNodeFormSeminorm_rev`).

The weighted norms of one-forms integrate over the piece only, so they are taken of the framed
read-back itself, on the one-forms where they are finite.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckFrameSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckFrameForm`: the read-backs of a
  section and of a one-form to the side of `e`, read in the frame `Ψ`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNeckFormSeminorm`: the seminorm
  of a bubble neck on one-forms.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNodeFormSeminorm`: the seminorm
  of an unsmoothed bubble node on one-forms.

## Main results

* `GluingParam.anchoredNeckSeminorm_eq_of_neckFrameSection`: the anchored neck seminorm of a
  representative of a section on a bubble neck depends only on the section.
* `GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection`,
  `GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection_rev`: the anchored node seminorm of a
  representative of a section at an unsmoothed bubble node depends only on the section, and not
  on the branch.
* `GluingParam.bubbleNodeFormSpace_rev`, `GluingParam.bubbleNodeFormSeminorm_rev`: the space and
  the seminorm of one-forms at an unsmoothed bubble node do not depend on the branch.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.6: the exponential weights and the
  anchors on the necks and at the nodes of the glued domain.
-/

public noncomputable section

open MeasureTheory Set TauCeti NodalGluing
open scoped ENNReal Manifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E)

/-! ### The framed read-backs -/

/-- **The framed read-back of a section to the side of a node**: the read-back
`GluingParam.neckSection` of the `F`-valued function `z ↦ (Ψ z)⁻¹ (ξ z)`, linear in `ξ`. -/
def neckFrameSection (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (GluedCurve (g.glueDomain hr).data → E) →ₗ[ℝ] (ℝ × ℝ → F) :=
  g.neckSection hr ρ₀ e ∘ₗ LinearMap.piMap fun z ↦ (Ψ z).symm.toLinearEquiv.toLinearMap

@[simp]
theorem neckFrameSection_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : GluedCurve (g.glueDomain hr).data → E) (st : ℝ × ℝ) :
    g.neckFrameSection hr Ψ ρ₀ e ξ st =
      (Ψ (g.neckSide hr ρ₀ e st.1 st.2)).symm (ξ (g.neckSide hr ρ₀ e st.1 st.2)) := by
  simp [neckFrameSection]

/-- **The framed read-back of a one-form to the side of a node**: the read-back
`GluingParam.neckForm` of `η` in the coordinates `(s, t)`, followed at `(s, t)` by `(Ψ z)⁻¹`, `z`
being the image of `(s, t)` under the side map. It is linear in `η`. -/
def neckFrameForm (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E) →ₗ[ℝ]
      (ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) where
  toFun η st :=
    ((Ψ (g.neckSide hr ρ₀ e st.1 st.2)).symm : E →L[ℝ] F).comp (g.neckForm hr ρ₀ e η st)
  map_add' η θ := by
    funext st
    rw [neckForm_add, Pi.add_apply, ContinuousLinearMap.comp_add, Pi.add_apply]
  map_smul' c η := by
    funext st
    rw [neckForm_const_smul, Pi.smul_apply, ContinuousLinearMap.comp_smul, RingHom.id_apply,
      Pi.smul_apply]

@[simp]
theorem neckFrameForm_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E))
    (st a : ℝ × ℝ) :
    g.neckFrameForm hr Ψ ρ₀ e η st a =
      (Ψ (g.neckSide hr ρ₀ e st.1 st.2)).symm (g.neckForm hr ρ₀ e η st a) :=
  (rfl)

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-! ### The neck of a smoothed bubble node -/

/-- **The anchored seminorm of a bubble neck depends only on the section**: for a node whose neck
has positive length `L = g.neckLength ρ₀ e.1`, two elements `ζ`, `ζ'` of the space
`SymplecticGeometry.anchoredNeckSpace F r δ L` that both agree almost everywhere on the neck with
the framed read-back of a section `ξ` to the side of `e` have the same anchored neck seminorm. -/
theorem anchoredNeckSeminorm_eq_of_neckFrameSection {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (hL : 0 < g.neckLength ρ₀ e.1) {ξ : GluedCurve (g.glueDomain hr).data → E}
    {ζ ζ' : anchoredNeckSpace F r δ (g.neckLength ρ₀ e.1)}
    (hζ : (ζ : ℝ × ℝ → F) =ᵐ[neckMeasure (g.neckLength ρ₀ e.1)] g.neckFrameSection hr Ψ ρ₀ e ξ)
    (hζ' : (ζ' : ℝ × ℝ → F) =ᵐ[neckMeasure (g.neckLength ρ₀ e.1)]
      g.neckFrameSection hr Ψ ρ₀ e ξ) :
    anchoredNeckSeminorm r δ (g.neckLength ρ₀ e.1) ζ =
      anchoredNeckSeminorm r δ (g.neckLength ρ₀ e.1) ζ' := by
  rw [anchoredNeckSeminorm_apply, anchoredNeckSeminorm_apply,
    anchoredNeckENorm_congr_ae hL (mem_anchoredNeckSpace_iff.mp ζ.property).1.continuous
      (mem_anchoredNeckSpace_iff.mp ζ'.property).1.continuous (hζ.trans hζ'.symm)]

variable (r) in
/-- The one-forms whose framed read-back to the side of `e` has finite weighted norm on the neck
of length `L = g.neckLength ρ₀ e.1`. -/
def bubbleNeckFormSpace (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Submodule ℝ (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E) :=
  (neckFormSpace F r δ (g.neckLength ρ₀ e.1)).comap (g.neckFrameForm hr Ψ ρ₀ e)

theorem mem_bubbleNeckFormSpace_iff {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    {η : (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E)} :
    η ∈ g.bubbleNeckFormSpace hr Ψ r δ ρ₀ e ↔
      neckFormENorm r δ (g.neckLength ρ₀ e.1) (g.neckFrameForm hr Ψ ρ₀ e η) ≠ ∞ := by
  rw [bubbleNeckFormSpace, Submodule.mem_comap, mem_neckFormSpace_iff]

variable (r) in
/-- **The seminorm of a bubble neck on one-forms**: for a node with `g.nodeParam e.1 ≠ 0`, the
weighted neck seminorm `SymplecticGeometry.neckFormSeminorm r δ L`, with
`L = log (ρ₀² / ‖g.nodeParam e.1‖)`, of the read-back of a one-form to the side of `e`, read in the
frame `Ψ`: the `Lʳ` norm of its value on `∂_s`, weighted by `e^{δ min (s, L - s)}`. -/
def bubbleNeckFormSeminorm (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Seminorm ℝ (g.bubbleNeckFormSpace hr Ψ r δ ρ₀ e) :=
  (neckFormSeminorm r δ (g.neckLength ρ₀ e.1)).comp
    ((g.neckFrameForm hr Ψ ρ₀ e).submoduleComap _)

/-- The framed read-back of a one-form of `g.bubbleNeckFormSpace` lies in the space of the
weighted neck seminorm. -/
theorem neckFrameForm_mem_neckFormSpace {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNeckFormSpace hr Ψ r δ ρ₀ e) :
    g.neckFrameForm hr Ψ ρ₀ e η ∈ neckFormSpace F r δ (g.neckLength ρ₀ e.1) :=
  η.property

/-- The seminorm of a bubble neck on one-forms is the weighted neck seminorm of the framed
read-back. -/
theorem bubbleNeckFormSeminorm_apply {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNeckFormSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNeckFormSeminorm hr Ψ r δ ρ₀ e η =
      neckFormSeminorm r δ (g.neckLength ρ₀ e.1)
        ⟨g.neckFrameForm hr Ψ ρ₀ e η, g.neckFrameForm_mem_neckFormSpace hr Ψ η⟩ :=
  (rfl)

theorem bubbleNeckFormSeminorm_apply_eq_toReal {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNeckFormSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNeckFormSeminorm hr Ψ r δ ρ₀ e η =
      (neckFormENorm r δ (g.neckLength ρ₀ e.1) (g.neckFrameForm hr Ψ ρ₀ e η)).toReal := by
  rw [bubbleNeckFormSeminorm_apply, neckFormSeminorm_apply]

/-! ### An unsmoothed bubble node -/

/-- **The anchored seminorm of an unsmoothed bubble node depends only on the section**: two
triples `ζ`, `ζ'` of `SymplecticGeometry.anchoredNodeSpace F r δ` whose anchors are both the
framed value `(Ψ z₀)⁻¹ (ξ z₀)` of a section `ξ` at the node point `z₀ = g.endNode hr e`, and whose
two maps both agree almost everywhere on the end with the framed read-backs of `ξ` to the ends of
`e` and of its reverse `(e.1, !e.2)`, have the same anchored node seminorm. -/
theorem anchoredNodeSeminorm_eq_of_neckFrameSection {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    {ξ : GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : anchoredNodeSpace F r δ}
    (hζ₀ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1 = (Ψ (g.endNode hr e)).symm (ξ (g.endNode hr e)))
    (hζ₁ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ e ξ)
    (hζ₂ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ)
    (hζ'₀ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1 =
      (Ψ (g.endNode hr e)).symm (ξ (g.endNode hr e)))
    (hζ'₁ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ e ξ)
    (hζ'₂ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ) :
    anchoredNodeSeminorm r δ ζ = anchoredNodeSeminorm r δ ζ' := by
  have hζ := mem_anchoredNodeSpace_iff.mp ζ.property
  have hζ' := mem_anchoredNodeSpace_iff.mp ζ'.property
  rw [anchoredNodeSeminorm_apply, anchoredNodeSeminorm_apply, hζ₀, hζ'₀,
    anchoredNodeENorm_congr_ae _ hζ.1.continuous hζ'.1.continuous hζ.2.1.continuous
      hζ'.2.1.continuous (hζ₁.trans hζ'₁.symm) (hζ₂.trans hζ'₂.symm)]

/-- **The anchored seminorm of an unsmoothed bubble node does not depend on the branch**: at a
node `e.1` that is not a break, with `g.nodeParam e.1 = 0`, let `ζ` be a triple of
`SymplecticGeometry.anchoredNodeSpace F r δ` that measures a section `ξ` from the branch `e`, as
in `GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection`, and `ζ'` one that measures it from
the branch `(e.1, !e.2)`: its anchor is the framed value at `g.endNode hr (e.1, !e.2)`, and its
two maps agree almost everywhere on the end with the framed read-backs to the ends of
`(e.1, !e.2)` and of `e`. Then `ζ` and `ζ'` have the same anchored node seminorm, since the two
branches give the same node point (`GluingParam.endNode_rev`) and the node norm is symmetric in
its two ends. -/
theorem anchoredNodeSeminorm_eq_of_neckFrameSection_rev {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hf : g.nodeParam e.1 = 0)
    {ξ : GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : anchoredNodeSpace F r δ}
    (hζ₀ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1 = (Ψ (g.endNode hr e)).symm (ξ (g.endNode hr e)))
    (hζ₁ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ e ξ)
    (hζ₂ : (ζ : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ)
    (hζ'₀ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1 =
      (Ψ (g.endNode hr (e.1, !e.2))).symm (ξ (g.endNode hr (e.1, !e.2))))
    (hζ'₁ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ)
    (hζ'₂ : (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2 =ᵐ[cylinderEndMeasure]
      g.neckFrameSection hr Ψ ρ₀ e ξ) :
    anchoredNodeSeminorm r δ ζ = anchoredNodeSeminorm r δ ζ' := by
  have hζ := mem_anchoredNodeSpace_iff.mp ζ.property
  have hζ' := mem_anchoredNodeSpace_iff.mp ζ'.property
  rw [anchoredNodeSeminorm_apply, anchoredNodeSeminorm_apply, hζ₀, hζ'₀, g.endNode_rev hr he hf,
    anchoredNodeENorm_comm _ (ζ' : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1,
    anchoredNodeENorm_congr_ae _ hζ.1.continuous hζ'.2.1.continuous hζ.2.1.continuous
      hζ'.1.continuous (hζ₁.trans hζ'₂.symm) (hζ₂.trans hζ'₁.symm)]

variable (r) in
/-- The one-forms whose framed read-backs to the ends of `e` and of its reverse both have finite
weighted end norm. -/
def bubbleNodeFormSpace (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Submodule ℝ (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E) :=
  (endFormSpace F r δ).comap (g.neckFrameForm hr Ψ ρ₀ e) ⊓
    (endFormSpace F r δ).comap (g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2))

theorem mem_bubbleNodeFormSpace_iff {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    {η : (∀ (_ : (g.glueDomain hr).V) (z : OnePoint ℂ), TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E)} :
    η ∈ g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e ↔
      endFormENorm r δ (g.neckFrameForm hr Ψ ρ₀ e η) ≠ ∞ ∧
        endFormENorm r δ (g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2) η) ≠ ∞ := by
  rw [bubbleNodeFormSpace, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
    mem_endFormSpace_iff, mem_endFormSpace_iff]

/-- The space of one-forms of an unsmoothed bubble node is the same for the branch `e` and for
its reverse `(e.1, !e.2)`. -/
theorem bubbleNodeFormSpace_rev (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    g.bubbleNodeFormSpace hr Ψ r δ ρ₀ (e.1, !e.2) = g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e := by
  simp only [bubbleNodeFormSpace, Bool.not_not, Prod.mk.eta]
  exact inf_comm _ _

/-- The framed read-back to the end of `e` of a one-form of `g.bubbleNodeFormSpace` has finite
weighted end norm. -/
theorem neckFrameForm_mem_endFormSpace {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :
    g.neckFrameForm hr Ψ ρ₀ e η ∈ endFormSpace F r δ :=
  (Submodule.mem_inf.mp η.property).1

/-- The framed read-back to the end of the reverse of `e` of a one-form of
`g.bubbleNodeFormSpace` has finite weighted end norm. -/
theorem neckFrameForm_rev_mem_endFormSpace {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :
    g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2) η ∈ endFormSpace F r δ :=
  (Submodule.mem_inf.mp η.property).2

variable (r) in
/-- **The seminorm of an unsmoothed bubble node on one-forms**: for a node with
`g.nodeParam e.1 = 0`, the sum over the ends of `e` and of its reverse of the weighted end
seminorms `SymplecticGeometry.endFormSeminorm r δ` of the framed read-backs of a one-form: on each
end, the `Lʳ` norm of its value on `∂_s`, weighted by `e^{δ s}`. -/
def bubbleNodeFormSeminorm (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Seminorm ℝ (g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :=
  (endFormSeminorm r δ).comp ((g.neckFrameForm hr Ψ ρ₀ e).submoduleComap _ ∘ₗ
      Submodule.inclusion inf_le_left) +
    (endFormSeminorm r δ).comp ((g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2)).submoduleComap _ ∘ₗ
      Submodule.inclusion inf_le_right)

/-- The seminorm of an unsmoothed bubble node on one-forms is the sum of the weighted end
seminorms of the framed read-backs to the two ends. -/
theorem bubbleNodeFormSeminorm_apply {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNodeFormSeminorm hr Ψ r δ ρ₀ e η =
      endFormSeminorm r δ ⟨g.neckFrameForm hr Ψ ρ₀ e η, g.neckFrameForm_mem_endFormSpace hr Ψ η⟩ +
        endFormSeminorm r δ
          ⟨g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2) η, g.neckFrameForm_rev_mem_endFormSpace hr Ψ η⟩ :=
  (rfl)

theorem bubbleNodeFormSeminorm_apply_eq_toReal {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNodeFormSeminorm hr Ψ r δ ρ₀ e η =
      (endFormENorm r δ (g.neckFrameForm hr Ψ ρ₀ e η)).toReal +
        (endFormENorm r δ (g.neckFrameForm hr Ψ ρ₀ (e.1, !e.2) η)).toReal := by
  rw [bubbleNodeFormSeminorm_apply, endFormSeminorm_apply, endFormSeminorm_apply]

/-- **The seminorm of an unsmoothed bubble node on one-forms does not depend on the branch**: a
one-form of the space of `e` lies in that of `(e.1, !e.2)` (`GluingParam.bubbleNodeFormSpace_rev`),
and its seminorms for the two branches agree, the sum over the two ends being symmetric. -/
theorem bubbleNodeFormSeminorm_rev {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (η : g.bubbleNodeFormSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNodeFormSeminorm hr Ψ r δ ρ₀ (e.1, !e.2)
        ⟨η, (g.bubbleNodeFormSpace_rev hr Ψ δ ρ₀ e).ge η.property⟩ =
      g.bubbleNodeFormSeminorm hr Ψ r δ ρ₀ e η := by
  rw [bubbleNodeFormSeminorm_apply_eq_toReal, bubbleNodeFormSeminorm_apply_eq_toReal]
  simp only [Bool.not_not, Prod.mk.eta]
  exact add_comm _ _

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
