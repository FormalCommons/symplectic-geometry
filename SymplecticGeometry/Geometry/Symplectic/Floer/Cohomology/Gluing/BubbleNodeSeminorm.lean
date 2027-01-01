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

* For a node with `g.nodeParam e.1 ≠ 0`, the neck is `s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`.
  A section contributes the anchored neck seminorm `SymplecticGeometry.anchoredNeckSeminorm` of
  its framed read-back (`GluingParam.bubbleNeckSeminorm`), and a one-form the weighted neck
  seminorm `SymplecticGeometry.neckFormSeminorm` of its framed read-back
  (`GluingParam.bubbleNeckFormSeminorm`). Read from the other side, the neck is the same, with
  `(s, t)` replaced by `(L - s, -t - θ / 2π)` for the argument `θ` of the gluing parameter
  (`GluingParam.neckSide_eq_neckSide_rev`); these seminorms are defined from one side.
* For a node with `g.nodeParam e.1 = 0`, each side is an end `s ∈ [0, ∞)`. A section contributes
  the anchored node seminorm `SymplecticGeometry.anchoredNodeSeminorm` of the framed read-backs on
  the ends of `e` and of its reverse `(e.1, !e.2)`, with the framed value at the node point
  `GluingParam.endNode` as the shared anchor, counted once (`GluingParam.bubbleNodeSeminorm`). A
  one-form contributes the sum of the weighted end seminorms
  `SymplecticGeometry.endFormSeminorm` of its framed read-backs on the two ends
  (`GluingParam.bubbleNodeFormSeminorm`).

Each seminorm is defined, for every branch, on the sections or one-forms whose framed read-backs
lie in the space where the seminorm of `AnchoredNorm.lean` is finite, as the composite of that
seminorm with the framed read-back; its `_apply` lemma unfolds it to that seminorm, and its
`_apply_eq_toReal` lemma to the `ℝ≥0∞`-valued norm.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckFrameSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckFrameForm`: the read-backs of a
  section and of a one-form to the side of `e`, read in the frame `Ψ`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNeckSeminorm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNeckFormSeminorm`: the seminorms
  of a bubble neck, on sections and on one-forms.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNodeSeminorm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNodeFormSeminorm`: the seminorms
  of an unsmoothed bubble node, on sections and on one-forms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.6: the exponential weights and the
  anchors on the necks and at the nodes of the glued domain.
-/

public noncomputable section

open Set TauCeti NodalGluing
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

variable (r) in
/-- The sections whose framed read-back to the side of `e` lies in the space
`SymplecticGeometry.anchoredNeckSpace` of the neck of length `L = g.neckLength ρ₀ e.1`: it is
differentiable and its anchored neck norm is finite. -/
def bubbleNeckSpace (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Submodule ℝ (GluedCurve (g.glueDomain hr).data → E) :=
  (anchoredNeckSpace F r δ (g.neckLength ρ₀ e.1)).comap (g.neckFrameSection hr Ψ ρ₀ e)

theorem mem_bubbleNeckSpace_iff {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    {ξ : GluedCurve (g.glueDomain hr).data → E} :
    ξ ∈ g.bubbleNeckSpace hr Ψ r δ ρ₀ e ↔ Differentiable ℝ (g.neckFrameSection hr Ψ ρ₀ e ξ) ∧
      anchoredNeckENorm r δ (g.neckLength ρ₀ e.1) (g.neckFrameSection hr Ψ ρ₀ e ξ) ≠ ∞ := by
  rw [bubbleNeckSpace, Submodule.mem_comap, mem_anchoredNeckSpace_iff]

variable (r) in
/-- **The seminorm of a bubble neck on sections**: for a node with `g.nodeParam e.1 ≠ 0`, the
anchored neck seminorm `SymplecticGeometry.anchoredNeckSeminorm r δ L`, with
`L = log (ρ₀² / ‖g.nodeParam e.1‖)`, of the read-back of a section to the side of `e`, read in the
frame `Ψ`: the norm of its mean `m` over the middle circle plus the `Lʳ` norms of its difference
with `m` and of its two partial derivatives, weighted by `e^{δ min (s, L - s)}`. -/
def bubbleNeckSeminorm (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Seminorm ℝ (g.bubbleNeckSpace hr Ψ r δ ρ₀ e) :=
  (anchoredNeckSeminorm r δ (g.neckLength ρ₀ e.1)).comp
    ((g.neckFrameSection hr Ψ ρ₀ e).submoduleComap _)

/-- The framed read-back of a section of `g.bubbleNeckSpace` lies in the space of the anchored
neck seminorm. -/
theorem neckFrameSection_mem_anchoredNeckSpace {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNeckSpace hr Ψ r δ ρ₀ e) :
    g.neckFrameSection hr Ψ ρ₀ e ξ ∈ anchoredNeckSpace F r δ (g.neckLength ρ₀ e.1) :=
  ξ.property

/-- The seminorm of a bubble neck is the anchored neck seminorm of the framed read-back. -/
theorem bubbleNeckSeminorm_apply {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNeckSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNeckSeminorm hr Ψ r δ ρ₀ e ξ =
      anchoredNeckSeminorm r δ (g.neckLength ρ₀ e.1) 
        ⟨g.neckFrameSection hr Ψ ρ₀ e ξ, g.neckFrameSection_mem_anchoredNeckSpace hr Ψ ξ⟩ :=
  (rfl)

theorem bubbleNeckSeminorm_apply_eq_toReal {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNeckSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNeckSeminorm hr Ψ r δ ρ₀ e ξ =
      (anchoredNeckENorm r δ (g.neckLength ρ₀ e.1) (g.neckFrameSection hr Ψ ρ₀ e ξ)).toReal := by
  rw [bubbleNeckSeminorm_apply, anchoredNeckSeminorm_apply]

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

/-- **The framed read-back of a section at a node**: the triple of the framed value
`(Ψ z₀)⁻¹ (ξ z₀)` at the node point `z₀ = g.endNode hr e` and of the framed read-backs to the ends
of `e` and of its reverse `(e.1, !e.2)`, linear in `ξ`. -/
def nodeFrameSection (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (GluedCurve (g.glueDomain hr).data → E) →ₗ[ℝ] F × (ℝ × ℝ → F) × (ℝ × ℝ → F) :=
  ((g.endAnchor hr e).prod ((g.neckSection hr ρ₀ e).prod (g.neckSection hr ρ₀ (e.1, !e.2)))) ∘ₗ
    LinearMap.piMap fun z ↦ (Ψ z).symm.toLinearEquiv.toLinearMap

@[simp]
theorem nodeFrameSection_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : GluedCurve (g.glueDomain hr).data → E) :
    g.nodeFrameSection hr Ψ ρ₀ e ξ = ((Ψ (g.endNode hr e)).symm (ξ (g.endNode hr e)),
      g.neckFrameSection hr Ψ ρ₀ e ξ, g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ) := by
  ext <;> simp [nodeFrameSection, neckFrameSection]

variable (r) in
/-- The sections whose framed read-back at the node lies in the space
`SymplecticGeometry.anchoredNodeSpace`: the framed read-backs to the two ends are differentiable
and the anchored node norm is finite. -/
def bubbleNodeSpace (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Submodule ℝ (GluedCurve (g.glueDomain hr).data → E) :=
  (anchoredNodeSpace F r δ).comap (g.nodeFrameSection hr Ψ ρ₀ e)

theorem mem_bubbleNodeSpace_iff {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    {ξ : GluedCurve (g.glueDomain hr).data → E} :
    ξ ∈ g.bubbleNodeSpace hr Ψ r δ ρ₀ e ↔
      Differentiable ℝ (g.neckFrameSection hr Ψ ρ₀ e ξ) ∧
        Differentiable ℝ (g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ) ∧
        anchoredNodeENorm r δ ((Ψ (g.endNode hr e)).symm (ξ (g.endNode hr e)))
          (g.neckFrameSection hr Ψ ρ₀ e ξ) (g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ) ≠ ∞ := by
  rw [bubbleNodeSpace, Submodule.mem_comap, mem_anchoredNodeSpace_iff, nodeFrameSection_apply]

variable (r) in
/-- **The seminorm of an unsmoothed bubble node on sections**: for a node with
`g.nodeParam e.1 = 0`, the anchored node seminorm `SymplecticGeometry.anchoredNodeSeminorm r δ` of
the framed read-backs of a section to the ends of `e` and of its reverse, with its framed value
at the node point as the shared anchor: the norm of the anchor, counted once, plus on each end
the `Lʳ` norms of the difference with the anchor and of the two partial derivatives, weighted by
`e^{δ s}`. -/
def bubbleNodeSeminorm (δ ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Seminorm ℝ (g.bubbleNodeSpace hr Ψ r δ ρ₀ e) :=
  (anchoredNodeSeminorm r δ).comp ((g.nodeFrameSection hr Ψ ρ₀ e).submoduleComap _)

/-- The framed read-back at the node of a section of `g.bubbleNodeSpace` lies in the space of the
anchored node seminorm. -/
theorem nodeFrameSection_mem_anchoredNodeSpace {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNodeSpace hr Ψ r δ ρ₀ e) :
    g.nodeFrameSection hr Ψ ρ₀ e ξ ∈ anchoredNodeSpace F r δ :=
  ξ.property

/-- The seminorm of an unsmoothed bubble node is the anchored node seminorm of the framed
read-back. -/
theorem bubbleNodeSeminorm_apply {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNodeSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNodeSeminorm hr Ψ r δ ρ₀ e ξ =
      anchoredNodeSeminorm r δ 
        ⟨g.nodeFrameSection hr Ψ ρ₀ e ξ, g.nodeFrameSection_mem_anchoredNodeSpace hr Ψ ξ⟩ :=
  (rfl)

theorem bubbleNodeSeminorm_apply_eq_toReal {δ ρ₀ : ℝ} {e : x.domain.Flag × Bool}
    (ξ : g.bubbleNodeSpace hr Ψ r δ ρ₀ e) :
    g.bubbleNodeSeminorm hr Ψ r δ ρ₀ e ξ =
      (anchoredNodeENorm r δ ((Ψ (g.endNode hr e)).symm ((ξ : _ → E) (g.endNode hr e)))
        (g.neckFrameSection hr Ψ ρ₀ e ξ)
        (g.neckFrameSection hr Ψ ρ₀ (e.1, !e.2) ξ)).toReal := by
  rw [bubbleNodeSeminorm_apply, anchoredNodeSeminorm_apply]
  simp only [nodeFrameSection_apply]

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

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
