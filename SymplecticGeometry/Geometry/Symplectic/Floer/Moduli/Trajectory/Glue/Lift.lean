/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Lift
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Punctures
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.LocalInverse
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Maps on the glued trajectory domain from maps off the necks

Let `D` be a trajectory domain, `a ≥ 0` parameters at the breaks and `t` at the nodes, and `r`
radii that fit the necks of the gluing parameters `D.glueParam a t`. Let `Φ` be a map on the
normalization of `D` that takes the same value at two points off the necks whenever
`TrajectoryDomain.glueIncl h ha` sends them to the same point of the glued trajectory domain
`D.glue a t h ha`. This file turns `Φ` into a map `TrajectoryDomain.glueLift` on the glued curve
of the glued domain, and into a map `TrajectoryDomain.gluePuncturedLift` on its punctured domain,
the form in which maps on a trajectory domain enter Floer trajectories (`PreTrajectory`).

The glued domain is the smoothed tree of `D` with the special points moved
(`TrajectoryDomain.glueSmoothingIso`), and `glueIncl` is `TreeCurve.smoothingIncl` followed by
the homeomorphism of glued curves of that isomorphism. So `glueLift` is the lift
`TreeCurve.NeckDiscs.smoothingLift` of `Plumbing/Smoothing/Lift.lean` followed by the inverse
homeomorphism, and its properties come from those of `smoothingLift`:

* it sends `glueIncl p` to `Φ p` for `p` off the necks
  (`TrajectoryDomain.glueLift_glueIncl`) and is the only map that does
  (`TrajectoryDomain.eq_glueLift`);
* it is continuous when `Φ` is continuous off the necks
  (`TrajectoryDomain.continuous_glueLift`);
* composed with the quotient map from the normalization of the glued domain, it is `C^n` when `Φ`
  is `C^n` off the necks (`TrajectoryDomain.contMDiff_glueLift_quotient_mk`), and `C^n` at each
  point that is not a flag point when `Φ` is `C^n` off the necks and off the flag points of the
  nodes with vanishing gluing parameter
  (`TrajectoryDomain.contMDiffAt_glueLift_quotient_mk_of_notMem_flagPointSet`). The isomorphism
  `glueSmoothingIso` acts by Möbius transformations, and preserves the flag points.

For the punctured domain, `Φ` need only be given at the points off the necks whose class lies in
the punctured domain of `D`. A point off the necks goes to the punctured glued domain exactly when
its class lies in the punctured domain of `D` (`TrajectoryDomain.glueIncl_mem_punctured` and
`TrajectoryDomain.mk_mem_punctured_of_glueIncl_mem_punctured`), so `gluePuncturedLift` is
`glueLift` of the map that agrees with `Φ` at these points and is constant at the others,
restricted to the punctured glued domain. It sends `glueIncl p` to `Φ p` at these points
(`TrajectoryDomain.gluePuncturedLift_glueIncl`), is the only map that does
(`TrajectoryDomain.eq_gluePuncturedLift`), is continuous when `Φ` is continuous at these points
(`TrajectoryDomain.continuous_gluePuncturedLift`), and is `C^n` on every cylinder and every
sphere of the glued domain, in the coordinates `TrajectoryDomain.cylinderPoint` and
`TrajectoryDomain.spherePoint` that `PreTrajectory` uses, when `Φ` is `C^n` at these points
(`TrajectoryDomain.contMDiff_gluePuncturedLift_cylinderPoint`,
`TrajectoryDomain.contMDiff_gluePuncturedLift_spherePoint`). These points include the flag points
of the nodes that stay, so no point is left out.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueLift`: the map on the glued domain given by a map
  off the necks.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluePuncturedLift`: the map on the punctured glued
  domain given by a map at the points off the necks of the punctured domain of `D`.

## Main results

* `glueLift_glueIncl`, `eq_glueLift`: the value of the lift along `glueIncl`, and its uniqueness.
* `continuous_glueLift`, `contMDiff_glueLift_quotient_mk`,
  `contMDiffAt_glueLift_quotient_mk_of_notMem_flagPointSet`: its regularity.
* `gluePuncturedLift_glueIncl`, `eq_gluePuncturedLift`: the same for the punctured lift.
* `continuous_gluePuncturedLift`, `contMDiff_gluePuncturedLift_cylinderPoint`,
  `contMDiff_gluePuncturedLift_spherePoint`: the regularity of the punctured lift.

All names above are in the namespace `SymplecticGeometry.Floer.TrajectoryDomain`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open Topology
open scoped Manifold ContDiff OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ} {r : D.Flag → ℝ}
  (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)
  {M : Type*} (Φ : (Σ _ : D.V, OnePoint ℂ) → M)

/-! ### The lift on the glued domain -/

/-- **The map on the glued domain given by a map off the necks.** If the radii `r` fit the necks,
the lift `TreeCurve.NeckDiscs.smoothingLift` of `Φ` to the smoothed tree of `D`, read on the
glued domain through the isomorphism `TrajectoryDomain.glueSmoothingIso`. When `Φ` takes the same
value at two points off the necks with the same image under `glueIncl`, it sends the image of
each point `p` off the necks to `Φ p` (`TrajectoryDomain.glueLift_glueIncl`). -/
def glueLift : GluedCurve (D.glue a t h ha).data → M :=
  hr.smoothingLift h D.eq_of_det_specialVector_eq_zero Φ ∘
    (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.symm

theorem glueLift_def :
    glueLift hr h ha Φ = hr.smoothingLift h D.eq_of_det_specialVector_eq_zero Φ ∘
      (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.symm :=
  (rfl)

/-- On the normalization of the glued domain, the lift is the lift to the smoothed tree composed
with the inverse of `TrajectoryDomain.glueSmoothingIso`. -/
theorem glueLift_quotient_mk (x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ) :
    glueLift hr h ha Φ (Quotient.mk _ x) =
      hr.smoothingLift h D.eq_of_det_specialVector_eq_zero Φ
        (Quotient.mk _ ((glueSmoothingIso h ha).toIso.symm x)) := by
  rw [glueLift_def, Function.comp_apply, ← Iso.gluedCurveHomeomorph_symm,
    Iso.gluedCurveHomeomorph_mk]

section Lift

variable {hr h ha Φ}
  (hΦ : ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r,
    ∀ q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r,
      glueIncl h ha p = glueIncl h ha q → Φ p = Φ q)

include hΦ

/-- The hypothesis of the lift to the smoothed tree: `Φ` takes the same value at two points off
the necks with the same image under `TreeCurve.smoothingIncl`. -/
private theorem smoothingIncl_hyp (p) (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (q) (hq : q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (e : D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p =
      D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero q) :
    Φ p = Φ q :=
  hΦ p hp q hq (by rw [glueIncl_def, glueIncl_def, e])

/-- **The lift sends the image of a point off the necks to its value.** If `Φ` takes the same
value at two points off the necks with the same image in the glued domain, the lift sends
`glueIncl h ha p` to `Φ p` for each point `p` off the necks. -/
theorem glueLift_glueIncl {p : Σ _ : D.V, OnePoint ℂ}
    (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r) :
    glueLift hr h ha Φ (glueIncl h ha p) = Φ p := by
  rw [glueLift_def, Function.comp_apply, glueIncl_def, Homeomorph.symm_apply_apply]
  exact TreeCurve.NeckDiscs.smoothingLift_smoothingIncl (smoothingIncl_hyp hΦ) hp

/-- **Uniqueness of the lift.** If `Φ` takes the same value at two points off the necks with the
same image in the glued domain, a map on the glued domain that sends `glueIncl h ha p` to `Φ p`
for each point `p` off the necks is the lift. -/
theorem eq_glueLift {u : GluedCurve (D.glue a t h ha).data → M}
    (hu : ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r, u (glueIncl h ha p) = Φ p) :
    u = glueLift hr h ha Φ := by
  funext z
  obtain ⟨⟨p, hp⟩, rfl⟩ := surjective_domRestrict_glueIncl ha hr z
  rw [domRestrict_apply, hu p hp, glueLift_glueIncl hΦ hp]

/-- **The lift is continuous** when `Φ` is continuous on the points off the necks and takes the
same value at two points off the necks with the same image in the glued domain. -/
theorem continuous_glueLift [TopologicalSpace M]
    (hc : ContinuousOn Φ (D.offNecks D.centeredCoord (D.glueParam a t) r)) :
    Continuous (glueLift hr h ha Φ) :=
  (TreeCurve.NeckDiscs.continuous_smoothingLift (smoothingIncl_hyp hΦ) hc).comp
    (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.symm.continuous

/-- **The lift is continuous at a point where `Φ` is continuous at its preimages.** If `Φ` takes
the same value at two points off the necks with the same image in the glued domain, and is
continuous at each point off the necks that `glueIncl` sends to the class of `x`, the lift
composed with the quotient map from the normalization of the glued domain is continuous at `x`. -/
theorem continuousAt_glueLift_quotient_mk [TopologicalSpace M]
    {x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ}
    (hc : ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r,
      glueIncl h ha p = Quotient.mk _ x → ContinuousAt Φ p) :
    ContinuousAt (fun x' ↦ glueLift hr h ha Φ (Quotient.mk _ x')) x := by
  set e := (glueSmoothingIso h ha).toIso
  obtain ⟨g, hgc, -, hev⟩ := hr.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq (e.symm x)
  have hgx := hev.self_of_nhds
  have hcx := hc _ hgx.1 (by
    rw [glueIncl_def, hgx.2, Iso.gluedCurveHomeomorph_mk, Iso.apply_symm_apply])
  simp_rw [glueLift_quotient_mk]
  exact ContinuousAt.comp (f := e.symm)
    ((hcx.comp hgc.continuous.continuousAt).congr
      (TreeCurve.NeckDiscs.smoothingLift_quotient_mk_eventuallyEq (smoothingIncl_hyp hΦ)
        hev).symm)
    e.symm.continuous.continuousAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

omit hΦ in
/-- The inverse of `TrajectoryDomain.glueSmoothingIso` is `C^n` over `𝕜`, as a holomorphic map
between the normalizations. -/
private theorem contMDiff_glueSmoothingIso_symm :
    ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n (glueSmoothingIso h ha).toIso.symm := by
  have hc := (glueSmoothingIso h ha).toIso.symm.toDiffeomorph.contMDiff
  simpa only [modelWithCornersSelf_restrictScalars, Iso.coe_toDiffeomorph] using
    ((hc.mdifferentiable (by simp)).contMDiff (n := n)).restrictScalars 𝕜

/-- **The lift is `C^n` at a point where `Φ` is `C^n` at its preimages.** If `Φ` takes the same
value at two points off the necks with the same image in the glued domain, and is `C^n` at each
point off the necks that `glueIncl` sends to the class of `x`, the lift composed with the quotient
map from the normalization of the glued domain is `C^n` at `x`. -/
theorem contMDiffAt_glueLift_quotient_mk {x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ}
    (hs : ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r,
      glueIncl h ha p = Quotient.mk _ x → ContMDiffAt 𝓘(𝕜, ℂ) I n Φ p) :
    ContMDiffAt 𝓘(𝕜, ℂ) I n (fun x' ↦ glueLift hr h ha Φ (Quotient.mk _ x')) x := by
  set e := (glueSmoothingIso h ha).toIso
  obtain ⟨g, hgc, -, hev⟩ := hr.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq (e.symm x)
  have hgx := hev.self_of_nhds
  have hsx := hs _ hgx.1 (by
    rw [glueIncl_def, hgx.2, Iso.gluedCurveHomeomorph_mk, Iso.apply_symm_apply])
  simp_rw [glueLift_quotient_mk]
  exact ContMDiffAt.comp (f := e.symm) x
    (TreeCurve.NeckDiscs.contMDiffAt_smoothingLift_quotient_mk_of_eventually
      (smoothingIncl_hyp hΦ) hgc hev hsx)
    (contMDiff_glueSmoothingIso_symm (h := h) (ha := ha) x)

/-- **The lift is `C^n` on the normalization of the glued domain** when `Φ` is `C^n` on the
points off the necks and takes the same value at two points off the necks with the same image in
the glued domain. -/
theorem contMDiff_glueLift_quotient_mk
    (hs : ContMDiffOn 𝓘(𝕜, ℂ) I n Φ (D.offNecks D.centeredCoord (D.glueParam a t) r)) :
    ContMDiff 𝓘(𝕜, ℂ) I n (fun x ↦ glueLift hr h ha Φ (Quotient.mk _ x)) := by
  simp_rw [glueLift_quotient_mk]
  exact (TreeCurve.NeckDiscs.contMDiff_smoothingLift_quotient_mk (smoothingIncl_hyp hΦ) hs).comp
    contMDiff_glueSmoothingIso_symm

/-- **Off the flag points, the lift is `C^n` where `Φ` is `C^n` off the necks and off the flag
points of the nodes with vanishing gluing parameter.** If `Φ` takes the same value at two points
off the necks with the same image in the glued domain, and is `C^n` on the points off the necks
that are not flag points of a node with vanishing gluing parameter, the lift composed with the
quotient map from the normalization of the glued domain is `C^n` at every point that is not a
flag point of the glued domain. -/
theorem contMDiffAt_glueLift_quotient_mk_of_notMem_flagPointSet
    (hs : ContMDiffOn 𝓘(𝕜, ℂ) I n Φ (D.offNecks D.centeredCoord (D.glueParam a t) r \
      D.zeroFlagPoints D.specialVector (D.glueParam a t)))
    {x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ} (hx : x ∉ flagPointSet (D.glue a t h ha).data) :
    ContMDiffAt 𝓘(𝕜, ℂ) I n (fun x' ↦ glueLift hr h ha Φ (Quotient.mk _ x')) x := by
  set e := (glueSmoothingIso h ha).toIso
  simp_rw [glueLift_quotient_mk]
  exact ContMDiffAt.comp (f := e.symm) x
    (TreeCurve.NeckDiscs.contMDiffAt_smoothingLift_quotient_mk_of_notMem_flagPointSet
      (smoothingIncl_hyp hΦ) (fun _ ↦ D.specialVector_ne_zero _) hs
      ((Iso.apply_mem_flagPointSet_iff e.symm x).not.2 hx))
    (contMDiff_glueSmoothingIso_symm (h := h) (ha := ha) x)

end Lift

/-! ### The lift on the punctured glued domain -/


open scoped Classical in
/-- **The map on the punctured glued domain given by a map off the necks.** If the radii `r` fit
the necks, the lift `TrajectoryDomain.glueLift`, restricted to the punctured domain of the glued
domain, of the map that is `Φ` at the points whose class lies in the punctured domain of `D` and
constant at the others. Only the values of `Φ` at the points off the necks whose class lies in the
punctured domain of `D` matter: when `Φ` takes the same value at two such points with the same
image in the glued domain, it sends the image of each such point `p` to `Φ p`
(`TrajectoryDomain.gluePuncturedLift_glueIncl`). -/
def gluePuncturedLift (z : (D.glue a t h ha).punctured) : M :=
  glueLift hr h ha (fun p ↦ if Quotient.mk _ p ∈ D.punctured then Φ p
    else Φ ⟨D.cylinders 0, ∞⟩) (z : GluedCurve (D.glue a t h ha).data)

open scoped Classical in
theorem gluePuncturedLift_def :
    gluePuncturedLift hr h ha Φ = fun z : (D.glue a t h ha).punctured ↦
      glueLift hr h ha (fun p ↦
      if Quotient.mk _ p ∈ D.punctured then Φ p else Φ ⟨D.cylinders 0, ∞⟩)
        (z : GluedCurve (D.glue a t h ha).data) :=
  (rfl)

section Punctured

variable {hr h ha Φ}
  (hΦp : ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r, Quotient.mk _ p ∈ D.punctured →
    ∀ q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r, Quotient.mk _ q ∈ D.punctured →
      glueIncl h ha p = glueIncl h ha q → Φ p = Φ q)

include hr in
/-- Two points off the necks with the same image in the glued domain both have their class in the
punctured domain of `D`, or neither has. -/
private theorem mk_mem_punctured_iff_of_glueIncl_eq {p q : Σ _ : D.V, OnePoint ℂ}
    (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hq : q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (e : glueIncl h ha p = glueIncl h ha q) :
    Quotient.mk _ p ∈ D.punctured ↔ Quotient.mk _ q ∈ D.punctured :=
  ⟨fun hpD ↦ mk_mem_punctured_of_glueIncl_mem_punctured ha hr hq
      (e ▸ glueIncl_mem_punctured ha hr hp hpD),
    fun hqD ↦ mk_mem_punctured_of_glueIncl_mem_punctured ha hr hp
      (e.symm ▸ glueIncl_mem_punctured ha hr hq hqD)⟩

include hr hΦp

open scoped Classical in
/-- The map that is `Φ` on the classes in the punctured domain of `D` and constant elsewhere takes
the same value at two points off the necks with the same image in the glued domain. -/
private theorem ite_hyp :
    ∀ p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r,
      ∀ q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r, glueIncl h ha p = glueIncl h ha q →
        (if Quotient.mk _ p ∈ D.punctured then Φ p else Φ ⟨D.cylinders 0, ∞⟩) =
          (if Quotient.mk _ q ∈ D.punctured then Φ q else Φ ⟨D.cylinders 0, ∞⟩) := by
  intro p hp q hq e
  by_cases hpD : Quotient.mk _ p ∈ D.punctured
  · have hqD := (mk_mem_punctured_iff_of_glueIncl_eq (hr := hr) hp hq e).1 hpD
    simp only [hpD, hqD, ↓reduceIte]
    exact hΦp p hp hpD q hq hqD e
  · have hqD := (mk_mem_punctured_iff_of_glueIncl_eq (hr := hr) hp hq e).not.1 hpD
    simp only [hpD, hqD, ↓reduceIte]

/-- **The punctured lift sends the image of a point to its value.** If `Φ` takes the same value at
two points off the necks whose classes lie in the punctured domain of `D` and that have the same
image in the glued domain, the punctured lift sends `glueIncl h ha p` to `Φ p` for each such point
`p`. -/
theorem gluePuncturedLift_glueIncl {p : Σ _ : D.V, OnePoint ℂ}
    (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hpD : Quotient.mk _ p ∈ D.punctured) :
    gluePuncturedLift hr h ha Φ ⟨glueIncl h ha p, glueIncl_mem_punctured ha hr hp hpD⟩ = Φ p := by
  classical
  rw [gluePuncturedLift_def]
  dsimp only
  rw [glueLift_glueIncl (ite_hyp (hr := hr) hΦp) hp]
  simp only [hpD, ↓reduceIte]

/-- **Uniqueness of the punctured lift.** If `Φ` takes the same value at two points off the necks
whose classes lie in the punctured domain of `D` and that have the same image in the glued domain,
a map on the punctured glued domain that sends `glueIncl h ha p` to `Φ p` for each such point `p`
is the punctured lift. -/
theorem eq_gluePuncturedLift {u : (D.glue a t h ha).punctured → M}
    (hu : ∀ p (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
      (hpD : Quotient.mk _ p ∈ D.punctured),
        u ⟨glueIncl h ha p, glueIncl_mem_punctured ha hr hp hpD⟩ = Φ p) :
    u = gluePuncturedLift hr h ha Φ := by
  funext z
  obtain ⟨⟨p, hp⟩, hpz⟩ := surjective_domRestrict_glueIncl ha hr z.val
  rw [domRestrict_apply] at hpz
  have hpD := mk_mem_punctured_of_glueIncl_mem_punctured ha hr hp (hpz ▸ z.property)
  obtain rfl : (⟨glueIncl h ha p, glueIncl_mem_punctured ha hr hp hpD⟩ :
      (D.glue a t h ha).punctured) = z := Subtype.ext hpz
  rw [hu p hp hpD, gluePuncturedLift_glueIncl hΦp hp hpD]

/-- **The punctured lift is continuous** when `Φ` is continuous on the points off the necks whose
classes lie in the punctured domain of `D`, and takes the same value at two such points with the
same image in the glued domain. -/
theorem continuous_gluePuncturedLift [TopologicalSpace M]
    (hc : ContinuousOn Φ (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data)))) :
    Continuous (gluePuncturedLift hr h ha Φ) := by
  classical
  have hq := isQuotientMap_quotient_mk'.restrictPreimage_isOpen
    (D.glue a t h ha).punctured.isOpen
  rw [hq.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨x, hx⟩
  have hU : IsOpen (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))) :=
    (D.isOpen_offNecks _ _ hr.det_ne_zero hr.pos).inter
      (D.punctured.isOpen.preimage continuous_quot_mk)
  refine ((continuousAt_glueLift_quotient_mk (ite_hyp (hr := hr) hΦp) fun p hp e ↦ ?_).comp
    continuous_subtypeVal.continuousAt :)
  have hpD := mk_mem_punctured_of_glueIncl_mem_punctured ha hr hp (by rw [e]; exact hx)
  refine ((hc p ⟨hp, hpD⟩).continuousAt (hU.mem_nhds ⟨hp, hpD⟩)).congr ?_
  filter_upwards [hU.mem_nhds ⟨hp, hpD⟩] with q hq
  simp only [show Quotient.mk _ q ∈ D.punctured from hq.2, ↓reduceIte]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- On the normalization of the glued domain, the punctured lift is `C^n` at the points whose class
lies in the punctured glued domain, when `Φ` is `C^n` on the points off the necks whose classes lie
in the punctured domain of `D`. -/
private theorem contMDiffAt_glueLift_ite
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) I n Φ (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))))
    {x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ}
    (hx : Quotient.mk _ x ∈ (D.glue a t h ha).punctured) :
    open scoped Classical in
    ContMDiffAt 𝓘(ℝ, ℂ) I n (fun x' ↦ glueLift hr h ha (fun p ↦
      if Quotient.mk _ p ∈ D.punctured then Φ p else Φ ⟨D.cylinders 0, ∞⟩)
        (Quotient.mk _ x')) x := by
  classical
  have hU : IsOpen (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))) :=
    (D.isOpen_offNecks _ _ hr.det_ne_zero hr.pos).inter
      (D.punctured.isOpen.preimage continuous_quot_mk)
  refine contMDiffAt_glueLift_quotient_mk (ite_hyp (hr := hr) hΦp) fun p hp e ↦ ?_
  have hpD := mk_mem_punctured_of_glueIncl_mem_punctured ha hr hp (by rw [e]; exact hx)
  refine ((hs p ⟨hp, hpD⟩).contMDiffAt (hU.mem_nhds ⟨hp, hpD⟩)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ⟨hp, hpD⟩] with q hq
  simp only [show Quotient.mk _ q ∈ D.punctured from hq.2, ↓reduceIte]

/-- **The punctured lift is `C^n` on the cylinders.** If `Φ` takes the same value at two points
off the necks whose classes lie in the punctured domain of `D` and that have the same image in the
glued domain, and is `C^n` on these points, then on each cylinder `i` of the glued domain the map
`(s, t) ↦ gluePuncturedLift (cylinderPoint i (s, t))` is `C^n`. -/
theorem contMDiff_gluePuncturedLift_cylinderPoint
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) I n Φ (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))))
    (i : Fin ((D.glue a t h ha).length + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n
      fun z ↦ gluePuncturedLift hr h ha Φ ((D.glue a t h ha).cylinderPoint i z) := by
  intro z
  simp_rw [gluePuncturedLift_def, coe_cylinderPoint]
  exact (contMDiffAt_glueLift_ite hΦp hs
    ((D.glue a t h ha).coe_cylinderPoint i z ▸ Subtype.property _)).comp z
    (((contMDiff_sigmaMk _).comp OnePoint.contMDiff_coe_cylinderExp_mk) z)

/-- **The punctured lift is `C^n` on the spheres.** If `Φ` takes the same value at two points off
the necks whose classes lie in the punctured domain of `D` and that have the same image in the
glued domain, and is `C^n` on these points, then on each component `v` of the glued domain that is
not a cylinder the map `z ↦ gluePuncturedLift (spherePoint hv z)` is `C^n`. -/
theorem contMDiff_gluePuncturedLift_spherePoint
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) I n Φ (D.offNecks D.centeredCoord (D.glueParam a t) r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))))
    {v : (D.glue a t h ha).V} (hv : v ∉ range (D.glue a t h ha).cylinders) :
    ContMDiff 𝓘(ℝ, ℂ) I n
      fun z ↦ gluePuncturedLift hr h ha Φ ((D.glue a t h ha).spherePoint hv z) := by
  intro z
  simp_rw [gluePuncturedLift_def, coe_spherePoint]
  exact (contMDiffAt_glueLift_ite hΦp hs
    ((D.glue a t h ha).coe_spherePoint hv z ▸ Subtype.property _)).comp z
    ((contMDiff_sigmaMk (M := fun _ : (D.glue a t h ha).V ↦ OnePoint ℂ) v).comp contMDiff_id z)

end Punctured

end TrajectoryDomain

end SymplecticGeometry.Floer

end
