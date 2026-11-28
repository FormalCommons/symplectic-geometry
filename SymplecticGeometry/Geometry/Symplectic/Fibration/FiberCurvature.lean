/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber

/-!
# Smoothness of the curvature read on a fibre

For an Ehresmann connection `hD` on `proj : M → B`, a trivialization `e` of `proj` with model
fibre `F`, a point `b` of its base set and vector fields `v₁ v₂` on `B`, the field
`hD.curvatureIn IF e b v₁ v₂` on `F` is the curvature `[v₁♯, v₂♯] - [v₁, v₂]♯` at `e⁻¹ (b, y)`
carried to `F` by the derivative of the fibre coordinate `x ↦ (e x).2`. This file shows that it
is a smooth vector field on `F` when everything in sight is smooth, and bundles it as a smooth
section of the tangent bundle of `F`.

## Main results

* `TauCeti.IsEhresmannConnection.contMDiff_curvatureIn`: for a `C^k` connection on a map that is
  `C^(k+1)` on the source of a trivialization `e`, where `e` is `C^(m+1)` with `C^m` inverse,
  and fields on the base that are `C^k` at `b`, the field `hD.curvatureIn IF e b v₁ v₂` is `C^m`
  whenever `m + 1 ≤ k`.
* `TauCeti.IsEhresmannConnection.contMDiff_curvatureIn_trivAt`: the smooth case, for a chart of a
  smooth atlas of `proj`.
* `TauCeti.IsEhresmannConnection.smoothCurvatureIn`: in that case, the curvature on the fibre as
  an element of `Cₛ^∞⟮IF; EF, TangentSpace IF⟯`.

The proof composes the curvature field on `M`, smooth at each point of the fibre over `b`
(`TauCeti.IsEhresmannConnection.contMDiffAt_curvature`), with the fibre inclusion over `b`
(`Bundle.Trivialization.contMDiff_fiberInclusionMap`), and then with the tangent map of the fibre
coordinate of `e`, which is smooth near the image of the fibre inclusion (Mathlib's
`ContMDiffAt.contMDiffAt_tangentMap`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB 1 B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM 1 M]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {n : ℕ∞ω}

/-- **The curvature on a fibre is smooth.** Let `hD` be an Ehresmann connection of class at least
`C^k` on a map `proj`, and let `e` be a trivialization of `proj` that is `C^(m+1)` on its source
and whose inverse is `C^m` on its target, with `m + 1 ≤ k`, such that `proj` is `C^(k+1)` on the
source of `e`. Let `b` be in the base set of `e`, and let `v₁ v₂` be vector fields on `B` that are
`C^k` at `b`. Then the curvature read on the fibre over `b`, `hD.curvatureIn IF e b v₁ v₂`, is a
`C^m` vector field on `F`. -/
theorem contMDiff_curvatureIn {k m : ℕ∞} [IsManifold IM (k + 1) M] [IsManifold IB (k + 1) B]
    [IsManifold IF 1 F] (hD : IsEhresmannConnection IM IB n proj D) (hkn : (k : ℕ∞ω) ≤ n)
    (hmk : m + 1 ≤ k) {e : Trivialization F proj}
    (hproj : ContMDiffOn IM IB (k + 1) proj e.source) {v₁ v₂ : Π b : B, TangentSpace IB b}
    {b : B} (hv₁ : ContMDiffAt IB IB.tangent k (T% v₁) b)
    (hv₂ : ContMDiffAt IB IB.tangent k (T% v₂) b)
    (he : ContMDiffOn IM (IB.prod IF) (m + 1) e e.source)
    (he' : ContMDiffOn (IB.prod IF) IM m e.toOpenPartialHomeomorph.symm e.target)
    (hb : b ∈ e.baseSet) :
    ContMDiff IF IF.tangent m (T% (hD.curvatureIn IF e b v₁ v₂)) := by
  intro y
  have hy : e.fiberInclusionMap hb y ∈ e.source := e.fiberInclusionMap_mem_source hb y
  have hpy : proj (e.fiberInclusionMap hb y) = b := by
    simp [Trivialization.fiberInclusionMap_apply, e.proj_symm_apply' hb]
  -- The curvature field on `M`, read along the fibre inclusion over `b`.
  have hK : ContMDiffAt IF IM.tangent m
      (fun y ↦ (⟨e.fiberInclusionMap hb y, hD.curvature v₁ v₂ (e.fiberInclusionMap hb y)⟩ :
        TangentBundle IM M)) y :=
    (hD.contMDiffAt_curvature hkn hmk ((hproj _ hy).contMDiffAt (e.open_source.mem_nhds hy))
      (hpy.symm ▸ hv₁) (hpy.symm ▸ hv₂)).comp y (e.contMDiff_fiberInclusionMap he' hb y)
  have hsnd : ContMDiffAt IM IF (m + 1) (fun x ↦ (e x).2) (e.fiberInclusionMap hb y) :=
    (e.contMDiffOn_snd he).contMDiffAt (e.open_source.mem_nhds hy)
  refine ((hsnd.contMDiffAt_tangentMap le_rfl).comp y hK).congr_of_eventuallyEq
    (.of_forall fun z ↦ ?_)
  -- The tangent map puts the image vector over `(e (e⁻¹ (b, z))).2`, which is `z`. The tangent
  -- spaces at both points are `EF` by definition, so the cast in `mk_cast` is the identity.
  dsimp only [Function.comp_apply, tangentMap]
  rw [curvatureIn_def, ← e.fiberInclusionMap_apply hb]
  exact TotalSpace.mk_cast (e.leftInverse_snd_fiberInclusionMap hb z) _

section Atlas

variable [IsManifold IM ∞ M] [IsManifold IB ∞ B] [IsManifold IF 1 F] {A : MapFiber.Atlas F proj}

/-- **The curvature on a fibre is smooth**, for a chart of a smooth atlas. Let `hD` be a smooth
Ehresmann connection on `proj`, let `A` be a smooth atlas of `proj` and let `v₁ v₂` be smooth
vector fields on `B`. Then for `b` in the base set of the chart `A.trivAt b'`, the curvature
read on the fibre over `b` in that chart is a smooth vector field on `F`. -/
theorem contMDiff_curvatureIn_trivAt (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hA : A.IsContMDiff ∞ IB IF IM) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (hv₁ : ContMDiff IB IB.tangent ∞ (T% v₁)) (hv₂ : ContMDiff IB IB.tangent ∞ (T% v₂))
    {b' b : B} (hb : b ∈ (A.trivAt b').baseSet) :
    ContMDiff IF IF.tangent ∞ (T% (hD.curvatureIn IF (A.trivAt b') b v₁ v₂)) :=
  hD.contMDiff_curvatureIn (k := ⊤) (m := ⊤) le_rfl le_rfl hA.contMDiff_proj.contMDiffOn
    (hv₁ b) (hv₂ b) (hA.contMDiffOn_trivAt b') (hA.contMDiffOn_trivAt_symm b') hb

/-- **The curvature on a fibre, as a smooth vector field.** For a smooth Ehresmann connection
`hD` on `proj`, a smooth atlas `A` of `proj`, smooth vector fields `v₁ v₂` on `B` and `b` in the
base set of the chart `A.trivAt b'`, the curvature `hD.curvatureIn IF (A.trivAt b') b v₁ v₂`
read on the fibre over `b`, as a smooth section of the tangent bundle of `F`. -/
def smoothCurvatureIn (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hA : A.IsContMDiff ∞ IB IF IM) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (hv₁ : ContMDiff IB IB.tangent ∞ (T% v₁)) (hv₂ : ContMDiff IB IB.tangent ∞ (T% v₂))
    {b' b : B} (hb : b ∈ (A.trivAt b').baseSet) : Cₛ^∞⟮IF; EF, TangentSpace IF (M := F)⟯ where
  toFun := hD.curvatureIn IF (A.trivAt b') b v₁ v₂
  contMDiff_toFun := hD.contMDiff_curvatureIn_trivAt hA hv₁ hv₂ hb

@[simp]
theorem coe_smoothCurvatureIn (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hA : A.IsContMDiff ∞ IB IF IM) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (hv₁ : ContMDiff IB IB.tangent ∞ (T% v₁)) (hv₂ : ContMDiff IB IB.tangent ∞ (T% v₂))
    {b' b : B} (hb : b ∈ (A.trivAt b').baseSet) :
    ⇑(hD.smoothCurvatureIn hA hv₁ hv₂ hb) = hD.curvatureIn IF (A.trivAt b') b v₁ v₂ :=
  (rfl)

end Atlas

end TauCeti.IsEhresmannConnection

end
