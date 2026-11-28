/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import SymplecticGeometry.Geometry.Manifold.Submersion.HorizontalLiftField
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import SymplecticGeometry.Geometry.Manifold.Submersion.VerticalProjection
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The exterior derivative of a two-form, contracted with two horizontal lifts, on a fibre

Let `hD` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C^2` map `proj : M → B`, and `τ` a
two-form on `M` that is vertically closed for `proj`: `dτ(η₁, η₂, v) = 0` whenever `η₁` and `η₂`
are vertical. For fields `v₁ v₂` on `B` with horizontal lifts `v₁♯ v₂♯`, this file shows that
the one-form `γ = dτ(v₁♯, v₂♯, ·)` on `M` has an exterior derivative that vanishes on any two
vertical vectors. So the pull-back of `γ` to a fibre is closed. Read through a chart of a smooth
atlas of `proj`, this is the closedness of the one-form `y ↦ dτ(v₁♯, v₂♯, dι ·)` on the model
fibre `F`, where `ι` is the fibre inclusion of the chart; it is the last term of the curvature
identity `TauCeti.IsEhresmannConnection.apply_curvatureIn_eq_mvfderiv_sub_mextDeriv`.

When `hD` is the connection of `τ` and is symplectic for an atlas and a form on `F`, `τ` is
vertically closed (`TauCeti.IsEhresmannConnection.IsSymplectic.mextDeriv_apply_eq_zero`), so the
result applies there; the proof needs only vertical closedness, and `hD` may be any connection.

The proof follows the discussion of symplectic connections in Guillemin–Lerman–Sternberg
[GuilleminLermanSternberg1996], §1.4, and McDuff–Salamon [McDuffSalamon2017], §6.4. Extend two
vertical vectors to vertical fields `W₁ W₂`, the vertical projections of local extensions, as in
the proof of `TauCeti.IsEhresmannConnection.apply_curvature_eq_mvfderiv_sub_mextDeriv`. Expand
`d(dτ) = 0` (Tau Ceti's `TauCeti.SmoothForm.mextDeriv_mextDeriv`) on `v₁♯, v₂♯, W₁, W₂` by the
invariant formula `TauCeti.mextDeriv_apply_three`. The brackets `[vᵢ♯, Wⱼ]` are vertical
(`ContMDiffAt.mlieBracket_mem_ker_mfderiv_of_eventually_related`), so every term in which
`dτ` sees two vertical vectors vanishes. What is left is
`W₁(γ(W₂)) - W₂(γ(W₁)) - γ([W₁, W₂]) = 0`, which is `dγ(W₁, W₂)` by
`TauCeti.mextDeriv_apply_one`. On the fibre, Tau Ceti's `TauCeti.mpullback_mextDeriv_at` moves
the exterior derivative through the pull-back.

## Main results

* `TauCeti.IsEhresmannConnection.exists_mdifferentiableAt_verticalField`: a vertical vector is
  the value of a vertical field differentiable at its base point.
* `TauCeti.IsEhresmannConnection.mextDeriv_interior_horizontalLiftField_apply_eq_zero`: for
  vertically closed `τ`, `dγ` vanishes on two vertical vectors.
* `TauCeti.IsEhresmannConnection.mpullback_interior_horizontalLiftField_apply`: the pull-back of
  `γ` by a map `f`, evaluated on `w`, is `dτ(v₁♯, v₂♯, df w)`.
* `TauCeti.IsEhresmannConnection.mextDeriv_mpullback_interior_horizontalLiftField_eq_zero`: the
  pull-back of `γ` by a fibre inclusion of a smooth atlas is closed.

## References

* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4.
* [D. McDuff and D. Salamon, *Errata*][McDuffSalamon2019Errata]
-/

public section

noncomputable section

open Bundle Filter VectorField
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB 2 B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {n : ℕ∞ω}

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

omit [CompleteSpace EB] [CompleteSpace EM] in
/-- **Vertical fields through a vertical vector.** For a `C^n` Ehresmann connection, `1 ≤ n`, on
a `C^2` map `proj`, every vertical vector `η` at `x` is the value at `x` of a field `W` that is
vertical at every point and differentiable at `x`: the vertical projection of a local extension
of `η`. -/
theorem exists_mdifferentiableAt_verticalField (hD : IsEhresmannConnection IM IB n proj D)
    (hn : 1 ≤ n) (hproj : ContMDiff IM IB 2 proj) {x : M} {η : TangentSpace IM x}
    (hη : η ∈ (mfderiv IM IB proj x).ker) :
    ∃ W : Π y : M, TangentSpace IM y, W x = η ∧ (∀ y, W y ∈ (mfderiv IM IB proj y).ker) ∧
      MDifferentiableAt IM IM.tangent (T% W) x := by
  have hD₁ := hD.of_le hn
  refine ⟨fun y ↦ hD₁.verticalProjection y (FiberBundle.extend EM η y), ?_,
    fun y ↦ hD₁.verticalProjection_apply_mem y _, ?_⟩
  · simp only [FiberBundle.extend_apply_self, hD₁.verticalProjection_apply_of_mem_ker hη]
  · have h1 := hD₁.contMDiff_totalSpace_verticalProjection (by rwa [one_add_one_eq_two])
    exact ((h1 _).comp x (FiberBundle.contMDiffAt_extend (k := 1) (I := IM) EM η)
      ).mdifferentiableAt one_ne_zero

/-- **`dτ(v₁♯, v₂♯, ·)` is closed along the fibres.** Let `hD` be a `C^n` Ehresmann connection,
`1 ≤ n`, on a `C^2` map `proj`, `τ` a two-form on `M` that is vertically closed for `proj`, and
`v₁ v₂` fields on `B` that are `C^1` at `proj x`, with horizontal lifts `v₁♯ v₂♯`. Then the
exterior derivative of the one-form `dτ(v₁♯, v₂♯, ·)` vanishes at `x` on any two vertical
vectors. -/
theorem mextDeriv_interior_horizontalLiftField_apply_eq_zero
    (hD : IsEhresmannConnection IM IB n proj D) (hn : 1 ≤ n) (hproj : ContMDiff IM IB 2 proj)
    {τ : SmoothTwoForm IM M} (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    {v₁ v₂ : Π b : B, TangentSpace IB b} {x : M}
    (hv₁ : ContMDiffAt IB IB.tangent 1 (T% v₁) (proj x))
    (hv₂ : ContMDiffAt IB IB.tangent 1 (T% v₂) (proj x))
    {η₁ η₂ : TangentSpace IM x} (hη₁ : η₁ ∈ (mfderiv IM IB proj x).ker)
    (hη₂ : η₂ ∈ (mfderiv IM IB proj x).ker) :
    mextDeriv (((mextDeriv τ.val).interior (hD.horizontalLiftField v₁)).interior
      (hD.horizontalLiftField v₂)) x ![η₁, η₂] = 0 := by
  obtain ⟨W₁, hW₁x, hW₁v, hW₁⟩ := hD.exists_mdifferentiableAt_verticalField hn hproj hη₁
  obtain ⟨W₂, hW₂x, hW₂v, hW₂⟩ := hD.exists_mdifferentiableAt_verticalField hn hproj hη₂
  set U₁ := hD.horizontalLiftField v₁
  set U₂ := hD.horizontalLiftField v₂
  have hU₁ : MDifferentiableAt IM IM.tangent (T% U₁) x :=
    hD.mdifferentiableAt_horizontalLiftField hn (hproj x) hv₁
  have hU₂ : MDifferentiableAt IM IM.tangent (T% U₂) x :=
    hD.mdifferentiableAt_horizontalLiftField hn (hproj x) hv₂
  have hdτ := ((isSmoothForm_def 1 _).mp
    (isSmoothForm_mextDeriv τ.isSmoothForm (n := 1) (by simp)) x).mdifferentiableAt one_ne_zero
  have hγ := RoughForm.mdifferentiableAt_interior hU₂ (RoughForm.mdifferentiableAt_interior hU₁ hdτ)
  rw [← hW₁x, ← hW₂x, TauCeti.mextDeriv_apply_one hγ hW₁ hW₂]
  simp only [RoughForm.interior_apply]
  -- `dτ` vanishes as soon as two of its arguments are vertical, in any two slots.
  have h₀₁ (y : M) {a b : TangentSpace IM y} (ha : a ∈ (mfderiv IM IB proj y).ker)
      (hb : b ∈ (mfderiv IM IB proj y).ker) (c : TangentSpace IM y) :
      mextDeriv τ.val y ![a, b, c] = 0 :=
    SmoothTwoForm.isVerticallyClosed_iff.1 hτ y a ha b hb c
  have h₁₂ (y : M) {a b : TangentSpace IM y} (ha : a ∈ (mfderiv IM IB proj y).ker)
      (hb : b ∈ (mfderiv IM IB proj y).ker) (c : TangentSpace IM y) :
      mextDeriv τ.val y ![c, a, b] = 0 := by
    rw [ContinuousAlternatingMap.map_vecCons_rotate, h₀₁ y ha hb]
  have h₀₂ (y : M) {a b : TangentSpace IM y} (ha : a ∈ (mfderiv IM IB proj y).ker)
      (hb : b ∈ (mfderiv IM IB proj y).ker) (c : TangentSpace IM y) :
      mextDeriv τ.val y ![a, c, b] = 0 := by
    rw [ContinuousAlternatingMap.map_vecCons_rotate, ContinuousAlternatingMap.map_vecCons_rotate,
      h₀₁ y hb ha]
  -- The brackets of the lifts with the vertical fields are vertical.
  have hpx : ContMDiffAt IM IB 2 proj x := hproj x
  have hbr {v : Π b : B, TangentSpace IB b} (hv : ContMDiffAt IB IB.tangent 1 (T% v) (proj x))
      {W : Π y : M, TangentSpace IM y} (hW : MDifferentiableAt IM IM.tangent (T% W) x)
      (hWv : ∀ y, W y ∈ (mfderiv IM IB proj y).ker) :
      mlieBracket IM (hD.horizontalLiftField v) W x ∈ (mfderiv IM IB proj x).ker :=
    hpx.mlieBracket_mem_ker_mfderiv_of_eventually_related (by simp)
      (hD.mdifferentiableAt_horizontalLiftField hn hpx hv) hW
      (hv.mdifferentiableAt one_ne_zero)
      (.of_forall fun y ↦ hD.mfderiv_horizontalLiftField v y) (.of_forall hWv)
  -- Expand `d(dτ) = 0` on `U₁, U₂, W₁, W₂`; only the terms of `dγ(W₁, W₂)` survive.
  have h := TauCeti.mextDeriv_apply_three hdτ hU₁ hU₂ hW₁ hW₂
  have hz₁ : (fun y ↦ mextDeriv τ.val y ![U₂ y, W₁ y, W₂ y]) = 0 :=
    funext fun y ↦ h₁₂ y (hW₁v y) (hW₂v y) _
  have hz₂ : (fun y ↦ mextDeriv τ.val y ![U₁ y, W₁ y, W₂ y]) = 0 :=
    funext fun y ↦ h₁₂ y (hW₁v y) (hW₂v y) _
  rw [SmoothForm.mextDeriv_mextDeriv, hz₁, hz₂, mvfderiv_zero, h₁₂ x (hW₁v x) (hW₂v x),
    h₀₂ x (hbr hv₁ hW₁ hW₁v) (hW₂v x), h₀₂ x (hbr hv₁ hW₂ hW₂v) (hW₁v x),
    h₀₂ x (hbr hv₂ hW₁ hW₁v) (hW₂v x), h₀₂ x (hbr hv₂ hW₂ hW₂v) (hW₁v x),
    ContinuousAlternatingMap.map_vecCons_rotate (mextDeriv τ.val x) (mlieBracket IM W₁ W₂ x)] at h
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply,
    sub_zero, add_zero] at h
  linarith


section Fiber

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F]

omit [CompleteSpace EB] [IsManifold IB 2 B] [CompleteSpace EM] [IsManifold IF ∞ F] in
/-- The pull-back by a map `f : F → M` of the one-form `dτ(v₁♯, v₂♯, ·)`, at `y` and on a tangent
vector `w`, is `dτ(v₁♯, v₂♯, df w)` at `f y`. -/
theorem mpullback_interior_horizontalLiftField_apply (hD : IsEhresmannConnection IM IB n proj D)
    (τ : SmoothTwoForm IM M) (f : F → M) (v₁ v₂ : Π b : B, TangentSpace IB b) (y : F)
    (w : TangentSpace IF y) :
    mpullback IF IM f (((mextDeriv τ.val).interior (hD.horizontalLiftField v₁)).interior
        (hD.horizontalLiftField v₂)) y ![w] =
      mextDeriv τ.val (f y)
        ![hD.horizontalLiftField v₁ (f y), hD.horizontalLiftField v₂ (f y),
          mfderiv IF IM f y w] := by
  rw [TauCeti.mpullback_apply, RoughForm.interior_apply, RoughForm.interior_apply]
  congr 3
  funext i
  fin_cases i
  rfl

/-- **`dτ(v₁♯, v₂♯, ·)` is closed on each fibre.** Let `A` be a smooth atlas of `proj` with fibre
`F`, `hD` a `C^n` Ehresmann connection on `proj` with `1 ≤ n`, and `τ` a two-form on `M` that is
vertically closed for `proj`. Let `ι` be the inclusion of the fibre over a point `b` of the base
set of a chart `A.trivAt b'`, and `v₁ v₂` fields on `B` that are `C^1` at `b`, with horizontal
lifts `v₁♯ v₂♯`. Then the one-form on `F` that `dτ(v₁♯, v₂♯, ·)` pulls back to by `ι`, which takes
`w` at `y` to `dτ(v₁♯, v₂♯, dι w)` at `ι y`
(`TauCeti.IsEhresmannConnection.mpullback_interior_horizontalLiftField_apply`), is closed. -/
theorem mextDeriv_mpullback_interior_horizontalLiftField_eq_zero
    (hD : IsEhresmannConnection IM IB n proj D) (hn : 1 ≤ n) {A : MapFiber.Atlas F proj}
    (hA : A.IsContMDiff ∞ IB IF IM) {τ : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ) {b' b : B}
    (hb : b ∈ (A.trivAt b').baseSet) {v₁ v₂ : Π b : B, TangentSpace IB b}
    (hv₁ : ContMDiffAt IB IB.tangent 1 (T% v₁) b) (hv₂ : ContMDiffAt IB IB.tangent 1 (T% v₂) b) :
    mextDeriv (mpullback IF IM ((A.trivAt b').fiberInclusionMap hb)
      (((mextDeriv τ.val).interior (hD.horizontalLiftField v₁)).interior
        (hD.horizontalLiftField v₂))) = 0 := by
  have hproj : ContMDiff IM IB 2 proj := hA.contMDiff_proj.of_le (by simp)
  have hi : ContMDiff IF IM 2 ((A.trivAt b').fiberInclusionMap hb) :=
    ((A.trivAt b').contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b') hb).of_le
      (by simp)
  funext y
  have hpy : proj ((A.trivAt b').fiberInclusionMap hb y) = b :=
    (A.trivAt b').proj_fiberInclusionMap hb y
  -- The contracted form is `C^1` at the image of `y`.
  have hU {v : Π b : B, TangentSpace IB b} (hv : ContMDiffAt IB IB.tangent 1 (T% v) b) :=
    hD.contMDiffAt_one_horizontalLiftField hn (hproj ((A.trivAt b').fiberInclusionMap hb y))
      (by rwa [hpy])
  have hdτ := (isSmoothForm_def 1 _).mp
    (isSmoothForm_mextDeriv τ.isSmoothForm (n := 1) (by simp))
    ((A.trivAt b').fiberInclusionMap hb y)
  have hγ := RoughForm.contMDiffAt_interior (hU hv₂) (RoughForm.contMDiffAt_interior (hU hv₁) hdτ)
  rw [← mpullback_mextDeriv_at (hi y) hγ]
  ext w
  have hw : (fun i ↦ mfderiv IF IM ((A.trivAt b').fiberInclusionMap hb) y (w i)) =
      ![mfderiv IF IM ((A.trivAt b').fiberInclusionMap hb) y (w 0),
        mfderiv IF IM ((A.trivAt b').fiberInclusionMap hb) y (w 1)] := by
    funext i
    fin_cases i <;> rfl
  have hker (u : TangentSpace IF y) :
      mfderiv IF IM ((A.trivAt b').fiberInclusionMap hb) y u ∈
        (mfderiv IM IB proj ((A.trivAt b').fiberInclusionMap hb y)).ker :=
    (A.trivAt b').mfderiv_proj_mfderiv_fiberInclusionMap_apply (IM := IM) (IB := IB) hb y u
  rw [TauCeti.mpullback_apply, hw, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply]
  exact hD.mextDeriv_interior_horizontalLiftField_apply_eq_zero hn hproj hτ (by rwa [hpy])
    (by rwa [hpy]) (hker _) (hker _)

end Fiber

end TauCeti.IsEhresmannConnection
