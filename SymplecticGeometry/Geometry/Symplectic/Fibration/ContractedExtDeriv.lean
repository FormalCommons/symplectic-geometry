/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import SymplecticGeometry.Geometry.Manifold.Submersion.HorizontalLiftField
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Symplectic.Fibration.FiberCurvature
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import SymplecticGeometry.Geometry.Manifold.Submersion.Curvature
import SymplecticGeometry.Geometry.Manifold.Submersion.VerticalProjection
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.VectorField
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Interior
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import SymplecticGeometry.Geometry.Manifold.DeRham.PeriodicLoop

/-!
# The exterior derivative of a two-form, contracted with two horizontal lifts, on a fibre

Let `hD` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C^2` map `proj : M → B`, and `τ` a
two-form on `M` that is vertically closed for `proj`: `dτ(η₁, η₂, v) = 0` whenever `η₁` and `η₂`
are vertical. For fields `v₁ v₂` on `B` with horizontal lifts `v₁♯ v₂♯`, this file shows that
the one-form `γ = dτ(v₁♯, v₂♯, ·)` on `M` has an exterior derivative that vanishes on any two
vertical vectors. So the pull-back of `γ` to a fibre is closed. Read through a chart of a smooth
atlas of `proj`, this is the closedness of the one-form `y ↦ dτ(v₁♯, v₂♯, dι ·)` on the model
fibre `F`, where `ι` is the fibre inclusion of the chart
(`TauCeti.mpullback_interior_interior_apply` writes the pull-back in this form); it is the last
term of the curvature identity
`TauCeti.IsEhresmannConnection.apply_curvatureIn_eq_mvfderiv_sub_mextDeriv`.

Symplectic connections give such forms. Let `A` be a smooth atlas of `proj` whose model fibre
`F` is compact, `σ` a symplectic form on `F`, and `τ` a two-form on `M` that restricts to `σ` on
the fibres of `A`. Then the connection of `τ` is symplectic for `A` and `σ` exactly when `τ` is
vertically closed (`TauCeti.IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed`). If
moreover the coordinate changes of `A` preserve `σ`, every smooth connection that is symplectic
for `A` and `σ` is the connection of such a vertically closed `τ`
(`TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed`). The results
here need only vertical closedness, and `hD` may be any connection, not only that of `τ`.

Combined with that curvature identity, this shows that the curvature of a symplectic connection
is a symplectic vector field on each fibre: the curvature identity writes the contraction of `σ`
with the curvature read on the fibre as `dg - β`, where `g = τ(v₁♯, v₂♯)` and `β` is the
pull-back of `γ` to the fibre. Since `d(dg) = 0` (Tau Ceti's
`TauCeti.mextDeriv_mextDeriv_ofFunction`) and `dβ = 0`, the contraction is closed. For a
symplectic connection, the vertically closed `τ` is the one that
`TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed` gives.

On a preconnected fibre, a closed one-form whose periods on smooth periodic loops vanish is exact
(`TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero`), and a primitive of the
contraction of `σ` with a vector field is a Hamiltonian of that field (Tau Ceti's
`TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq`). So, for a symplectic
connection, the curvature on a fibre is Hamiltonian as soon as these periods vanish.

The proof that `dγ` vanishes on vertical vectors follows the discussion of symplectic
connections in Guillemin–Lerman–Sternberg
[GuilleminLermanSternberg1996], §1.4, and McDuff–Salamon [McDuffSalamon2017], §6.4. Extend two
vertical vectors to vertical fields `W₁ W₂`
(`TauCeti.IsEhresmannConnection.exists_mdifferentiableAt_verticalField`). Expand `d(dτ) = 0`
(Tau Ceti's `TauCeti.SmoothForm.mextDeriv_mextDeriv`) on `v₁♯, v₂♯, W₁, W₂` by the invariant
formula `TauCeti.mextDeriv_apply_three`. The brackets `[vᵢ♯, Wⱼ]` are vertical
(`TauCeti.IsEhresmannConnection.mlieBracket_horizontalLiftField_mem_ker`), so every term in which
`dτ` sees two vertical vectors vanishes
(`TauCeti.SmoothTwoForm.IsVerticallyClosed.mextDeriv_apply_eq_zero₁₂` and
`TauCeti.SmoothTwoForm.IsVerticallyClosed.mextDeriv_apply_eq_zero₀₂`). What is left is
`W₁(γ(W₂)) - W₂(γ(W₁)) - γ([W₁, W₂]) = 0`, which is `dγ(W₁, W₂)` by
`TauCeti.mextDeriv_apply_one`. On the fibre, Tau Ceti's `TauCeti.mpullback_mextDeriv_at` moves
the exterior derivative through the pull-back.

## Main results

* `TauCeti.IsEhresmannConnection.mextDeriv_interior_horizontalLiftField_apply_eq_zero`: for
  vertically closed `τ`, `dγ` vanishes on two vertical vectors.
* `TauCeti.IsEhresmannConnection.mextDeriv_mpullback_interior_horizontalLiftField_eq_zero`: the
  pull-back of `γ` by a fibre inclusion of a smooth atlas is closed.
* `TauCeti.IsEhresmannConnection.mextDeriv_interior_curvatureIn_eq_zero`: for the connection of a
  vertically closed `τ` that restricts to `σ`, the contraction of `σ` with the curvature read
  on a fibre is closed.
* `TauCeti.IsEhresmannConnection.IsSymplectic.mextDeriv_interior_curvatureIn_eq_zero` and
  `TauCeti.IsEhresmannConnection.IsSymplectic.smoothCurvatureIn_mem_symplecticVectorFields`: the
  same for a symplectic connection, whose curvature on each fibre is thus a symplectic vector
  field of `σ`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.exists_isHamiltonianVectorField_curvatureIn`: on a
  preconnected fibre, if the integrals of that closed one-form along all smooth `1`-periodic
  loops vanish, the curvature on the fibre is a Hamiltonian vector field of a smooth function.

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
  have hpx : ContMDiffAt IM IB 2 proj x := hproj x
  -- The brackets of the lifts with the vertical fields are vertical.
  have hbr {v : Π b : B, TangentSpace IB b} (hv : ContMDiffAt IB IB.tangent 1 (T% v) (proj x))
      {W : Π y : M, TangentSpace IM y} (hW : MDifferentiableAt IM IM.tangent (T% W) x)
      (hWv : ∀ y, W y ∈ (mfderiv IM IB proj y).ker) :
      mlieBracket IM (hD.horizontalLiftField v) W x ∈ (mfderiv IM IB proj x).ker :=
    hD.mlieBracket_horizontalLiftField_mem_ker hn hpx hv hW (.of_forall hWv)
  -- Expand `d(dτ) = 0` on `U₁, U₂, W₁, W₂`; only the terms of `dγ(W₁, W₂)` survive.
  have h := TauCeti.mextDeriv_apply_three hdτ hU₁ hU₂ hW₁ hW₂
  have hz₁ : (fun y ↦ mextDeriv τ.val y ![U₂ y, W₁ y, W₂ y]) = 0 :=
    funext fun y ↦ hτ.mextDeriv_apply_eq_zero₁₂ (hW₁v y) (hW₂v y) _
  have hz₂ : (fun y ↦ mextDeriv τ.val y ![U₁ y, W₁ y, W₂ y]) = 0 :=
    funext fun y ↦ hτ.mextDeriv_apply_eq_zero₁₂ (hW₁v y) (hW₂v y) _
  rw [SmoothForm.mextDeriv_mextDeriv, hz₁, hz₂, mvfderiv_zero,
    hτ.mextDeriv_apply_eq_zero₁₂ (hW₁v x) (hW₂v x),
    hτ.mextDeriv_apply_eq_zero₀₂ (hbr hv₁ hW₁ hW₁v) (hW₂v x),
    hτ.mextDeriv_apply_eq_zero₀₂ (hbr hv₁ hW₂ hW₂v) (hW₁v x),
    hτ.mextDeriv_apply_eq_zero₀₂ (hbr hv₂ hW₁ hW₁v) (hW₂v x),
    hτ.mextDeriv_apply_eq_zero₀₂ (hbr hv₂ hW₂ hW₂v) (hW₁v x),
    ContinuousAlternatingMap.map_vecCons_rotate (mextDeriv τ.val x) (mlieBracket IM W₁ W₂ x)] at h
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply,
    sub_zero, add_zero] at h
  linarith


section Fiber

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F]

/-- **`dτ(v₁♯, v₂♯, ·)` is closed on each fibre.** Let `A` be a smooth atlas of `proj` with fibre
`F`, `hD` a `C^n` Ehresmann connection on `proj` with `1 ≤ n`, and `τ` a two-form on `M` that is
vertically closed for `proj`. Let `ι` be the inclusion of the fibre over a point `b` of the base
set of a chart `A.trivAt b'`, and `v₁ v₂` fields on `B` that are `C^1` at `b`, with horizontal
lifts `v₁♯ v₂♯`. Then the one-form on `F` that `dτ(v₁♯, v₂♯, ·)` pulls back to by `ι`, which takes
`w` at `y` to `dτ(v₁♯, v₂♯, dι w)` at `ι y` (`TauCeti.mpullback_interior_interior_apply`), is
closed. -/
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

/-- **The curvature on a fibre is a symplectic vector field, for a vertically closed form.** Let
`A` be a smooth atlas of `proj` with fibre `F`, `τ` a two-form on `M` that restricts to `σ` on
the fibres of `A` and is vertically closed for `proj`, and `hD` the connection of `τ`, a `C^n`
Ehresmann connection with `2 ≤ n`. For a chart `e` of `A`, a point `b` of its base set and
`C^2` fields `v₁ v₂` on `B`, the contraction of `σ` with the curvature on the fibre over `b`,
read in `e`, is a closed one-form on `F`. -/
theorem mextDeriv_interior_curvatureIn_eq_zero {τ : SmoothTwoForm IM M}
    (hD : IsEhresmannConnection IM IB n proj (SmoothTwoForm.horizontalDistribution IB proj τ))
    (hn : 2 ≤ n) {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM)
    {σ : SmoothTwoForm IF F} (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    (hτσ : A.RestrictsTo σ τ) {b' b : B} (hb : b ∈ (A.trivAt b').baseSet)
    {v₁ v₂ : Π b : B, TangentSpace IB b} (hv₁ : ContMDiff IB IB.tangent 2 (T% v₁))
    (hv₂ : ContMDiff IB IB.tangent 2 (T% v₂)) :
    mextDeriv (RoughForm.interior (hD.curvatureIn IF (A.trivAt b') b v₁ v₂) σ.val) = 0 := by
  have hn₁ : 1 ≤ n := le_trans (by norm_num) hn
  have hproj : ContMDiff IM IB ∞ proj := hA.contMDiff_proj
  have hι : ContMDiff IF IM ∞ ((A.trivAt b').fiberInclusionMap hb) :=
    (A.trivAt b').contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b') hb
  -- The horizontal lifts are `C^2`, the connection being so.
  have hL {v : Π b : B, TangentSpace IB b} (hv : ContMDiff IB IB.tangent 2 (T% v)) :
      ContMDiff IM IM.tangent 2 (T% (hD.horizontalLiftField v)) := by
    rw [← hD.horizontalLiftField_of_le v hn]
    exact (hD.of_le hn).contMDiff_horizontalLiftField (hproj.of_le (by simp)) hv
  set g : F → ℝ := fun y ↦ τ.val ((A.trivAt b').fiberInclusionMap hb y)
    ![hD.horizontalLiftField v₁ ((A.trivAt b').fiberInclusionMap hb y),
      hD.horizontalLiftField v₂ ((A.trivAt b').fiberInclusionMap hb y)]
  set β := mpullback IF IM ((A.trivAt b').fiberInclusionMap hb)
    (((mextDeriv τ.val).interior (hD.horizontalLiftField v₁)).interior
      (hD.horizontalLiftField v₂)) with hβ_def
  have hg : ContMDiff IF 𝓘(ℝ) 2 g := by
    have := τ.contMDiff_apply (b := id) (hL hv₁) (hL hv₂)
    exact (by simpa using this : ContMDiff IM 𝓘(ℝ) 2 (fun x ↦ τ.val x
      ![hD.horizontalLiftField v₁ x, hD.horizontalLiftField v₂ x])).comp (hι.of_le (by simp))
  have hβ : IsSmoothForm IF 1 β :=
    (((isSmoothForm_mextDeriv τ.isSmoothForm (n := 1) (by simp)).interior
      ((hL hv₁).of_le (by simp))).interior ((hL hv₂).of_le (by simp))).mpullback
      (hι.of_le (by simp))
  have hdg : IsSmoothForm IF 1 (mextDeriv (RoughForm.ofFunction IF g)) :=
    isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.2 hg) (by norm_num)
  -- By the curvature identity, the contraction is `dg - β`.
  have hX : RoughForm.interior (hD.curvatureIn IF (A.trivAt b') b v₁ v₂) σ.val =
      mextDeriv (RoughForm.ofFunction IF g) - β := by
    funext y
    ext w
    rw [RoughForm.interior_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      mextDeriv_ofFunction_apply, hβ_def, mpullback_interior_interior_apply,
      ← mvfderiv_apply_eq_mfderiv_apply]
    exact hD.apply_curvatureIn_eq_mvfderiv_sub_mextDeriv hn₁ hA hτσ hb
      ((hv₁ b).of_le (by simp)) ((hv₂ b).of_le (by simp)) y w
  funext y
  rw [hX, mextDeriv_sub ((hdg.contDiffWithinAt_inChartAt_self y).differentiableWithinAt
      one_ne_zero) ((hβ.contDiffWithinAt_inChartAt_self y).differentiableWithinAt one_ne_zero),
    mextDeriv_mextDeriv_ofFunction hg,
    hD.mextDeriv_mpullback_interior_horizontalLiftField_eq_zero hn₁ hA hτ hb
      ((hv₁ b).of_le (by simp)) ((hv₂ b).of_le (by simp))]
  simp

section Symplectic

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] [CompactSpace F]

/-- **The curvature of a symplectic connection is symplectic on each fibre.** Let `A` be a smooth
atlas of `proj` with compact model fibre `F`, whose coordinate changes preserve a symplectic form
`σ` on `F`, and `hD` a smooth Ehresmann connection on `proj` that is symplectic for `A` and
`σ`. For a chart `e` of `A`, a point `b` of its base set and `C^2` fields `v₁ v₂` on `B`, the
contraction of `σ` with the curvature on the fibre over `b`, read in `e`, is a closed one-form
on `F`. -/
theorem IsSymplectic.mextDeriv_interior_curvatureIn_eq_zero
    {hD : IsEhresmannConnection IM IB ∞ proj D}
    {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM) {σ : SmoothTwoForm IF F}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hS : hD.IsSymplectic A σ) {b' b : B} (hb : b ∈ (A.trivAt b').baseSet)
    {v₁ v₂ : Π b : B, TangentSpace IB b} (hv₁ : ContMDiff IB IB.tangent 2 (T% v₁))
    (hv₂ : ContMDiff IB IB.tangent 2 (T% v₂)) :
    mextDeriv (RoughForm.interior (hD.curvatureIn IF (A.trivAt b') b v₁ v₂) σ.val) = 0 := by
  obtain ⟨τ, hτσ, hτ, rfl⟩ := hS.exists_restrictsTo_isVerticallyClosed hA hH hσ
  exact hD.mextDeriv_interior_curvatureIn_eq_zero (by simp) hA hτ hτσ hb hv₁ hv₂

/-- **The curvature of a symplectic connection is symplectic on each fibre**, for the curvature
as a smooth vector field. In the setting of
`TauCeti.IsEhresmannConnection.IsSymplectic.mextDeriv_interior_curvatureIn_eq_zero`, with smooth
fields `v₁ v₂` on `B`, the curvature on the fibre over `b` read in a chart is a symplectic vector
field of `σ`. -/
theorem IsSymplectic.smoothCurvatureIn_mem_symplecticVectorFields
    {hD : IsEhresmannConnection IM IB ∞ proj D}
    {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM) {σ : SmoothTwoForm IF F}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hS : hD.IsSymplectic A σ) {b' b : B} (hb : b ∈ (A.trivAt b').baseSet)
    {v₁ v₂ : Π b : B, TangentSpace IB b} (hv₁ : ContMDiff IB IB.tangent ∞ (T% v₁))
    (hv₂ : ContMDiff IB IB.tangent ∞ (T% v₂)) :
    hD.smoothCurvatureIn hA hv₁ hv₂ hb ∈ σ.symplecticVectorFields := by
  rw [SmoothTwoForm.mem_symplecticVectorFields_iff, coe_smoothCurvatureIn]
  exact hS.mextDeriv_interior_curvatureIn_eq_zero hA hH hσ hb (hv₁.of_le (by simp))
    (hv₂.of_le (by simp))

/-- **Vanishing periods make the curvature Hamiltonian.** In the setting of
`TauCeti.IsEhresmannConnection.IsSymplectic.smoothCurvatureIn_mem_symplecticVectorFields`, let the
compact model fibre `F` be preconnected. If the contraction of `σ` with the curvature on the fibre
over `b`, read in the chart `A.trivAt b'`, has integral zero over `[0, 1]` along every smooth
`1`-periodic curve in `F`, then that curvature is the Hamiltonian vector field of a smooth
function on `F`. -/
theorem IsSymplectic.exists_isHamiltonianVectorField_curvatureIn [FiniteDimensional ℝ EF]
    [T2Space F] [PreconnectedSpace F] {hD : IsEhresmannConnection IM IB ∞ proj D}
    {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM) {σ : SmoothTwoForm IF F}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hS : hD.IsSymplectic A σ) {b' b : B} (hb : b ∈ (A.trivAt b').baseSet)
    {v₁ v₂ : Π b : B, TangentSpace IB b} (hv₁ : ContMDiff IB IB.tangent ∞ (T% v₁))
    (hv₂ : ContMDiff IB IB.tangent ∞ (T% v₂))
    (hper : ∀ c : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) IF ∞ c → Function.Periodic c 1 →
      pathIntegral (RoughForm.interior (hD.curvatureIn IF (A.trivAt b') b v₁ v₂) σ.val) c 0 1 =
        0) :
    ∃ f : F → ℝ, ContMDiff IF 𝓘(ℝ) ∞ f ∧
      σ.IsHamiltonianVectorField f (hD.curvatureIn IF (A.trivAt b') b v₁ v₂) := by
  have hc : σ.interiorₗ (hD.smoothCurvatureIn hA hv₁ hv₂ hb) ∈ closedForms IF F 1 :=
    (mem_closedForms IF _).2 <| by
      rw [SmoothTwoForm.coe_interiorₗ]
      exact SmoothTwoForm.mem_symplecticVectorFields_iff.1 <|
        hS.smoothCurvatureIn_mem_symplecticVectorFields hA hH hσ hb hv₁ hv₂
  have he : σ.interiorₗ (hD.smoothCurvatureIn hA hv₁ hv₂ hb) ∈ exactForms IF F 1 :=
    (mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero hc).2 fun c hc hcp ↦ by
      rw [SmoothTwoForm.coe_interiorₗ, coe_smoothCurvatureIn]
      exact hper c hc hcp
  obtain ⟨f, hf, hdf⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms IF he
  refine ⟨f, hf, ?_⟩
  rw [SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq,
    ← coe_smoothCurvatureIn hD hA hv₁ hv₂ hb, hdf, SmoothTwoForm.coe_interiorₗ]

end Symplectic

end Fiber

end TauCeti.IsEhresmannConnection
