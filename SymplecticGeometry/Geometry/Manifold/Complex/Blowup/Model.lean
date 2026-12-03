/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import SymplecticGeometry.Algebra.Notation.Pi.Basic
public import TauCeti.Analysis.Calculus.ContDiff.Pi
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Instances.Cylinder
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Topology.Algebra.Projectivization
import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Instances.Projectivization
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.LinearAlgebra.Projectivization.Basic
import TauCeti.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The model blowup of `ℂⁿ⁺¹` at the origin

For `n : ℕ` and `E := Fin (n + 1) → ℂ`, the blowup of `E` at `0` is the incidence set of the pairs
`(ℓ, z) ∈ ℙ ℂ E × E` with `z` on the line `ℓ`, as in McDuff–Salamon (7.1.1). It comes with the
projection `pr` to `ℙ ℂ E` and the blowdown map to `E`; the blowdown is a bijection off the
exceptional divisor, the fibre `ℙ ℂ E × {0}` over the origin.

This file sets up the incidence set with its subspace topology, the two projections, the
exceptional divisor, and the `n + 1` charts of McDuff–Salamon, Exercise 7.1.2 (i), with the
transitions between them, and makes the incidence set a complex manifold on which both
projections, and the inclusion into `ℙ ℂ E × E`, are holomorphic. Off the divisor, the
blowdown is a biholomorphism onto the nonzero vectors of `E`.

## Main definitions and results

* `SymplecticGeometry.blowupModel n`: the incidence set in `ℙ ℂ E × E`, and
  `SymplecticGeometry.isClosed_blowupModel`: it is closed (Tau Ceti's
  `Projectivization.isClosed_setOfPred_mem_submodule`).
* `SymplecticGeometry.BlowupModel n`: the incidence set as a type, with the subspace topology.
* `SymplecticGeometry.BlowupModel.pr` and `SymplecticGeometry.BlowupModel.blowdown`: the
  continuous projections to `ℙ ℂ E` and to `E`.
* `SymplecticGeometry.BlowupModel.exceptionalDivisor n`: the fibre of the blowdown over `0`,
  which is the range of the zero section `SymplecticGeometry.BlowupModel.zeroSection`
  (`SymplecticGeometry.BlowupModel.exceptionalDivisor_eq_range`).
* `SymplecticGeometry.BlowupModel.offDivisorOpens n`: the complement of the exceptional divisor,
  as an open set.
* `SymplecticGeometry.BlowupModel.dense_exceptionalDivisor_compl`: the complement of the
  exceptional divisor is dense, since `(ℓ, t • v)` tends to `(ℓ, 0)` as `t → 0`.
* `SymplecticGeometry.BlowupModel.closedNbhd n ε` (`L(ε)`) and
  `SymplecticGeometry.BlowupModel.openNbhd n ε`: the points whose blowdown `z` has Euclidean norm
  `‖complexToRealEuclidean _ z‖ ≤ ε`, resp. `< ε` (the norm of `E` itself is the sup norm). The
  first is compact (`isCompact_closedNbhd`, since `ℙ ℂ E` is compact and the model is closed in
  `ℙ ℂ E × E`), the second open, and both contain the exceptional divisor for `0 < ε`. The divisor
  is their intersection (`biInter_gt_closedNbhd`), and since `L(1)` is compact every
  neighbourhood of it contains some `L(ε)` (`exists_closedNbhd_subset`, `exists_openNbhd_subset`,
  by `TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet`): the open sets `L(ε)` form
  a basis of neighbourhoods of the divisor (`hasBasis_nhdsSet_exceptionalDivisor`). In the
  Hermitian space `EuclideanSpace ℂ (Fin (n + 1))`, `openNbhd n ε` is the preimage of the open
  ball of radius `ε` (`mem_openNbhd_iff_mem_ball`).
* `SymplecticGeometry.BlowupModel.openNbhdOpens n ε`: `openNbhd n ε`, as an open subset of the
  model, and `SymplecticGeometry.BlowupModel.openNbhdComplDivisor n ε`: `openNbhd n ε ∖ Z`, as an
  open subset of the model, the meet of the former and `offDivisorOpens n`.
* `SymplecticGeometry.BlowupModel.blowupModelChart i`, for `i : Fin (n + 1)`: the chart of the
  blowup over Tau Ceti's affine open `Projectivization.affineOpen i`, onto all of `E`. At the place
  `i` it records `z i`, and at the others the affine coordinates `Projectivization.affineChart i ℓ`
  of the line; its inverse is `w ↦ ([update w i 1], w i • update w i 1)`. In this chart the
  blowdown is `z i = w i`, `z j = w i * w j` (`blowdown_blowupModelChart_symm_apply`).
* `SymplecticGeometry.BlowupModel.blowupModelChart_symm_trans_source` and
  `SymplecticGeometry.BlowupModel.blowupModelChart_symm_trans_apply`: the transition from the
  chart `i` to the chart `k`. For `k ≠ i` it is defined where `w k ≠ 0`, and sends `w` to `w'`
  with `w' k = w i * w k` and `w' j = v j / w k` for `j ≠ k`, where `v = update w i 1`.
* `SymplecticGeometry.BlowupModel.instChartedSpace` and
  `SymplecticGeometry.BlowupModel.instIsManifold`: these charts form an atlas modelled on `E`, whose
  transitions are analytic, so the blowup is a complex manifold of dimension `n + 1` (a `C^r`
  manifold for every `r`). The chart at `p` is taken at the index Tau Ceti's atlas of `ℙ ℂ E` uses
  at `p.pr`. Instance search finds `T2Space` and `SecondCountableTopology` from the subspace.
* `SymplecticGeometry.BlowupModel.contMDiff_iff_forall_contMDiff_comp_blowupModelChart_symm`: a
  map out of the blowup is `C^r` exactly when it is `C^r` read in each chart, and
  `SymplecticGeometry.BlowupModel.contMDiffAt_iff_contMDiffAt_comp_blowupModelChart_symm`: the
  same at one point of the source of a chart.
* `SymplecticGeometry.BlowupModel.contMDiffAt_iff_contMDiffAt_pr_comp_and_blowdown_comp`: a map
  into the blowup is `C^r` at a point, for `r ≥ 1`, exactly when its two projections are.
* `SymplecticGeometry.BlowupModel.contMDiffAt_real_iff_contMDiffAt_pr_comp_and_blowdown_comp`:
  the same for the real structures, for maps out of a real manifold and every `r`.
* `SymplecticGeometry.BlowupModel.contMDiff_pr`, `SymplecticGeometry.BlowupModel.contMDiff_blowdown`
  and `SymplecticGeometry.BlowupModel.contMDiff_blowupModel_val`: the projection to `ℙ ℂ E`, the
  blowdown and the inclusion into `ℙ ℂ E × E` are holomorphic.
* `SymplecticGeometry.BlowupModel.contMDiff_zeroSection`: the zero section is holomorphic, since
  composed with the inclusion into `ℙ ℂ E × E` it is `ℓ ↦ (ℓ, 0)`.
* `SymplecticGeometry.BlowupModel.isSmoothEmbedding_blowupModel_val`: the inclusion into
  `ℙ ℂ E × E` is a holomorphic embedding (`Manifold.IsSmoothEmbedding`), and
  `SymplecticGeometry.BlowupModel.isMAnalyticSubmanifold_blowupModel`: so the incidence set is a
  complex submanifold of `ℙ ℂ E × E` of dimension `n + 1` (Tau Ceti's
  `TauCeti.IsMAnalyticSubmanifold`).
* `SymplecticGeometry.BlowupModel.mfderiv_pr_eq_zero_and_mfderiv_blowdown_eq_zero_iff`: a real
  tangent vector of the blowup on which the real differentials of `pr` and of the blowdown both
  vanish is zero, since the real differential of the inclusion is injective (Tau Ceti's
  `TauCeti.injective_mfderiv_restrictScalars`).
* `SymplecticGeometry.BlowupModel.blowdownDiffeomorph n`: off the exceptional divisor, the blowdown
  is a biholomorphism of open subsets onto Tau Ceti's `TauCeti.puncturedSpace E`, with inverse
  `z ↦ ([z], z)`, the point `SymplecticGeometry.BlowupModel.ofNeZero`
  (`coe_blowdownDiffeomorph`, `blowdownDiffeomorph_symm_apply`).
* `SymplecticGeometry.BlowupModel.isLocalDiffeomorphAt_blowdown`: so the blowdown is a local
  biholomorphism at each point off the divisor.
* `SymplecticGeometry.BlowupModel.isPseudoholomorphic_ofComplexManifold_blowdown`: the blowdown
  is pseudoholomorphic for the almost complex structures of the complex manifolds `BlowupModel n`
  and `E`, by Tau Ceti's `TauCeti.isPseudoholomorphic_ofComplexManifold_iff`; so is the projection
  (`SymplecticGeometry.BlowupModel.isPseudoholomorphic_ofComplexManifold_pr`), to the structure of
  the complex manifold `ℙ ℂ E`.
* `SymplecticGeometry.BlowupModel.isRegularPoint_pr` and
  `SymplecticGeometry.BlowupModel.isRegularPoint_pr_real`: every point of the model, the
  exceptional divisor included, is a regular point of the projection, for the complex and for the
  real models.
* `SymplecticGeometry.BlowupModel.blowdownDiffeomorphDimOne`: for `n = 0`, where `ℙ ℂ E` is a
  point, the blowdown is a biholomorphism of `BlowupModel 0` onto `E = Fin 1 → ℂ`, since it is
  the chart `blowupModelChart 0` (`blowupModelChart_zero_eq_blowdown`), whose source and target
  are the whole spaces.

## Implementation notes

The atlas, the choice of `chartAt`, the proof of the manifold instance by
`isManifold_of_contDiffOn`, and the smoothness of the charts and of their inverses follow Tau Ceti's
`Projectivization.instChartedSpace`, `Projectivization.instIsManifold`,
`Projectivization.contMDiffOn_affineChart` and `Projectivization.contMDiff_affineChart_symm`
(`TauCeti.Geometry.Manifold.Instances.Projectivization`). The projection is shown holomorphic by
Tau Ceti's `Projectivization.contMDiffAt_of_eventually_eq_mk`.

The inclusion is an immersion by Tau Ceti's `ContMDiffOn.isImmersionAt_of_comp_eventuallyEq_id`:
near a point whose line lies in `affineOpen i`, reading the chart `i` on `ℙ ℂ E × E` and applying
its inverse gives a holomorphic left inverse. The submanifold statement then follows from Tau
Ceti's `Manifold.IsSmoothEmbedding.isMAnalyticSubmanifold_range`.

Dually, the projection is regular at a point `p` by Tau Ceti's
`TauCeti.isRegularPoint_of_comp_eventuallyEq_id`: if the line of `p` lies in `affineOpen i`, then
the inverse of the chart `i`, applied to the affine coordinates of a line `ℓ` with the coordinate
`i` of `p` inserted at `i`, is a holomorphic section of the projection near `p.pr` through `p`.
The real statement follows by the library's `TauCeti.IsRegularPoint.restrictScalars'`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.1.
* [P. Griffiths, J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 1, §4.
* R. Gompf, A. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS (1999), §8.2.
-/

public section

open Projectivization Filter Topology
open scoped LinearAlgebra.Projectivization

namespace SymplecticGeometry

variable (n : ℕ)

/-- The incidence set of the blowup of `ℂⁿ⁺¹` at the origin: the pairs `(ℓ, z)` of a complex line
`ℓ` through the origin and a vector `z` on it. -/
def blowupModel : Set (ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) :=
  {p | p.2 ∈ p.1.submodule}

variable {n} in
@[simp]
theorem mem_blowupModel_iff {p : ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)} :
    p ∈ blowupModel n ↔ p.2 ∈ p.1.submodule :=
  Iff.rfl

/-- The incidence set of the blowup is closed in `ℙ ℂ E × E`. -/
theorem isClosed_blowupModel : IsClosed (blowupModel n) :=
  isClosed_setOfPred_mem_submodule

/-- The blowup of `ℂⁿ⁺¹` at the origin, as the incidence set `blowupModel n` with the subspace
topology. -/
abbrev BlowupModel : Type := blowupModel n

namespace BlowupModel

variable {n}

/-- The projection of the blowup to the projective space: `(ℓ, z) ↦ ℓ`. -/
def pr (p : BlowupModel n) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  p.val.fst

/-- The blowdown map of the blowup to `ℂⁿ⁺¹`: `(ℓ, z) ↦ z`. -/
def blowdown (p : BlowupModel n) : Fin (n + 1) → ℂ :=
  p.val.snd

theorem pr_def (p : BlowupModel n) : p.pr = p.val.1 :=
  (rfl)

theorem blowdown_def (p : BlowupModel n) : p.blowdown = p.val.2 :=
  (rfl)

@[simp]
theorem pr_mk (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ) (h : (ℓ, z) ∈ blowupModel n) :
    pr ⟨(ℓ, z), h⟩ = ℓ :=
  (rfl)

@[simp]
theorem blowdown_mk (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ)
    (h : (ℓ, z) ∈ blowupModel n) : blowdown ⟨(ℓ, z), h⟩ = z :=
  (rfl)

theorem blowdown_mem_submodule (p : BlowupModel n) : p.blowdown ∈ p.pr.submodule :=
  p.property

/-- A point of the blowup is determined by its projection and its blowdown. -/
theorem ext {p q : BlowupModel n} (h₁ : p.pr = q.pr) (h₂ : p.blowdown = q.blowdown) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

@[fun_prop, continuity]
theorem continuous_pr : Continuous (pr : BlowupModel n → ℙ ℂ (Fin (n + 1) → ℂ)) :=
  continuous_fst.comp continuous_subtypeVal

@[fun_prop, continuity]
theorem continuous_blowdown : Continuous (blowdown : BlowupModel n → Fin (n + 1) → ℂ) :=
  continuous_snd.comp continuous_subtypeVal

variable (n) in
/-- The exceptional divisor of the blowup: the fibre `{(ℓ, 0)}` of the blowdown over the
origin. -/
def exceptionalDivisor : Set (BlowupModel n) :=
  {p | p.blowdown = 0}

@[simp]
theorem mem_exceptionalDivisor_iff {p : BlowupModel n} :
    p ∈ exceptionalDivisor n ↔ p.blowdown = 0 :=
  Iff.rfl

theorem isClosed_exceptionalDivisor : IsClosed (exceptionalDivisor n) :=
  isClosed_eq continuous_blowdown continuous_const

variable (n) in
/-- The complement of the exceptional divisor, as an open set of the blowup. -/
def offDivisorOpens : TopologicalSpace.Opens (BlowupModel n) :=
  ⟨(exceptionalDivisor n)ᶜ, isClosed_exceptionalDivisor.isOpen_compl⟩

theorem offDivisorOpens_def :
    offDivisorOpens n = ⟨(exceptionalDivisor n)ᶜ, isClosed_exceptionalDivisor.isOpen_compl⟩ :=
  (rfl)

@[simp]
theorem coe_offDivisorOpens :
    (offDivisorOpens n : Set (BlowupModel n)) = (exceptionalDivisor n)ᶜ := by
  rw [offDivisorOpens_def, TopologicalSpace.Opens.coe_mk]

@[simp]
theorem mem_offDivisorOpens {p : BlowupModel n} :
    p ∈ offDivisorOpens n ↔ p ∉ exceptionalDivisor n := by
  rw [← SetLike.mem_coe, coe_offDivisorOpens, Set.mem_compl_iff]

/-- A point of the blowup is off the exceptional divisor exactly when its blowdown is nonzero. -/
theorem mem_offDivisorOpens_iff_blowdown_ne_zero {p : BlowupModel n} :
    p ∈ offDivisorOpens n ↔ p.blowdown ≠ 0 := by
  rw [mem_offDivisorOpens, mem_exceptionalDivisor_iff]

/-- The zero section of the blowup over the projective space: `ℓ ↦ (ℓ, 0)`. -/
def zeroSection (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) : BlowupModel n :=
  ⟨(ℓ, 0), ℓ.submodule.zero_mem⟩

@[simp]
theorem coe_zeroSection (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (zeroSection ℓ : ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) = (ℓ, 0) :=
  (rfl)

@[simp]
theorem pr_zeroSection (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) : (zeroSection ℓ).pr = ℓ :=
  (rfl)

@[simp]
theorem blowdown_zeroSection (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) : (zeroSection ℓ).blowdown = 0 :=
  (rfl)

theorem zeroSection_injective :
    Function.Injective (zeroSection : ℙ ℂ (Fin (n + 1) → ℂ) → BlowupModel n) :=
  fun ℓ ℓ' h => by simpa using congrArg pr h

@[fun_prop, continuity]
theorem continuous_zeroSection :
    Continuous (zeroSection : ℙ ℂ (Fin (n + 1) → ℂ) → BlowupModel n) :=
  (Continuous.prodMk_left _).subtype_mk _

/-- The zero section is a topological embedding of `ℙ ℂ (Fin (n + 1) → ℂ)` into the blowup, since
`pr` is a continuous left inverse of it. -/
theorem isEmbedding_zeroSection :
    Topology.IsEmbedding (zeroSection : ℙ ℂ (Fin (n + 1) → ℂ) → BlowupModel n) :=
  Function.LeftInverse.isEmbedding (f := pr) pr_zeroSection continuous_pr continuous_zeroSection

/-- The exceptional divisor is the image of the zero section. -/
theorem exceptionalDivisor_eq_range : exceptionalDivisor n = Set.range zeroSection := by
  ext p
  refine ⟨fun hp => ⟨p.pr, ?_⟩, ?_⟩
  · exact ext rfl (mem_exceptionalDivisor_iff.1 hp).symm
  · rintro ⟨ℓ, rfl⟩
    exact blowdown_zeroSection ℓ

/-- The complement of the exceptional divisor is dense in the blowup: a point `(ℓ, 0)` is the
limit of `(ℓ, t • v)` as `t → 0`, for `v` spanning `ℓ`. -/
theorem dense_exceptionalDivisor_compl : Dense (exceptionalDivisor n)ᶜ := by
  intro p
  by_cases hp : p.blowdown = 0
  · have hrep : p.pr.rep ∈ p.pr.submodule := mem_submodule_iff.2 fun _ => mk_rep _
    let γ : ℂ → BlowupModel n := fun t => ⟨(p.pr, t • p.pr.rep), p.pr.submodule.smul_mem t hrep⟩
    have hγ : Continuous γ :=
      (continuous_const.prodMk (continuous_id.smul continuous_const)).subtype_mk _
    have h0 : γ 0 = p := ext rfl (by simp [γ, hp])
    rw [← h0]
    refine mem_closure_of_tendsto (hγ.continuousAt.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact fun h => smul_ne_zero ht p.pr.rep_ne_zero
      ((blowdown_mk _ _ _).symm.trans (mem_exceptionalDivisor_iff.1 h))
  · exact subset_closure hp

/-! ### The neighbourhoods `L(ε)` of the exceptional divisor -/

section Nbhd

open Set TauCeti

variable (n) in
/-- `L(ε)`: the points of the model blowup whose blowdown has Euclidean norm at most `ε`. -/
def closedNbhd (ε : ℝ) : Set (BlowupModel n) :=
  blowdown ⁻¹' {z | ‖complexToRealEuclidean (Fin (n + 1)) z‖ ≤ ε}

variable (n) in
/-- The points of the model blowup whose blowdown has Euclidean norm less than `ε`. -/
def openNbhd (ε : ℝ) : Set (BlowupModel n) :=
  blowdown ⁻¹' {z | ‖complexToRealEuclidean (Fin (n + 1)) z‖ < ε}

@[simp]
theorem mem_closedNbhd_iff {ε : ℝ} {p : BlowupModel n} :
    p ∈ closedNbhd n ε ↔ ‖complexToRealEuclidean (Fin (n + 1)) p.blowdown‖ ≤ ε :=
  Iff.rfl

theorem notMem_closedNbhd_iff {ε : ℝ} {p : BlowupModel n} :
    p ∉ closedNbhd n ε ↔ ε < ‖complexToRealEuclidean (Fin (n + 1)) p.blowdown‖ :=
  mem_closedNbhd_iff.not.trans not_le

@[simp]
theorem mem_openNbhd_iff {ε : ℝ} {p : BlowupModel n} :
    p ∈ openNbhd n ε ↔ ‖complexToRealEuclidean (Fin (n + 1)) p.blowdown‖ < ε :=
  Iff.rfl

/-- A point lies in `openNbhd n ε` exactly when its blowdown, read in the Hermitian space
`EuclideanSpace ℂ (Fin (n + 1))`, lies in the open ball of radius `ε` about `0`. -/
theorem mem_openNbhd_iff_mem_ball {ε : ℝ} {p : BlowupModel n} :
    p ∈ openNbhd n ε ↔
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm p.blowdown ∈ Metric.ball 0 ε := by
  rw [mem_openNbhd_iff, norm_complexToRealEuclidean, mem_ball_zero_iff,
    PiLp.continuousLinearEquiv_symm_apply]

theorem openNbhd_subset_closedNbhd (ε : ℝ) : openNbhd n ε ⊆ closedNbhd n ε :=
  fun _ hp ↦ (mem_closedNbhd_iff).2 (mem_openNbhd_iff.1 hp).le

/-- For a continuous map `f` into the model and a continuous radius `c`, the points `x` with
`f x ∈ closedNbhd n (c x)` form a closed set. -/
theorem isClosed_setOfPred_mem_closedNbhd {X : Type*} [TopologicalSpace X] {f : X → BlowupModel n}
    {c : X → ℝ} (hf : Continuous f) (hc : Continuous c) :
    IsClosed {x | f x ∈ closedNbhd n (c x)} := by
  simp only [mem_closedNbhd_iff]
  exact isClosed_le ((complexToRealEuclidean (Fin (n + 1))).continuous.comp
    (continuous_blowdown.comp hf)).norm hc

/-- For a continuous map `f` into the model and a continuous radius `c`, the points `x` with
`f x ∈ openNbhd n (c x)` form an open set. -/
theorem isOpen_setOfPred_mem_openNbhd {X : Type*} [TopologicalSpace X] {f : X → BlowupModel n}
    {c : X → ℝ} (hf : Continuous f) (hc : Continuous c) :
    IsOpen {x | f x ∈ openNbhd n (c x)} := by
  simp only [mem_openNbhd_iff]
  exact isOpen_lt ((complexToRealEuclidean (Fin (n + 1))).continuous.comp
    (continuous_blowdown.comp hf)).norm hc

theorem isOpen_openNbhd (ε : ℝ) : IsOpen (openNbhd n ε) :=
  isOpen_setOfPred_mem_openNbhd continuous_id continuous_const

theorem isClosed_closedNbhd (ε : ℝ) : IsClosed (closedNbhd n ε) :=
  isClosed_setOfPred_mem_closedNbhd continuous_id continuous_const

/-- `L(ε)` is compact: it is the part of the closed incidence set lying over a compact subset of
`ℙ ℂ E × E`. -/
theorem isCompact_closedNbhd (ε : ℝ) : IsCompact (closedNbhd n ε) := by
  have hK : IsCompact {z : Fin (n + 1) → ℂ | ‖complexToRealEuclidean (Fin (n + 1)) z‖ ≤ ε} := by
    have := (complexToRealEuclidean (Fin (n + 1))).toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1) ⊕ Fin (n + 1))) ε)
    simpa [Metric.closedBall, Set.preimage] using this
  have h : closedNbhd n ε = Subtype.val ⁻¹' (univ ×ˢ
      {z : Fin (n + 1) → ℂ | ‖complexToRealEuclidean (Fin (n + 1)) z‖ ≤ ε}) := by
    ext p
    simp [blowdown_def]
  rw [h]
  exact (isClosed_blowupModel n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ.prod hK)

/-- Over a compact space `X`, for a continuous radius `c`, the pairs `(x, p)` with
`p ∈ closedNbhd n (c x)` form a compact subset of `X × BlowupModel n`. -/
theorem isCompact_setOfPred_mem_closedNbhd {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {c : X → ℝ} (hc : Continuous c) :
    IsCompact {q : X × BlowupModel n | q.2 ∈ closedNbhd n (c q.1)} := by
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  exact (isCompact_univ.prod (isCompact_closedNbhd (n := n) C)).of_isClosed_subset
    (isClosed_setOfPred_mem_closedNbhd continuous_snd (hc.comp continuous_fst))
    fun q hq ↦ ⟨mem_univ _,
      mem_closedNbhd_iff.2 ((mem_closedNbhd_iff.1 hq).trans (hC ⟨q.1, rfl⟩))⟩

/-- For `0 < ε`, the exceptional divisor lies in the open neighbourhood of radius `ε`. -/
theorem exceptionalDivisor_subset_openNbhd {ε : ℝ} (hε : 0 < ε) :
    exceptionalDivisor n ⊆ openNbhd n ε := fun p hp ↦ by
  rw [mem_exceptionalDivisor_iff] at hp
  simpa [hp] using hε

/-- For `0 < ε`, the point `zeroSection ℓ` of the exceptional divisor lies in the open
neighbourhood of radius `ε`. -/
theorem zeroSection_mem_openNbhd {ε : ℝ} (hε : 0 < ε) (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) :
    zeroSection ℓ ∈ openNbhd n ε :=
  exceptionalDivisor_subset_openNbhd hε (exceptionalDivisor_eq_range ▸ ⟨ℓ, rfl⟩)

/-- For `0 < ε`, the exceptional divisor lies in `L(ε)`. -/
theorem exceptionalDivisor_subset_closedNbhd {ε : ℝ} (hε : 0 < ε) :
    exceptionalDivisor n ⊆ closedNbhd n ε :=
  (exceptionalDivisor_subset_openNbhd hε).trans (openNbhd_subset_closedNbhd ε)

@[gcongr]
theorem closedNbhd_mono {ε ε' : ℝ} (h : ε ≤ ε') : closedNbhd n ε ⊆ closedNbhd n ε' :=
  fun _ hp ↦ (mem_closedNbhd_iff).2 ((mem_closedNbhd_iff.1 hp).trans h)

@[gcongr]
theorem openNbhd_mono {ε ε' : ℝ} (h : ε ≤ ε') : openNbhd n ε ⊆ openNbhd n ε' :=
  fun _ hp ↦ (mem_openNbhd_iff).2 ((mem_openNbhd_iff.1 hp).trans_le h)

/-- For `a < b`, the closed neighbourhood of radius `a` lies in the open one of radius `b`. -/
theorem closedNbhd_subset_openNbhd {a b : ℝ} (h : a < b) : closedNbhd n a ⊆ openNbhd n b :=
  fun _ hp ↦ (mem_openNbhd_iff).2 ((mem_closedNbhd_iff.1 hp).trans_lt h)

/-- The exceptional divisor is the intersection of the sets `L(ε)` over all `0 < ε`. -/
theorem biInter_gt_closedNbhd :
    ⋂ ε > (0 : ℝ), closedNbhd n ε = exceptionalDivisor n := by
  ext p
  simp only [mem_iInter, mem_closedNbhd_iff, mem_exceptionalDivisor_iff]
  refine ⟨fun h ↦ ?_, fun h ε hε ↦ by simpa [h] using hε.le⟩
  have h0 : ‖complexToRealEuclidean (Fin (n + 1)) p.blowdown‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h ε hε) (norm_nonneg _)
  simpa using h0

/-- The sets `L(ε)` shrink to the exceptional divisor: every neighbourhood of the divisor
contains `L(ε)` for some `0 < ε`. -/
theorem exists_closedNbhd_subset {U : Set (BlowupModel n)}
    (hU : U ∈ 𝓝ˢ (exceptionalDivisor n)) : ∃ ε, 0 < ε ∧ closedNbhd n ε ⊆ U :=
  TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet zero_lt_one
    (isCompact_closedNbhd (n := n) 1)
    ((complexToRealEuclidean (Fin (n + 1))).continuous.comp
      continuous_blowdown).norm.continuousOn
    (fun p hp ↦ norm_pos_iff.2 (by simpa [mem_exceptionalDivisor_iff] using hp)) hU

/-- Every neighbourhood of the exceptional divisor contains `openNbhd n ε` for some `0 < ε`. -/
theorem exists_openNbhd_subset {U : Set (BlowupModel n)}
    (hU : U ∈ 𝓝ˢ (exceptionalDivisor n)) : ∃ ε, 0 < ε ∧ openNbhd n ε ⊆ U :=
  (exists_closedNbhd_subset hU).imp fun _ h ↦ ⟨h.1, (openNbhd_subset_closedNbhd _).trans h.2⟩

/-- The sets `openNbhd n ε`, for `0 < ε`, form a basis of neighbourhoods of the exceptional
divisor. -/
theorem hasBasis_nhdsSet_exceptionalDivisor :
    (𝓝ˢ (exceptionalDivisor n)).HasBasis (0 < ·) (openNbhd n) :=
  ⟨fun _ ↦ ⟨exists_openNbhd_subset, fun ⟨ε, hε, hU⟩ ↦ Filter.mem_of_superset
    ((isOpen_openNbhd ε).mem_nhdsSet.2 (exceptionalDivisor_subset_openNbhd hε)) hU⟩⟩

variable (n) in
/-- `openNbhd n ε`: the points of the model blowup whose blowdown has Euclidean norm less than
`ε`, as an open subset. -/
def openNbhdOpens (ε : ℝ) : TopologicalSpace.Opens (BlowupModel n) :=
  ⟨openNbhd n ε, isOpen_openNbhd ε⟩

@[simp]
theorem coe_openNbhdOpens (ε : ℝ) : (openNbhdOpens n ε : Set (BlowupModel n)) = openNbhd n ε :=
  (rfl)

@[simp]
theorem mem_openNbhdOpens_iff {ε : ℝ} {p : BlowupModel n} :
    p ∈ openNbhdOpens n ε ↔ p ∈ openNbhd n ε :=
  Iff.rfl

/-- Over a compact space `X`, for a continuous radius `c` with `c x < r`, the pairs `(x, p)` of
`X × openNbhdOpens n r` with `p ∈ closedNbhd n (c x)` form a compact set. -/
theorem isCompact_setOf_mem_closedNbhd_openNbhdOpens {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {c : X → ℝ} {r : ℝ} (hc : Continuous c) (hcr : ∀ x, c x < r) :
    IsCompact {q : X × openNbhdOpens n r | (q.2 : BlowupModel n) ∈ closedNbhd n (c q.1)} := by
  rw [(IsEmbedding.id.prodMap IsEmbedding.subtypeVal).isCompact_iff]
  convert isCompact_setOfPred_mem_closedNbhd (n := n) hc using 1
  refine Subset.antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hq
  · exact ⟨(q.1, ⟨q.2, mem_openNbhdOpens_iff.2 (closedNbhd_subset_openNbhd (hcr q.1) hq)⟩),
      hq, rfl⟩

variable (n) in
/-- `openNbhd n ε ∖ Z`: the points of the model blowup off the exceptional divisor whose
blowdown has Euclidean norm less than `ε`, as an open subset: the intersection of
`openNbhdOpens n ε` with `offDivisorOpens n`. -/
noncomputable def openNbhdComplDivisor (ε : ℝ) : TopologicalSpace.Opens (BlowupModel n) :=
  openNbhdOpens n ε ⊓ offDivisorOpens n

theorem openNbhdComplDivisor_def (ε : ℝ) :
    openNbhdComplDivisor n ε = openNbhdOpens n ε ⊓ offDivisorOpens n :=
  (rfl)

@[simp]
theorem coe_openNbhdComplDivisor (ε : ℝ) :
    (openNbhdComplDivisor n ε : Set (BlowupModel n)) = openNbhd n ε \ exceptionalDivisor n := by
  rw [openNbhdComplDivisor_def, TopologicalSpace.Opens.coe_inf, coe_openNbhdOpens,
    coe_offDivisorOpens, Set.sdiff_eq]

@[simp]
theorem mem_openNbhdComplDivisor_iff {ε : ℝ} {p : BlowupModel n} :
    p ∈ openNbhdComplDivisor n ε ↔ p ∈ openNbhd n ε ∧ p ∉ exceptionalDivisor n := by
  rw [← SetLike.mem_coe, coe_openNbhdComplDivisor, Set.mem_sdiff]

/-- `openNbhdComplDivisor n ε` lies in the complement `offDivisorOpens n` of the divisor. -/
theorem openNbhdComplDivisor_le_offDivisorOpens (ε : ℝ) :
    openNbhdComplDivisor n ε ≤ offDivisorOpens n := by
  rw [openNbhdComplDivisor_def]
  exact inf_le_right

variable (n) in
/-- `openNbhd n ε ∖ Z` lies in `openNbhd n ε`. -/
theorem openNbhdComplDivisor_le_openNbhdOpens (ε : ℝ) :
    openNbhdComplDivisor n ε ≤ openNbhdOpens n ε := by
  rw [openNbhdComplDivisor_def]
  exact inf_le_left


end Nbhd

/-! ### The charts -/

section Chart

open Function

/-- The line through `update w i 1` contains `w i • update w i 1`. -/
theorem mk_update_one_smul_mem_blowupModel (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (mk ℂ (update w i 1) (update_ne_zero w i one_ne_zero), w i • update w i 1) ∈ blowupModel n := by
  rw [mem_blowupModel_iff, submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The chart `i` of the blowup `BlowupModel n`, defined on the pairs `(ℓ, z)` whose line `ℓ`
lies in the affine open `affineOpen i` of `ℙ ℂ E`. Its value `w` has `w i = z i`, and for
`j ≠ i` its coordinate `w j` is the ratio `v j / v i` for any `v` spanning `ℓ`, so that the
coordinates other than `i` are the affine coordinates `affineChart i ℓ` of the line. Its inverse
sends `w` to the pair `(ℓ, z)` with `ℓ` spanned by `update w i 1` and `z = w i • update w i 1`. -/
noncomputable def blowupModelChart (i : Fin (n + 1)) :
    OpenPartialHomeomorph (BlowupModel n) (Fin (n + 1) → ℂ) where
  toFun p := Fin.insertNth i (p.blowdown i) (affineChart i p.pr)
  invFun w := ⟨_, mk_update_one_smul_mem_blowupModel w i⟩
  source := pr ⁻¹' affineOpen i
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := (mk_mem_affineOpen_iff i _ (update_ne_zero w i one_ne_zero)).2 (by simp)
  left_inv' p hp := by
    have hv (x : ℂ) : update (Fin.insertNth i x (affineChart i p.pr)) i 1 =
        normalizedRep (LinearMap.proj i) p.pr := by
      rw [Fin.update_insertNth, insertNth_one_affineChart_eq_normalizedRep i hp]
    refine ext ?_ ?_
    · simp only [pr_mk, Fin.insertNth_apply_same, hv]
      conv_rhs => rw [← mk_rep p.pr]
      exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, (normalizedRep_def _ _).symm⟩
    · simp only [blowdown_mk, Fin.insertNth_apply_same, hv]
      rw [affineOpen_eq_linearProjectionDomain] at hp
      simpa using apply_smul_normalizedRep hp p.blowdown_mem_submodule
  right_inv' w _ := by
    ext j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;>
      simp [Fin.succAbove_ne]
  open_source := (isOpen_affineOpen i).preimage continuous_pr
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((continuous_apply i).comp continuous_blowdown).continuousOn.finInsertNth i
      ((continuousOn_affineChart i).comp continuous_pr.continuousOn fun _ hp => hp)
  continuousOn_invFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    have hv : Continuous fun w : Fin (n + 1) → ℂ => update w i 1 :=
      continuous_id.update i continuous_const
    refine Continuous.prodMk ?_ ((continuous_apply i).smul hv)
    simp_rw [← affineChart_symm_removeNth]
    exact (continuous_affineChart_symm i).comp (continuous_pi fun _ => continuous_apply _)

variable (i : Fin (n + 1))

/-- The chart `i` reads off `z i` at the place `i` and the affine coordinates of the line at the
other places. -/
theorem blowupModelChart_apply (p : BlowupModel n) :
    blowupModelChart i p = Fin.insertNth i (p.blowdown i) (affineChart i p.pr) :=
  (rfl)

@[simp]
theorem blowupModelChart_apply_self (p : BlowupModel n) :
    blowupModelChart i p i = p.blowdown i := by
  simp [blowupModelChart_apply]

/-- Off the place `i`, the chart `i` is the ratio `v j / v i` for any `v` spanning the line.
(Outside the source both sides are `0`.) -/
theorem blowupModelChart_apply_of_ne (p : BlowupModel n) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hpv : p.pr = mk ℂ v hv) {j : Fin (n + 1)} (hj : j ≠ i) :
    blowupModelChart i p j = v j / v i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  simp [blowupModelChart_apply, hpv]

/-- The inverse of the chart `i` sends `w` to `([update w i 1], w i • update w i 1)`. -/
theorem blowupModelChart_symm_apply (w : Fin (n + 1) → ℂ) :
    (blowupModelChart i).symm w =
      ⟨(mk ℂ (update w i 1) (update_ne_zero w i one_ne_zero), w i • update w i 1),
        mk_update_one_smul_mem_blowupModel w i⟩ :=
  (rfl)

@[simp]
theorem pr_blowupModelChart_symm_apply (w : Fin (n + 1) → ℂ) :
    ((blowupModelChart i).symm w).pr = mk ℂ (update w i 1) (update_ne_zero w i one_ne_zero) :=
  (rfl)

/-- The blowdown read in the chart `i` is `w ↦ w i • update w i 1`; that is, `z i = w i` and
`z j = w i * w j` for `j ≠ i`. -/
theorem blowdown_blowupModelChart_symm_apply (w : Fin (n + 1) → ℂ) :
    ((blowupModelChart i).symm w).blowdown = w i • update w i 1 :=
  (rfl)

@[simp]
theorem blowdown_blowupModelChart_symm_apply_self (w : Fin (n + 1) → ℂ) :
    ((blowupModelChart i).symm w).blowdown i = w i := by
  simp [blowdown_blowupModelChart_symm_apply]

@[simp]
theorem blowdown_blowupModelChart_symm_apply_of_ne (w : Fin (n + 1) → ℂ) {j : Fin (n + 1)}
    (hj : j ≠ i) : ((blowupModelChart i).symm w).blowdown j = w i * w j := by
  simp [blowdown_blowupModelChart_symm_apply, hj]

@[simp]
theorem blowupModelChart_source : (blowupModelChart i).source = pr ⁻¹' affineOpen i :=
  (rfl)

@[simp]
theorem blowupModelChart_target : (blowupModelChart (n := n) i).target = Set.univ :=
  (rfl)

/-- On the source of the chart `i`, the point of `E` under a point of the model is `0` exactly
when its coordinate `i`, which is the coordinate `i` of the chart, vanishes. -/
theorem blowdown_apply_eq_zero_iff {p : BlowupModel n} (hp : p ∈ (blowupModelChart i).source) :
    p.blowdown i = 0 ↔ p.blowdown = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Pi.zero_apply]⟩
  rw [← (blowupModelChart i).left_inv hp, blowdown_blowupModelChart_symm_apply,
    blowupModelChart_apply_self, h, zero_smul]

/-! ### Transitions between the charts -/

/-- The transition from the chart `i` to the chart `k` is defined where `update w i 1` has a
nonzero coordinate `k`. -/
theorem blowupModelChart_symm_trans_source (k : Fin (n + 1)) :
    ((blowupModelChart i).symm.trans (blowupModelChart k)).source =
      {w | update w i 1 k ≠ 0} := by
  ext w
  simp

/-- For `k ≠ i`, the transition from the chart `i` to the chart `k` is defined where `w k ≠ 0`. -/
theorem blowupModelChart_symm_trans_source_of_ne {k : Fin (n + 1)} (hk : k ≠ i) :
    ((blowupModelChart i).symm.trans (blowupModelChart k)).source = {w | w k ≠ 0} := by
  rw [blowupModelChart_symm_trans_source]
  ext w
  simp [update_of_ne hk]

/-- The chart `k` at the image of `w` under the inverse of the chart `i`, at a place `j ≠ k`:
with `v = update w i 1`, it is `v j / v k`. -/
@[simp]
theorem blowupModelChart_blowupModelChart_symm_apply_of_ne (k : Fin (n + 1))
    (w : Fin (n + 1) → ℂ) {j : Fin (n + 1)} (hj : j ≠ k) :
    blowupModelChart k ((blowupModelChart i).symm w) j = update w i 1 j / update w i 1 k :=
  blowupModelChart_apply_of_ne k _ _ (pr_blowupModelChart_symm_apply i w) hj

/-- The transition from the chart `i` to the chart `k`: with `v = update w i 1`, it sends `w` to
`w'` with `w' k = w i * v k` and `w' j = v j / v k` for `j ≠ k`. -/
theorem blowupModelChart_symm_trans_apply (k : Fin (n + 1)) (w : Fin (n + 1) → ℂ) :
    (blowupModelChart i).symm.trans (blowupModelChart k) w =
      Fin.insertNth k (w i * update w i 1 k)
        (fun j => update w i 1 (k.succAbove j) / update w i 1 k) := by
  ext j
  refine Fin.succAboveCases k ?_ (fun j => ?_) j <;>
    simp [Fin.succAbove_ne, blowdown_blowupModelChart_symm_apply]

theorem blowupModelChart_symm_trans_apply_self (k : Fin (n + 1)) (w : Fin (n + 1) → ℂ) :
    (blowupModelChart i).symm.trans (blowupModelChart k) w k = w i * update w i 1 k := by
  simp [blowdown_blowupModelChart_symm_apply]

theorem blowupModelChart_symm_trans_apply_of_ne (k : Fin (n + 1)) (w : Fin (n + 1) → ℂ)
    {j : Fin (n + 1)} (hj : j ≠ k) :
    (blowupModelChart i).symm.trans (blowupModelChart k) w j =
      update w i 1 j / update w i 1 k := by
  simp [hj]

end Chart

/-! ### The complex manifold structure -/

section Manifold

open Function
open scoped ContDiff Manifold

/-- The atlas of the blowup consisting of its `n + 1` charts `blowupModelChart i`. The chart at a
point `p` is the chart at the index that Tau Ceti's atlas of `ℙ ℂ E` uses at `p.pr`. -/
noncomputable instance instChartedSpace : ChartedSpace (Fin (n + 1) → ℂ) (BlowupModel n) where
  atlas := Set.range blowupModelChart
  chartAt p := blowupModelChart (exists_mem_affineOpen p.pr).choose
  mem_chart_source p := by
    rw [blowupModelChart_source]
    exact (exists_mem_affineOpen p.pr).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

/-- The charts of the atlas of the blowup are exactly the charts `blowupModelChart i`. -/
theorem mem_atlas_iff (e : OpenPartialHomeomorph (BlowupModel n) (Fin (n + 1) → ℂ)) :
    e ∈ atlas (Fin (n + 1) → ℂ) (BlowupModel n) ↔ ∃ i, blowupModelChart i = e :=
  Iff.rfl

/-- Each chart `blowupModelChart i` belongs to the atlas of the blowup. -/
theorem blowupModelChart_mem_atlas (i : Fin (n + 1)) :
    blowupModelChart i ∈ atlas (Fin (n + 1) → ℂ) (BlowupModel n) :=
  Set.mem_range_self i

/-- The chart at `p` is the chart `blowupModelChart i` at the index `i` that Tau Ceti's atlas of
`ℙ ℂ E` uses at `p.pr`. -/
theorem chartAt_eq (p : BlowupModel n) :
    chartAt (Fin (n + 1) → ℂ) p = blowupModelChart (exists_mem_affineOpen p.pr).choose :=
  (rfl)

/-- The transitions between the charts of the blowup are `C^r` for every `r`, including the
analytic order `ω`. -/
theorem contDiffOn_blowupModelChart_symm_trans (i k : Fin (n + 1)) (r : ℕ∞ω) :
    ContDiffOn ℂ r ((blowupModelChart i).symm.trans (blowupModelChart k))
      ((blowupModelChart i).symm.trans (blowupModelChart k)).source := by
  have hv (j : Fin (n + 1)) : ContDiff ℂ r fun w : Fin (n + 1) → ℂ => update w i 1 j :=
    (contDiff_apply ℂ (fun _ => ℂ) j).comp (ContDiff.update_self i contDiff_const)
  rw [blowupModelChart_symm_trans_source]
  refine contDiffOn_pi.2 fun j => ?_
  by_cases hj : j = k
  · subst hj
    refine (((contDiff_apply ℂ (fun _ => ℂ) i).mul (hv j)).contDiffOn).congr fun w _ => ?_
    exact blowupModelChart_symm_trans_apply_self i j w
  · refine ((hv j).contDiffOn.div (hv k).contDiffOn fun w hw => hw).congr fun w _ => ?_
    exact blowupModelChart_symm_trans_apply_of_ne i k w hj

/-- The blowup of `ℂⁿ⁺¹` at the origin, with the charts `blowupModelChart i`, is a `C^r` manifold
for every `r`; for `r = ω` it is a complex manifold of dimension `n + 1`. -/
instance instIsManifold (r : ℕ∞ω) : IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) r (BlowupModel n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩
  simpa using contDiffOn_blowupModelChart_symm_trans i k r

/-- Each chart `blowupModelChart i` lies in the maximal atlas of the blowup. -/
theorem blowupModelChart_mem_maximalAtlas (r : ℕ∞ω) (i : Fin (n + 1)) :
    blowupModelChart i ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + 1) → ℂ) r (BlowupModel n) :=
  IsManifold.subset_maximalAtlas (blowupModelChart_mem_atlas i)

/-- Each chart of the blowup is a `C^r` map on its source. -/
theorem contMDiffOn_blowupModelChart (i : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (blowupModelChart i)
      (blowupModelChart i).source :=
  contMDiffOn_of_mem_maximalAtlas (blowupModelChart_mem_maximalAtlas r i)

/-- The inverse of each chart of the blowup is a `C^r` map on all of `E`. -/
theorem contMDiff_blowupModelChart_symm (i : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (blowupModelChart (n := n) i).symm := by
  rw [← contMDiffOn_univ]
  simpa using contMDiffOn_symm_of_mem_maximalAtlas (blowupModelChart_mem_maximalAtlas r i)

/-- A map out of the blowup is `C^r` at a point `p` of the source of the chart `i` if and only if
it is `C^r` read in that chart, at the image of `p`. -/
theorem contMDiffAt_iff_contMDiffAt_comp_blowupModelChart_symm {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace H] {I : ModelWithCorners ℂ F H}
    [TopologicalSpace M] [ChartedSpace H M] {f : BlowupModel n → M} {r : ℕ∞ω} {p : BlowupModel n}
    {i : Fin (n + 1)} (hp : p ∈ (blowupModelChart i).source) :
    ContMDiffAt 𝓘(ℂ, Fin (n + 1) → ℂ) I r f p ↔
      ContMDiffAt 𝓘(ℂ, Fin (n + 1) → ℂ) I r (f ∘ (blowupModelChart i).symm)
        (blowupModelChart i p) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas
    (blowupModelChart_mem_maximalAtlas r i) hp]
  simp [contMDiffWithinAt_univ]

/-- A map out of the blowup is `C^r` if and only if it is `C^r` read in each chart
`blowupModelChart i`, that is, composed with the inverse of each chart, a map defined on all of
`E`. -/
theorem contMDiff_iff_forall_contMDiff_comp_blowupModelChart_symm {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace H] {I : ModelWithCorners ℂ F H}
    [TopologicalSpace M] [ChartedSpace H M] {f : BlowupModel n → M} {r : ℕ∞ω} :
    ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) I r f ↔
      ∀ i, ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) I r (f ∘ (blowupModelChart i).symm) := by
  refine ⟨fun hf i => hf.comp (contMDiff_blowupModelChart_symm i r), fun hf p => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p.pr
  exact (contMDiffAt_iff_contMDiffAt_comp_blowupModelChart_symm
    (by rwa [blowupModelChart_source])).2 (hf i _)

/-- The projection of the blowup to `ℙ ℂ E` is `C^r` for every `r`; for `r = ω` it is
holomorphic. -/
theorem contMDiff_pr (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ) r (pr : BlowupModel n → _) :=
  -- In the chart `i`, the line `pr` is spanned by `update w i 1`.
  contMDiff_iff_forall_contMDiff_comp_blowupModelChart_symm.2 fun i _ =>
    contMDiffAt_of_eventually_eq_mk
      (ContDiff.update_self i contDiff_const).contMDiff.contMDiffAt
      (Eventually.of_forall fun w =>
        ⟨update_ne_zero w i one_ne_zero, pr_blowupModelChart_symm_apply i w⟩)

/-- The blowdown map of the blowup to `E` is `C^r` for every `r`; for `r = ω` it is
holomorphic. -/
theorem contMDiff_blowdown (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (blowdown : BlowupModel n → _) :=
  -- In the chart `i`, the blowdown is `w ↦ w i • update w i 1`.
  contMDiff_iff_forall_contMDiff_comp_blowupModelChart_symm.2 fun i =>
    (((contDiff_apply ℂ (fun _ => ℂ) i).smul
      (ContDiff.update_self i contDiff_const)).contMDiff).congr fun w =>
        blowdown_blowupModelChart_symm_apply i w

/-- The inclusion of the blowup into `ℙ ℂ E × E` is `C^r` for every `r`; for `r = ω` it is
holomorphic. -/
theorem contMDiff_blowupModel_val (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) r
      (Subtype.val : BlowupModel n → ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) := by
  have h : (Subtype.val : BlowupModel n → _) = fun p => (pr p, blowdown p) :=
    funext fun p => Prod.ext (pr_def p).symm (blowdown_def p).symm
  rw [h]
  exact (contMDiff_pr r).prodMk (contMDiff_blowdown r)

/-- The blowup is nonempty; for instance, it contains the image of `0` under the inverse of the
chart `0`. -/
instance instNonempty : Nonempty (BlowupModel n) :=
  ⟨(blowupModelChart 0).symm 0⟩

/-- The inclusion of the blowup into `ℙ ℂ E × E` is a `C^r` smooth embedding for every `r ≥ 1`;
for `r = ω` it is a holomorphic embedding. -/
theorem isSmoothEmbedding_blowupModel_val {r : ℕ∞ω} (hr : 1 ≤ r) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (n + 1) → ℂ) (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
      r (Subtype.val : BlowupModel n → ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) := by
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun p => ?_, IsEmbedding.subtypeVal⟩
  obtain ⟨i, hi⟩ := exists_mem_affineOpen (pr p)
  have hsrc : p ∈ (blowupModelChart i).source := by rw [blowupModelChart_source]; exact hi
  -- Near `p`, the chart `i` read on `ℙ ℂ E × E`, followed by its inverse, is a `C^r` left inverse
  -- of the inclusion.
  let φ : ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ :=
    fun q => Fin.insertNth i (q.2 i) (affineChart i q.1)
  have hL : ContDiff ℂ r fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) =>
      Fin.insertNth (α := fun _ => ℂ) i (q.2 i) q.1 :=
    ((contDiff_apply ℂ (fun _ => ℂ) i).comp contDiff_snd).finInsertNth (F := fun _ => ℂ) i
      contDiff_fst
  have hpair : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
      𝓘(ℂ, (Fin n → ℂ) × (Fin (n + 1) → ℂ)) r
      (fun q : ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => (affineChart i q.1, q.2))
      (Prod.fst ⁻¹' affineOpen i) :=
    ((contMDiffOn_affineChart i r).comp contMDiffOn_fst fun _ hq => hq).prodMk_space
      contMDiffOn_snd
  have hφ : ContMDiffAt (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) 𝓘(ℂ, Fin (n + 1) → ℂ) r φ
      p.val :=
    hL.contMDiff.contMDiffAt.comp _
      (hpair.contMDiffAt (((isOpen_affineOpen i).preimage continuous_fst).mem_nhds hi))
  have hφval : φ ∘ Subtype.val = blowupModelChart i := by
    funext q
    rw [comp_apply, blowupModelChart_apply, pr_def, blowdown_def]
  have hleft : (blowupModelChart i).symm ∘ φ ∘ Subtype.val =ᶠ[𝓝 p] id := by
    rw [hφval]
    exact (blowupModelChart i).eventually_left_inverse hsrc
  exact (contMDiff_blowupModel_val r).contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id
    isOpen_univ (Set.mem_univ p) hr
    (((contMDiff_blowupModelChart_symm i r).contMDiffAt.comp _ hφ).mdifferentiableAt
      (by rintro rfl; simp at hr)) hleft

/-- A real tangent vector of the blowup is zero exactly when the real differentials of the
projection to `ℙ ℂ E` and of the blowdown both vanish on it: the real differential of the
inclusion into `ℙ ℂ E × E` is injective, since the inclusion is a holomorphic immersion. -/
theorem mfderiv_pr_eq_zero_and_mfderiv_blowdown_eq_zero_iff {p : BlowupModel n}
    {v : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) p} :
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) pr p v = 0 ∧
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) blowdown p v = 0 ↔ v = 0 := by
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => by simp [h]⟩
  have hinj := TauCeti.injective_mfderiv_restrictScalars ℝ
    ((TauCeti.isImmersion_iff_forall_isImmersionAt.1
      (isSmoothEmbedding_blowupModel_val (n := n) (r := ∞) (by simp)).isImmersion
        p).mfderiv_injective
      (by simp))
  rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
    modelWithCornersSelf_restrictScalars] at hinj
  have hd : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ))
      (Subtype.val : BlowupModel n → ℙ ℂ (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) p := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (((contMDiff_blowupModel_val (n := n) ∞).mdifferentiable (by simp)) p).restrictScalars ℝ
  -- The two differentials are the components of the differential of the inclusion.
  refine hinj ((Prod.ext ?_ ?_).trans (map_zero _).symm)
  · rwa [show (pr : BlowupModel n → _) = fun q ↦ q.val.1 from funext pr_def,
      hd.mfderiv_fst_apply] at h₁
  · rwa [show (blowdown : BlowupModel n → _) = fun q ↦ q.val.2 from funext blowdown_def,
      hd.mfderiv_snd_apply] at h₂

/-- The zero section `ℓ ↦ (ℓ, 0)` of the blowup is `C^r` for every `r`; for `r = ω` it is
holomorphic. -/
theorem contMDiff_zeroSection (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r
      (zeroSection : ℙ ℂ (Fin (n + 1) → ℂ) → BlowupModel n) := by
  -- Composed with the inclusion into `ℙ ℂ E × E`, it is `ℓ ↦ (ℓ, 0)`.
  refine ContMDiff.of_le ?_ le_top
  exact ((isSmoothEmbedding_blowupModel_val (n := n) (r := ω) le_top).contMDiff_iff_comp).2
    (contMDiff_id.prodMk contMDiff_const)

/-- The incidence set `blowupModel n` is a complex submanifold of `ℙ ℂ E × E` of dimension
`n + 1`: Tau Ceti's `TauCeti.IsMAnalyticSubmanifold` for the product model, with any continuous
linear identification `e` of the model space `(Fin n → ℂ) × E` with some `Fin m → ℂ`. -/
theorem isMAnalyticSubmanifold_blowupModel {m : ℕ}
    (e : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) ≃L[ℂ] Fin m → ℂ) :
    TauCeti.IsMAnalyticSubmanifold (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) e (n + 1)
      (blowupModel n) := by
  have := (isSmoothEmbedding_blowupModel_val (n := n) (r := ω) le_top).isMAnalyticSubmanifold_range
    (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ)) e
  rwa [Subtype.range_coe] at this

/-- A map into the blowup is `C^r` at a point, for `r ≥ 1`, if and only if its composites with the
projection to `ℙ ℂ E` and with the blowdown are. -/
theorem contMDiffAt_iff_contMDiffAt_pr_comp_and_blowdown_comp {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace H] {I : ModelWithCorners ℂ F H}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → BlowupModel n} {x : M} {r : ℕ∞ω}
    (hr : 1 ≤ r) :
    ContMDiffAt I 𝓘(ℂ, Fin (n + 1) → ℂ) r f x ↔
      ContMDiffAt I 𝓘(ℂ, Fin n → ℂ) r (fun y => (f y).pr) x ∧
        ContMDiffAt I 𝓘(ℂ, Fin (n + 1) → ℂ) r (fun y => (f y).blowdown) x := by
  rw [(isSmoothEmbedding_blowupModel_val hr).contMDiffAt_iff_comp, contMDiffAt_prod_iff]
  simp only [comp_def, ← pr_def, ← blowdown_def]

/-- A map from a real manifold into the blowup is `C^r` at a point, for the real structure of the
blowup, if and only if its composites with the projection to `ℙ ℂ E` and with the blowdown are,
for the real structures of `ℙ ℂ E` and `E`. -/
theorem contMDiffAt_real_iff_contMDiffAt_pr_comp_and_blowdown_comp {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → BlowupModel n} {x : M} {r : ℕ∞ω} :
    ContMDiffAt I 𝓘(ℝ, Fin (n + 1) → ℂ) r f x ↔
      ContMDiffAt I 𝓘(ℝ, Fin n → ℂ) r (fun y => (f y).pr) x ∧
        ContMDiffAt I 𝓘(ℝ, Fin (n + 1) → ℂ) r (fun y => (f y).blowdown) x := by
  refine ⟨fun hf => ⟨((contMDiff_pr r).restrictScalars' ℝ).contMDiffAt.comp x hf,
    ((contMDiff_blowdown r).restrictScalars' ℝ).contMDiffAt.comp x hf⟩, fun ⟨hpr, hbl⟩ => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_affineOpen (f x).pr
  have hU := (isOpen_affineOpen (K := ℂ) i).mem_nhds hi
  -- Near `x`, `f` is the inverse of the chart `i` applied to the chart `i` read on `f`.
  have hL : ContDiff ℝ r fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) =>
      Fin.insertNth (α := fun _ => ℂ) i (q.2 i) q.1 :=
    ((contDiff_apply ℝ (fun _ => ℂ) i).comp contDiff_snd).finInsertNth (F := fun _ => ℂ) i
      contDiff_fst
  have hc : ContMDiffAt I 𝓘(ℝ, Fin n → ℂ) r (fun y => affineChart i (f y).pr) x :=
    ((contMDiffOn_affineChart_of_isManifold i).contMDiffAt hU).comp x hpr
  refine ((((contMDiff_blowupModelChart_symm i r).restrictScalars' ℝ).contMDiffAt).comp x
    (hL.contMDiff.contMDiffAt.comp x (hc.prodMk_space hbl))).congr_of_eventuallyEq ?_
  filter_upwards [hpr.continuousAt.preimage_mem_nhds hU] with y hy
  rw [comp_apply, comp_apply, ← blowupModelChart_apply,
    (blowupModelChart i).left_inv (by rwa [blowupModelChart_source])]

-- Instance search finds the subspace instances of `ℙ ℂ E × E`.
example : T2Space (BlowupModel n) := inferInstance

example : SecondCountableTopology (BlowupModel n) := inferInstance

end Manifold

/-! ### The blowdown off the exceptional divisor -/

section Blowdown

open Function TopologicalSpace
open scoped ContDiff Manifold

/-- A nonzero vector `z` lies on the line it spans, so `(mk z, z)` is a point of the blowup. -/
theorem mk_self_mem_blowupModel {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (mk ℂ z hz, z) ∈ blowupModel n := by
  rw [mem_blowupModel_iff, submodule_mk]
  exact Submodule.mem_span_singleton_self z

/-- The point `([z], z)` of the blowup over a nonzero vector `z`: the line spanned by `z`,
together with `z`. -/
noncomputable def ofNeZero {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : BlowupModel n :=
  ⟨(mk ℂ z hz, z), mk_self_mem_blowupModel hz⟩

theorem ofNeZero_def {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ofNeZero hz = ⟨(mk ℂ z hz, z), mk_self_mem_blowupModel hz⟩ :=
  (rfl)

@[simp]
theorem pr_ofNeZero {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : (ofNeZero hz).pr = mk ℂ z hz := by
  rw [ofNeZero_def, pr_mk]

@[simp]
theorem blowdown_ofNeZero {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : (ofNeZero hz).blowdown = z := by
  rw [ofNeZero_def, blowdown_mk]

/-- The point `([z], z)` over a nonzero `z` is off the exceptional divisor. -/
theorem ofNeZero_notMem_exceptionalDivisor {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ofNeZero hz ∉ exceptionalDivisor n := by
  simpa using hz

/-- Off the exceptional divisor, the line of a point of the blowup is spanned by its blowdown. -/
theorem mk_blowdown {p : BlowupModel n} (hp : p.blowdown ≠ 0) : mk ℂ p.blowdown hp = p.pr :=
  mem_submodule_iff.1 p.blowdown_mem_submodule hp

/-- A point of the blowup over `0` is the point of the exceptional divisor on its own line. -/
theorem eq_zeroSection_pr {p : BlowupModel n} (h : p.blowdown = 0) : p = zeroSection p.pr :=
  ext (pr_zeroSection _).symm (by rw [h, blowdown_zeroSection])

/-- Off the exceptional divisor, a point of the blowup is determined by its blowdown. -/
theorem eq_of_blowdown_eq {p q : BlowupModel n} (hp : p.blowdown ≠ 0)
    (h : p.blowdown = q.blowdown) : p = q :=
  ext (by rw [← mk_blowdown hp, ← mk_blowdown (h ▸ hp)]; simp only [h]) h

/-- Off the exceptional divisor, a point of the blowup is the point `([z], z)` over its
blowdown `z`. -/
@[simp]
theorem ofNeZero_blowdown {p : BlowupModel n} (hp : p.blowdown ≠ 0) : ofNeZero hp = p :=
  ext (by rw [pr_ofNeZero, mk_blowdown]) (blowdown_ofNeZero hp)

variable (n) in
/-- The blowdown `π` off the exceptional divisor, as a biholomorphism from the open complement of
the divisor onto the punctured space `TauCeti.puncturedSpace E` of nonzero vectors. Its inverse
sends `z ≠ 0` to the point `(mk z, z)`.

Of the milestone below, this states that the blowdown is a biholomorphism off the exceptional
divisor; `blowupModelTotalSpaceDiffeomorph` (in `Blowup/Tautological.lean`) states that `pr` is
the tautological line bundle, with the divisor as its zero section.

Milestone: *Tautological line bundle and the exceptional divisor*. -/
noncomputable def blowdownDiffeomorph :
    offDivisorOpens n ≃ₘ^ω⟮𝓘(ℂ, Fin (n + 1) → ℂ), 𝓘(ℂ, Fin (n + 1) → ℂ)⟯
      TauCeti.puncturedSpace (Fin (n + 1) → ℂ) where
  toFun p := ⟨p.val.blowdown, TauCeti.mem_puncturedSpace.2 <|
    mem_offDivisorOpens_iff_blowdown_ne_zero.1 p.property⟩
  invFun z := ⟨ofNeZero (TauCeti.mem_puncturedSpace.1 z.property),
    mem_offDivisorOpens.2 (ofNeZero_notMem_exceptionalDivisor _)⟩
  left_inv p := Subtype.ext <| ofNeZero_blowdown <|
    mem_offDivisorOpens_iff_blowdown_ne_zero.1 p.property
  right_inv z := Subtype.ext <| blowdown_ofNeZero (TauCeti.mem_puncturedSpace.1 z.property)
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_blowdown ω).comp contMDiff_subtypeVal)
  contMDiff_invFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    refine ((isSmoothEmbedding_blowupModel_val (n := n) (r := ω) le_top).contMDiff_iff_comp).2
      fun z => ?_
    exact (contMDiffAt_of_eventually_eq_mk contMDiff_subtypeVal.contMDiffAt
      (Eventually.of_forall fun y => ⟨TauCeti.mem_puncturedSpace.1 y.property, rfl⟩)).prodMk
      contMDiff_subtypeVal.contMDiffAt

@[simp]
theorem coe_blowdownDiffeomorph (p : offDivisorOpens n) :
    (blowdownDiffeomorph n p : Fin (n + 1) → ℂ) = p.val.blowdown :=
  (rfl)

@[simp]
theorem blowdownDiffeomorph_symm_apply (z : TauCeti.puncturedSpace (Fin (n + 1) → ℂ)) :
    ((blowdownDiffeomorph n).symm z : BlowupModel n) =
      ofNeZero (TauCeti.mem_puncturedSpace.1 z.property) :=
  (rfl)

/-- Off the exceptional divisor, the blowdown of the model is a local biholomorphism. -/
theorem isLocalDiffeomorphAt_blowdown {p : BlowupModel n} (hp : p.blowdown ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω blowdown p :=
  (blowdownDiffeomorph n).isLocalDiffeomorphAt_of_coe_eq
    (fun v ↦ (coe_blowdownDiffeomorph v).symm) ⟨p, by simpa using hp⟩

open TauCeti TauCeti.SmoothAlmostComplexStructure TauCeti.ComplexManifold in
/-- The blowdown of the model is pseudoholomorphic, from the structure of the complex manifold
`BlowupModel n` to that of `ℂⁿ⁺¹`. -/
theorem isPseudoholomorphic_ofComplexManifold_blowdown :
    IsPseudoholomorphic (ofComplexManifold (Fin (n + 1) → ℂ) (BlowupModel n))
      (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)) blowdown :=
  isPseudoholomorphic_ofComplexManifold_iff.2 ((contMDiff_blowdown ∞).mdifferentiable (by simp))

open TauCeti TauCeti.SmoothAlmostComplexStructure TauCeti.ComplexManifold in
/-- The projection of the model to `ℙ ℂ E` is pseudoholomorphic, from the structure of the complex
manifold `BlowupModel n` to that of `ℙ ℂ E`. -/
theorem isPseudoholomorphic_ofComplexManifold_pr :
    IsPseudoholomorphic (ofComplexManifold (Fin (n + 1) → ℂ) (BlowupModel n))
      (ofComplexManifold (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))) pr :=
  isPseudoholomorphic_ofComplexManifold_iff.2 ((contMDiff_pr ∞).mdifferentiable (by simp))

/-- Every point of the model, the exceptional divisor included, is a regular point of the
projection to `ℙ ℂ E`, for the complex models: its complex differential is onto. -/
theorem isRegularPoint_pr (p : BlowupModel n) :
    TauCeti.IsRegularPoint 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ) pr p := by
  -- If the line of `p` lies in `affineOpen i`, then `ℓ ↦ (blowupModelChart i).symm w`, with `w`
  -- the coordinate `p.blowdown i` at `i` and `affineChart i ℓ` elsewhere, is a holomorphic
  -- section of `pr` near `p.pr` through `p`.
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p.pr
  let s : ℙ ℂ (Fin (n + 1) → ℂ) → BlowupModel n := fun ℓ =>
    (blowupModelChart i).symm (Fin.insertNth i (p.blowdown i) (affineChart i ℓ))
  have hsp : s p.pr = p := (blowupModelChart i).left_inv (by rwa [blowupModelChart_source])
  have hU : affineOpen i ∈ 𝓝 p.pr := (isOpen_affineOpen i).mem_nhds hi
  have hs : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) 1 s p.pr :=
    (contMDiff_blowupModelChart_symm i 1).contMDiffAt.comp _
      (((contDiff_const.finInsertNth (F := fun _ => ℂ) i contDiff_id).contMDiff.contMDiffAt).comp
        _ ((contMDiffOn_affineChart i 1).contMDiffAt hU))
  have hps : pr ∘ s =ᶠ[𝓝 p.pr] id := Filter.mem_of_superset hU fun ℓ hℓ => by
    simp only [Set.mem_ofPred_eq, Function.comp_apply, s, pr_blowupModelChart_symm_apply,
      Fin.update_insertNth, mk_insertNth_one_affineChart hℓ, id]
  rw [← hsp]
  exact TauCeti.isRegularPoint_of_comp_eventuallyEq_id
    ((contMDiff_pr 1).mdifferentiable one_ne_zero _) (hs.mdifferentiableAt one_ne_zero) hps

/-- Every point of the model, the exceptional divisor included, is a regular point of the
projection to `ℙ ℂ E` as a map of the underlying real manifolds: its real differential is
onto. -/
theorem isRegularPoint_pr_real (p : BlowupModel n) :
    TauCeti.IsRegularPoint 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) pr p :=
  (isRegularPoint_pr p).restrictScalars'
    ((contMDiff_pr 1).mdifferentiable one_ne_zero p)

/-! ### Complex dimension one -/

/-- For `n = 0` the chart `0` of the model is the blowdown: a line of `Fin 1 → ℂ` has no affine
coordinate, and the chart records the blowdown at the only place. -/
theorem blowupModelChart_zero_eq_blowdown :
    ⇑(blowupModelChart (n := 0) 0) = blowdown := by
  funext p j
  obtain rfl := Fin.fin_one_eq_zero j
  exact blowupModelChart_apply_self 0 p

/-- **The blowdown in complex dimension one.** For `n = 0`, the blowdown of the model is a
biholomorphism of `BlowupModel 0` onto `Fin 1 → ℂ`, with inverse the inverse of the chart
`blowupModelChart 0`. Here `ℙ ℂ (Fin 1 → ℂ)` is a point, so the exceptional divisor is a single
point. -/
noncomputable def blowdownDiffeomorphDimOne :
    BlowupModel 0 ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) where
  toFun := blowdown
  invFun := (blowupModelChart 0).symm
  left_inv p := by
    rw [← blowupModelChart_zero_eq_blowdown]
    exact (blowupModelChart 0).left_inv (by simp)
  right_inv w := by
    rw [← blowupModelChart_zero_eq_blowdown]
    exact (blowupModelChart 0).right_inv (by simp [blowupModelChart_target])
  contMDiff_toFun := contMDiff_blowdown ω
  contMDiff_invFun := contMDiff_blowupModelChart_symm 0 ω

@[simp]
theorem coe_blowdownDiffeomorphDimOne : ⇑blowdownDiffeomorphDimOne = blowdown :=
  (rfl)

@[simp]
theorem coe_blowdownDiffeomorphDimOne_symm :
    ⇑blowdownDiffeomorphDimOne.symm = (blowupModelChart (n := 0) 0).symm :=
  (rfl)

end Blowdown

end BlowupModel

end SymplecticGeometry

end
