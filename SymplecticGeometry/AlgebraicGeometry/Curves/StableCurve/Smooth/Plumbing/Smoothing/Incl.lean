/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.Topology.Compactification.OnePoint.MoebiusDisc
import SymplecticGeometry.Topology.Maps.Open
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The points off the necks and their map into the smoothed tree of spheres

Let `C : TreeCurve L` be a tree of spheres, `Z e` invertible coordinate matrices at its branches,
`y p ∈ ℂ²` homogeneous coordinates of its special points, `τ f ∈ ℂ` gluing parameters and `r f`
radii, one for each node. At a branch `e`, a point `z` of its component has the coordinates
`![a, b] = adjugate (Z e) *ᵥ OnePoint.toHomogeneous z`, those of the point `(Z e)⁻¹ • z` up to the
factor `det (Z e)`. The plumbing of `C` at the nodes with `τ f ≠ 0` along the branch matrices
`C.branchMatrix Z τ` of `Smooth/Plumbing/Matrix.lean`, as in McDuff–Salamon's Appendix D and
Pardon's §C.1, glues the two ends of such a node along `u * u' = τ f`, `u` and `u'` being the
points in the coordinates of the branch and of its reverse, and leaves out the cores
`‖u‖ ≤ ‖τ f‖ / r f`. A core may contain the point `∞` of its component.

`TreeCurve.offNecks C Z τ r` is the set of points of the normalization `Σ _ : C.V, OnePoint ℂ`
whose coordinates at every branch out of their component over a node with `τ f ≠ 0` satisfy
`‖τ f‖ * ‖b‖ < r f * ‖a‖`; a node with `τ f = 0` removes nothing. For invertible coordinate
matrices and positive radii it is open (`TreeCurve.isOpen_offNecks`): by
`OnePoint.isOpen_setOf_mul_norm_mulVec_toHomogeneous_lt`, on each component it leaves out the
images of finitely many closed discs under Möbius transformations. When the radii fit the necks
(`TreeCurve.NeckDiscs`), it contains the special points that survive the smoothing, the marks and
the flag points of the nodes with `τ f = 0`, at the points of their vectors
(`TreeCurve.NeckDiscs.mk_specialPoint_mem_offNecks`). When the vector of each flag point `e` is
`Z e *ᵥ ![0, 1]`, the flag points of the nodes with `τ f ≠ 0` are not off the necks
(`TreeCurve.NeckDiscs.mk_specialPoint_inl_notMem_offNecks`).

`TreeCurve.offSqrtCores C Z τ` is the smaller set of points whose coordinates at every such branch
satisfy `‖τ f‖ * ‖b‖ ^ 2 < ‖a‖ ^ 2`, outside the disc of radius `√‖τ f‖`. It does not mention
the radii, and since `‖τ f‖ < r f ^ 2` it lies off the necks for all radii that fit them
(`TreeCurve.NeckDiscs.offSqrtCores_subset_offNecks`). The surviving special points lie in it too
(`TreeCurve.NeckDiscs.mk_specialPoint_mem_offSqrtCores`).

`TreeCurve.smoothingIncl C τ h hy` sends a point `⟨u, z⟩` of the normalization to the glued curve
of the smoothed tree `C.smoothing τ h hy` of `Smoothing/Basic.lean`: to the class of `u`, at the
image of `z` under the Möbius transformation `TreeCurve.smoothingMoebius C Z τ u`, by which
`TreeCurve.smoothingPoint` places the special points too. So it is
`TreeCurve.smoothingNormalizationMap` followed by the quotient map (`TreeCurve.smoothingIncl_def`).
It is continuous
(`TreeCurve.continuous_smoothingIncl`), and sends each surviving special point of `C`, at the
point of its vector, to the corresponding special point of the smoothed tree
(`TreeCurve.smoothingIncl_smoothingSpecialPointIndex`): the marks to the marks
(`TreeCurve.smoothingIncl_mark`), and the flag points of a node with `τ f = 0` to its node
(`TreeCurve.smoothingIncl_flag_of_eq_zero`). On the normalization of the smoothed tree, these
flag points already land on flag points (`TreeCurve.smoothingNormalizationMap_mem_flagPointSet`).

The map identifies the points of the annuli of a smoothed node across it, and on one component it
is not open at the flag points of a node with `τ f = 0`, since the other branch of the node meets
every neighbourhood of their image. Let `TreeCurve.zeroFlagPoints C y τ` be these flag points, at
the points of their vectors. If the radii fit the necks and no vector `y p` vanishes, the map
restricted to the points of one component off the necks and outside
`TreeCurve.zeroFlagPoints C y τ` is an open embedding
(`TreeCurve.NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk`): by the plumbing relation
below such a point is never sent to a flag point of the smoothed tree
(`TreeCurve.NeckDiscs.smoothingNormalizationMap_notMem_flagPointSet`), and off the flag points
the quotient map onto the glued curve is an open embedding
(`TauCeti.NodalGluing.isOpenEmbedding_domRestrict_quotient_mk`). So the map restricted to all
these points is open (`TreeCurve.NeckDiscs.isOpenMap_domRestrict_smoothingIncl`).

Two points off the necks have the same image exactly when they are equal, or are the two flag
points of a node with `τ f = 0`, or lie on the two ends of a branch `e` over a node with
`τ f ≠ 0` with coordinates `![a, b]` at `e` and `![a', b']` at its reverse such that
`a * a' = τ f * b * b'` (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`). For two points
of one class this follows the argument of
`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne`
in `Smoothing/Neck.lean` (`TreeCurve.NeckDiscs.eq_or_exists_mul_eq_of_ofHomogeneous_eq`): the
transition matrices split at the median `m` of the two components and the base component
(`TreeCurve.det_transitionMatrix_mulVec_eq_zero_of_isBetween`), and seen from `m` a point off the
necks on another component lands in the open disc at the first neck towards it, and in its core
unless it lies on the next component (`TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec`).
By `adjugate_mulVec_branchMatrix_mulVec`, the branch matrix of `e` sends the coordinates
`![a', b']` at the reverse of `e` to `det (Z e) • ![τ f * b', a']` at `e`, which gives the
relation above. Two points off the square-root cores never satisfy this relation, since
`‖τ f * b * b'‖ < ‖a * a'‖` for them; so the map is injective on the points off the square-root
cores outside `TreeCurve.zeroFlagPoints C y τ` (`TreeCurve.injOn_smoothingIncl`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.offNecks`: the points off the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.offSqrtCores`: the points off the square-root cores
  of the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.zeroFlagPoints`: the flag points of the nodes with
  vanishing gluing parameter.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl`: their map into the glued curve of the
  smoothed tree.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isOpen_offNecks`: the points off the necks form an
  open set.
* `SymplecticGeometry.StableCurve.TreeCurve.continuous_smoothingIncl`: the map is continuous.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_mark`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_flag_of_eq_zero`: it sends the marks of
  `C` to those of the smoothed tree, and the flag points of the nodes with vanishing gluing
  parameter to the nodes of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingNormalizationMap_mem_flagPointSet`: these
  flag points go to flag points of the normalization of the smoothed tree.
* `TreeCurve.NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk`:
  on each component, away from those flag points, the map is an open embedding.
* `TreeCurve.NeckDiscs.isOpenMap_domRestrict_smoothingIncl`: away
  from those flag points, the map is open.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`: the
  points off the necks that the map identifies.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered`:
  points on the two ends of a smoothed node that satisfy the plumbing relation, on or off the
  necks, have the same image; in centred coordinates, this is `w * w' = τ e.1`.
* `SymplecticGeometry.StableCurve.TreeCurve.injOn_smoothingIncl`: the map is injective on the
  points off the square-root cores, away from the flag points of the nodes with vanishing gluing
  parameter.
* `TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_specialPoint_iff`: the points off the necks
  that the map sends to the image of a surviving special point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Metric Topology TauCeti NodalGluing

open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### The points off the necks -/

section OffNecks

variable (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
  (τ : C.Flag → ℂ) (r : C.Flag → ℝ)

/-- **The points off the necks.** The points `⟨u, z⟩` of the normalization of `C` such that, for
every branch `e` out of `u` over a node with `τ e.1 ≠ 0`, the coordinates
`![a, b] = adjugate (Z e) *ᵥ OnePoint.toHomogeneous z` of `z` at `e` satisfy
`‖τ e.1‖ * ‖b‖ < r e.1 * ‖a‖`: the point `(Z e)⁻¹ • z` lies outside the closed disc of radius
`‖τ e.1‖ / r e.1` around `0`, for positive `r e.1`. -/
def offNecks : Set (Σ _ : C.V, OnePoint ℂ) :=
  {p | ∀ e : (serreGraph C.data).E, τ e.1 ≠ 0 → (C.marking.specialPoint (.inl e)).1 = p.1 →
    ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖ <
      r e.1 * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖}

variable {C Z τ r} in
theorem mem_offNecks_iff {p : Σ _ : C.V, OnePoint ℂ} :
    p ∈ C.offNecks Z τ r ↔ ∀ e : (serreGraph C.data).E, τ e.1 ≠ 0 →
      (C.marking.specialPoint (.inl e)).1 = p.1 →
        ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖ <
          r e.1 * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖ :=
  Iff.rfl

variable {Z} in
/-- **The points off the necks form an open set**, for invertible coordinate matrices and positive
radii: on each component, finitely many closed discs are left out, each the image of a closed
disc of `ℂ` under a Möbius transformation. -/
theorem isOpen_offNecks (hZ : ∀ e, (Z e).det ≠ 0) (hr : ∀ f, 0 < r f) :
    IsOpen (C.offNecks Z τ r) := by
  rw [isOpen_sigma_iff]
  intro u
  have : Sigma.mk u ⁻¹' C.offNecks Z τ r = ⋂ (e : (serreGraph C.data).E) (_ : τ e.1 ≠ 0)
      (_ : (C.marking.specialPoint (.inl e)).1 = u),
        {z | ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ <
          r e.1 * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖} := by
    ext z
    simp only [mem_preimage, mem_offNecks_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦
      OnePoint.isOpen_setOf_mul_norm_mulVec_toHomogeneous_lt (Matrix.det_adjugate_ne_zero (hZ e))
        _ (hr _)

variable {C Z y τ r} in
/-- **The surviving special points lie off the necks.** If the radii fit the necks, a mark or a
flag point of a node with `τ f = 0`, at the point of its vector, lies off the necks: the other
special points of a component lie outside the closed disc of radius `r f` at a branch over `f`,
which contains the core of radius `‖τ f‖ / r f`. -/
theorem NeckDiscs.mk_specialPoint_mem_offNecks (h : C.NeckDiscs Z y τ r)
    {p : C.Flag × Bool ⊕ L} (hp : ∀ e, p = .inl e → τ e.1 = 0) :
    (⟨(C.marking.specialPoint p).1, OnePoint.ofHomogeneous (y p)⟩ : Σ _ : C.V, OnePoint ℂ) ∈
      C.offNecks Z τ r := by
  rw [mem_offNecks_iff]
  intro e he hu
  have hlt := h.lt_norm e p hu.symm (fun hpe ↦ he (hp e hpe))
  have hyp : y p ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  obtain ⟨c, hc, hcy⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hyp
  dsimp only
  rw [hcy, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  nlinarith [mul_lt_mul_of_pos_left (h.norm_mul_lt_of_lt e.1 hlt) (norm_pos_iff.2 hc)]

variable {C Z y τ r} in
/-- **The flag points of a smoothed node lie in the necks.** If the radii fit the necks and the
vector of the flag point of a branch `e` is `Z e *ᵥ ![0, 1]`, so that its coordinates at `e` are
`![0, det (Z e)]`, then for `τ e.1 ≠ 0` that flag point, at the point of its vector, is not off the
necks. -/
theorem NeckDiscs.mk_specialPoint_inl_notMem_offNecks (h : C.NeckDiscs Z y τ r)
    {e : (serreGraph C.data).E} (hyZ : y (.inl e) = Z e *ᵥ ![0, 1]) (he : τ e.1 ≠ 0) :
    (⟨(C.marking.specialPoint (.inl e)).1, OnePoint.ofHomogeneous (y (.inl e))⟩ :
      Σ _ : C.V, OnePoint ℂ) ∉ C.offNecks Z τ r := by
  have hadj : (Z e).adjugate *ᵥ y (.inl e) = (Z e).det • ![0, 1] := by
    rw [hyZ, Matrix.adjugate_mulVec_mulVec]
  have hyp : y (.inl e) ≠ 0 := fun h0 ↦ h.det_ne_zero e (by
    simpa [h0] using (congrFun hadj 1).symm)
  obtain ⟨c, -, hcy⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hyp
  intro hp
  have hlt := (mem_offNecks_iff.1 hp) e he rfl
  dsimp only at hlt
  rw [hcy, Matrix.mulVec_smul, hadj] at hlt
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, norm_zero, mul_one] at hlt
  exact hlt.not_ge (by positivity)

/-- **The points off the square-root cores.** The points `⟨u, z⟩` of the normalization of `C` such
that, for every branch `e` out of `u` over a node with `τ e.1 ≠ 0`, the coordinates
`![a, b] = adjugate (Z e) *ᵥ OnePoint.toHomogeneous z` of `z` at `e` satisfy
`‖τ e.1‖ * ‖b‖ ^ 2 < ‖a‖ ^ 2`: the point `(Z e)⁻¹ • z` lies outside the closed disc of radius
`√‖τ e.1‖` around `0`. Unlike `TreeCurve.offNecks`, this set does not depend on radii; it lies off
the necks for all radii that fit them (`TreeCurve.NeckDiscs.offSqrtCores_subset_offNecks`). -/
def offSqrtCores : Set (Σ _ : C.V, OnePoint ℂ) :=
  {p | ∀ e : (serreGraph C.data).E, τ e.1 ≠ 0 → (C.marking.specialPoint (.inl e)).1 = p.1 →
    ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖ ^ 2 <
      ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖ ^ 2}

variable {C Z τ} in
theorem mem_offSqrtCores_iff {p : Σ _ : C.V, OnePoint ℂ} :
    p ∈ C.offSqrtCores Z τ ↔ ∀ e : (serreGraph C.data).E, τ e.1 ≠ 0 →
      (C.marking.specialPoint (.inl e)).1 = p.1 →
        ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖ ^ 2 <
          ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖ ^ 2 :=
  Iff.rfl

variable {C Z y τ r} in
/-- **The points off the square-root cores lie off the necks.** If the radii fit the necks, then
`‖τ f‖ < r f ^ 2`, so the disc of radius `√‖τ f‖` contains the core of radius `‖τ f‖ / r f`. -/
theorem NeckDiscs.offSqrtCores_subset_offNecks (h : C.NeckDiscs Z y τ r) :
    C.offSqrtCores Z τ ⊆ C.offNecks Z τ r := fun p hp e he hu ↦ by
  have hlt := hp e he hu
  have hτ := h.norm_lt_sq e.1
  have hr := h.pos e.1
  set a := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖
  set b := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖
  have ha : 0 < a := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [zero_pow two_ne_zero]; exact (by positivity : 0 ≤ ‖τ e.1‖ * b ^ 2).trans_lt hlt)
  -- `(‖τ‖ * b) ^ 2 ≤ ‖τ‖ * a ^ 2 < (r * a) ^ 2`.
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  calc (‖τ e.1‖ * b) ^ 2 = ‖τ e.1‖ * (‖τ e.1‖ * b ^ 2) := by ring
    _ ≤ ‖τ e.1‖ * a ^ 2 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
    _ < r e.1 ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hτ (by positivity)
    _ = (r e.1 * a) ^ 2 := by ring

variable {C Z y τ r} in
/-- **The surviving special points lie off the square-root cores.** If the radii fit the necks, a
mark or a flag point of a node with `τ f = 0`, at the point of its vector, lies off the square-root
cores: at a branch over `f` it lies outside the closed disc of radius `r f`, which contains the
disc of radius `√‖τ f‖`. -/
theorem NeckDiscs.mk_specialPoint_mem_offSqrtCores (h : C.NeckDiscs Z y τ r)
    {p : C.Flag × Bool ⊕ L} (hp : ∀ e, p = .inl e → τ e.1 = 0) :
    (⟨(C.marking.specialPoint p).1, OnePoint.ofHomogeneous (y p)⟩ : Σ _ : C.V, OnePoint ℂ) ∈
      C.offSqrtCores Z τ := by
  rw [mem_offSqrtCores_iff]
  intro e he hu
  have hlt := h.lt_norm e p hu.symm (fun hpe ↦ he (hp e hpe))
  have hyp : y p ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  obtain ⟨c, hc, hcy⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hyp
  dsimp only
  rw [hcy, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  have hτ := h.norm_lt_sq e.1
  have hr := h.pos e.1
  have hc' : 0 < ‖c‖ ^ 2 := by positivity
  set a := ‖((Z e).adjugate *ᵥ y p) 0‖
  set b := ‖((Z e).adjugate *ᵥ y p) 1‖
  -- `‖τ‖ * b ^ 2 ≤ (r * b) ^ 2 < a ^ 2`, then scale by `‖c‖ ^ 2`.
  have hab : ‖τ e.1‖ * b ^ 2 < a ^ 2 := by
    calc ‖τ e.1‖ * b ^ 2 ≤ r e.1 ^ 2 * b ^ 2 := by gcongr
      _ = (r e.1 * b) ^ 2 := by ring
      _ < a ^ 2 := by gcongr
  calc ‖τ e.1‖ * (‖c‖ * b) ^ 2 = ‖c‖ ^ 2 * (‖τ e.1‖ * b ^ 2) := by ring
    _ < ‖c‖ ^ 2 * a ^ 2 := mul_lt_mul_of_pos_left hab hc'
    _ = (‖c‖ * a) ^ 2 := by ring

/-- **The flag points that survive the smoothing.** The points `⟨u, z⟩` of the normalization of
`C` at the flag points `e` of the nodes with `τ e.1 = 0`, on their components `u`, at the points
`z` of their vectors `y (.inl e)`. The plumbing keeps these nodes, so the map into the smoothed
tree glues these points in pairs. -/
def zeroFlagPoints : Set (Σ _ : C.V, OnePoint ℂ) :=
  {p | ∃ e : C.Flag × Bool, τ e.1 = 0 ∧
    p = ⟨(C.marking.specialPoint (.inl e)).1, OnePoint.ofHomogeneous (y (.inl e))⟩}

variable {C y τ} in
theorem mem_zeroFlagPoints_iff {p : Σ _ : C.V, OnePoint ℂ} :
    p ∈ C.zeroFlagPoints y τ ↔ ∃ e : C.Flag × Bool, τ e.1 = 0 ∧
      p = ⟨(C.marking.specialPoint (.inl e)).1, OnePoint.ofHomogeneous (y (.inl e))⟩ :=
  Iff.rfl

/-- There are finitely many flag points that survive the smoothing. -/
theorem finite_zeroFlagPoints : (C.zeroFlagPoints y τ).Finite :=
  (Set.finite_range fun e : {e : C.Flag × Bool // τ e.1 = 0} ↦
    (⟨(C.marking.specialPoint (.inl e.val)).1, OnePoint.ofHomogeneous (y (.inl e.val))⟩ :
      Σ _ : C.V, OnePoint ℂ)).subset
    fun _ ⟨e, he, hp⟩ ↦ ⟨⟨e, he⟩, hp.symm⟩

variable {Z} in
/-- The points off the necks that are not flag points surviving the smoothing form an open
set, for invertible coordinate matrices and positive radii. -/
theorem isOpen_offNecks_diff_zeroFlagPoints (hZ : ∀ e, (Z e).det ≠ 0) (hr : ∀ f, 0 < r f) :
    IsOpen (C.offNecks Z τ r \ C.zeroFlagPoints y τ) :=
  (C.isOpen_offNecks τ r hZ hr).sdiff (C.finite_zeroFlagPoints y τ).isClosed

end OffNecks

/-! ### The plumbing relation -/

section Plumbing

variable {C} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ}

/-- The plumbing relation between two points of the normalization is symmetric: a branch `e` from
the component of `p` to that of `q` gives the reverse branch from `q` to `p`. -/
private theorem exists_mul_eq_symm {p q : Σ _ : C.V, OnePoint ℂ}
    (h : ∃ e : (serreGraph C.data).E, τ e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧
        ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
          τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1) :
    ∃ e : (serreGraph C.data).E, τ e.1 ≠ 0 ∧ (serreGraph C.data).src e = q.1 ∧
      (serreGraph C.data).tgt e = p.1 ∧
        ((Z e).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 =
          τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 := by
  obtain ⟨e, ht, hs, htg, hrel⟩ := h
  refine ⟨(serreGraph C.data).rev e, by rwa [serreGraph_rev_fst], by rwa [SerreGraph.src_rev],
    by rwa [SerreGraph.tgt_rev], ?_⟩
  rw [SerreGraph.rev_rev, serreGraph_rev_fst]
  linear_combination hrel

namespace NeckDiscs

/-- One point on the median and one beyond it. Let `p` be a point off the necks, `e` a branch out
of the component of `p` over a node with `τ e.1 ≠ 0`, on the path to the component of `q`, and
let the transition matrix carry the homogeneous coordinates of `q` to a vector `W` whose
coordinates at `e` lie in the open disc there, and in the core unless the component of `q` is the
target of `e`. If `W` gives the point of `p`, then `p` and `q` lie on the two ends of `e` and
satisfy the plumbing relation `a * a' = τ e.1 * b * b'` in their coordinates at `e` and at its
reverse. -/
private theorem exists_mul_eq_of_src_eq (h : C.NeckDiscs Z y τ r) {p q : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks Z τ r) {e : (serreGraph C.data).E} (ht : τ e.1 ≠ 0)
    (hs : (serreGraph C.data).src e = p.1)
    (hlt : ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) 0‖ <
      r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) 1‖)
    (hle : q.1 ≠ (serreGraph C.data).tgt e →
      r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) 0‖ ≤
      ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) 1‖)
    (hdet : (Matrix.of ![OnePoint.toHomogeneous p.2,
      C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ OnePoint.toHomogeneous q.2]).det = 0) :
    ∃ e : (serreGraph C.data).E, τ e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧
        ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
          τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1 := by
  -- The point `p` lies outside the core of the neck of `e`.
  have hoff := hp e ht (by rw [Marking.fst_specialPoint_inl, hs])
  have hW1 : ((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) p.1 q.1 *ᵥ
      OnePoint.toHomogeneous q.2)) 1 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hlt
    exact (norm_nonneg _).not_gt hlt
  by_cases hw : q.1 = (serreGraph C.data).tgt e
  swap
  · exact absurd hdet (Matrix.det_ne_zero_of_norm_mulVec_lt_of_le hoff (hle hw) hW1)
  obtain ⟨u, z⟩ := p
  obtain ⟨w, z'⟩ := q
  dsimp only at hs hw hdet hoff ⊢
  subst hs hw
  refine ⟨e, ht, rfl, rfl, ?_⟩
  rw [C.transitionMatrix_src_tgt] at hdet
  have hd := congrArg ((Z e).adjugate.det * ·) hdet
  rw [mul_zero, ← Matrix.det_of_mulVec_mulVec, adjugate_mulVec_branchMatrix_mulVec,
    Matrix.det_fin_two] at hd
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hd
  have hZ := h.det_ne_zero e
  apply mul_left_cancel₀ hZ
  linear_combination hd

/-- **The plumbing relation seen from the components of one class.** Let the radii `r` fit the
coordinate matrices `Z`, the vectors `y` and the gluing parameters `τ`, and let `p` and `q` be
points off the necks on components in the class of `v` in the curve smoothed at the nodes with
`τ f ≠ 0`. If the transition matrices of the branch matrices carry them to the same point of the
projective line of `v`, then `p = q`, or `p` and `q` lie on the two ends of a branch `e` over a
node with `τ e.1 ≠ 0` and their coordinates `![a, b]` at `e` and `![a', b']` at its reverse
satisfy `a * a' = τ e.1 * b * b'`. -/
theorem eq_or_exists_mul_eq_of_ofHomogeneous_eq (h : C.NeckDiscs Z y τ r) {v : C.V}
    {p q : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks Z τ r) (hq : q ∈ C.offNecks Z τ r)
    (hu : C.data.contractClass {f | τ f ≠ 0} v = C.data.contractClass {f | τ f ≠ 0} p.1)
    (hw : C.data.contractClass {f | τ f ≠ 0} v = C.data.contractClass {f | τ f ≠ 0} q.1)
    (heq : OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) v p.1 *ᵥ
        OnePoint.toHomogeneous p.2) =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) v q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) :
    p = q ∨ ∃ e : (serreGraph C.data).E, τ e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧
        ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
          τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
            ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1 := by
  -- Split both transition matrices at the median `m` of `v`, `p.1` and `q.1`.
  obtain ⟨m, ⟨hvu, hm, hvw⟩, -⟩ := C.isTree.existsUnique_isBetween v p.1 q.1
  have hdet := det_transitionMatrix_mulVec_eq_zero_of_isBetween h.det_ne_zero (fun _ hf ↦ hf)
    hu hvu hvw (OnePoint.det_eq_zero_of_ofHomogeneous_eq heq)
  rw [FlagPairData.contractClass_eq_iff C.isTree] at hu hw
  -- Both points lie outside the core at the last neck of the path from `m`.
  have hP : ∀ {s : Σ _ : C.V, OnePoint ℂ}, s ∈ C.offNecks Z τ r →
      (∀ e, (serreGraph C.data).Crosses m s.1 e → τ e.1 ≠ 0) →
      ∀ e', (serreGraph C.data).Crosses m s.1 e' → (serreGraph C.data).tgt e' = s.1 →
        ‖τ e'.1‖ * ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ
          OnePoint.toHomogeneous s.2) 1‖ < r e'.1 *
          ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ OnePoint.toHomogeneous s.2) 0‖ := by
    intro s hs hS e' he' heu
    have := hs ((serreGraph C.data).rev e') (by rw [serreGraph_rev_fst]; exact hS e' he')
      (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, heu])
    rwa [serreGraph_rev_fst] at this
  have hSu : ∀ e, (serreGraph C.data).Crosses m p.1 e → τ e.1 ≠ 0 :=
    fun e he ↦ hu e (hvu.crosses_of_crosses_right he)
  have hSw : ∀ e, (serreGraph C.data).Crosses m q.1 e → τ e.1 ≠ 0 :=
    fun e he ↦ hw e (hvw.crosses_of_crosses_right he)
  rcases h.eq_or_norm_lt_transitionMatrix_mulVec (hP hp hSu) with hum | ⟨e, hse, he, hlt, hle⟩ <;>
    rcases h.eq_or_norm_lt_transitionMatrix_mulVec (hP hq hSw) with
      hwm | ⟨e₂, hse₂, he₂, hlt₂, hle₂⟩
  · -- Both points lie on `m`.
    left
    subst hum
    rw [hwm, C.transitionMatrix_self, Matrix.one_mulVec, Matrix.one_mulVec] at hdet
    refine Sigma.ext hwm.symm (heq_of_eq ?_)
    rw [← OnePoint.ofHomogeneous_toHomogeneous p.2, ← OnePoint.ofHomogeneous_toHomogeneous q.2]
    exact (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (OnePoint.toHomogeneous_ne_zero _)
      (OnePoint.toHomogeneous_ne_zero _)).2 hdet
  · -- `p` lies on `m`, and `q` lands at the first neck towards it.
    subst hum
    rw [C.transitionMatrix_self, Matrix.one_mulVec] at hdet
    exact .inr (h.exists_mul_eq_of_src_eq hp (hSw e₂ he₂) hse₂ hlt₂ hle₂ hdet)
  · -- `q` lies on `m`, and `p` lands at the first neck towards it.
    subst hwm
    rw [C.transitionMatrix_self, Matrix.one_mulVec] at hdet
    exact .inr (exists_mul_eq_symm
      (h.exists_mul_eq_of_src_eq hq (hSu e he) hse hlt hle
        (by rw [Matrix.det_of_swap, hdet, neg_zero])))
  -- The first necks towards `p.1` and towards `q.1` lie over different nodes, since `m` lies
  -- between them; so their closed discs are disjoint.
  exact absurd hdet (Matrix.det_ne_zero_of_norm_mulVec_lt
    (h.lt_norm_of_norm_le e e₂ (fst_ne_fst_of_isBetween C.isTree.isAcyclic hm hse he hse₂ he₂)
      (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hse, hse₂]) _
      (Matrix.ne_zero_of_norm_mulVec_lt hlt) hlt.le) hlt₂).1

end NeckDiscs

/-- A special point `σ` of `C` that is a mark or a flag point of a node with vanishing gluing
parameter is in no plumbing relation with a point off the necks: across a smoothed node, a point
off the necks meets only points inside the open disc of radius `r` at the other end, which misses
the other special points of that component. -/
private theorem not_mul_eq_of_specialPoint (h : C.NeckDiscs Z y τ r)
    {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks Z τ r) {σ : C.Flag × Bool ⊕ L} (hσ : ∀ e, σ = .inl e → τ e.1 = 0)
    (e : (serreGraph C.data).E) (ht : τ e.1 ≠ 0) (hs : (serreGraph C.data).src e = p.1)
    (htg : (serreGraph C.data).tgt e = (C.marking.specialPoint σ).1)
    (hrel : ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ
          OnePoint.toHomogeneous (OnePoint.ofHomogeneous (y σ))) 0 =
      τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ
          OnePoint.toHomogeneous (OnePoint.ofHomogeneous (y σ))) 1) : False := by
  have hoff := hp e ht (by rw [Marking.fst_specialPoint_inl, hs])
  have h2 := h.lt_norm ((serreGraph C.data).rev e) σ
    (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, htg])
    (fun h' ↦ ht (by simpa [serreGraph_rev_fst] using hσ _ h'))
  rw [serreGraph_rev_fst] at h2
  have hyσ : y σ ≠ 0 := fun h0 ↦ by simp [h0] at h2
  obtain ⟨c, hc, hcy⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hyσ
  rw [hcy, Matrix.mulVec_smul] at hrel
  simp only [Pi.smul_apply, smul_eq_mul] at hrel
  set a := ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0
  set b := ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1
  set a' := ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ y σ) 0
  set b' := ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ y σ) 1
  have ha : a ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hoff
    exact (by positivity : (0 : ℝ) ≤ ‖τ e.1‖ * ‖b‖).not_gt hoff
  -- The point `y σ` lies outside the closed disc at the reverse of `e` that `p` meets.
  refine mul_sub_mul_ne_zero_of_norm_lt_of_norm_le (c := r e.1) (d := 1) (x := τ e.1 * b)
    (by rwa [one_mul]) (by rw [one_mul, norm_mul]; exact hoff.le) ha (sub_eq_zero.2 ?_)
  exact mul_left_cancel₀ hc (by linear_combination hrel)

/-- A point off the necks whose image in the normalization of the smoothed tree is the flag point
of a branch `g` of the smoothed tree is the flag point of the corresponding branch of `C`, at the
point of its vector. -/
private theorem eq_flagPoint_of_mk_eq (h : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hr : C.NeckDiscs Z y τ r) (hy0 : ∀ p, y p ≠ 0) {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks Z τ r) (g : (C.smoothing τ h hy).Flag × Bool)
    (hg : C.smoothingNormalizationMap τ h hy p =
      flagPoint (C.smoothing τ h hy).data g) :
    p = ⟨(C.marking.specialPoint (.inl ((C.smoothingNodeEquiv τ h hy g.1 : C.Flag), g.2))).1,
      OnePoint.ofHomogeneous (y (.inl ((C.smoothingNodeEquiv τ h hy g.1 : C.Flag), g.2)))⟩ := by
  set σ : C.Flag × Bool ⊕ L := .inl ((C.smoothingNodeEquiv τ h hy g.1 : C.Flag), g.2)
  have hσ : ∀ e, σ = .inl e → τ e.1 = 0 :=
    (C.mem_range_smoothingSpecialPointIndex_iff τ h hy).1
      ⟨.inl g, C.smoothingSpecialPointIndex_inl τ h hy g⟩
  rw [← Marking.specialPoint_inl, specialPoint_smoothing, smoothingSpecialPointIndex_inl,
    smoothingPoint_def, smoothingNormalizationMap_def] at hg
  obtain ⟨hc, h2⟩ := Sigma.mk.inj hg
  replace hc := (C.smoothingComponentEquiv τ h hy).symm.injective hc
  replace h2 := eq_of_heq h2
  rw [smoothingMoebius_smul _ _ hr.det_ne_zero, ← hc,
    ← OnePoint.ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous _ (hy0 σ)] at h2
  rcases hr.eq_or_exists_mul_eq_of_ofHomogeneous_eq
    (q := ⟨(C.marking.specialPoint σ).1, OnePoint.ofHomogeneous (y σ)⟩) hp
    (hr.mk_specialPoint_mem_offNecks hσ) (FlagPairData.contractClass_contractBase _ _ _)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hc) h2 with h' | h'
  · exact h'
  · obtain ⟨e, ht, hs, htg, hrel⟩ := h'
    exact (not_mul_eq_of_specialPoint hr hp hσ e ht hs htg hrel).elim

end Plumbing

/-! ### The map into the smoothed tree -/

section Incl

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} (τ : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)

/-- **The map of the normalization into the smoothed tree.** It sends a point `⟨u, z⟩` to the
class of `u` in the glued curve of `C.smoothing τ h hy`, at the image of `z` under the Möbius
transformation `C.smoothingMoebius Z τ u` of `u` onto that class: the transition matrix of the
branch matrices from `u` to the base component of the class. It is defined on the whole
normalization, though the plumbing uses only its restriction to the points off the necks. -/
noncomputable def smoothingIncl (p : Σ _ : C.V, OnePoint ℂ) :
    GluedCurve (C.smoothing τ h hy).data :=
  Quotient.mk _ (C.smoothingNormalizationMap τ h hy p)

theorem smoothingIncl_def (p : Σ _ : C.V, OnePoint ℂ) :
    C.smoothingIncl τ h hy p =
      Quotient.mk _ (C.smoothingNormalizationMap τ h hy p) :=
  (rfl)

/-- **The map into the smoothed tree is continuous.** On each component it is the Möbius
transformation `TreeCurve.smoothingMoebius`, followed by the quotient map. -/
theorem continuous_smoothingIncl : Continuous (C.smoothingIncl τ h hy) := by
  rw [funext (C.smoothingIncl_def τ h hy)]
  exact continuous_quotient_mk'.comp (C.continuous_smoothingNormalizationMap τ h hy)

/-- **The surviving special points go to the special points of the smoothed tree.** The special
point of `C` that a branch or a label of the smoothed tree names, at the point of its vector
`y p ≠ 0`, goes to the special point of that branch or label. -/
theorem smoothingIncl_smoothingSpecialPointIndex (q : (C.smoothing τ h hy).Flag × Bool ⊕ L)
    (hq : y (C.smoothingSpecialPointIndex τ h hy q) ≠ 0) :
    C.smoothingIncl τ h hy
        ⟨(C.marking.specialPoint (C.smoothingSpecialPointIndex τ h hy q)).1,
          OnePoint.ofHomogeneous (y (C.smoothingSpecialPointIndex τ h hy q))⟩ =
      Quotient.mk _ ((C.smoothing τ h hy).marking.specialPoint q) := by
  rw [smoothingIncl_def, smoothingNormalizationMap_def, specialPoint_smoothing,
    C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ h.choose_spec.det_ne_zero hq]

/-- **The marks go to the marks.** The mark of a label `l` of `C`, at the point of its vector
`y (.inr l) ≠ 0`, goes to the mark of `l` on the smoothed tree. -/
theorem smoothingIncl_mark (l : L) (hl : y (.inr l) ≠ 0) :
    C.smoothingIncl τ h hy
        ⟨(C.marking.specialPoint (.inr l)).1, OnePoint.ofHomogeneous (y (.inr l))⟩ =
      Quotient.mk _ ((C.smoothing τ h hy).marking.point l) := by
  simpa only [smoothingSpecialPointIndex_inr, Marking.specialPoint_inr] using
    C.smoothingIncl_smoothingSpecialPointIndex τ h hy (.inr l)
      (by rwa [smoothingSpecialPointIndex_inr])

/-- **The flag points of a node that stays go to its node.** For a node `f` with `τ f = 0`, each
of its flag points, at the point of its vector `y (.inl (f, s)) ≠ 0`, goes to the node of the
smoothed tree that `f` gives (`TreeCurve.smoothingNodeEquiv`). -/
theorem smoothingIncl_flag_of_eq_zero {f : C.Flag} (hf : τ f = 0) (s : Bool)
    (hfs : y (.inl (f, s)) ≠ 0) :
    C.smoothingIncl τ h hy
        ⟨(C.marking.specialPoint (.inl (f, s))).1, OnePoint.ofHomogeneous (y (.inl (f, s)))⟩ =
      nodeOfFlag _ ((C.smoothingNodeEquiv τ h hy).symm ⟨f, hf⟩) := by
  have := C.smoothingIncl_smoothingSpecialPointIndex τ h hy
    (.inl ((C.smoothingNodeEquiv τ h hy).symm ⟨f, hf⟩, s))
    (by simpa only [smoothingSpecialPointIndex_inl, Equiv.apply_symm_apply] using hfs)
  simpa only [smoothingSpecialPointIndex_inl, Equiv.apply_symm_apply, Marking.specialPoint_inl,
    mk_flagPoint] using this

variable {C τ h hy} {r : C.Flag → ℝ}

/-- **The flag points of the nodes that stay go to flag points of the smoothed tree.** For a
point `p` of `C` at a flag point of a node with `τ f = 0`, when no flag vector `y (.inl e)`
vanishes, the image of `p` in the normalization of `C.smoothing τ h hy` under
`TreeCurve.smoothingNormalizationMap` is a flag point of the smoothed tree. -/
theorem smoothingNormalizationMap_mem_flagPointSet {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.zeroFlagPoints y τ) (hy0 : ∀ e, y (.inl e) ≠ 0) :
    C.smoothingNormalizationMap τ h hy p ∈
      flagPointSet (C.smoothing τ h hy).data := by
  obtain ⟨e, he, rfl⟩ := hp
  rw [smoothingNormalizationMap_def, flagPointSet_eq_range]
  refine ⟨((C.smoothingNodeEquiv τ h hy).symm ⟨e.1, he⟩, e.2), ?_⟩
  rw [← Marking.specialPoint_inl (C.smoothing τ h hy).marking, specialPoint_smoothing,
    smoothingSpecialPointIndex_inl, Equiv.apply_symm_apply]
  dsimp only
  rw [C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ h.choose_spec.det_ne_zero
    (hy0 _)]

/-- **The points off the necks miss the flag points of the smoothed tree.** If the radii `r` fit
the necks and the vectors `y p` do not vanish, a point off the necks that is not a flag point of a
node with `τ f = 0` goes to no flag point of the normalization of `C.smoothing τ h hy` under
`TreeCurve.smoothingNormalizationMap`: by the plumbing relation, a point off the necks sent to such
a flag point is the flag point of a node with `τ f = 0`, at the point of its vector. -/
theorem NeckDiscs.smoothingNormalizationMap_notMem_flagPointSet (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ p, y p ≠ 0) {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks Z τ r \ C.zeroFlagPoints y τ) :
    C.smoothingNormalizationMap τ h hy p ∉ flagPointSet (C.smoothing τ h hy).data := by
  rw [flagPointSet_eq_range]
  rintro ⟨g, hg⟩
  exact hp.2 ⟨_, (C.smoothingNodeEquiv τ h hy g.1).property,
    eq_flagPoint_of_mk_eq h hy hr hy0 hp.1 g hg.symm⟩

/-- **On each component, the map off the necks is an open embedding.** If the radii `r` fit the
necks and the vectors `y p` do not vanish, then for each component `u` of `C`, the map into the
smoothed tree, restricted to the points of `u` off the necks that are not flag points of a node
with `τ f = 0`, is an open embedding into the glued curve of `C.smoothing τ h hy`. On `u` the map
is the Möbius transformation `TreeCurve.smoothingMoebius` followed by the quotient map
(`TreeCurve.smoothingIncl_def`), and these points miss the flag points of the smoothed tree, off
which the quotient map is an open embedding
(`TauCeti.NodalGluing.isOpenEmbedding_domRestrict_quotient_mk`). -/
theorem NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ p, y p ≠ 0) (u : C.V) :
    IsOpenEmbedding ((Sigma.mk u ⁻¹' (C.offNecks Z τ r \ C.zeroFlagPoints y τ)).domRestrict
      fun z ↦ C.smoothingIncl τ h hy ⟨u, z⟩) := by
  set D := Sigma.mk u ⁻¹' (C.offNecks Z τ r \ C.zeroFlagPoints y τ)
  have hD : IsOpen D :=
    (C.isOpen_offNecks_diff_zeroFlagPoints y τ r hr.det_ne_zero hr.pos).preimage
      continuous_sigmaMk
  set g := C.smoothingMoebius Z τ u
  set c := (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ u)
  have hk (z : D) : (⟨c, g • z.val⟩ : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) ∉
      flagPointSet (C.smoothing τ h hy).data := by
    have := hr.smoothingNormalizationMap_notMem_flagPointSet (h := h) (hy := hy) hy0 z.property
    rwa [smoothingNormalizationMap_def] at this
  let k := (flagPointSet (C.smoothing τ h hy).data)ᶜ.codRestrict
    (fun z : D ↦ (⟨c, g • z.val⟩ : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ)) hk
  have hkemb : IsOpenEmbedding k := (IsOpenEmbedding.sigmaMk.comp
    ((Homeomorph.smul g).isOpenEmbedding.comp hD.isOpenEmbedding_subtypeVal)).codRestrict _ hk
  have hfac : D.domRestrict (fun z ↦ C.smoothingIncl τ h hy ⟨u, z⟩) =
      (flagPointSet (C.smoothing τ h hy).data)ᶜ.domRestrict (Quotient.mk _) ∘ k := by
    funext z
    rw [Function.comp_apply, Set.domRestrict_apply, Set.domRestrict_apply,
      Set.val_codRestrict_apply, smoothingIncl_def,
      smoothingNormalizationMap_def]
  rw [hfac]
  exact (isOpenEmbedding_domRestrict_quotient_mk _).comp hkemb

/-- **The map off the necks is open.** If the radii `r` fit the necks and the vectors `y p` do
not vanish, the map into the smoothed tree, restricted to the points off the necks that are not
flag points of a node with `τ f = 0`, is an open map into the glued curve of
`C.smoothing τ h hy`: its restriction to each component is an open embedding
(`TreeCurve.NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk`). -/
theorem NeckDiscs.isOpenMap_domRestrict_smoothingIncl (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ p, y p ≠ 0) :
    IsOpenMap
      ((C.offNecks Z τ r \ C.zeroFlagPoints y τ).domRestrict (C.smoothingIncl τ h hy)) :=
  Set.isOpenMap_domRestrict_sigma.2 fun u ↦
    (hr.isOpenEmbedding_domRestrict_smoothingIncl_mk hy0 u).isOpenMap

end Incl

/-! ### The plumbing relation of the map -/

section Relation

variable {C} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ}
  {h : ∃ r, C.NeckDiscs Z y τ r}
  {hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q}

/-- **Points that satisfy the plumbing relation are identified.** Let the coordinate matrices
`Z e` be invertible, and let `p` and `q` lie on the source and the target of a branch `e` over a
node with `τ e.1 ≠ 0`, with coordinates `![a, b]` at `e` and `![a', b']` at its reverse such that
`a * a' = τ e.1 * b * b'`. Then `p` and `q` have the same image in the glued curve of the smoothed
tree. Unlike `TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`, the points need not lie off
the necks. -/
theorem smoothingIncl_eq_smoothingIncl_of_mul_eq (hZ : ∀ e, (Z e).det ≠ 0)
    {p q : Σ _ : C.V, OnePoint ℂ} {e : (serreGraph C.data).E} (ht : τ e.1 ≠ 0)
    (hs : (serreGraph C.data).src e = p.1) (htg : (serreGraph C.data).tgt e = q.1)
    (hrel : ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
          ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
        τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
          ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1) :
    C.smoothingIncl τ h hy p = C.smoothingIncl τ h hy q := by
  obtain ⟨u, z⟩ := p
  obtain ⟨w, z'⟩ := q
  dsimp only at hs htg hrel
  subst hs htg
  -- The branch matrix of `e` carries `z'` to `z`.
  have hd := C.det_branchMatrix_ne_zero ht (hZ e) (hZ _)
  have hB : C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z' ≠ 0 :=
    mt (Matrix.eq_zero_of_mulVec_eq_zero hd) (OnePoint.toHomogeneous_ne_zero z')
  have hz : OnePoint.ofHomogeneous (C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z') = z := by
    conv_rhs => rw [← OnePoint.ofHomogeneous_toHomogeneous z]
    refine (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hB
      (OnePoint.toHomogeneous_ne_zero z)).2 ?_
    refine (mul_eq_zero.1 ?_).resolve_left (Matrix.det_adjugate_ne_zero (hZ e))
    rw [← Matrix.det_of_mulVec_mulVec, adjugate_mulVec_branchMatrix_mulVec,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -(Z e).det * hrel
  -- The two ends of `e` lie in one class, where the Möbius transformations differ by the branch
  -- matrix of `e`.
  rw [smoothingIncl_def, smoothingIncl_def, smoothingNormalizationMap_def,
    smoothingNormalizationMap_def]
  dsimp only
  rw [← hz, ← smoothingMoebius_tgt_smul hZ ht,
    FlagPairData.contractClass_src_eq_tgt (S := {f | τ f ≠ 0}) ht]

/-- **The plumbing relation in centred coordinates.** Let the coordinate matrices `Z e` be
invertible and `e` a branch over a node with `τ e.1 ≠ 0`. The point of the source of `e` with
coordinate `w` at `e`, that is with homogeneous coordinates `Z e *ᵥ ![w, 1]`, and the point of
its target with coordinate `w'` at the reverse branch have the same image in the glued curve of
the smoothed tree when `w * w' = τ e.1`. -/
theorem smoothingIncl_eq_smoothingIncl_of_mul_eq_centered (hZ : ∀ e, (Z e).det ≠ 0)
    {e : (serreGraph C.data).E} (ht : τ e.1 ≠ 0) {w w' : ℂ} (hw : w * w' = τ e.1) :
    C.smoothingIncl τ h hy
        ⟨(serreGraph C.data).src e, OnePoint.ofHomogeneous (Z e *ᵥ ![w, 1])⟩ =
      C.smoothingIncl τ h hy ⟨(serreGraph C.data).tgt e,
        OnePoint.ofHomogeneous (Z ((serreGraph C.data).rev e) *ᵥ ![w', 1])⟩ := by
  obtain ⟨c, -, hcv⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul
    (Matrix.mulVec_vecCons_one_ne_zero (hZ e) w)
  obtain ⟨c', -, hcv'⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul
    (Matrix.mulVec_vecCons_one_ne_zero (hZ ((serreGraph C.data).rev e)) w')
  refine smoothingIncl_eq_smoothingIncl_of_mul_eq hZ ht rfl rfl ?_
  dsimp only
  rw [hcv, hcv', Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.adjugate_mul]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hw]
  ring

/-- **The plumbing relation.** Let the radii `r` fit the coordinate matrices `Z`, the vectors `y`
and the gluing parameters `τ`, and let the vectors `y p` not vanish. Two points `p` and `q` off
the necks have the same image in the glued curve of the smoothed tree exactly when
* `p = q`; or
* they are the two flag points of a node `f` with `τ f = 0`, at the points of their vectors; or
* they lie on the two ends of a branch `e` over a node with `τ e.1 ≠ 0`, and their coordinates
  `![a, b] = adjugate (Z e) *ᵥ OnePoint.toHomogeneous p.2` at `e` and `![a', b']` at its reverse
  satisfy `a * a' = τ e.1 * b * b'`; in the coordinates `u = (Z e)⁻¹ • p.2` and
  `u' = (Z (rev e))⁻¹ • q.2`, this is `u * u' = τ e.1`. -/
theorem NeckDiscs.smoothingIncl_eq_smoothingIncl_iff (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ p, y p ≠ 0) {p q : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks Z τ r)
    (hq : q ∈ C.offNecks Z τ r) :
    C.smoothingIncl τ h hy p = C.smoothingIncl τ h hy q ↔
      p = q ∨
        (∃ (f : C.Flag) (s : Bool), τ f = 0 ∧
          p = ⟨(C.marking.specialPoint (.inl (f, s))).1,
            OnePoint.ofHomogeneous (y (.inl (f, s)))⟩ ∧
          q = ⟨(C.marking.specialPoint (.inl (f, !s))).1,
            OnePoint.ofHomogeneous (y (.inl (f, !s)))⟩) ∨
        ∃ e : (serreGraph C.data).E, τ e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
          (serreGraph C.data).tgt e = q.1 ∧
            ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
                ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
              τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
                ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [smoothingIncl_def, smoothingIncl_def] at heq
    rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact heq)) with
      hrep | hflag
    · -- The images agree on the normalization of the smoothed tree.
      rw [smoothingNormalizationMap_def, smoothingNormalizationMap_def] at hrep
      obtain ⟨hc, h2⟩ := Sigma.mk.inj hrep
      replace hc := (C.smoothingComponentEquiv τ h hy).symm.injective hc
      replace h2 := eq_of_heq h2
      rw [smoothingMoebius_smul _ _ hr.det_ne_zero, smoothingMoebius_smul _ _ hr.det_ne_zero,
        ← hc] at h2
      rcases hr.eq_or_exists_mul_eq_of_ofHomogeneous_eq hp hq
        (FlagPairData.contractClass_contractBase _ _ _)
        ((FlagPairData.contractClass_contractBase _ _ _).trans hc) h2 with h' | h'
      exacts [.inl h', .inr (.inr h')]
    · -- The images are the two flag points of a node of the smoothed tree.
      obtain ⟨g, h1, h2⟩ := flagRel_iff_exists_flagPoint.1 hflag
      exact .inr (.inl ⟨_, g.2, (C.smoothingNodeEquiv τ h hy g.1).property,
        eq_flagPoint_of_mk_eq h hy hr hy0 hp g h1, eq_flagPoint_of_mk_eq h hy hr hy0 hq _ h2⟩)
  rintro (rfl | ⟨f, s, hf, rfl, rfl⟩ | ⟨e, ht, hs, htg, hrel⟩)
  · rfl
  · rw [smoothingIncl_flag_of_eq_zero _ _ _ _ hf _ (hy0 _),
      smoothingIncl_flag_of_eq_zero _ _ _ _ hf _ (hy0 _)]
  · exact smoothingIncl_eq_smoothingIncl_of_mul_eq hr.det_ne_zero ht hs htg hrel

/-- **The points off the necks sent to a surviving special point.** Let the radii `r` fit the
necks, let the vectors `y p` not vanish, and let `σ` be a mark or a flag point of a node with
`τ f = 0`. A point `p` off the necks has the same image in the glued curve of the smoothed tree as
`σ`, at the point of its vector, exactly when `p` is that point, or `p` and `σ` are the two flag
points of a node `f` with `τ f = 0`, at the points of their vectors: across a smoothed node, a
point off the necks meets no such special point. -/
theorem NeckDiscs.smoothingIncl_eq_smoothingIncl_specialPoint_iff (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ p, y p ≠ 0) {p : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks Z τ r)
    {σ : C.Flag × Bool ⊕ L} (hσ : ∀ e, σ = .inl e → τ e.1 = 0) :
    C.smoothingIncl τ h hy p = C.smoothingIncl τ h hy
        ⟨(C.marking.specialPoint σ).1, OnePoint.ofHomogeneous (y σ)⟩ ↔
      p = ⟨(C.marking.specialPoint σ).1, OnePoint.ofHomogeneous (y σ)⟩ ∨
        ∃ (f : C.Flag) (s : Bool), τ f = 0 ∧
          p = ⟨(C.marking.specialPoint (.inl (f, s))).1,
            OnePoint.ofHomogeneous (y (.inl (f, s)))⟩ ∧
          (⟨(C.marking.specialPoint σ).1, OnePoint.ofHomogeneous (y σ)⟩ :
            Σ _ : C.V, OnePoint ℂ) =
            ⟨(C.marking.specialPoint (.inl (f, !s))).1,
              OnePoint.ofHomogeneous (y (.inl (f, !s)))⟩ := by
  rw [hr.smoothingIncl_eq_smoothingIncl_iff hy0 hp (hr.mk_specialPoint_mem_offNecks hσ)]
  refine ⟨fun h' ↦ ?_, fun h' ↦ h'.imp_right .inl⟩
  rcases h' with h' | h' | ⟨e, ht, hs, htg, hrel⟩
  · exact .inl h'
  · exact .inr h'
  · exact (not_mul_eq_of_specialPoint hr hp hσ e ht hs htg hrel).elim

/-- Two points off the square-root cores on the two ends of a branch `e` with `τ e.1 ≠ 0` are in
no plumbing relation: with coordinates `![a, b]` at `e` and `![a', b']` at its reverse,
`‖τ e.1‖ * ‖b‖ ^ 2 < ‖a‖ ^ 2` and `‖τ e.1‖ * ‖b'‖ ^ 2 < ‖a'‖ ^ 2` give
`‖τ e.1 * b * b'‖ < ‖a * a'‖`. -/
private theorem not_mul_eq_of_mem_offSqrtCores {p q : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offSqrtCores Z τ) (hq : q ∈ C.offSqrtCores Z τ) (e : (serreGraph C.data).E)
    (ht : τ e.1 ≠ 0) (hs : (serreGraph C.data).src e = p.1)
    (htg : (serreGraph C.data).tgt e = q.1)
    (hrel : ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
      τ e.1 * ((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1) : False := by
  have h1 := hp e ht (by rw [Marking.fst_specialPoint_inl, hs])
  have h2 := hq ((serreGraph C.data).rev e) (by rwa [serreGraph_rev_fst])
    (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, htg])
  rw [serreGraph_rev_fst] at h2
  have hn := congrArg (‖·‖ ^ 2) hrel
  simp only [norm_mul, mul_pow] at hn
  set a := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖
  set b := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖
  set a' := ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0‖
  set b' := ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1‖
  have ha : 0 < a ^ 2 := (by positivity : 0 ≤ ‖τ e.1‖ * b ^ 2).trans_lt h1
  -- `(‖τ‖ * b * b') ^ 2 = (‖τ‖ * b ^ 2) * (‖τ‖ * b' ^ 2) < a ^ 2 * a' ^ 2`.
  have : ‖τ e.1‖ ^ 2 * b ^ 2 * b' ^ 2 < a ^ 2 * a' ^ 2 :=
    calc ‖τ e.1‖ ^ 2 * b ^ 2 * b' ^ 2 = (‖τ e.1‖ * b ^ 2) * (‖τ e.1‖ * b' ^ 2) := by ring
      _ ≤ a ^ 2 * (‖τ e.1‖ * b' ^ 2) := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ < a ^ 2 * a' ^ 2 := mul_lt_mul_of_pos_left h2 ha
  exact this.ne hn.symm

/-- **The map is injective off the square-root cores.** If the radii fit the necks and the
vectors `y p` do not vanish, the map into the glued curve of the smoothed tree is injective on the
points off the square-root cores (`TreeCurve.offSqrtCores`) that are not flag points of a node
with `τ f = 0`. Such points lie off the necks, and no two of them satisfy the plumbing relation of
`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`. -/
theorem injOn_smoothingIncl (hy0 : ∀ p, y p ≠ 0) :
    InjOn (C.smoothingIncl τ h hy) (C.offSqrtCores Z τ \ C.zeroFlagPoints y τ) := by
  intro p hp q hq heq
  have hr := h.choose_spec
  rcases (hr.smoothingIncl_eq_smoothingIncl_iff hy0 (hr.offSqrtCores_subset_offNecks hp.1)
    (hr.offSqrtCores_subset_offNecks hq.1)).1 heq with
      hpq | ⟨f, s, hf, rfl, -⟩ | ⟨e, ht, hs, htg, hrel⟩
  · exact hpq
  · exact (hp.2 ⟨_, hf, rfl⟩).elim
  · exact (not_mul_eq_of_mem_offSqrtCores hp.1 hq.1 e ht hs htg hrel).elim

end Relation

end TreeCurve

end SymplecticGeometry.StableCurve

end
