/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Basic
public import TauCeti.Geometry.Symplectic.Floer.Chart
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyFamily
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Membership in the Cayley balls is an open condition in families

Fix a smooth almost complex structure `J₀` and a nondegenerate two-form `ω` on `M`. At each
point `x`, the Cayley ball `TauCeti.SymplecticForm.cayleyBall` of `ω_x` at `J₀ x` consists of the
endomorphisms `C` of `T_x M` that anticommute with `J₀ x` and satisfy
`ω(C v, J₀ C v) < ω(v, J₀ v)` for every `v ≠ 0`. The second condition says that the bilinear form
`(v, w) ↦ ω(v, J₀ w) - ω(C v, J₀ C w)` is positive on nonzero diagonal vectors, which is an open
condition on a form on a finite-dimensional space
(`TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos`).

Read in the chart at a point `α`, with `ω(·, J₀ ·)` written as Tau Ceti's
`TauCeti.SmoothTwoForm.associatedBilinFormInChartAt` and the endomorphisms written in the
trivialization of `End(TM)` given by `ContinuousLinearMap.inCoordinates`, this form depends
continuously on the point and on a parameter `z`, as soon as the family `η z x` of endomorphisms
does. So membership of `η z x` in the Cayley ball at `x` persists for `(z, x)` near a pair where it
holds, among the parameters of the set `S` on which `η` is continuous
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_mem_cayleyBall`). Over a compact set `L` of
points, the tube lemma (`IsCompact.eventually_forall_of_forall_eventually`) turns this into an open
neighbourhood of every set `K ⊆ S` of parameters at which the family lies in the Cayley balls at
the points of `L`, on which it still does
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_forall_mem_cayleyBall`).
For a compact manifold, `L` is all of `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_forall_mem_cayleyBall_of_compactSpace`).
Then take a family `ζ` that is smooth in the charts over a set `T` of parameters and lies in the
Cayley balls over a closed set `K ⊆ T`. Multiplied by a smooth cutoff equal to `1` on `K` and to
`0` off such a neighbourhood of `K`, it lies in the balls over all of `T`, since the balls are
balanced and contain `0`. Its Cayley parametrization
(`TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family`) is then a family of tame structures,
smooth in the charts over `T`, whose member at `z ∈ K` is the Cayley parametrization of `ζ z`
(`TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family_of_isClosed`).

The openness argument follows Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_nhds_forall_mul_norm_mvfderiv_sq_le`, which
reads tameness in the same charts through `associatedBilinFormInChartAt`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.eventually_mem_cayleyBall`: membership in the Cayley ball
  is open jointly in the parameter and the point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_forall_mem_cayleyBall`: it holds on an open
  neighbourhood of a set of parameters where it holds, uniformly over a compact set of points.
* `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family_of_isClosed`: on a compact
  manifold, the Cayley parametrization of a family in the Cayley balls over a closed set of
  parameters extends from that set to a smooth family of tame structures.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley ball of tame complex structures).
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.2 (families of almost complex structures through their Cayley coordinates).
-/

public section

open Bundle ContinuousLinearMap Filter Set Topology
open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {P : Type*} [TopologicalSpace P] {S : Set P}
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {η : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}

/-- In the chart at `α`, the form `ω(v, J₀ w) - ω(C v, J₀ C w)` at the point
`x = (extChartAt I α).symm y`, for `C = η z x` read in the trivialization of `End(TM)`. -/
private noncomputable def cayleyDefectInChartAt (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) (α : M)
    (η : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) (p : P × E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let b := ω.associatedBilinFormInChartAt α (fun _ : P ↦ J₀.almostComplexStructureAt) p
  let c := inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
    ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2))
  b - ((compL ℝ E E ℝ).flip c).comp (b.comp c)

omit [TopologicalSpace P] in
/-- At the chart image of a point `x` of the chart source, the form `cayleyDefectInChartAt`
evaluated twice on the coordinates of a tangent vector `v` is `ω(v, J₀ v) - ω(C v, J₀ C v)`. -/
private theorem cayleyDefectInChartAt_extChartAt (hω : ω.IsNondegenerate) {α x : M}
    (hx : x ∈ (extChartAt I α).source) (z : P) (v : TangentSpace I x) :
    cayleyDefectInChartAt ω J₀ α η (z, extChartAt I α x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v) =
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v) -
        hω.symplecticFormAt x (η z x v) (J₀.almostComplexStructureAt x (η z x v)) := by
  set T := trivializationAt E (TangentSpace I) α
  have hxT : x ∈ T.baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  -- The endomorphism read in coordinates sends the coordinates of `v` to those of `η z x v`.
  have hc : inCoordinates E (TangentSpace I) E (TangentSpace I) α
      ((extChartAt I α).symm (extChartAt I α x)) α ((extChartAt I α).symm (extChartAt I α x))
      (η z ((extChartAt I α).symm (extChartAt I α x))) (T.continuousLinearMapAt ℝ x v) =
      T.continuousLinearMapAt ℝ x (η z x v) := by
    rw [(extChartAt I α).left_inv hx, inCoordinates, comp_apply, comp_apply,
      T.symmL_continuousLinearMapAt hxT]
  simp only [cayleyDefectInChartAt, sub_apply, comp_apply, flip_apply,
    compL_apply]
  rw [hc, ω.associatedBilinFormInChartAt_extChartAt _ z hx,
    ω.associatedBilinFormInChartAt_extChartAt _ z hx, ← hω.symplecticFormAt_apply,
    ← hω.symplecticFormAt_apply]

/-- The form `cayleyDefectInChartAt` is continuous on `S ×ˢ (extChartAt I α).target` when the
family `η`, read in the trivialization of `End(TM)` at `α`, is. -/
private theorem continuousOn_cayleyDefectInChartAt {α : M}
    (hη : ContinuousOn (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target)) :
    ContinuousOn (cayleyDefectInChartAt ω J₀ α η) (S ×ˢ (extChartAt I α).target) := by
  have hb : ContinuousOn
      (ω.associatedBilinFormInChartAt α (fun _ : P ↦ J₀.almostComplexStructureAt))
      (S ×ˢ (extChartAt I α).target) :=
    continuousOn_associatedBilinFormInChartAt (fun _ hp ↦ hp.2)
      ((ContinuousOn.comp (s := S ×ˢ (extChartAt I α).target) (J₀.contDiffOn_inChart α).continuousOn
        continuousOn_snd fun _ hp ↦ hp.2).congr
        fun p _ ↦ Floer.almostComplexInChartAt_almostComplexStructureAt (fun _ : P ↦ J₀) α p)
  -- Subtraction of bilinear forms is not found continuous by instance search here, so the form
  -- is shown continuous entry by entry.
  refine continuousOn_clm_apply.2 fun u ↦ continuousOn_clm_apply.2 fun w ↦ ?_
  simp only [cayleyDefectInChartAt, sub_apply, comp_apply, flip_apply, compL_apply]
  exact ((hb.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
    ((hb.clm_apply (hη.clm_apply continuousOn_const)).clm_apply (hη.clm_apply continuousOn_const))

/-- **Membership in the Cayley balls is open in the parameter and the point.** Let `ω` be a
nondegenerate two-form and `J₀` a smooth almost complex structure on `M`, and let `η z x` be
endomorphisms of the tangent spaces depending on a parameter `z`, whose expression in the
trivialization of `End(TM)` at `m` is continuous on `S ×ˢ (extChartAt I m).target`. If `η k m` lies
in the Cayley ball of `ω_m` at `J₀ m` for some `k ∈ S`, then `η z x` lies in the Cayley ball of
`ω_x` at `J₀ x` for every `(z, x)` near `(k, m)` with `z ∈ S` at which `η z x` anticommutes with
`J₀ x`. -/
theorem IsNondegenerate.eventually_mem_cayleyBall (hω : ω.IsNondegenerate) {k : P} {m : M}
    (hk : k ∈ S)
    (hη : ContinuousOn (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) m ((extChartAt I m).symm p.2) m
        ((extChartAt I m).symm p.2) (η p.1 ((extChartAt I m).symm p.2)))
      (S ×ˢ (extChartAt I m).target))
    (h : (η k m).toLinearMap ∈
      (hω.symplecticFormAt m).cayleyBall (J₀.almostComplexStructureAt m)) :
    ∀ᶠ q : P × M in 𝓝 (k, m), q.1 ∈ S →
      (η q.1 q.2).toLinearMap * (J₀.almostComplexStructureAt q.2).toLinearMap =
        -((J₀.almostComplexStructureAt q.2).toLinearMap * (η q.1 q.2).toLinearMap) →
      (η q.1 q.2).toLinearMap ∈
        (hω.symplecticFormAt q.2).cayleyBall (J₀.almostComplexStructureAt q.2) := by
  set φ := extChartAt I m
  set T := trivializationAt E (TangentSpace I) m
  set Φ := cayleyDefectInChartAt ω J₀ m η
  set O := {b : E →L[ℝ] E →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < b v v}
  -- At a point of the chart source, the contraction condition is `Φ (z, φ x) ∈ O`.
  have key : ∀ z, ∀ x ∈ φ.source, Φ (z, φ x) ∈ O ↔ ∀ v : TangentSpace I x, v ≠ 0 →
      hω.symplecticFormAt x (η z x v) (J₀.almostComplexStructureAt x (η z x v)) <
        hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v) := by
    intro z x hx
    have hxT : x ∈ T.baseSet :=
      TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
    refine ⟨fun hΦ v hv ↦ ?_, fun hb a ha ↦ ?_⟩
    · have := hΦ (T.continuousLinearMapAt ℝ x v) fun h0 ↦ hv <| by
        rw [← T.symmL_continuousLinearMapAt (R := ℝ) hxT v, h0, map_zero]
      rw [cayleyDefectInChartAt_extChartAt hω hx] at this
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v : TangentSpace I x, T.continuousLinearMapAt ℝ x v = a :=
        ⟨T.symmL ℝ x a, Trivialization.continuousLinearMapAt_symmL _ hxT a⟩
      rw [cayleyDefectInChartAt_extChartAt hω hx]
      exact sub_pos.2 (hb v fun hv ↦ ha (by rw [hv, map_zero]))
  have hm : (k, φ m) ∈ S ×ˢ φ.target := ⟨hk, mem_extChartAt_target m⟩
  have hO : ∀ᶠ p in 𝓝[S ×ˢ φ.target] (k, φ m), Φ p ∈ O :=
    (continuousOn_cayleyDefectInChartAt hη (k, φ m) hm).eventually_mem
      (isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds
        ((key k m (mem_extChartAt_source m)).2 (SymplecticForm.mem_cayleyBall.1 h).2))
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin.1 hO
  -- Pull the neighbourhood back along `(z, x) ↦ (z, φ x)`, which is continuous at `(k, m)`.
  have hg : ContinuousAt (fun q : P × M ↦ (q.1, φ q.2)) (k, m) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (k, m))
      (continuousAt_extChartAt (I := I) m) continuousAt_snd)
  filter_upwards [hg.preimage_mem_nhds (hu.mem_nhds hus.1),
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) m)]
    with q hqu hqs hqS hanti
  exact SymplecticForm.mem_cayleyBall.2 ⟨hanti, (key q.1 q.2 hqs).1
    (hus.2 ⟨hqu, hqS, φ.map_source hqs⟩)⟩

/-- **A uniform neighbourhood of parameters in the Cayley balls.** Let `ω` be a nondegenerate
two-form and `J₀` a smooth almost complex structure on `M`, let `L ⊆ M` be compact,
let `K ⊆ S` be sets of parameters, and let `η z x` be endomorphisms of the tangent spaces
such that

* for every `α ∈ L`, the expression of `η` in the trivialization of `End(TM)` at `α` is continuous
  on `S ×ˢ (extChartAt I α).target`;
* `η z x` anticommutes with `J₀ x` for `z ∈ S` and `x ∈ L`;
* `η z x` lies in the Cayley ball of `ω_x` at `J₀ x` for `z ∈ K` and `x ∈ L`.

Then there is an open set `U ⊇ K` such that `η z x` lies in the Cayley ball of `ω_x` at `J₀ x`
for every `z ∈ U ∩ S` and `x ∈ L`. -/
theorem IsNondegenerate.exists_isOpen_forall_mem_cayleyBall (hω : ω.IsNondegenerate)
    {K : Set P} {L : Set M} (hKS : K ⊆ S) (hL : IsCompact L)
    (hη : ∀ α ∈ L, ContinuousOn (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    (hanti : ∀ z ∈ S, ∀ x ∈ L,
      (η z x).toLinearMap * (J₀.almostComplexStructureAt x).toLinearMap =
        -((J₀.almostComplexStructureAt x).toLinearMap * (η z x).toLinearMap))
    (hball : ∀ z ∈ K, ∀ x ∈ L, (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U ∩ S, ∀ x ∈ L, (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  refine ⟨interior {z | z ∈ S → ∀ x ∈ L, (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)}, isOpen_interior,
    fun k hk ↦ mem_interior_iff_mem_nhds.2 ?_, fun z hz x hx ↦ interior_subset hz.1 hz.2 x hx⟩
  -- Near each `(k, m)` with `m ∈ L` the family stays in the balls; the tube lemma over `L`.
  have := hL.eventually_forall_of_forall_eventually (x₀ := k)
    (P := fun z x ↦ z ∈ S → x ∈ L → (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x))
    fun m hm ↦ (hω.eventually_mem_cayleyBall (hKS hk) (hη m hm) (hball k hk m hm)).mono
      fun q hq hqS hqL ↦ hq hqS (hanti q.1 hqS q.2 hqL)
  filter_upwards [this] with z hz hzS x hx using hz x hx hzS hx

/-- **A uniform neighbourhood of parameters in the Cayley balls, on a compact manifold.** The case
`L = M` of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_forall_mem_cayleyBall`: if `η`
is continuous in the charts over `S`, anticommutes with `J₀` over `S` and lies in the Cayley balls
over `K ⊆ S`, then it lies in the Cayley balls at every point for the parameters of
`S` in an open neighbourhood of `K`. -/
theorem IsNondegenerate.exists_isOpen_forall_mem_cayleyBall_of_compactSpace [CompactSpace M]
    (hω : ω.IsNondegenerate) {K : Set P} (hKS : K ⊆ S)
    (hη : ∀ α : M, ContinuousOn (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    (hanti : ∀ z ∈ S, ∀ x,
      (η z x).toLinearMap * (J₀.almostComplexStructureAt x).toLinearMap =
        -((J₀.almostComplexStructureAt x).toLinearMap * (η z x).toLinearMap))
    (hball : ∀ z ∈ K, ∀ x, (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U ∩ S, ∀ x, (η z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  obtain ⟨U, hU, hKU, h⟩ := hω.exists_isOpen_forall_mem_cayleyBall hKS isCompact_univ
    (fun α _ ↦ hη α) (fun z hz x _ ↦ hanti z hz x) fun z hz x _ ↦ hball z hz x
  exact ⟨U, hU, hKU, fun z hz x ↦ h z hz x (mem_univ x)⟩

/-- **A family of fields in the Cayley balls over a closed set of parameters gives a family of
tame structures.** Let `J₀` be compatible with `ω` on a compact manifold, and let `ζ z`, for `z`
in a finite-dimensional space `Q`, be a family of fields of endomorphisms of the tangent spaces
that is `C^∞` in the charts over `T ⊆ Q`, anticommutes with `J₀` over `T`, and lies in the
Cayley balls of `ω` at `J₀` over a closed set `K ⊆ T`. Then there is a family `J` of smooth almost
complex structures, tamed by `ω` over `T` and `C^∞` in the charts over `T`, such that `J z` is
the Cayley parametrization of `ζ z` relative to `J₀` for `z ∈ K`. -/
theorem Compatible.exists_cayleyParam_family_of_isClosed [CompactSpace M]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {T K : Set Q}
    (h₀ : ω.Compatible J₀) (hK : IsClosed K) (hKT : K ⊆ T)
    {ζ : Q → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hζ : ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Q × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (ζ p.1 ((extChartAt I α).symm p.2)))
      (T ×ˢ (extChartAt I α).target))
    (hanti : ∀ z ∈ T, ∀ x,
      (ζ z x).toLinearMap * (J₀.almostComplexStructureAt x).toLinearMap =
        -((J₀.almostComplexStructureAt x).toLinearMap * (ζ z x).toLinearMap))
    (hball : ∀ z ∈ K, ∀ x, (ζ z x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    ∃ J : Q → SmoothAlmostComplexStructure I M,
      (∀ z ∈ K, ∀ x, (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (ζ z x)) ∧
      (∀ z ∈ T, ω.Tames (J z)) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
        (T ×ˢ (extChartAt I α).target) := by
  have hω := h₀.isNondegenerate
  obtain ⟨U, hU, hKU, hUball⟩ := hω.exists_isOpen_forall_mem_cayleyBall_of_compactSpace hKT
    (fun α ↦ (hζ α).continuousOn) hanti hball
  -- a cutoff `ρ`, equal to `1` on `K` and to `0` off `U`
  obtain ⟨ρ, hρ, hρr, hρ0, hρ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  have hc (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Q × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (ρ p.1 • ζ p.1 ((extChartAt I α).symm p.2)))
      (T ×ˢ (extChartAt I α).target) :=
    ((hρ.comp contDiff_fst).contDiffOn.smul (hζ α)).congr fun p _ ↦ inCoordinates_smul (ρ p.1) _
  have hb (z : Q) (hz : z ∈ T) (x : M) : (ρ z • ζ z x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
    have htame := hω.tames_iff.1 h₀.tames x
    rw [ContinuousLinearMap.toLinearMap_smul]
    by_cases hzU : z ∈ U
    · refine htame.balanced_cayleyBall.smul_mem ?_ (hUball z ⟨hzU, hz⟩ x)
      rw [Real.norm_eq_abs, abs_of_nonneg (hρr ⟨z, rfl⟩).1]
      exact (hρr ⟨z, rfl⟩).2
    · rw [(hρ0 z).1 hzU, zero_smul]
      exact htame.zero_mem_cayleyBall
  obtain ⟨J, hJ, hJt, hJc⟩ := h₀.exists_cayleyParam_family hc hb
  refine ⟨J, fun z hz x ↦ ?_, hJt, hJc⟩
  rw [hJ z (hKT hz) x, (hρ1 z).1 hz, one_smul]

end SmoothTwoForm

end TauCeti
