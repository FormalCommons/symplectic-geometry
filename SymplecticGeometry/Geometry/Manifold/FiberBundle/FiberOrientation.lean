/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import SymplecticGeometry.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Family

/-!
# Orientation behaviour of the fibre maps of a diffeomorphism over the base

Let `A` and `A'` be `C^n` atlases, `n ≠ 0`, of maps `proj : M → B` and `proj' : M' → B` with the
same model fibre `F`, a preconnected finite-dimensional real manifold with an orientation `oF`, and
suppose that the coordinate changes of both atlases preserve `oF` (both have structure group
`Diffeomorph.orientationPreservingSubgroup _ oF`). Let `Φ : M ≃ₘ^n⟮IM, IM'⟯ M'` be a
diffeomorphism over the base, `proj' ∘ Φ = proj`. Over a point `b` of the base sets of
`A.trivAt b₀` and `A'.trivAt b₁`, the fibre map of `Φ` read through these two charts is the
diffeomorphism `v ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).symm (b, v)))).2` of `F`
(`Bundle.Trivialization.fiberDiffeomorph`).

If `B` is preconnected, these fibre maps either all preserve `oF` at every point, or all reverse
it at every point. The argument has three steps:

* each fibre map is a diffeomorphism of the preconnected manifold `F`, so it preserves `oF`
  everywhere or reverses it everywhere
  (`IsLocalDiffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`);
* a change of charts composes the fibre map on both sides with coordinate changes
  (`Bundle.Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans` and
  `Bundle.Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph`), which lie in the
  structure group (`TauCeti.MapFiber.Atlas.HasStructureGroup.coordChangeDiffeomorph_mem`), so
  whether the fibre map lies in the structure group does not depend on the charts
  (`TauCeti.MapFiber.Atlas.HasStructureGroup.fiberDiffeomorph_mem_iff`, for any structure group);
* over the base sets of the charts at a point `a`, the fibre maps form a jointly smooth family
  (`Bundle.Trivialization.contMDiffOn_snd_comp_symm`), so their behaviour is locally constant
  in the point of the base (Tau Ceti's
  `TauCeti.Manifold.Orientation.isLocallyConstant_isOrientationPreservingAt`), hence constant on
  the preconnected base.

## Main results

* `HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`:
  over a preconnected base, the fibre maps of a diffeomorphism over the base all preserve or all
  reverse the orientation of the fibre;
* `HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt_trivAt`:
  the same, for the fibre maps over `c` through the chart of `A` at `c`, the form that the
  transport lemmas of `Geometry/Symplectic/Fibration/Basic.lean` take as hypothesis.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 15 (orientations).
-/

public section

open Bundle Filter Set TauCeti.Manifold.Orientation
open scoped Manifold Topology ContDiff

namespace TauCeti.MapFiber.Atlas

variable {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F] [PreconnectedSpace F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B} {A : Atlas F proj} {A' : Atlas F proj'}
  {ι : Type*} [Fintype ι] {oF : Manifold.Orientation IF F ι}

/-- **The fibre maps of a diffeomorphism over a preconnected base all preserve or all reverse
the fibre orientation.** Let `A` and `A'` be `C^n` atlases, `n ≠ 0`, of `proj : M → B` and
`proj' : M' → B` with the same preconnected, finite-dimensional, oriented model fibre `(F, oF)`,
whose coordinate changes preserve `oF`, and let `Φ : M → M'` be a `C^n` diffeomorphism with
`proj' ∘ Φ = proj`. If `B` is preconnected, then either for all charts `A.trivAt b₀` and
`A'.trivAt b₁`, all points `b` of both base sets and all `v : F`, the fibre diffeomorphism of `Φ`
over `b` through these charts (`Bundle.Trivialization.fiberDiffeomorph`) preserves `oF` at `v`,
or for all of them it reverses `oF` at `v`. -/
theorem HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    [IsManifold IB 1 B] [PreconnectedSpace B] {hn : n ≠ 0}
    (hH : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hH' : A'.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) :
    (∀ b₀ b₁ b (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) v,
      IsOrientationPreservingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v) ∨
    (∀ b₀ b₁ b (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) v,
      IsOrientationReversingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v) := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨v₀⟩⟩
  · exact .inl fun _ _ _ _ _ v ↦ isEmptyElim v
  -- Whether the fibre map over `b` through the charts at `b` preserves `oF`.
  obtain ⟨Q, hQdef⟩ : ∃ Q : B → Prop, ∀ b, Q b ↔ (A.trivAt b).fiberDiffeomorph (A'.trivAt b)
      (hA.isContMDiff_trivAt b) (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b)
      (A'.mem_baseSet_trivAt b) ∈ Diffeomorph.orientationPreservingSubgroup hn oF :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  -- Each fibre map preserves `oF` everywhere or reverses it everywhere.
  have hdi {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :=
    IsLocalDiffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
      (Diffeomorph.isLocalDiffeomorph ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁)) hn oF oF
  -- Over `b`, the fibre map through any charts preserves `oF` everywhere exactly when `Q b`.
  have hQ {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      Q b ↔ ∀ v, IsOrientationPreservingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v := by
    rw [hQdef, ← Diffeomorph.mem_orientationPreservingSubgroup_iff (hn := hn),
      hH.fiberDiffeomorph_mem_iff hH' hA hA' Φ h hb₀ hb₁]
  -- It does so as soon as it preserves `oF` at `v₀`.
  have hQ₀ {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      Q b ↔ IsOrientationPreservingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v₀ := by
    rw [hQ hb₀ hb₁]
    refine ⟨fun hp ↦ hp v₀, fun hp ↦ (hdi hb₀ hb₁).resolve_right fun hr ↦ ?_⟩
    exact not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _ ⟨hp, hr v₀⟩
  -- `Q` is locally constant, since the fibre maps through the charts at `a` form a smooth family
  -- over the base sets of these charts.
  have hloc : IsLocallyConstant Q := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun a ↦ ?_
    let U : TopologicalSpace.Opens B :=
      ⟨(A.trivAt a).baseSet ∩ (A'.trivAt a).baseSet,
        (A.trivAt a).open_baseSet.inter (A'.trivAt a).open_baseSet⟩
    have ha : a ∈ U := ⟨A.mem_baseSet_trivAt a, A'.mem_baseSet_trivAt a⟩
    let G : U × F → F := fun q ↦
      (A'.trivAt a (Φ ((A.trivAt a).toOpenPartialHomeomorph.symm ((q.1 : B), q.2)))).2
    have hG : ContMDiff (IB.prod IF) IF 1 G := by
      refine ((Trivialization.contMDiffOn_snd_comp_symm (A.trivAt a) (A'.trivAt a)
        (hA.contMDiffOn_trivAt_symm a) (hA'.contMDiffOn_trivAt a) Φ.contMDiff h).comp_contMDiff
        (contMDiff_subtypeVal.prodMap contMDiff_id) fun q ↦ ⟨q.1.property, mem_univ _⟩).of_le ?_
      exact ENat.one_le_iff_ne_zero_withTop.mpr hn
    -- Over `q`, the slice of `G` is the fibre diffeomorphism through the charts at `a`.
    have hGq (q : U) : (fun y ↦ G (q, y)) = ⇑((A.trivAt a).fiberDiffeomorph (A'.trivAt a)
        (hA.isContMDiff_trivAt a) (hA'.isContMDiff_trivAt a) Φ h q.property.1 q.property.2) :=
      funext fun w ↦ (Trivialization.fiberDiffeomorph_apply ..).symm
    have hGd (q : U) : (mfderiv IF IF (fun y ↦ G (q, y)) v₀).IsInvertible := by
      rw [hGq]
      exact Diffeomorph.isInvertible_mfderiv _ hn
    have hQG (q : U) : Q q ↔ IsOrientationPreservingAt oF oF (fun y ↦ G (q, y)) v₀ := by
      rw [hGq q]
      exact hQ₀ q.property.1 q.property.2
    have hev := (isLocallyConstant_isOrientationPreservingAt oF oF hG v₀ hGd).eventually_eq
      ⟨a, ha⟩
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨a, ha⟩, Filter.eventually_map]
    filter_upwards [hev] with q hq
    exact propext ((hQG q).trans (Iff.of_eq hq) |>.trans (hQG ⟨a, ha⟩).symm)
  by_cases hall : ∀ b, Q b
  · exact .inl fun b₀ b₁ b hb₀ hb₁ ↦ (hQ hb₀ hb₁).1 (hall b)
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    refine .inr fun b₀ b₁ b hb₀ hb₁ ↦ (hdi hb₀ hb₁).resolve_left fun hp ↦ hc ?_
    rwa [hloc.apply_eq_of_preconnectedSpace c b, hQ hb₀ hb₁]

namespace HasStructureGroup

/-- **The fibre maps of a diffeomorphism over a preconnected base, read through the chart of the
source at the point, all preserve or all reverse the fibre orientation.** This is
`HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt` for the
charts `A.trivAt c` and `A'.trivAt b'` over a point `c` of the base set of `A'.trivAt b'`: in this
form its two cases are the fibre hypotheses of
`IsOrientedCompatible.mpullback_diffeomorph_symm` (with `oF' = oF`) and of
`IsOrientedCompatible.mpullback_diffeomorph_symm_of_isOrientationReversingAt`. -/
theorem forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt_trivAt
    [IsManifold IB 1 B] [PreconnectedSpace B] {hn : n ≠ 0}
    (hH : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hH' : A'.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) :
    (∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      IsOrientationPreservingAt oF oF ((A.trivAt c).fiberDiffeomorph (A'.trivAt b')
        (hA.isContMDiff_trivAt c) (hA'.isContMDiff_trivAt b') Φ h (A.mem_baseSet_trivAt c) hc')
        v) ∨
    (∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      IsOrientationReversingAt oF oF ((A.trivAt c).fiberDiffeomorph (A'.trivAt b')
        (hA.isContMDiff_trivAt c) (hA'.isContMDiff_trivAt b') Φ h (A.mem_baseSet_trivAt c) hc')
        v) :=
  (hH.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt hH' hA hA' Φ h).imp
    (fun hp b' c hc' ↦ hp c b' c _ hc') fun hr b' c hc' ↦ hr c b' c _ hc'

end HasStructureGroup

end TauCeti.MapFiber.Atlas

end
