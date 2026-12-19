/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import SymplecticGeometry.Data.Finset.Card
import SymplecticGeometry.Geometry.Manifold.FiberBundle.TrivializationExtension
import SymplecticGeometry.Topology.Connected.Clopen
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.Geometry.Manifold.Topology

/-!
# Symplectic trivializations over a neighbourhood of the 1-skeleton

Let `proj : M → B` carry an atlas `A` with model fibre `F` and a two-form `σ` on `F`, such that
every smooth loop of `B` has a symplectic trivialization along it
(`TauCeti.MapFiber.Atlas.HasSymplecticTrivializationsAlongLoops`). This file is about gluing
symplectic trivializations of `proj`, that is trivializations whose coordinate changes with the
charts of `A` preserve `σ`, so as to cover a neighbourhood of the 1-skeleton of a triangulation
of `B`.

The first step is a condition on coordinate changes. For two symplectic trivializations `e` and
`e'`, preconnected open sets `V` and `W` inside their base sets, and two points `q`, `q'` of
`V ∩ W`, let `g x` be the coordinate change from `e` to `e'` over `x`. Then
`(g q')⁻¹ * g q` lies in the isotopy stabilizer of `σ`
(`TauCeti.MapFiber.Atlas.coordChange_inv_mul_mem_isotopyStabilizer`). Indeed, join `q` to `q'`
by a smooth curve in `V` and `q'` back to `q` by one in `W`, take the loop they form
(`SymplecticGeometry.loopConcat`) and a symplectic trivialization `Φ` along it. Read in `e`, the
slices of `Φ` over the first half of the loop give an isotopy of `F` preserving `σ`, and so do
its slices over the second half, read in `e'`
(`IsSymplecticTrivializationAlong.diffeomorphIn_mul_inv_mem_isotopyStabilizer`). At `q` and `q'`
the two readings differ by `g q` and `g q'`
(`IsSymplecticTrivializationAlong.diffeomorphIn_eq_mul_diffeomorphIn`), so `(g q')⁻¹ * g q` is
the product of the first isotopy's final map and a conjugate, by a diffeomorphism preserving `σ`,
of the second one's (Tau Ceti's `TauCeti.SmoothForm.mul_mul_inv_mem_isotopyStabilizer`).

The second step glues. Let `P` be a finite set of compact connected pieces of `B`, each inside
the base set of a chart of `A`, any two of which share only finitely many points, and whose union
is preconnected. Start from the chart over one piece. While some piece is missing, the
preconnectedness of the union gives a missing piece `C` that meets the union `S` of the pieces
already covered (`IsPreconnected.exists_mem_sdiff_inter_nonempty`); `S` and `C` lie in the
connected components `W` of the current base set and `V` of the chart's base set, which are
open since `B` is locally connected. By the first step, any two of the finitely many points of
`S ∩ C` meet the condition of
`SymplecticGeometry.exists_trivialization_union_of_inter_finite`, which glues the chart to the
current trivialization over `S ∪ C`
(`TauCeti.MapFiber.Atlas.exists_trivialization_sUnion`).

For a triangulation `f : Realization K ≃ₜ B` of a compact connected `B`, the image of the
1-skeleton is path connected and is cut into such pieces by
`AbstractSimplicialComplex.exists_finite_cover_image_skeleton_one`. The component of the base set
of the glued trivialization that contains this image is then a path-connected open neighbourhood
of it (`TauCeti.MapFiber.Atlas.exists_trivialization_skeleton_one`).

## Main results

* `TauCeti.MapFiber.Atlas.coordChange_inv_mul_mem_isotopyStabilizer`: the coordinate changes
  between two symplectic trivializations at two points joined inside preconnected open subsets of
  both base sets differ by an element of the isotopy stabilizer of `σ`.
* `TauCeti.MapFiber.Atlas.exists_trivialization_sUnion`: a symplectic trivialization whose base
  set contains a preconnected finite union of compact connected pieces, each in the base set of a
  chart, that pairwise meet in finite sets.
* `TauCeti.MapFiber.Atlas.exists_trivialization_skeleton_one`: a symplectic trivialization over a
  path-connected open neighbourhood of the image of the 1-skeleton of a triangulation.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Exercise 6.5.1.

Of that exercise, `exists_trivialization_skeleton_one` proves only one implication, from the
hypothesis of symplectic trivializations along all loops rather than from the holonomy condition;
see `ERRATA.md`.
-/

public section

open Set SymplecticGeometry
open scoped Manifold ContDiff

namespace TauCeti

namespace MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F] {proj : M → B} {A : Atlas F proj}

/-- **Coordinate changes between symplectic trivializations differ by an isotopy.** Suppose every
smooth loop of `B` has a symplectic trivialization along it. Let `e` and `e'` be smooth
trivializations of `proj` whose coordinate changes with the charts of `A` preserve `σ`, `V` and
`W` preconnected open sets inside the base sets of `e` and `e'`, and `q`, `q'` points of `V ∩ W`.
If `g q` and `g q'` are diffeomorphisms of `F` that are the coordinate changes from `e` to `e'`
over `q` and `q'`, then `(g q')⁻¹ * g q` lies in the isotopy stabilizer of `σ`. -/
theorem coordChange_inv_mul_mem_isotopyStabilizer {σ : SmoothTwoForm IF F}
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) {e e' : Bundle.Trivialization F proj}
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (he' : e'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {V W : Set B} (hVo : IsOpen V) (hV : IsPreconnected V) (hVe : V ⊆ e.baseSet)
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWe : W ⊆ e'.baseSet)
    {g : B → F ≃ₘ⟮IF, IF⟯ F} {q q' : B} (hq : q ∈ V ∩ W) (hq' : q' ∈ V ∩ W)
    (hgq : ⇑(g q) = e.coordChange e' q) (hgq' : ⇑(g q') = e.coordChange e' q') :
    (g q')⁻¹ * g q ∈ SmoothForm.isotopyStabilizer σ := by
  obtain ⟨γ₁, hγ₁, h₁₀, h₁₁, h₁V⟩ :=
    exists_contMDiff_curve_of_isOpen (I := IB) (n := ⊤) hVo hV hq.1 hq'.1
  obtain ⟨γ₂, hγ₂, h₂₀, h₂₁, h₂W⟩ :=
    exists_contMDiff_curve_of_isOpen (I := IB) (n := ⊤) hWo hW hq'.2 hq.2
  set γ := loopConcat γ₁ γ₂ with hγ_def
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := hγ₁.loopConcat hγ₂
    ((h₁₁ 1 le_rfl).trans (h₂₀ 0 le_rfl).symm) ((h₂₁ 1 le_rfl).trans (h₁₀ 0 le_rfl).symm)
  obtain ⟨Φ, hΦ⟩ := (hasSymplecticTrivializationsAlongLoops_def A σ).1 hL γ hγ
    (loopConcat_periodic _ _)
  have hγ₀ : γ 0 = q := by rw [hγ_def, loopConcat_zero, h₁₀ 0 le_rfl]
  have hγ₁' : γ 1 = q := by rw [hγ_def, loopConcat_one, h₁₀ 0 le_rfl]
  have hγh : γ (1 / 2) = q' := by rw [hγ_def, loopConcat_half, h₁₁ 1 le_rfl]
  -- The first half of the loop runs in `V`, the second half in `W`.
  have hV' : γ '' uIcc 0 (1 / 2) ⊆ e.baseSet := by
    rw [uIcc_of_le (by norm_num), image_subset_iff]
    exact fun t ht ↦ hVe (range_subset_iff.2 h₁V (mapsTo_loopConcat_Icc_zero_half γ₁ γ₂ ht))
  have hW' : γ '' uIcc (1 / 2) 1 ⊆ e'.baseSet := by
    rw [uIcc_of_le (by norm_num), image_subset_iff]
    exact fun t ht ↦ hWe (range_subset_iff.2 h₂W (mapsTo_loopConcat_Icc_half_one
      ((h₁₁ 1 le_rfl).trans (h₂₀ 0 le_rfl).symm) ((h₂₁ 1 le_rfl).trans (h₁₀ 0 le_rfl).symm) ht))
  have h₀ : γ 0 ∈ e.baseSet := hγ₀ ▸ hVe hq.1
  have h₁ : γ 1 ∈ e.baseSet := hγ₁' ▸ hVe hq.1
  have h₁' : γ 1 ∈ e'.baseSet := hγ₁' ▸ hWe hq.2
  have hh : γ (1 / 2) ∈ e.baseSet := hγh ▸ hVe hq'.1
  have hh' : γ (1 / 2) ∈ e'.baseSet := hγh ▸ hWe hq'.2
  set c := he.coordChangeMem
  set c' := he'.coordChangeMem
  -- The two readings at `q'` and at `q` differ by `g q'` and `g q`.
  have hgq'' : g q' = hΦ.diffeomorphIn c' (1 / 2) hh' * (hΦ.diffeomorphIn c (1 / 2) hh)⁻¹ :=
    eq_mul_inv_of_mul_eq (hΦ.diffeomorphIn_eq_mul_diffeomorphIn c c' hh hh'
      (hγh ▸ hgq')).symm
  have hgq''' : g q = hΦ.diffeomorphIn c' 1 h₁' * (hΦ.diffeomorphIn c 0 h₀)⁻¹ := by
    have h₀₁ : hΦ.diffeomorphIn c 1 h₁ = hΦ.diffeomorphIn c 0 h₀ := by
      simpa using hΦ.diffeomorphIn_add_one c h₀ (by simpa using h₁)
    refine eq_mul_inv_of_mul_eq ?_
    rw [← h₀₁]
    exact (hΦ.diffeomorphIn_eq_mul_diffeomorphIn c c' h₁ h₁' (hγ₁' ▸ hgq)).symm
  have hk : hΦ.diffeomorphIn c (1 / 2) hh * (hΦ.diffeomorphIn c' (1 / 2) hh')⁻¹ ∈
      SmoothForm.diffeomorphStabilizer σ :=
    mul_mem (hΦ.diffeomorphIn_mem c _ _) (inv_mem (hΦ.diffeomorphIn_mem c' _ _))
  have key := mul_mem (SmoothForm.mul_mul_inv_mem_isotopyStabilizer hk
    (hΦ.diffeomorphIn_mul_inv_mem_isotopyStabilizer he' hW' hh' h₁'))
    (hΦ.diffeomorphIn_mul_inv_mem_isotopyStabilizer he hV' h₀ hh)
  rw [hgq'', hgq''']
  convert key using 1
  group

section Skeleton

variable [T2Space B] [FiniteDimensional ℝ EB] [IB.Boundaryless] {σ : SmoothTwoForm IF F}

/-- One step of the induction of `exists_trivialization_sUnion`: a symplectic trivialization over
a closed preconnected `S` extends over a compact preconnected `C` in the base set of a chart of
`A` that meets `S` in finitely many points. -/
private theorem exists_trivialization_union_of_isPreconnected [SigmaCompactSpace B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) {S C : Set B} (hSc : IsClosed S)
    (hSp : IsPreconnected S) (hCc : IsCompact C) (hCp : IsPreconnected C) {b : B}
    (hCb : C ⊆ (A.trivAt b).baseSet) (hSC : (S ∩ C).Finite) {e : Bundle.Trivialization F proj}
    (hSe : S ⊆ e.baseSet)
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ)) :
    ∃ e' : Bundle.Trivialization F proj, S ∪ C ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ) := by
  have := IB.locallyPathConnectedSpace_of_chartedSpace B
  have he₀ := hA.isContMDiffCoordChangeMem_trivAt hS b
  obtain ⟨g, hg, -, -⟩ := he₀.exists_coe_eq_coordChange_contMDiffOn he
  refine exists_trivialization_union_of_inter_finite hA hS hSc hCc hCb hSC e hSe he g
    (fun x hx ↦ (hg x ⟨hCb hx.2, hSe hx.1⟩).1) fun q hq q' hq' ↦ ?_
  -- Join `q` and `q'` in the component of `(A.trivAt b).baseSet` containing `C`, and in that of
  -- `e.baseSet` containing `S`.
  have h := coordChange_inv_mul_mem_isotopyStabilizer hL he₀ he
    (A.trivAt b).open_baseSet.connectedComponentIn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) e.open_baseSet.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (g := fun x ↦ (g x : F ≃ₘ⟮IF, IF⟯ F))
    ⟨hCp.subset_connectedComponentIn hq.2 hCb hq.2, hSp.subset_connectedComponentIn hq.1 hSe hq.1⟩
    ⟨hCp.subset_connectedComponentIn hq.2 hCb hq'.2,
      hSp.subset_connectedComponentIn hq.1 hSe hq'.1⟩
    (hg q ⟨hCb hq.2, hSe hq.1⟩).1 (hg q' ⟨hCb hq'.2, hSe hq'.1⟩).1
  obtain ⟨Θ, hΘ, hΘf⟩ := SmoothForm.mem_isotopyStabilizer.1 h
  exact ⟨Θ, hΘ, by simpa using hΘf⟩

/-- **A symplectic trivialization over finitely many pieces.** Let `B` be nonempty, Hausdorff,
σ-compact, finite dimensional and without boundary, and suppose every smooth loop of `B`
has a symplectic trivialization along it. Let `P` be a finite set of compact connected subsets of
`B`, each in the base set of a chart of `A`, any two distinct members of which meet in a finite
set, and whose union is preconnected. Then there is a smooth trivialization of `proj` whose
coordinate changes with the charts of `A` preserve `σ` and whose base set contains the union of
`P`. -/
theorem exists_trivialization_sUnion [SigmaCompactSpace B] [Nonempty B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) {P : Finset (Set B)}
    (hP : ∀ C ∈ P, IsCompact C ∧ IsConnected C ∧ ∃ b, C ⊆ (A.trivAt b).baseSet)
    (hPi : (P : Set (Set B)).Pairwise fun C D ↦ (C ∩ D).Finite)
    (hPc : IsPreconnected (⋃₀ (P : Set (Set B)))) :
    ∃ e : Bundle.Trivialization F proj, ⋃₀ (P : Set (Set B)) ⊆ e.baseSet ∧
      e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ) := by
  classical
  have hcl (Q : Finset (Set B)) (hQ : Q ⊆ P) : IsClosed (⋃₀ (Q : Set (Set B))) :=
    Q.finite_toSet.isClosed_sUnion fun C hC ↦ (hP C (hQ hC)).1.isClosed
  rcases P.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨A.trivAt b, by simp, hA.isContMDiffCoordChangeMem_trivAt hS b⟩
  -- Add the pieces one at a time, each meeting the union of those already added.
  suffices key : ∀ n, ∀ Q ⊆ P, (P \ Q).card = n → IsPreconnected (⋃₀ (Q : Set (Set B))) →
      (⋃₀ (Q : Set (Set B))).Nonempty →
      (∃ e : Bundle.Trivialization F proj, ⋃₀ (Q : Set (Set B)) ⊆ e.baseSet ∧
        e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ)) →
      ∃ e : Bundle.Trivialization F proj, ⋃₀ (P : Set (Set B)) ⊆ e.baseSet ∧
        e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ) by
    obtain ⟨-, hC₀c, b, hC₀b⟩ := hP C₀ hC₀
    exact key _ {C₀} (Finset.singleton_subset_iff.2 hC₀) rfl (by simpa using hC₀c.2)
      (by simpa using hC₀c.1)
      ⟨A.trivAt b, by simpa using hC₀b, hA.isContMDiffCoordChangeMem_trivAt hS b⟩
  intro n
  induction n with
  | zero =>
    intro Q _ hn _ _ ⟨e, hQe, he⟩
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact ⟨e, (sUnion_mono (by exact_mod_cast hn)).trans hQe, he⟩
  | succ n ih =>
    intro Q hQ hn hQp hQn ⟨e, hQe, he⟩
    -- Some piece `C` not yet added meets the union of those added.
    obtain ⟨C₁, hC₁⟩ : (P \ Q).Nonempty := by
      rw [← Finset.card_pos, hn]
      exact n.succ_pos
    obtain ⟨C, hC, x, ⟨D, hD, hxD⟩, hxC⟩ := hPc.exists_mem_sdiff_inter_nonempty hQ
      (fun C hC ↦ (hP C hC).1.isClosed) hQn hC₁ (hP C₁ (Finset.mem_sdiff.1 hC₁).1).2.1.nonempty
    rw [Finset.mem_sdiff] at hC
    obtain ⟨hCc, hCp, b, hCb⟩ := hP C hC.1
    have hQC : (⋃₀ (Q : Set (Set B)) ∩ C).Finite :=
      (Q.finite_toSet.biUnion fun D hD ↦ hPi (hQ hD) hC.1 fun h ↦ hC.2 (h ▸ hD)).subset
        fun y ⟨⟨D, hD, hyD⟩, hyC⟩ ↦ mem_biUnion hD ⟨hyD, hyC⟩
    obtain ⟨e', he'Q, he'⟩ := exists_trivialization_union_of_isPreconnected hA hS hL (hcl Q hQ)
      hQp hCc hCp.2 hCb hQC hQe he
    have hU : ⋃₀ ((insert C Q : Finset (Set B)) : Set (Set B)) = C ∪ ⋃₀ (Q : Set (Set B)) := by
      rw [Finset.coe_insert, sUnion_insert]
    refine ih (insert C Q) (Finset.insert_subset hC.1 hQ) ?_ ?_ ?_ ⟨e', ?_, he'⟩
    · rw [Finset.sdiff_insert]
      exact Finset.card_erase_of_mem_of_card_eq_add_one (Finset.mem_sdiff.2 hC) hn
    · rw [hU]
      exact hCp.2.union x hxC ⟨D, hD, hxD⟩ hQp
    · rw [hU]
      exact ⟨x, Or.inl hxC⟩
    · rw [hU, union_comm]
      exact he'Q


/-- **A symplectic trivialization over an open neighbourhood of the 1-skeleton.** Let `B` be
compact, connected, Hausdorff, finite dimensional and without boundary, suppose every smooth
loop of `B` has a symplectic trivialization along it, and let `f : Realization K ≃ₜ B` be a
triangulation of `B`, not necessarily smooth. Then there are a smooth trivialization `Φ` of
`proj` whose coordinate changes with the charts of `A` preserve `σ`, and a path-connected open
set `U` inside its base set that contains the image under `f` of the realization of the
1-skeleton of `K`.

This is a part of [McDuffSalamon2017], Exercise 6.5.1, from a different hypothesis: it assumes
trivializations along all loops instead of the holonomy condition, and proves nothing of the
converse or of the case of the circle (see `ERRATA.md`). -/
theorem exists_trivialization_skeleton_one [CompactSpace B] [ConnectedSpace B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) {ι : Type*}
    {K : AbstractSimplicialComplex ι} (f : AbstractSimplicialComplex.Realization K ≃ₜ B) :
    ∃ (Φ : Bundle.Trivialization F proj) (U : TopologicalSpace.Opens B), PathConnectedSpace U ∧
      (U : Set B) ⊆ Φ.baseSet ∧
      f '' range (AbstractSimplicialComplex.realizationMap (K.skeleton_le 1)) ⊆ U ∧
      Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ) := by
  have := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  have : CompactSpace (AbstractSimplicialComplex.Realization K) := f.symm.compactSpace
  have : Finite ι := (AbstractSimplicialComplex.compactSpace_realization_iff_finite K).1 ‹_›
  set B₁ := f '' range (AbstractSimplicialComplex.realizationMap (K.skeleton_le 1))
  have hB₁ : IsPathConnected B₁ :=
    AbstractSimplicialComplex.isPathConnected_image_range_realizationMap_skeleton one_pos f
  -- Cut `B₁` into pieces, each in the base set of a chart of `A`.
  obtain ⟨P, hP, hPi, hPB⟩ := AbstractSimplicialComplex.exists_finite_cover_image_skeleton_one
    f.continuous f.injective (fun b ↦ (A.trivAt b).open_baseSet)
    fun x _ ↦ mem_iUnion.2 ⟨x, A.mem_baseSet_trivAt x⟩
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_trivialization_sUnion hA hS hL hP hPi
    (hPB ▸ hB₁.isConnected.isPreconnected)
  rw [hPB] at hΦ
  -- `U` is the component of `Φ.baseSet` containing `B₁`.
  obtain ⟨x, hx⟩ := hB₁.nonempty
  have hUo : IsOpen (connectedComponentIn Φ.baseSet x) := Φ.open_baseSet.connectedComponentIn
  refine ⟨Φ, ⟨_, hUo⟩, ?_, connectedComponentIn_subset _ _,
    hB₁.isConnected.isPreconnected.subset_connectedComponentIn hx hΦ, hΦs⟩
  exact isPathConnected_iff_pathConnectedSpace.1 <| hUo.isConnected_iff_isPathConnected.1 <|
    isConnected_connectedComponentIn_iff.2 (hΦ hx)

end Skeleton

end MapFiber.Atlas

end TauCeti

end
