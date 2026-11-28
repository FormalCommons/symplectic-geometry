/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Topology.FiberBundle.FiberwiseGluing

/-!
# Diffeomorphisms of locally trivial maps glued from fibrewise maps in charts

`Bundle.Trivialization.glueFiberwise`
(`SymplecticGeometry.Topology.FiberBundle.FiberwiseGluing`) glues fibrewise maps
`k i b : F ≃ F'`, given in trivializations `e i` and `e' i` over sets `V i` covering `B`, to a
map `M → M'` over `B`. When `M`, `M'`, `B`, `F` and `F'` are manifolds, the `V i` are open, the
trivializations and their inverses are `C^n`, and the maps `(b, v) ↦ k i b v` and
`(b, v) ↦ (k i b)⁻¹ v` are `C^n` on `V i × F` and `V i × F'`, the glued map is a `C^n`
diffeomorphism over `B` (`Bundle.Trivialization.glueFiberwiseDiffeomorph`). This is how two
bundles with the same clutching data, up to a change of charts, are shown to be isomorphic over
the base when the fibrewise maps do not lie in a Lie group, so that Tau Ceti's
`TauCeti.diffeomorphOfCohomologous` does not apply. The charts of a `C^n` atlas
(`TauCeti.MapFiber.Atlas.IsContMDiff`) satisfy the smoothness hypotheses.

## Main definitions

* `Bundle.Trivialization.glueFiberwiseDiffeomorph`: the glued map, as a `C^n` diffeomorphism.

## Main results

* `Bundle.Trivialization.contMDiff_glueFiberwise`: the glued map is `C^n`.
* `Bundle.Trivialization.exists_diffeomorph_of_disjoint_cover`: trivializations over an open set
  and over disjoint open sets, related on the overlaps by fibrewise diffeomorphisms, give a
  diffeomorphism over `B`.

## Implementation notes

The smoothness proof follows Tau Ceti's `TauCeti.contMDiff_of_localTriv_snd`
(`TauCeti.Geometry.Manifold.FiberBundle.GroupCocycle`): near a point over `V i`, the glued map is
`e i`, then `(b, v) ↦ (b, k i b v)`, then the inverse of `e' i`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §2 (equivalence
  of coordinate bundles through maps of the coordinate functions).
-/

public section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Bundle.Trivialization

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF'] {HF' : Type*}
  [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 EF' HF'} {F' : Type*} [TopologicalSpace F']
  [ChartedSpace HF' F']
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M']
  {proj : M → B} {proj' : M' → B} {ι : Type*} {V : ι → Set B} {e : ι → Trivialization F proj}
  {e' : ι → Trivialization F' proj'} {k : ι → B → F ≃ F'} (hV : ∀ b, ∃ i, b ∈ V i)
  (hVo : ∀ i, IsOpen (V i)) (hVe : ∀ i, V i ⊆ (e i).baseSet)
  (hVe' : ∀ i, V i ⊆ (e' i).baseSet)
  (hk : ∀ i j, ∀ b ∈ V i ∩ V j, ∀ v,
    (e' i).coordChange (e' j) b (k i b v) = k j b ((e i).coordChange (e j) b v))

include hVo hVe hVe' hk in
/-- **The glued map is smooth.** If the `V i` are open, the trivializations `e i` are `C^n` on
their sources, the inverses of the `e' i` are `C^n` on their targets, and each
`(b, v) ↦ k i b v` is `C^n` on `V i × F`, then the map glued from the `k i` is `C^n`. -/
theorem contMDiff_glueFiberwise (he : ∀ i, ContMDiffOn IM (IB.prod IF) n (e i) (e i).source)
    (he' : ∀ i, ContMDiffOn (IB.prod IF') IM' n (e' i).toOpenPartialHomeomorph.symm
      (e' i).target)
    (hks : ∀ i, ContMDiffOn (IB.prod IF) IF' n (fun q : B × F ↦ k i q.1 q.2) (V i ×ˢ univ)) :
    ContMDiff IM IM' n (glueFiberwise e e' k hV) := by
  intro p
  obtain ⟨i, hi⟩ := hV (proj p)
  -- Over `V i`, the glued map is `e i`, then `(b, v) ↦ (b, k i b v)`, then `(e' i)⁻¹`.
  have hW : IsOpen ((e i).source ∩ proj ⁻¹' V i) :=
    (e i).continuousOn_proj.isOpen_inter_preimage (e i).open_source (hVo i)
  have hpW : p ∈ (e i).source ∩ proj ⁻¹' V i := ⟨(e i).mem_source.2 (hVe i hi), hi⟩
  have hmaps : MapsTo (e i) ((e i).source ∩ proj ⁻¹' V i) (V i ×ˢ univ) := fun x hx ↦
    ⟨by rw [(e i).coe_fst hx.1]; exact hx.2, mem_univ _⟩
  have hg : ContMDiffOn IM IM' n
      (fun x ↦ (e' i).toOpenPartialHomeomorph.symm ((e i x).1, k i (e i x).1 (e i x).2))
      ((e i).source ∩ proj ⁻¹' V i) :=
    (he' i).comp ((contMDiffOn_fst.prodMk (hks i)).comp ((he i).mono inter_subset_left) hmaps)
      fun x hx ↦ (e' i).mem_target.2 (hVe' i (hmaps hx).1)
  refine (hg.contMDiffAt (hW.mem_nhds hpW)).congr_of_eventuallyEq
    (eventually_of_mem (hW.mem_nhds hpW) fun x hx ↦ ?_)
  dsimp only
  rw [glueFiberwise_of_mem hV hVe hVe' hk hx.2, (e i).coe_fst hx.1]

include hVo hVe hVe' hk in
/-- **Fibrewise diffeomorphisms in charts glue to a diffeomorphism over the base.** Let the open
sets `V i` cover `B`, with `V i` in the base sets of trivializations `e i` of `proj : M → B` and
`e' i` of `proj' : M' → B` that are `C^n` with `C^n` inverses. Let `k i b : F ≃ F'` agree under the
coordinate changes of `e` and `e'` on the overlaps, with `(b, v) ↦ k i b v` and
`(b, v) ↦ (k i b)⁻¹ v` of class `C^n` on `V i × F` and `V i × F'`. Then the map that reads
`(b, v) ↦ (b, k i b v)` through `e i` and `e' i` over each `V i` is a `C^n` diffeomorphism
`M ≃ M'` over `B` (`Bundle.Trivialization.proj_glueFiberwise`,
`Bundle.Trivialization.glueFiberwise_of_mem`). -/
noncomputable def glueFiberwiseDiffeomorph
    (he : ∀ i, ContMDiffOn IM (IB.prod IF) n (e i) (e i).source)
    (he_symm : ∀ i, ContMDiffOn (IB.prod IF) IM n (e i).toOpenPartialHomeomorph.symm
      (e i).target)
    (he' : ∀ i, ContMDiffOn IM' (IB.prod IF') n (e' i) (e' i).source)
    (he'_symm : ∀ i, ContMDiffOn (IB.prod IF') IM' n (e' i).toOpenPartialHomeomorph.symm
      (e' i).target)
    (hks : ∀ i, ContMDiffOn (IB.prod IF) IF' n (fun q : B × F ↦ k i q.1 q.2) (V i ×ˢ univ))
    (hks_symm : ∀ i,
      ContMDiffOn (IB.prod IF') IF n (fun q : B × F' ↦ (k i q.1).symm q.2) (V i ×ˢ univ)) :
    M ≃ₘ^n⟮IM, IM'⟯ M' where
  toFun := glueFiberwise e e' k hV
  invFun := glueFiberwise e' e (fun i b ↦ (k i b).symm) hV
  left_inv := glueFiberwise_glueFiberwise_symm hV hVe hVe' hk
  right_inv := glueFiberwise_glueFiberwise_symm (k := fun i b ↦ (k i b).symm) hV hVe' hVe
    (coordChange_symm_apply_eq_symm_apply_coordChange hk)
  contMDiff_toFun := contMDiff_glueFiberwise hV hVo hVe hVe' hk he he'_symm hks
  contMDiff_invFun := contMDiff_glueFiberwise hV hVo hVe' hVe
    (coordChange_symm_apply_eq_symm_apply_coordChange hk) he' he_symm hks_symm

variable {hV hVo hVe hVe' hk}
variable {he : ∀ i, ContMDiffOn IM (IB.prod IF) n (e i) (e i).source}
  {he_symm : ∀ i, ContMDiffOn (IB.prod IF) IM n (e i).toOpenPartialHomeomorph.symm (e i).target}
  {he' : ∀ i, ContMDiffOn IM' (IB.prod IF') n (e' i) (e' i).source}
  {he'_symm : ∀ i, ContMDiffOn (IB.prod IF') IM' n (e' i).toOpenPartialHomeomorph.symm
    (e' i).target}
  {hks : ∀ i, ContMDiffOn (IB.prod IF) IF' n (fun q : B × F ↦ k i q.1 q.2) (V i ×ˢ univ)}
  {hks_symm : ∀ i,
    ContMDiffOn (IB.prod IF') IF n (fun q : B × F' ↦ (k i q.1).symm q.2) (V i ×ˢ univ)}

/-- The glued diffeomorphism is the glued map. -/
@[simp]
theorem coe_glueFiberwiseDiffeomorph :
    ⇑(glueFiberwiseDiffeomorph hV hVo hVe hVe' hk he he_symm he' he'_symm hks hks_symm) =
      glueFiberwise e e' k hV :=
  (rfl)

/-- The inverse of the glued diffeomorphism is the map glued from the inverses `(k i b)⁻¹`. -/
@[simp]
theorem coe_glueFiberwiseDiffeomorph_symm :
    ⇑(glueFiberwiseDiffeomorph hV hVo hVe hVe' hk he he_symm he' he'_symm hks hks_symm).symm =
      glueFiberwise e' e (fun i b ↦ (k i b).symm) hV :=
  (rfl)

end Manifold

section DisjointCover

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B}

/-- **Gluing over an open set and disjoint open sets.** Let the open set `W` and the pairwise
disjoint open sets `D i` cover `B`. Let `e₀`, `e₀'` be trivializations of `proj` and `proj'`
over `W`, and `e i`, `e' i` trivializations over `D i`, all `C^n` with `C^n` inverses. Let
`k i b : F ≃ F` have `C^n` maps `(b, v) ↦ k i b v` and `(b, v) ↦ (k i b)⁻¹ v` on `D i × F`, and
suppose that `e₀'.coordChange (e' i) b = k i b ∘ e₀.coordChange (e i) b` for `b ∈ W ∩ D i`. Then
some `C^n` diffeomorphism `Φ : M ≃ M'` lies over `B`, reads as the identity through `e₀` and
`e₀'` over `W`, and reads as `(b, v) ↦ (b, k i b v)` through `e i` and `e' i` over `D i`. -/
theorem exists_diffeomorph_of_disjoint_cover {ι : Type*} {W : Set B} {D : ι → Set B}
    (hW : IsOpen W) (hD : ∀ i, IsOpen (D i)) (hcover : ∀ b, b ∈ W ∨ ∃ i, b ∈ D i)
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    {e₀ : Trivialization F proj} {e : ι → Trivialization F proj}
    {e₀' : Trivialization F proj'} {e' : ι → Trivialization F proj'} (he₀W : W ⊆ e₀.baseSet)
    (heD : ∀ i, D i ⊆ (e i).baseSet) (he₀'W : W ⊆ e₀'.baseSet)
    (he'D : ∀ i, D i ⊆ (e' i).baseSet)
    (he₀ : ContMDiffOn IM (IB.prod IF) n e₀ e₀.source)
    (he₀_symm : ContMDiffOn (IB.prod IF) IM n e₀.toOpenPartialHomeomorph.symm e₀.target)
    (he : ∀ i, ContMDiffOn IM (IB.prod IF) n (e i) (e i).source)
    (he_symm : ∀ i, ContMDiffOn (IB.prod IF) IM n (e i).toOpenPartialHomeomorph.symm (e i).target)
    (he₀' : ContMDiffOn IM' (IB.prod IF) n e₀' e₀'.source)
    (he₀'_symm : ContMDiffOn (IB.prod IF) IM' n e₀'.toOpenPartialHomeomorph.symm e₀'.target)
    (he' : ∀ i, ContMDiffOn IM' (IB.prod IF) n (e' i) (e' i).source)
    (he'_symm : ∀ i,
      ContMDiffOn (IB.prod IF) IM' n (e' i).toOpenPartialHomeomorph.symm (e' i).target)
    {k : ι → B → F ≃ F}
    (hks : ∀ i, ContMDiffOn (IB.prod IF) IF n (fun q : B × F ↦ k i q.1 q.2) (D i ×ˢ univ))
    (hks_symm : ∀ i,
      ContMDiffOn (IB.prod IF) IF n (fun q : B × F ↦ (k i q.1).symm q.2) (D i ×ˢ univ))
    (hk : ∀ i, ∀ b ∈ W ∩ D i, ∀ v,
      e₀'.coordChange (e' i) b v = k i b (e₀.coordChange (e i) b v)) :
    ∃ Φ : M ≃ₘ^n⟮IM, IM'⟯ M', (∀ p, proj' (Φ p) = proj p) ∧
      (∀ p, proj p ∈ W → e₀' (Φ p) = (proj p, (e₀ p).2)) ∧
      ∀ i p, proj p ∈ D i → e' i (Φ p) = (proj p, k i (proj p) (e i p).2) := by
  -- Glue over the cover indexed by `Option ι`: `none` for `W`, `some i` for `D i`.
  set V : Option ι → Set B := fun j ↦ j.elim W D
  have hV (b : B) : ∃ j, b ∈ V j :=
    (hcover b).elim (fun hb ↦ ⟨none, hb⟩) fun ⟨i, hb⟩ ↦ ⟨some i, hb⟩
  set E : Option ι → Trivialization F proj := fun j ↦ j.elim e₀ e
  set E' : Option ι → Trivialization F proj' := fun j ↦ j.elim e₀' e'
  set κ : Option ι → B → F ≃ F := fun j b ↦ j.elim (Equiv.refl F) fun i ↦ k i b
  have hVe (j : Option ι) : V j ⊆ (E j).baseSet := by
    cases j
    exacts [he₀W, heD _]
  have hVe' (j : Option ι) : V j ⊆ (E' j).baseSet := by
    cases j
    exacts [he₀'W, he'D _]
  have hκ (j j' : Option ι) (b : B) (hb : b ∈ V j ∩ V j') (v : F) :
      (E' j).coordChange (E' j') b (κ j b v) = κ j' b ((E j).coordChange (E j') b v) := by
    rcases j with _ | i <;> rcases j' with _ | i' <;>
      simp only [E, E', κ, Option.elim_none, Option.elim_some, Equiv.refl_apply]
    · rw [e₀'.coordChange_same_apply (he₀'W hb.1), e₀.coordChange_same_apply (he₀W hb.1)]
    · exact hk i' b hb v
    · exact coordChange_apply_eq_apply_coordChange_of_swap (f := id) (he₀W hb.2) (heD i hb.1)
        (he₀'W hb.2) (he'D i hb.1) (hk i b ⟨hb.2, hb.1⟩) v
    · by_cases hii' : i = i'
      · subst hii'
        rw [(e' i).coordChange_same_apply (he'D i hb.1), (e i).coordChange_same_apply (heD i hb.1)]
      · exact absurd hb.2 (Set.disjoint_left.1 (hdisj hii') hb.1)
  refine ⟨glueFiberwiseDiffeomorph hV (fun j ↦ by cases j; exacts [hW, hD _]) hVe hVe' hκ
    (fun j ↦ by cases j; exacts [he₀, he _]) (fun j ↦ by cases j; exacts [he₀_symm, he_symm _])
    (fun j ↦ by cases j; exacts [he₀', he' _]) (fun j ↦ by cases j; exacts [he₀'_symm, he'_symm _])
    (fun j ↦ by cases j; exacts [contMDiffOn_snd, hks _])
    (fun j ↦ by cases j; exacts [contMDiffOn_snd, hks_symm _]), fun p ↦ ?_, fun p hp ↦ ?_,
    fun i p hp ↦ ?_⟩ <;> rw [coe_glueFiberwiseDiffeomorph]
  · exact proj_glueFiberwise hV hVe' p
  · simpa only [E, E', κ, Option.elim_none, Equiv.refl_apply] using
      apply_glueFiberwise hV hVe hVe' hκ (i := none) hp
  · simpa only [E, E', κ, Option.elim_some] using
      apply_glueFiberwise hV hVe hVe' hκ (i := some i) hp

end DisjointCover

end Bundle.Trivialization

end
