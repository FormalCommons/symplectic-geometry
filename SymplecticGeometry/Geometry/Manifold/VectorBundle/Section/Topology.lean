/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import SymplecticGeometry.Geometry.Manifold.Instances.Icc
public import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Restriction
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Sections as maps into the total space, and fibrewise maps of sections

A `C^n` section `s` of a vector bundle `V` is also the `C^n` map `x ↦ ⟨x, s x⟩` into the total
space (`ContMDiffSection.toContMDiffMap`). For a covering frame system, this map is continuous from
Tau Ceti's frame topology on sections to the weak Whitney topology on `C^n` maps into the total
space (`ContMDiffSection.continuous_toContMDiffMap`). Read in a chart of the total space, which
Mathlib builds from a trivialization, a section is the pair of a chart of the base, which does not
depend on the section, and the coordinates of the section in that trivialization; these are
continuous in the section by Tau Ceti's `continuous_frameCoordinates_of_cover`.

The preferred trivializations `trivializationAt F V x`, each over its base set, form a covering
frame system that every vector bundle carries; its frame topology is
`ContMDiffSection.trivializationAtFrameTopology`. Since their base sets cover the base, Tau Ceti's
`frameTopology_le_of_cover` makes it finer than the frame topology of any other frame system
(`ContMDiffSection.trivializationAtFrameTopology_le`), so a family of sections that is continuous
into it is continuous into all of them. Likewise, the coordinates of a section in any
trivialization of the atlas are continuous for it, by Tau Ceti's
`continuous_frameCoordinates_of_cover`
(`ContMDiffSection.continuous_frameCoordinates_trivializationAtFrameTopology`).

The main result concerns fibre maps `Φ p x : V x → W x` that depend on a parameter `p` in a
manifold `P` and are jointly `C^n` in the parameter, the point and the fibre value on an open
subset `O` of the total space of `V`. For each `p` they send a section `s` with values in
`O` to the section `x ↦ Φ p x (s x)` of `W` (`ContMDiffSection.fiberwiseMap`), and this is jointly
continuous in `p` and `s` for the frame topologies (`ContMDiffSection.continuous_fiberwiseMap`).
In a frame of `W`, the coordinates of `x ↦ Φ p x (s x)` are the composite of the section,
viewed as a map into the points of `O` over the frame domain (Tau Ceti's
`ContMDiffMap.codRestrictOpens`), with the fibre maps read in the frame; Tau Ceti's continuity
of corestriction, of composition and of jointly `C^n` families in the weak Whitney topology
conclude.

The last result pulls sections back along a `C^n` family of maps `f (p, ·) : M → M'`: for fibre
maps `Φ p x : V' (f (p, x)) → W x` that are jointly `C^n` on the total space of Mathlib's pull-back
bundle `f *ᵖ V'` over `P × M`, the section `x ↦ Φ p x (s (f (p, x)))` of `W`
(`ContMDiffSection.pullbackMap`) is jointly continuous in `p` and `s`
(`ContMDiffSection.continuous_pullbackMap`). In a frame of `W` over `U'`, these sections are the
slices `x ↦ (p, x)` of one `C^n` map on `P × U'` that depends on `s` alone. That map is
continuous in `s` by Tau Ceti's locality of the weak Whitney topology
(`ContMDiffMap.continuous_of_forall_continuous_restrict`), on the open sets of `P × U'` that `f`
sends into the base set of one trivialization of `V'`, where it is a fixed map composed with the
frame coordinates of `s` along `f`. This proof of `continuous_pullbackMapCoord` adapts that of
Tau Ceti's `ContMDiffSection.continuous_map_frameTopology` to sections pulled back along a family
of maps.

Convergence in the frame topology is local: a family of sections converges if, near each
compact set of the base, it eventually agrees with a convergent family whose limit agrees there
with the expected one (`ContMDiffSection.tendsto_frameTopology_of_forall_isCompact`). Each chart
seminorm of Tau Ceti's frame topology only sees a section near a compact set, by Tau Ceti's
`Bundle.Trivialization.chartDerivativeSeminorm_eq_zero_of_eventuallyEq_zero`. Hence the infinite
concatenation (`SymplecticGeometry.infiniteConcat`) of families of sections over `P × [0, 1]`,
continuous into the frame topology and no longer moving on the sets of an open cover, is
continuous, its end included (`ContMDiffSection.continuous_infiniteConcat`). Before time `1` it
is locally one family composed with a continuous change of time; at time `1`, near a compact set
covered by finitely many of the open sets, it eventually agrees with the start of one later
family. Both cases come from `SymplecticGeometry.exists_eventually_infiniteConcat_eq` and
`SymplecticGeometry.eventually_infiniteConcat_mem`, which the proof of smoothness of maps,
`ContMDiff.infiniteConcat`, shares.

## Main definitions and results

* `ContMDiffSection.toContMDiffMap`, `ContMDiffSection.continuous_toContMDiffMap`
* `ContMDiffSection.trivializationAtFrameTopology`,
  `ContMDiffSection.continuous_trivializationAtFrameTopology_iff`,
  `ContMDiffSection.trivializationAtFrameTopology_le`,
  `ContMDiffSection.continuous_frameCoordinates_trivializationAtFrameTopology`
* `ContMDiffSection.fiberwiseMap`, `ContMDiffSection.continuous_fiberwiseMap`
* `ContMDiffSection.pullbackMap`, `ContMDiffSection.continuous_pullbackMap`
* `ContMDiffSection.tendsto_frameTopology_of_forall_isCompact`
* `ContMDiffSection.continuous_infiniteConcat`

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976],
  Chapter 2, §1 (the weak topology on spaces of `C^r` maps, as Tau Ceti builds it)
-/

public section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {n : ℕ∞ω}

/-- A `C^n` section, as the `C^n` map `x ↦ ⟨x, s x⟩` from the base into the total space. -/
def toContMDiffMap (s : Cₛ^n⟮I; F, V⟯) : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ :=
  ⟨fun x ↦ TotalSpace.mk' F x (s x), s.contMDiff⟩

/-- The map of a section sends `x` to the point `s x` of the fibre over `x`. -/
@[simp]
theorem toContMDiffMap_apply (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    toContMDiffMap s x = TotalSpace.mk' F x (s x) :=
  (rfl)

/-- A section is determined by its map into the total space. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : Cₛ^n⟮I; F, V⟯ → C^n⟮I, M; I.prod 𝓘(𝕜, F), _⟯) :=
  fun s t h ↦ ext fun x ↦ by
    simpa using (TotalSpace.mk_inj (b := x)).mp (congrArg (· x) h)

section Frames

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] [IsManifold I n M]

/-- Over the base set of `trivializationAt F V y.proj`, the coordinate derivatives of a section
read in the chart of the total space at `y` are those of the chart of `M` at `y.proj` paired with
those of the coordinates of the section in that trivialization. -/
private theorem iteratedFDerivWithin_extChartAt_toContMDiffMap (s : Cₛ^n⟮I; F, V⟯) (x : M)
    (y : TotalSpace F V) {w : E} (hw : w ∈ (extChartAt I x).target)
    (hS : (extChartAt I x).symm w ∈ (trivializationAt F V y.proj).baseSet ∧
      (extChartAt I x).symm w ∈ (chartAt H y.proj).source) (m : ℕ) (hm : m ≤ n) :
    iteratedFDerivWithin 𝕜 m (extChartAt (I.prod 𝓘(𝕜, F)) y ∘ toContMDiffMap s ∘
        (extChartAt I x).symm) (extChartAt I x).target w =
      (iteratedFDerivWithin 𝕜 m (extChartAt I y.proj ∘ (extChartAt I x).symm)
        (extChartAt I x).target w).prod
      (iteratedFDerivWithin 𝕜 m ((fun p ↦ (trivializationAt F V y.proj ⟨p, s p⟩).2) ∘
        (extChartAt I x).symm) (extChartAt I x).target w) := by
  set φ := extChartAt I x
  set t := trivializationAt F V y.proj
  have hev : extChartAt (I.prod 𝓘(𝕜, F)) y ∘ toContMDiffMap s ∘ φ.symm =ᶠ[𝓝[φ.target] w]
      fun v ↦ ((extChartAt I y.proj ∘ φ.symm) v, ((fun p ↦ (t ⟨p, s p⟩).2) ∘ φ.symm) v) := by
    filter_upwards [(continuousOn_extChartAt_symm (I := I) x w hw).eventually
      (t.open_baseSet.mem_nhds hS.1)] with v hv
    exact Bundle.extChartAt_apply_of_mem_baseSet y (x := toContMDiffMap s (φ.symm v)) hv
  have hsrc : toContMDiffMap s (φ.symm w) ∈ (extChartAt (I.prod 𝓘(𝕜, F)) y).source :=
    (Bundle.mem_extChartAt_source_iff y _).mpr (by rwa [extChartAt_source])
  have hpair := ((toContMDiffMap s).contDiffWithinAt_extChartAt hw hsrc).congr_of_eventuallyEq
    hev.symm (hev.eq_of_nhdsWithin hw).symm
  rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin hw)]
  exact iteratedFDerivWithin_prodMk (contDiff_fst.comp_contDiffWithinAt hpair)
    (contDiff_snd.comp_contDiffWithinAt hpair) (uniqueDiffOn_extChartAt_target x) hw hm

variable [LocallyCompactSpace E]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The local form of `continuous_toContMDiffMap`: a chart derivative test passed by a section at
a chart point is passed near that point by every nearby section. -/
private theorem eventually_toContMDiffMap_mem (hcover : ∀ x, ∃ i, x ∈ U i)
    {s₀ : Cₛ^n⟮I; F, V⟯} {x : M} {y : TotalSpace F V} {w : E}
    (hw : w ∈ (extChartAt I x).target)
    (h₀ : toContMDiffMap s₀ ((extChartAt I x).symm w) ∈ (extChartAt (I.prod 𝓘(𝕜, F)) y).source)
    {m : ℕ} (hm : m ≤ n) {W : Set (E [×m]→L[𝕜] (E × F))}
    (hW : W ∈ 𝓝 (iteratedFDerivWithin 𝕜 m (extChartAt (I.prod 𝓘(𝕜, F)) y ∘ toContMDiffMap s₀ ∘
      (extChartAt I x).symm) (extChartAt I x).target w)) :
    letI := frameTopology (I := I) (n := n) e U hU
    ∀ᶠ q : Cₛ^n⟮I; F, V⟯ × E in 𝓝 s₀ ×ˢ 𝓝[(extChartAt I x).target] w,
      toContMDiffMap q.1 ((extChartAt I x).symm q.2) ∈ (extChartAt (I.prod 𝓘(𝕜, F)) y).source ∧
      iteratedFDerivWithin 𝕜 m (extChartAt (I.prod 𝓘(𝕜, F)) y ∘ toContMDiffMap q.1 ∘
        (extChartAt I x).symm) (extChartAt I x).target q.2 ∈ W := by
  let _ := frameTopology (I := I) (n := n) e U hU
  set φ := extChartAt I x
  set t := trivializationAt F V y.proj
  rw [Bundle.mem_extChartAt_source_iff, extChartAt_source] at h₀
  have hφ := continuousOn_extChartAt_symm (I := I) x w hw
  have hS : ∀ᶠ q : Cₛ^n⟮I; F, V⟯ × E in 𝓝 s₀ ×ˢ 𝓝[φ.target] w,
      φ.symm q.2 ∈ t.baseSet ∧ φ.symm q.2 ∈ (chartAt H y.proj).source :=
    tendsto_snd.eventually ((hφ.eventually (t.open_baseSet.mem_nhds h₀.1)).and
      (hφ.eventually ((chartAt H y.proj).open_source.mem_nhds h₀.2)))
  have hT : ∀ᶠ q : Cₛ^n⟮I; F, V⟯ × E in 𝓝 s₀ ×ˢ 𝓝[φ.target] w, q.2 ∈ φ.target :=
    tendsto_snd.eventually self_mem_nhdsWithin
  -- The chart part does not depend on the section.
  have hA : Tendsto (fun q : Cₛ^n⟮I; F, V⟯ × E ↦
      iteratedFDerivWithin 𝕜 m (extChartAt I y.proj ∘ φ.symm) φ.target q.2)
      (𝓝 s₀ ×ˢ 𝓝[φ.target] w)
      (𝓝 (iteratedFDerivWithin 𝕜 m (extChartAt I y.proj ∘ φ.symm) φ.target w)) :=
    (((ContMDiffMap.id : C^n⟮I, M; I, M⟯).contDiffWithinAt_extChartAt hw
      (by rw [extChartAt_source]; exact h₀.2)).continuousWithinAt_iteratedFDerivWithin
        (uniqueDiffOn_extChartAt_target x) hm hw).tendsto.comp tendsto_snd
  -- The fibre part is controlled by the frame coordinates in `t`.
  let Ut : Opens M := t.baseSetOpens
  have hUt : (Ut : Set M) ⊆ t.baseSet := t.coe_baseSetOpens.subset
  have hB := ContMDiffMap.tendsto_iteratedFDerivWithin_of_eqOn_opens Ut
    ((continuous_frameCoordinates_of_cover e U hU hcover t Ut hUt).tendsto s₀)
    (f := fun s p ↦ (t ⟨p, s p⟩).2) (f₀ := fun p ↦ (t ⟨p, s₀ p⟩).2)
    (fun s p ↦ (t.frameCoordinates_apply hUt s p).symm)
    (fun p ↦ (t.frameCoordinates_apply hUt s₀ p).symm) x hw
    (Bundle.Trivialization.mem_baseSetOpens_iff.2 h₀.1) m hm
  have hlim := ((ContinuousMultilinearMap.prodL 𝕜 (fun _ : Fin m ↦ E) E F).continuous.tendsto
    _).comp (hA.prodMk_nhds hB)
  rw [iteratedFDerivWithin_extChartAt_toContMDiffMap s₀ x y hw h₀ m hm] at hW
  filter_upwards [hS, hT, hlim.eventually_mem hW] with q hq hqT hqW
  refine ⟨(Bundle.mem_extChartAt_source_iff y _).mpr (by rwa [extChartAt_source]), ?_⟩
  rw [iteratedFDerivWithin_extChartAt_toContMDiffMap q.1 x y hqT hq m hm]
  exact hqW

/-- For a covering frame system, `s ↦ toContMDiffMap s` is continuous from the frame topology on
sections to the weak Whitney topology on `C^n` maps into the total space. -/
theorem continuous_toContMDiffMap (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := frameTopology (I := I) (n := n) e U hU
    Continuous (toContMDiffMap : Cₛ^n⟮I; F, V⟯ → C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.mpr fun x y m hm K hK W hW h₀ ↦ ?_
  simp only [ContMDiffMap.mem_chartJetSet]
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  have h := eventually_toContMDiffMap_mem e U hU hcover w.property
    ((ContMDiffMap.mem_chartJetSet.mp h₀) w hw).1 hm
    (hW.mem_nhds ((ContMDiffMap.mem_chartJetSet.mp h₀) w hw).2)
  rw [nhds_prod_eq]
  exact (tendsto_id.prodMap (map_nhds_subtypeVal w).le).eventually h

end Frames

section TrivializationAt

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] [IsManifold I n M]

variable (I F V n) in
/-- The frame topology on the `C^n` sections of `V` given by the preferred trivializations
`trivializationAt F V x` of `V`, each over its base set. -/
@[instance_reducible]
noncomputable def trivializationAtFrameTopology : TopologicalSpace Cₛ^n⟮I; F, V⟯ :=
  frameTopology (I := I) (n := n) (trivializationAt F V)
    (fun x ↦ (trivializationAt F V x).baseSetOpens)
    fun x ↦ (trivializationAt F V x).coe_baseSetOpens.subset

variable (I F V n) in
theorem trivializationAtFrameTopology_def :
    trivializationAtFrameTopology I F V n =
      frameTopology (I := I) (n := n) (trivializationAt F V)
        (fun x ↦ (trivializationAt F V x).baseSetOpens)
        fun x ↦ (trivializationAt F V x).coe_baseSetOpens.subset :=
  (rfl)

/-- A family of sections is continuous for `trivializationAtFrameTopology` exactly when its
coordinates in each preferred trivialization `trivializationAt F V x`, over its base set, are
continuous for the weak Whitney topology. -/
theorem continuous_trivializationAtFrameTopology_iff {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} :
    letI := trivializationAtFrameTopology I F V n
    Continuous s ↔ ∀ x, Continuous fun p ↦
      (trivializationAt F V x).frameCoordinates (trivializationAt F V x).coe_baseSetOpens.subset
        (s p) := by
  rw [trivializationAtFrameTopology_def]
  exact continuous_frameTopology_iff_frameCoordinates (trivializationAt F V)
    (fun x ↦ (trivializationAt F V x).baseSetOpens)
    fun x ↦ (trivializationAt F V x).coe_baseSetOpens.subset

/-- The frame topology of the preferred trivializations is finer than the frame topology of any
frame system `e`, `U`. -/
theorem trivializationAtFrameTopology_le [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) :
    trivializationAtFrameTopology I F V n ≤ frameTopology (I := I) (n := n) e U hU := by
  rw [trivializationAtFrameTopology_def]
  exact frameTopology_le_of_cover (trivializationAt F V)
    (fun x ↦ (trivializationAt F V x).baseSetOpens)
    (fun x ↦ (trivializationAt F V x).coe_baseSetOpens.subset)
    (FiberBundle.exists_mem_baseSetOpens_trivializationAt F V) e U hU

/-- The coordinates of a section in any trivialization `e'` of the atlas, over an open set `U'`
in its base set, are continuous for the frame topology of the preferred trivializations. -/
theorem continuous_frameCoordinates_trivializationAtFrameTopology [LocallyCompactSpace E]
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] (U' : Opens M)
    (hU' : (U' : Set M) ⊆ e'.baseSet) :
    letI := trivializationAtFrameTopology I F V n
    Continuous (e'.frameCoordinates (I := I) (n := n) hU') := by
  rw [trivializationAtFrameTopology_def]
  exact continuous_frameCoordinates_of_cover (trivializationAt F V)
    (fun x ↦ (trivializationAt F V x).baseSetOpens)
    (fun x ↦ (trivializationAt F V x).coe_baseSetOpens.subset)
    (FiberBundle.exists_mem_baseSetOpens_trivializationAt F V) e' U' hU'

end TrivializationAt

section FiberwiseMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (Φ : P → ∀ x, V x → W x) {O : Set (TotalSpace F V)}
  (hΦ : ContMDiffOn (IP.prod (I.prod 𝓘(𝕜, F))) (I.prod 𝓘(𝕜, F')) n
    (fun q : P × TotalSpace F V ↦ TotalSpace.mk' F' q.2.proj (Φ q.1 q.2.proj q.2.snd))
    (univ ×ˢ O))

/-- The section `x ↦ Φ p x (s x)` of `W`, for a section `s` of `V` with values in `O`, where the
fibre maps `Φ p x : V x → W x` are jointly `C^n` on `P × O` in the parameter `p`, the point and the
fibre value. -/
def fiberwiseMap (p : P) (s : {s : Cₛ^n⟮I; F, V⟯ // ∀ x, ⟨x, s x⟩ ∈ O}) : Cₛ^n⟮I; F', W⟯ :=
  ⟨fun x ↦ Φ p x (s.val x),
    hΦ.comp_contMDiff (contMDiff_const.prodMk s.val.contMDiff) fun x ↦ ⟨mem_univ _, s.property x⟩⟩

/-- The value of `fiberwiseMap Φ hΦ p s` at `x` is `Φ p x (s x)`. -/
@[simp]
theorem fiberwiseMap_apply (p : P) (s : {s : Cₛ^n⟮I; F, V⟯ // ∀ x, ⟨x, s x⟩ ∈ O}) (x : M) :
    fiberwiseMap Φ hΦ p s x = Φ p x (s.val x) :=
  (rfl)

variable [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 F' W]
  [ContMDiffVectorBundle n F' W I]

include hΦ in
/-- Read in a trivialization `e'` of `W` in the atlas, the fibre maps give a jointly `C^n` map on
the product of the parameter space and the points of `O` over the base set of `e'`. -/
private theorem contMDiff_fiberwiseMap_coord (e' : Trivialization F' (π F' W))
    [MemTrivializationAtlas e'] (N : Opens (TotalSpace F V))
    (hN : ∀ v ∈ N, v ∈ O ∧ v.proj ∈ e'.baseSet) :
    ContMDiff (IP.prod (I.prod 𝓘(𝕜, F))) 𝓘(𝕜, F') n
      fun q : P × N ↦ (e' (TotalSpace.mk' F' (q.2 : TotalSpace F V).proj
        (Φ q.1 (q.2 : TotalSpace F V).proj (q.2 : TotalSpace F V).snd))).2 := by
  have h₁ := hΦ.comp_contMDiff (contMDiff_id.prodMap contMDiff_subtypeVal)
    fun q : P × N ↦ ⟨mem_univ _, (hN _ q.2.property).1⟩
  exact (contMDiff_snd.comp_contMDiffOn e'.contMDiffOn).comp_contMDiff h₁
    fun q ↦ e'.mem_source.mpr (hN _ q.2.property).2

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] [IsManifold I n M] [LocallyCompactSpace E]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {κ : Type*} (e' : κ → Trivialization F' (π F' W)) [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)

/-- A map of section spaces given fibrewise by fibre maps `Φ p x : V x → W x` that are jointly
`C^n` in the parameter `p`, the point and the fibre value, on an open subset `O` of the total
space of `V`, is jointly continuous in the parameter and the section for the frame topologies,
for a covering frame system of `V` and any frame system of `W`.

Continuity of `Φ` in the parameter alone would not do for `n ≥ 1`: on the trivial line bundle
over `ℝ`, the fibre maps `Φ t x v = v + t * sin (x / t)` (and `Φ 0 x v = v`) are continuous in
`(t, x, v)`, but the derivative in `x` of `Φ t x (s x) - s x` is `cos (x / t)`, which does not tend
to `0` as `t → 0`.

The proof composes, in the weak Whitney topology, the section viewed as a map into the open set of
points of `O` over a frame domain of `W` with the fibre maps read in that frame. Tau Ceti proves
continuity of composition when the models of the source and of the middle manifold are locally
compact; the middle manifold here has model `E × F`, which is why `F` is assumed locally compact
(every finite-dimensional `F` is). The statement should hold without this assumption. -/
theorem continuous_fiberwiseMap [IsManifold IP n P] [LocallyCompactSpace F] (hO : IsOpen O)
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := frameTopology (I := I) (n := n) e U hU
    letI := frameTopology (I := I) (n := n) e' U' hU'
    Continuous fun q : P × {s : Cₛ^n⟮I; F, V⟯ // ∀ x, ⟨x, s x⟩ ∈ O} ↦
      fiberwiseMap Φ hΦ q.1 q.2 := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (I := I) (n := n) e' U' hU'
  refine (continuous_frameTopology_iff_frameCoordinates e' U' hU').mpr fun j ↦ ?_
  -- The points of `O` over the base set of the frame `e' j`.
  let N : Opens (TotalSpace F V) :=
    ⟨O ∩ π F V ⁻¹' (e' j).baseSet,
      hO.inter ((e' j).open_baseSet.preimage (FiberBundle.continuous_proj F V))⟩
  -- A section, restricted to `U' j` and corestricted to `N`.
  have hr := ((ContMDiffMap.continuous_restrict (U' j)).comp
    (continuous_toContMDiffMap (n := n) e U hU hcover)).comp
      (continuous_subtypeVal (p := fun s : Cₛ^n⟮I; F, V⟯ ↦ ∀ x, ⟨x, s x⟩ ∈ O))
  have hσ := (ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney _ _ N).comp
    (hr.subtype_mk fun s (x : U' j) ↦
      by simp only [Function.comp_apply, ContMDiffMap.restrict_apply, toContMDiffMap_apply]
         exact ⟨s.property x, hU' j x.property⟩)
  -- The fibre maps read in the frame `e' j`.
  have hG₀ := contMDiff_fiberwiseMap_coord Φ hΦ (e' j) N fun _ hv ↦ hv
  let G : P → C^n⟮I.prod 𝓘(𝕜, F), N; 𝓘(𝕜, F'), F'⟯ := fun p ↦
    ⟨fun v ↦ (e' j (TotalSpace.mk' F' (v : TotalSpace F V).proj
      (Φ p (v : TotalSpace F V).proj (v : TotalSpace F V).snd))).2,
      hG₀.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hG : Continuous G := ContMDiff.continuous_manifoldWeakWhitney hG₀
  convert ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hG.comp continuous_fst).prodMk (hσ.comp continuous_snd)) using 1
  funext q
  ext x
  simp only [Function.comp_apply, ContMDiffMap.comp_apply,
    Bundle.Trivialization.frameCoordinates_apply, fiberwiseMap_apply]
  exact congrArg (fun v : TotalSpace F V ↦ (e' j ⟨v.proj, Φ q.1 v.proj v.snd⟩).2)
    (by simp : (⟨x, q.2.val x⟩ : TotalSpace F V) = _)

end FiberwiseMap

section PullbackMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V' : M' → Type*} [∀ y, TopologicalSpace (V' y)] [TopologicalSpace (TotalSpace F' V')]
  [∀ y, AddCommGroup (V' y)] [FiberBundle F' V']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (f : C^n⟮IP.prod I, P × M; I', M'⟯) (Φ : ∀ (p : P) (x : M), V' (f (p, x)) → W x)
  (hΦ : ContMDiff ((IP.prod I).prod 𝓘(𝕜, F')) (I.prod 𝓘(𝕜, G)) n
    fun q : TotalSpace F' (f *ᵖ V') ↦ TotalSpace.mk' G q.proj.2 (Φ q.proj.1 q.proj.2 q.snd))

include hΦ in
/-- For a section `s` of `V'`, the point `Φ p x (s (f (p, x)))` of the total space of `W` is
`C^n` in `(p, x)`. -/
private theorem contMDiff_pullbackMap_mk (s : Cₛ^n⟮I'; F', V'⟯) :
    ContMDiff (IP.prod I) (I.prod 𝓘(𝕜, G)) n
      fun a : P × M ↦ TotalSpace.mk' G a.2 (Φ a.1 a.2 (s (f a))) :=
  -- Tau Ceti's `pullback` is not exposed, so its values are read through `pullback_apply`.
  (hΦ.comp (s.pullback f).contMDiff).congr fun a ↦ by simp [pullback_apply]

/-- The section `x ↦ Φ p x (s (f (p, x)))` of `W`, for a section `s` of `V'`, where the fibre maps
`Φ p x : V' (f (p, x)) → W x` are jointly `C^n`, as a map from the total space of the pull-back
bundle `f *ᵖ V'` over `P × M` to the total space of `W`. -/
def pullbackMap (p : P) (s : Cₛ^n⟮I'; F', V'⟯) : Cₛ^n⟮I; G, W⟯ :=
  ⟨fun x ↦ Φ p x (s (f (p, x))),
    (contMDiff_pullbackMap_mk f Φ hΦ s).comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- The value of `pullbackMap f Φ hΦ p s` at `x` is `Φ p x (s (f (p, x)))`. -/
@[simp]
theorem pullbackMap_apply (p : P) (s : Cₛ^n⟮I'; F', V'⟯) (x : M) :
    pullbackMap f Φ hΦ p s x = Φ p x (s (f (p, x))) :=
  (rfl)

variable [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 G W]
  [ContMDiffVectorBundle n G W I]

include hΦ in
/-- Read in a trivialization `e'` of `W` in the atlas, on `P × U'` for an open `U'` inside its base
set, the fibre maps applied to a section `s` of `V'` give a `C^n` map. -/
private theorem contMDiff_pullbackMap_coord (s : Cₛ^n⟮I'; F', V'⟯)
    (e' : Trivialization G (π G W)) [MemTrivializationAtlas e'] (U' : Opens M)
    (hU' : (U' : Set M) ⊆ e'.baseSet) :
    ContMDiff (IP.prod I) 𝓘(𝕜, G) n fun a : P × U' ↦
      (e' ⟨(a.2 : M), Φ a.1 a.2 (s (f (a.1, a.2)))⟩).2 := by
  have h := (contMDiff_pullbackMap_mk f Φ hΦ s).comp
    (contMDiff_id.prodMap contMDiff_subtypeVal : ContMDiff (IP.prod I) (IP.prod I) n
      (Prod.map id Subtype.val : P × U' → P × M))
  exact (contMDiff_snd.comp_contMDiffOn e'.contMDiffOn).comp_contMDiff h
    fun a ↦ e'.mem_source.mpr (hU' a.2.property)

/-- The frame coordinates in `e'` of the sections `pullbackMap f Φ hΦ p s`, as one `C^n` map on
`P × U'`. -/
private def pullbackMapCoord (e' : Trivialization G (π G W)) [MemTrivializationAtlas e']
    (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet) (s : Cₛ^n⟮I'; F', V'⟯) :
    C^n⟮IP.prod I, P × U'; 𝓘(𝕜, G), G⟯ :=
  ⟨_, contMDiff_pullbackMap_coord f Φ hΦ s e' U' hU'⟩

/-- The value of `pullbackMapCoord f Φ hΦ e' U' hU' s` at `a`. -/
private theorem pullbackMapCoord_apply (e' : Trivialization G (π G W)) [MemTrivializationAtlas e']
    (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet) (s : Cₛ^n⟮I'; F', V'⟯) (a : P × U') :
    pullbackMapCoord f Φ hΦ e' U' hU' s a = (e' ⟨(a.2 : M), Φ a.1 a.2 (s (f (a.1, a.2)))⟩).2 :=
  (rfl)

variable [∀ y, Module 𝕜 (V' y)] [VectorBundle 𝕜 F' V'] [ContMDiffVectorBundle n F' V' I']

include hΦ in
/-- Read in a trivialization `t` of `V'` and a trivialization `e'` of `W`, on an open `A` of
`P × U'` that `f` sends into the base set of `t`, the fibre maps give a `C^n` map on `A × F'`. -/
private theorem contMDiff_pullbackMapTrivCoord (e' : Trivialization G (π G W))
    [MemTrivializationAtlas e'] (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet)
    (t : Trivialization F' (π F' V')) [MemTrivializationAtlas t] (A : Opens (P × U'))
    (hA : ∀ a : A, f ((a : P × U').1, (a : P × U').2) ∈ t.baseSet) :
    ContMDiff ((IP.prod I).prod 𝓘(𝕜, F')) 𝓘(𝕜, G) n fun z : A × F' ↦
      (e' ⟨((z.1 : P × U').2 : M), Φ (z.1 : P × U').1 (z.1 : P × U').2
        (t.symm (f ((z.1 : P × U').1, (z.1 : P × U').2)) z.2)⟩).2 := by
  have ha : ContMDiff ((IP.prod I).prod 𝓘(𝕜, F')) (IP.prod I) n
      fun z : A × F' ↦ (((z.1 : P × U').1, ((z.1 : P × U').2 : M)) : P × M) :=
    (contMDiff_id.prodMap contMDiff_subtypeVal).comp (contMDiff_subtypeVal.comp contMDiff_fst)
  have hv : ContMDiff ((IP.prod I).prod 𝓘(𝕜, F')) (I'.prod 𝓘(𝕜, F')) n
      fun z : A × F' ↦ TotalSpace.mk' F' (f ((z.1 : P × U').1, (z.1 : P × U').2))
        (t.symm (f ((z.1 : P × U').1, (z.1 : P × U').2)) z.2) :=
    (t.contMDiffOn_symm.comp_contMDiff ((f.contMDiff.comp ha).prodMk contMDiff_snd)
      fun z ↦ t.mem_target.mpr (hA z.1)).congr fun z ↦ t.mk_symm (hA z.1) z.2
  exact (contMDiff_snd.comp_contMDiffOn e'.contMDiffOn).comp_contMDiff
    (hΦ.comp ((Bundle.Pullback.contMDiff_iff f f.contMDiff (q := fun z : A × F' ↦
        (TotalSpace.mk' F' ((z.1 : P × U').1, ((z.1 : P × U').2 : M))
          (t.symm (f ((z.1 : P × U').1, (z.1 : P × U').2)) z.2) :
          TotalSpace F' (f *ᵖ V')))).mpr ⟨ha, hv⟩))
    fun z ↦ e'.mem_source.mpr (hU' (z.1 : P × U').2.property)

/-- The fibre maps read in the trivializations `t` of `V'` and `e'` of `W`, as one `C^n` map on
`A × F'`. -/
private noncomputable def pullbackMapTrivCoord (e' : Trivialization G (π G W))
    [MemTrivializationAtlas e'] (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet)
    (t : Trivialization F' (π F' V')) [MemTrivializationAtlas t] (A : Opens (P × U'))
    (hA : ∀ a : A, f ((a : P × U').1, (a : P × U').2) ∈ t.baseSet) :
    C^n⟮(IP.prod I).prod 𝓘(𝕜, F'), A × F'; 𝓘(𝕜, G), G⟯ :=
  ⟨_, contMDiff_pullbackMapTrivCoord f Φ hΦ e' U' hU' t A hA⟩

/-- The value of `pullbackMapTrivCoord f Φ hΦ e' U' hU' t A hA` at `z`. -/
private theorem pullbackMapTrivCoord_apply (e' : Trivialization G (π G W))
    [MemTrivializationAtlas e'] (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet)
    (t : Trivialization F' (π F' V')) [MemTrivializationAtlas t] (A : Opens (P × U'))
    (hA : ∀ a : A, f ((a : P × U').1, (a : P × U').2) ∈ t.baseSet) (z : A × F') :
    pullbackMapTrivCoord f Φ hΦ e' U' hU' t A hA z =
      (e' ⟨((z.1 : P × U').2 : M), Φ (z.1 : P × U').1 (z.1 : P × U').2
        (t.symm (f ((z.1 : P × U').1, (z.1 : P × U').2)) z.2)⟩).2 :=
  (rfl)

variable [IsManifold IP n P] [IsManifold I n M] [IsManifold I' n M'] [LocallyCompactSpace EP]
  [LocallyCompactSpace E] [LocallyCompactSpace E']
  {ι : Type*} (e : ι → Trivialization F' (π F' V')) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M') (hU : ∀ i, (U i : Set M') ⊆ (e i).baseSet)

/-- For a covering frame system of `V'`, the map `pullbackMapCoord` is continuous from the frame
topology to the weak Whitney topology on `C^n` maps on `P × U'`. Over the points that `f` sends
into the base set of a trivialization `t` of `V'`, it is the fixed map
`(a, v) ↦ (e' ⟨a.2, Φ a.1 a.2 (t.symm (f a) v)⟩).2` composed with `a ↦ (a, σ (f a))`, where `σ`
is the frame coordinate of the section in `t`. -/
private theorem continuous_pullbackMapCoord (hcover : ∀ y, ∃ i, y ∈ U i)
    (e' : Trivialization G (π G W)) [MemTrivializationAtlas e']
    (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet) :
    letI := frameTopology (I := I') (n := n) e U hU
    Continuous (pullbackMapCoord f Φ hΦ e' U' hU') := by
  let _ := frameTopology (I := I') (n := n) e U hU
  -- The family `f` on `P × U'`.
  let incl : C^n⟮IP.prod I, P × U'; IP.prod I, P × M⟯ :=
    ⟨Prod.map id Subtype.val, contMDiff_id.prodMap contMDiff_subtypeVal⟩
  let g : C^n⟮IP.prod I, P × U'; I', M'⟯ := f.comp incl
  have hg (a : P × U') : g a = f (a.1, a.2) := rfl
  -- The points of `P × U'` that `f` sends to the base set of the trivialization at `y`.
  let A (y : M') : Opens (P × U') :=
    ⟨g ⁻¹' (trivializationAt F' V' y).baseSet,
      (trivializationAt F' V' y).open_baseSet.preimage g.contMDiff.continuous⟩
  refine ContMDiffMap.continuous_of_forall_continuous_restrict A
    (fun a ↦ ⟨g a, mem_baseSet_trivializationAt F' V' (g a)⟩) fun y ↦ ?_
  set t := trivializationAt F' V' y
  let Ut : Opens M' := t.baseSetOpens
  -- On `A y`, the family `f`, with values in the base set of `t`.
  let gy : C^n⟮IP.prod I, A y; I', Ut⟯ := (g.restrict (A y)).codRestrictOpens Ut fun a ↦ by
    rw [ContMDiffMap.restrict_apply]; exact Bundle.Trivialization.mem_baseSetOpens_iff.2 a.property
  have hA (a : A y) : f ((a : P × U').1, (a : P × U').2) ∈ t.baseSet := a.property
  convert (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney
    (pullbackMapTrivCoord f Φ hΦ e' U' hU' t (A y) hA)).comp
    (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
      ((continuous_const (y := ContMDiffMap.id)).prodMk
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((continuous_frameCoordinates_of_cover e U hU hcover t Ut t.coe_baseSetOpens.subset).prodMk
          (continuous_const (y := gy)))))) using 1
  funext s
  ext a
  simp only [Function.comp_apply, ContMDiffMap.comp_apply, pullbackMapTrivCoord_apply,
    ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply, Bundle.Trivialization.frameCoordinates_apply,
    pullbackMapCoord_apply, ContMDiffMap.restrict_apply]
  have hgy : ((gy a : Ut) : M') = f ((a : P × U').1, (a : P × U').2) := by
    simp only [gy, ContMDiffMap.coe_codRestrictOpens_apply, ContMDiffMap.restrict_apply, hg]
  rw [congrArg (fun b ↦ (t ⟨b, s b⟩).2) hgy,
    t.symm_apply_apply_mk (b := f ((a : P × U').1, (a : P × U').2)) a.property]

/-- Pulling sections back along a `C^n` family `f (p, ·) : M → M'` of maps, followed by fibre maps
`Φ p x : V' (f (p, x)) → W x` that are jointly `C^n` on the total space of `f *ᵖ V'`, is jointly
continuous in the parameter and the section for the frame topologies: the map
`(p, s) ↦ pullbackMap f Φ hΦ p s` is continuous for a covering frame system of `V'` and any frame
system of `W`, when the models of `P`, `M` and `M'` are locally compact.

For `f = Prod.snd` this is close to `continuous_fiberwiseMap` with `O` the whole total space, but
it does not contain it: there the fibre maps are `C^n` on `P` times the total space of `V`, here
on the total space of `Prod.snd *ᵖ V`, and the local compactness asked of the models differs. -/
theorem continuous_pullbackMap (hcover : ∀ y, ∃ i, y ∈ U i)
    {κ : Type*} (e' : κ → Trivialization G (π G W)) [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet) :
    letI := frameTopology (I := I') (n := n) e U hU
    letI := frameTopology (I := I) (n := n) e' U' hU'
    Continuous fun q : P × Cₛ^n⟮I'; F', V'⟯ ↦ pullbackMap f Φ hΦ q.1 q.2 := by
  let _ := frameTopology (I := I') (n := n) e U hU
  let _ := frameTopology (I := I) (n := n) e' U' hU'
  refine (continuous_frameTopology_iff_frameCoordinates e' U' hU').mpr fun j ↦ ?_
  -- The slice `x ↦ (p, x)` of `P × U' j`, continuous in `p`.
  let slice : C(P, C^n⟮I, U' j; IP.prod I, P × U' j⟯) :=
    ContMDiffMap.manifoldWeakWhitneyCurry ContMDiffMap.id
  convert ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    (((continuous_pullbackMapCoord f Φ hΦ e U hU hcover (e' j) (U' j) (hU' j)).comp
      continuous_snd).prodMk (slice.continuous.comp continuous_fst)) using 1
  funext q
  ext x
  simp only [slice, Function.comp_apply, ContMDiffMap.comp_apply,
    ContMDiffMap.manifoldWeakWhitneyCurry_apply, ContMDiffMap.id_apply, pullbackMapCoord_apply,
    Bundle.Trivialization.frameCoordinates_apply, pullbackMap_apply]

end PullbackMap

section Locality

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Convergence in the frame topology is local on compact sets.** A family of sections `s`
converges to `s₀` along `l` in the frame topology if, for each compact `K` of the base, it agrees
near `K`, eventually along `l`, with a family `g` that converges to a section `g₀` agreeing with
`s₀` near `K`. -/
theorem tendsto_frameTopology_of_forall_isCompact {X : Type*} {l : Filter X}
    {s : X → Cₛ^n⟮I; F, V⟯} {s₀ : Cₛ^n⟮I; F, V⟯}
    (h : ∀ K : Set M, IsCompact K → ∃ (g : X → Cₛ^n⟮I; F, V⟯) (g₀ : Cₛ^n⟮I; F, V⟯),
      (let _ := frameTopology (I := I) (n := n) e U hU; Tendsto g l (𝓝 g₀)) ∧
      (∀ᶠ y in 𝓝ˢ K, s₀ y = g₀ y) ∧ ∀ᶠ p in l, ∀ᶠ y in 𝓝ˢ K, s p y = g p y) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Tendsto s l (𝓝 s₀) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  refine (tendsto_frameTopology_iff (I := I) (n := n) e U hU).mpr ?_
  intro i x K m hm
  -- The points of the base that `K` represents form a compact set.
  have hK : IsCompact (Subtype.val '' ((extChartAt I x).symm ''
      (Subtype.val '' (K : Set (extChartAt I x).target)))) :=
    ((K.isCompact.image continuous_subtypeVal).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono (by
        rintro _ ⟨z, -, rfl⟩; exact z.property))).image continuous_subtypeVal
  obtain ⟨g, g₀, hg, hg₀, hsg⟩ := h _ hK
  have hg' := (tendsto_frameTopology_iff (I := I) (n := n) e U hU).mp hg i x K m hm
  set q := (e i).chartDerivativeSeminorm (hU i) x K m hm
  -- The seminorm only sees the sections near that compact set.
  have hq₀ : q (g₀ - s₀) = 0 :=
    Bundle.Trivialization.chartDerivativeSeminorm_eq_zero_of_eventuallyEq_zero _ _ _ _ _ _ <|
      hg₀.mono fun y hy ↦ by simp [hy]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ ↦ apply_nonneg _ _) ?_
  filter_upwards [hsg] with p hp
  have hqp : q (s p - g p) = 0 :=
    Bundle.Trivialization.chartDerivativeSeminorm_eq_zero_of_eventuallyEq_zero _ _ _ _ _ _ <|
      hp.mono fun y hy ↦ by simp [hy]
  calc q (s p - s₀) = q ((s p - g p) + (g p - g₀) + (g₀ - s₀)) := by abel_nf
    _ ≤ q (s p - g p) + q (g p - g₀) + q (g₀ - s₀) :=
      (map_add_le_add q _ _).trans (add_le_add_left (map_add_le_add q _ _) _)
    _ = q (g p - g₀) := by rw [hqp, hq₀, zero_add, add_zero]

open SymplecticGeometry in
/-- **The infinite concatenation of continuous families of sections is continuous.** Let
`σ k : P × [0, 1] → Cₛ^n⟮I; F, V⟯` be families of sections, continuous into the frame topology,
each starting where the previous one ends, `σ (k + 1) (p, 0) = σ k (p, 1)`, and let `W k` be open
sets covering `M` such that the later families no longer move on `W k`:
`σ m (p, t) = σ k (p, 1)` on `W k` for `m > k`. Let `ε p` be a section equal on each `W k` to
`σ k (p, 1)`. Then the infinite concatenation of the families `σ k (p, ·)` ending at `ε p` is
continuous on `P × [0, 1]` into the frame topology. -/
theorem continuous_infiniteConcat {P : Type*} [TopologicalSpace P]
    {σ : ℕ → P × unitInterval → Cₛ^n⟮I; F, V⟯} {W : ℕ → Set M} {ε : P → Cₛ^n⟮I; F, V⟯}
    (hσ : let _ := frameTopology (I := I) (n := n) e U hU; ∀ k, Continuous (σ k))
    (hseam : ∀ k p, σ (k + 1) (p, 0) = σ k (p, 1))
    (hWo : ∀ k, IsOpen (W k)) (hW : ∀ x, ∃ k, x ∈ W k)
    (hσW : ∀ k m, k < m → ∀ q, ∀ x ∈ W k, σ m q x = σ k (q.1, 1) x)
    (hε : ∀ k p, ∀ x ∈ W k, ε p x = σ k (p, 1) x) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous fun q : P × unitInterval ↦ infiniteConcat (fun k s ↦ σ k (q.1, s)) (ε q.1) q.2 := by
  let _ := frameTopology (I := I) (n := n) e U hU
  refine continuous_iff_continuousAt.2 fun ⟨p, t⟩ ↦ ?_
  rcases lt_or_ge (t : ℝ) 1 with ht | ht
  · -- Before time `1`, near the stage `k` of `t`, the concatenation is `σ k` reparametrized.
    obtain ⟨k, hk⟩ := exists_eventually_infiniteConcat_eq (a := fun q k s ↦ σ k (q.1, s))
      (e := fun q : P × unitInterval ↦ ε q.1) (fun q m ↦ hseam m q.1)
      (continuous_snd.tendsto (p, t)) ht
    have hc : Continuous fun q : P × unitInterval ↦
        (q.1, TauCeti.collaredSmoothTransitionUnit (2 - 2 ^ (k + 1) * (1 - (q.2 : ℝ)))) :=
      continuous_fst.prodMk (TauCeti.continuous_collaredSmoothTransitionUnit.comp (by fun_prop))
    exact ((hσ k).comp hc).continuousAt.congr (hk.mono fun q hq ↦ hq.symm)
  · -- At time `1`, near a compact set covered by `W 0, …, W N`, the concatenation is eventually
    -- the start of `σ (N + 1)`.
    obtain rfl : t = 1 := Subtype.ext (le_antisymm (unitInterval.le_one t) ht)
    refine tendsto_frameTopology_of_forall_isCompact e U hU fun K hK ↦ ?_
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover W hWo fun x _ ↦ mem_iUnion.2 (hW x)
    set N := S.sup id
    have hWK : ∀ᶠ y in 𝓝ˢ K, y ∈ ⋃ i ∈ S, W i :=
      (isOpen_biUnion fun i _ ↦ hWo i).mem_nhdsSet.2 hS
    -- On `W i` with `i ≤ N`, every late value of the concatenation is `σ i (p, 1)` there, as is
    -- the start of `σ (N + 1)`.
    have hlate : ∀ q : P × unitInterval, (∀ s : Set Cₛ^n⟮I; F, V⟯,
        (∀ m, N < m → ∀ t, σ m (q.1, t) ∈ s) → ε q.1 ∈ s →
          infiniteConcat (fun k s ↦ σ k (q.1, s)) (ε q.1) q.2 ∈ s) →
        ∀ y ∈ ⋃ i ∈ S, W i,
          infiniteConcat (fun k s ↦ σ k (q.1, s)) (ε q.1) q.2 y = σ (N + 1) (q.1, 0) y := by
      intro q hq y hy
      obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
      have hiN : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [hσW i _ hiN _ y hy]
      exact hq {η : Cₛ^n⟮I; F, V⟯ | η y = σ i (q.1, 1) y}
        (fun m hm s ↦ hσW i m (hiN.trans_le hm) _ y hy) (hε i q.1 y hy)
    have hend := eventually_infiniteConcat_mem (a := fun q k s ↦ σ k (q.1, s))
      (e := fun q ↦ ε q.1) (continuous_snd.tendsto (p, 1)) N
    exact ⟨fun q ↦ σ (N + 1) (q.1, 0), σ (N + 1) (p, 0),
      ((hσ (N + 1)).comp (continuous_fst.prodMk continuous_const)).continuousAt,
      hWK.mono fun y hy ↦ hlate (p, 1) hend.self_of_nhds y hy,
      hend.mono fun q hq ↦ hWK.mono fun y hy ↦ hlate q hq y hy⟩

end Locality

end ContMDiffSection

end
