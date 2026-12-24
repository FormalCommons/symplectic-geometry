/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
import SymplecticGeometry.Topology.Bases
import SymplecticGeometry.Topology.Metrizable.Urysohn
import TauCeti.Topology.Homeomorph.Pi

/-!
# The Vietoris topology on `NonemptyCompacts`: continuity of images, Hausdorff distance

Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. Then a family of nonempty
compact sets `G : X → NonemptyCompacts β` with `G x = F x '' K` for `x ∈ S` is continuous on `S`
for the Vietoris topology (`TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image`).
The proof restricts to the subtypes `S` and `K` and applies Mathlib's
`Continuous.nonemptyCompacts_map'` to the constant family `⊤ : NonemptyCompacts K`. When `β` is
an emetric space, the Vietoris topology is the topology of the Hausdorff distance. A map `f` is
continuous when a continuous family of nonempty compact sets `K x` lies over `f x` through a
continuous map (`TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq`, and
`TopologicalSpace.Compacts.continuous_of_forall_mem_eq` for nonempty sets in `Compacts`).

A pointwise form holds for compact sets that move, under a map continuous only near them: if
`K : X → Compacts α` is continuous at `x₀` and `F` is continuous, as a function of two
variables, at each point of `{x₀} ×ˢ K x₀`, then a family `G : X → Compacts β` with
`G x = F x '' K x` near `x₀` is continuous at `x₀`
(`TopologicalSpace.Compacts.continuousAt_of_coe_eq_image`). As in the proof of Mathlib's
`Continuous.compacts_map'`, `G x` is the image of `{x} ×ˢ K x`, which depends continuously on
`x`; a generating open set of the Vietoris topology around `G x₀`, given by an open `U ⊆ β`, is
then handled through the interior of the preimage of `U` under `Function.uncurry F`. It is
enough that `F` be continuous within a set `S` that contains `{x} ×ˢ K x` for `x` near `x₀`
(`TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt`). Then
`{x} ×ˢ K x` is the image of a compact subset of the subspace `S`, which depends continuously on
`x` at `x₀` since the map of compact sets induced by an inducing map is inducing (Mathlib's
`Topology.IsInducing.compacts_map`), and the first form applies to `F` restricted to `S`.

More generally, for any uniform structure on a topological space `Y` that induces its topology,
the neighbourhoods of a nonempty compact set in the Vietoris topology are those of the Hausdorff
uniform structure (`TopologicalSpace.NonemptyCompacts.nhds_eq_comap_hausdorff`), and for a
pseudo-emetric they have a basis of Hausdorff edistance balls
(`TopologicalSpace.NonemptyCompacts.hasBasis_nhds_hausdorffEDist`), from Mathlib's
`IsCompact.nhds_hausdorff_eq_nhds_vietoris`. The uniform structure or metric is an explicit
argument, so that this applies to a space whose topology is not given by such an instance.

Compact sets in the fibres of a continuous map `p : X → B` on a compact space, with `B` and `Y`
Hausdorff, converge as soon as
their base points and their images under a continuous `f : X → Y` converge, if `f` is injective
on the fibre of the limit (`TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn`):
by the tube lemma, a closed set that the limit fibre meets only away from the preimage of a
compact set stays away from it over a neighbourhood of the base point.

The space of compact subsets of a pseudo-metrizable space, with the Vietoris topology, is
pseudo-metrizable (`TopologicalSpace.Compacts.pseudoMetrizableSpace`): Mathlib's Hausdorff
uniform structure on `Compacts` (`TopologicalSpace.Compacts.uniformSpace`) induces the Vietoris
topology, and is countably generated when the uniformity of the space is. For a metrizable space,
instance search then finds that the compact subsets form a metrizable space, as they are Hausdorff.

First countability of `Compacts X` is local
(`TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact`): it holds when each
compact subset of `X` lies in an open set `U` with `Compacts U` first countable, since the map
`Compacts U → Compacts X` induced by the inclusion is an open embedding (Mathlib's
`Topology.IsOpenEmbedding.compacts_map`), and first countability is local
(`FirstCountableTopology.of_forall_exists_isOpenEmbedding`). For instance, `Compacts (X × ∀ i, Y i)`
is first countable when `X` is pseudo-metrizable, `ι` is finite and each `Y i` is regular with
second countable open neighbourhoods of its points
(`TopologicalSpace.Compacts.firstCountableTopology_prod_pi`): a compact set lies in an open box
`X × ∏ i, U i` with each `U i` pseudo-metrizable
(`IsLindelof.exists_isOpen_superset_pseudoMetrizableSpace`), and then so is the box.

A homeomorphism `f : α ≃ₜ β` induces a homeomorphism `Compacts α ≃ₜ Compacts β` by taking images
(`Homeomorph.compactsCongr`), from Mathlib's `Continuous.compacts_map` for `f` and its inverse.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TopologicalSpace.NonemptyCompacts

variable {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α] [TopologicalSpace β]

/-- Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. A family `G` of nonempty
compact sets with `G x = F x '' K` for `x ∈ S` is continuous on `S`. -/
theorem continuousOn_of_coe_eq_image {F : X → α → β} {K : Set α} {S : Set X}
    {G : X → NonemptyCompacts β} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K))
    (hG : ∀ x ∈ S, (G x : Set β) = F x '' K) : ContinuousOn G S := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · intro x hx
    simpa [hG x hx] using (G x).nonempty
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨a, ha⟩⟩
  have hg : Continuous (Function.uncurry fun (x : S) (k : K) ↦ F x k) :=
    hF.comp_continuous (f := fun p : S × K ↦ ((p.1 : X), (p.2 : α))) (by fun_prop)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_const (y := (⊤ : NonemptyCompacts K))).nonemptyCompacts_map' hg using 1
  ext x : 1
  apply NonemptyCompacts.ext
  simp [hG x x.property, ← image_eq_range]

/-- **A map is continuous if a continuous family of compact sets lies over it.** Let
`K : X → NonemptyCompacts Y` be continuous and `p : Y → B` continuous. If `p` sends every point
of `K x` to `f x`, then `f` is continuous: `f x` lies in an open set `U` exactly when `K x` lies
in the open set `p ⁻¹' U`. -/
theorem continuous_of_forall_mem_eq {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    {K : X → NonemptyCompacts Y} (hK : Continuous K) {p : Y → B} (hp : Continuous p)
    {f : X → B} (hf : ∀ x, ∀ y ∈ K x, p y = f x) : Continuous f := by
  refine continuous_def.2 fun U hU ↦ ?_
  convert (isOpen_subsets_of_isOpen (hU.preimage hp)).preimage hK using 1
  ext x
  refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
  · simpa [hf x y hy] using hx
  · obtain ⟨y, hy⟩ := (K x).nonempty
    simpa [hf x y hy] using hx hy

section Hausdorff

variable {Y : Type*}

/-- **The Vietoris topology is the topology of the Hausdorff uniform structure.** For any
uniform structure `u` on `Y` that induces its topology, the neighbourhoods of a nonempty compact
set `K` are the preimages of the neighbourhoods of `K` for the Hausdorff uniform structure of `u`
(`UniformSpace.hausdorff`). The uniform structure is a parameter, so that the statement holds for
every uniform structure that induces a given topology, such as that of a pseudo-emetric. -/
theorem nhds_eq_comap_hausdorff [t : TopologicalSpace Y] (u : UniformSpace Y)
    (h : u.toTopologicalSpace = t) (K : NonemptyCompacts Y) :
    𝓝 K = comap (↑) (@nhds (Set Y) (@UniformSpace.hausdorff Y u).toTopologicalSpace K) := by
  subst h
  rw [@nhds_induced _ _ (.vietoris Y),
    @IsCompact.nhds_hausdorff_eq_nhds_vietoris _ u _ K.isCompact]

/-- For any pseudo-emetric `d` on `Y` that induces its topology, the neighbourhoods of a nonempty
compact set `K` have a basis of the sets of `L` at Hausdorff edistance less than `ε` from `K`, for
`ε > 0`. -/
theorem hasBasis_nhds_hausdorffEDist [t : TopologicalSpace Y] (d : PseudoEMetricSpace Y)
    (h : d.toUniformSpace.toTopologicalSpace = t) (K : NonemptyCompacts Y) :
    (𝓝 K).HasBasis (fun ε : ℝ≥0∞ ↦ 0 < ε) fun ε ↦ {L | @hausdorffEDist Y d L K < ε} := by
  rw [nhds_eq_comap_hausdorff d.toUniformSpace h]
  let := @PseudoEMetricSpace.hausdorff Y d
  -- The edistance of `PseudoEMetricSpace.hausdorff` is `hausdorffEDist` by definition.
  exact (nhds_basis_eball (x := (K : Set Y))).comap _

end Hausdorff

section Fibres

variable {ι X Y B : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace B] [T2Space B]

attribute [local instance] TopologicalSpace.vietoris

/-- **Convergence of compact sets in fibres from convergence of their images.** Let `X` be
compact, `f : X → Y` and `p : X → B` continuous, with `Y` and `B` Hausdorff, and let `f` be
injective on the fibre `p ⁻¹' {b₀}`. If nonempty compact sets `K i` eventually lie in the fibres
over `b i`, `K₀` lies in the fibre over `b₀`, `b i` tends to `b₀` and the images of `K i` under
`f` tend to the image of `K₀`, then `K i` tends to `K₀`. -/
theorem tendsto_of_tendsto_map_of_injOn {f : X → Y} (hf : Continuous f) {p : X → B}
    (hp : Continuous p) {l : Filter ι} {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X}
    {b : ι → B} {b₀ : B} (hK : ∀ᶠ i in l, ∀ x ∈ K i, p x = b i)
    (hK₀ : ∀ x ∈ K₀, p x = b₀)
    (hb : Tendsto b l (𝓝 b₀)) (hfK : Tendsto (fun i ↦ (K i).map f hf) l (𝓝 (K₀.map f hf)))
    (hinj : InjOn f (p ⁻¹' {b₀})) : Tendsto K l (𝓝 K₀) := by
  -- For a closed `C` whose points over `b₀` are not sent into a compact `S`, the points of `C`
  -- over some neighbourhood `W` of `b₀` are not sent into some open `O ⊇ S`: the image of `C` in
  -- `B × Y` is compact, hence closed, and misses `{b₀} ×ˢ S`, so the tube lemma applies.
  have tube : ∀ C : Set X, IsClosed C → ∀ S : Set Y, IsCompact S →
      (∀ x ∈ C, p x = b₀ → f x ∉ S) →
      ∃ W O, IsOpen W ∧ IsOpen O ∧ b₀ ∈ W ∧ S ⊆ O ∧ ∀ x ∈ C, p x ∈ W → f x ∉ O := by
    intro C hC S hS hCS
    have hT : IsClosed ((fun x ↦ (p x, f x)) '' C) :=
      (hC.isCompact.image (hp.prodMk hf)).isClosed
    obtain ⟨W, O, hW, hO, hbW, hSO, hWO⟩ := generalized_tube_lemma isCompact_singleton hS
      hT.isOpen_compl (by
        rintro ⟨b', y⟩ ⟨hb' : b' = b₀, hy⟩ ⟨x, hx, hxy⟩
        simp only [Prod.mk.injEq] at hxy
        exact hCS x hx (hxy.1.trans hb') (hxy.2 ▸ hy))
    exact ⟨W, O, hW, hO, singleton_subset_iff.1 hbW, hSO, fun x hx hxW hxO ↦
      hWO ⟨hxW, hxO⟩ ⟨x, hx, rfl⟩⟩
  rw [nhds_induced, tendsto_comap_iff, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) hK₀U
  · -- `K i` lies in `U` eventually: separate `Uᶜ` from the fibre over `b₀` near `f '' K₀`.
    obtain ⟨W, O, hW, hO, hbW, hSO, hWO⟩ := tube Uᶜ hU.isClosed_compl (f '' K₀)
      (K₀.isCompact.image hf) fun x hxU hx ⟨k, hk, hkx⟩ ↦
        hxU (hinj (hK₀ k hk) hx hkx ▸ hK₀U hk)
    filter_upwards [hK, hb (hW.mem_nhds hbW),
      hfK ((isOpen_subsets_of_isOpen hO).mem_nhds (by simpa using hSO))]
      with i hKi hbi hfi x hx
    by_contra hxU
    exact hWO x hxU (hKi x hx ▸ hbi) (hfi (by simpa using mem_image_of_mem f hx))
  · -- `K i` meets `V` eventually: separate `Vᶜ` from the point `f k` for `k ∈ K₀ ∩ V`.
    obtain ⟨k, hk, hkV⟩ := hK₀U
    obtain ⟨W, O, hW, hO, hbW, hSO, hWO⟩ := tube Vᶜ hV.isClosed_compl {f k}
      isCompact_singleton fun x hxV hx hxk ↦ hxV (hinj (hK₀ k hk) hx hxk.symm ▸ hkV)
    filter_upwards [hK, hb (hW.mem_nhds hbW), hfK ((isOpen_inter_nonempty_of_isOpen hO).mem_nhds
      ⟨f k, by simpa using mem_image_of_mem f hk, hSO rfl⟩)] with i hKi hbi hfi
    obtain ⟨y, hy, hyO⟩ := hfi
    obtain ⟨x, hx, rfl⟩ : y ∈ f '' K i := by simpa using hy
    by_contra hKV
    exact hWO x (fun hxV ↦ hKV ⟨x, hx, hxV⟩) (hKi x hx ▸ hbi) hyO

end Fibres

end TopologicalSpace.NonemptyCompacts

namespace TopologicalSpace.Compacts

/-- **A map is continuous if a continuous family of nonempty compact sets lies over it.** Let
`K : X → Compacts Y` be continuous with every `K x` nonempty, and `p : Y → B` continuous. If `p`
sends every point of `K x` to `f x`, then `f` is continuous. This is
`TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq` for compact sets that are not
bundled as nonempty. -/
theorem continuous_of_forall_mem_eq {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] {K : X → Compacts Y} (hK : Continuous K)
    (hne : ∀ x, (K x : Set Y).Nonempty) {p : Y → B} (hp : Continuous p) {f : X → B}
    (hf : ∀ x, ∀ y ∈ K x, p y = f x) : Continuous f :=
  NonemptyCompacts.continuous_of_forall_mem_eq (K := fun x ↦ ⟨K x, hne x⟩)
    (NonemptyCompacts.isEmbedding_toCompacts.continuous_iff.2 hK) hp hf

/-- Let `K : X → Compacts α` be continuous at `x₀`, and let `F : X → α → β` be continuous, as a
function of two variables, at each point of `{x₀} ×ˢ K x₀`. A family `G` of compact sets with
`G x = F x '' K x` for `x` near `x₀` is continuous at `x₀`. -/
theorem continuousAt_of_coe_eq_image {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [TopologicalSpace β] {K : X → Compacts α} {x₀ : X} (hK : ContinuousAt K x₀)
    {F : X → α → β} (hF : ∀ a ∈ K x₀, ContinuousAt (Function.uncurry F) (x₀, a))
    {G : X → Compacts β} (hG : ∀ᶠ x in 𝓝 x₀, (G x : Set β) = F x '' K x) :
    ContinuousAt G x₀ := by
  -- The compact sets `P x = {x} ×ˢ K x` depend continuously on `x` at `x₀`, and `G x` is the
  -- image of `P x` under `uncurry F` near `x₀`.
  let P : X → Compacts (X × α) := fun x ↦ {x} ×ˢ K x
  have hP : ContinuousAt P x₀ :=
    continuous_prod.continuousAt.comp (continuous_singleton.continuousAt.prodMk hK)
  -- A point `(x₀, a)` of `P x₀` sent into an open set `U` lies in the interior of the preimage.
  have hint : ∀ U : Set β, IsOpen U → ∀ a ∈ K x₀, F x₀ a ∈ U →
      (x₀, a) ∈ interior (Function.uncurry F ⁻¹' U) := fun U hU a ha hFa ↦
    mem_interior_iff_mem_nhds.2 (hF a ha (hU.mem_nhds hFa))
  -- The topology of `Compacts β` is induced by the Vietoris topology of `Set β`.
  let := TopologicalSpace.vietoris β
  rw [ContinuousAt, isEmbedding_coe.tendsto_nhds_iff,
    TopologicalSpace.tendsto_nhds_generateFrom_iff, hG.self_of_nhds]
  rintro _ (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) hGU
  · -- `G x ⊆ U` eventually, since `P x` lies in the interior of the preimage of `U`.
    have hPU : (P x₀ : Set (X × α)) ⊆ interior (Function.uncurry F ⁻¹' U) := by
      rintro ⟨x, a⟩ hxa
      obtain ⟨rfl, ha⟩ : x = x₀ ∧ a ∈ K x₀ := by simpa [P] using hxa
      exact hint U hU a ha (hGU (mem_image_of_mem _ ha))
    filter_upwards [hG, hP ((isOpen_subsets_of_isOpen isOpen_interior).mem_nhds hPU)]
      with x hGx hPx
    rw [mem_preimage, Function.comp_apply, mem_powerset_iff, hGx]
    rintro _ ⟨b, hb, rfl⟩
    have hxb : (x, b) ∈ (P x : Set (X × α)) := by simpa [P] using hb
    exact interior_subset (s := Function.uncurry F ⁻¹' U) (hPx hxb)
  · -- `G x` meets `V` eventually, since `P x` meets the interior of the preimage of `V`.
    obtain ⟨_, ⟨a, ha, rfl⟩, haV⟩ := hGU
    have hPV : ((P x₀ : Set (X × α)) ∩ interior (Function.uncurry F ⁻¹' V)).Nonempty :=
      ⟨(x₀, a), by simpa [P] using ha, hint V hV a ha haV⟩
    filter_upwards [hG, hP ((isOpen_inter_nonempty_of_isOpen isOpen_interior).mem_nhds hPV)]
      with x hGx hPx
    obtain ⟨⟨y, b⟩, hyb, hbV⟩ := hPx
    obtain ⟨rfl, hb⟩ : y = x ∧ b ∈ K x := by simpa [P] using hyb
    rw [mem_preimage, Function.comp_apply, mem_ofPred_eq, hGx]
    exact ⟨F y b, mem_image_of_mem _ hb, interior_subset (s := Function.uncurry F ⁻¹' V) hbV⟩

/-- Let `K : X → Compacts α` be continuous at `x₀`, let `S` be a set that contains `{x} ×ˢ K x`
for every `x` near `x₀`, and let `F : X → α → β` be continuous within `S`, as a function of two
variables, at each point of `{x₀} ×ˢ K x₀`. A family `G` of compact sets with `G x = F x '' K x`
for `x` near `x₀` is continuous at `x₀`. With `S = univ` this is `continuousAt_of_coe_eq_image`. -/
theorem continuousAt_of_coe_eq_image_of_continuousWithinAt {X α β : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [TopologicalSpace β] {K : X → Compacts α} {x₀ : X}
    (hK : ContinuousAt K x₀) {S : Set (X × α)} (hS : ∀ᶠ x in 𝓝 x₀, ∀ a ∈ K x, (x, a) ∈ S)
    {F : X → α → β} (hF : ∀ a ∈ K x₀, ContinuousWithinAt (Function.uncurry F) S (x₀, a))
    {G : X → Compacts β} (hG : ∀ᶠ x in 𝓝 x₀, (G x : Set β) = F x '' K x) :
    ContinuousAt G x₀ := by
  classical
  -- Near `x₀`, `{x} ×ˢ K x` is the image of a compact set `L x` of the subspace `S`, which
  -- depends continuously on `x` at `x₀` since `S` carries the induced topology.
  have hi : IsInducing (Subtype.val : S → X × α) := .subtypeVal
  have hP (x : X) (hx : ∀ a ∈ K x, (x, a) ∈ S) :
      ({x} ×ˢ K x : Compacts (X × α)) ∈ range (Compacts.map _ hi.continuous) := by
    rw [range_map hi]
    rintro ⟨y, a⟩ hya
    obtain ⟨rfl, ha⟩ : y = x ∧ a ∈ K x := by simpa using hya
    exact ⟨⟨(y, a), hx a ha⟩, rfl⟩
  let L : X → Compacts S := fun x ↦ if hx : ∀ a ∈ K x, (x, a) ∈ S then (hP x hx).choose else ⊥
  have hL : ∀ᶠ x in 𝓝 x₀, Compacts.map _ hi.continuous (L x) = {x} ×ˢ K x :=
    hS.mono fun x hx ↦ by
      simp only [L, dite_eq_left hx]
      exact (hP x hx).choose_spec
  have hLc : ContinuousAt L x₀ := by
    rw [hi.compacts_map.continuousAt_iff]
    exact (continuous_prod.continuousAt.comp (continuous_singleton.continuousAt.prodMk hK)).congr
      (hL.mono fun x hx ↦ hx.symm)
  -- `G x` is the image of `L x` under `F` restricted to `S`, which is continuous on `L x₀`.
  refine continuousAt_of_coe_eq_image (F := fun _ (p : S) ↦ Function.uncurry F p.val) hLc
    (fun p hp ↦ ?_) ?_
  · have hp' : p.val ∈ (Compacts.map _ hi.continuous (L x₀) : Set (X × α)) := by
      rw [coe_map]
      exact mem_image_of_mem _ hp
    rw [hL.self_of_nhds] at hp'
    obtain ⟨⟨x, a⟩, hxa⟩ := p
    obtain ⟨rfl, ha⟩ : x = x₀ ∧ a ∈ K x₀ := by simpa using hp'
    exact ContinuousAt.comp (g := S.domRestrict (Function.uncurry F)) (f := Prod.snd)
      ((continuousWithinAt_iff_continuousAt_domRestrict _ hxa).mp (hF a ha)) continuousAt_snd
  filter_upwards [hG, hL] with x hGx hLx
  rw [hGx, ← image_image (Function.uncurry F) Subtype.val, ← coe_map hi.continuous, hLx,
    coe_prod, coe_singleton, singleton_prod, image_image]
  simp only [Function.uncurry_apply_pair]

/-- **The compact subsets of a pseudo-metrizable space form a pseudo-metrizable space** for the
Vietoris topology: for any pseudo-metric inducing the topology of `α`, the Hausdorff uniform
structure induces the Vietoris topology of `Compacts α` and is countably generated. -/
instance pseudoMetrizableSpace {α : Type*} [TopologicalSpace α] [PseudoMetrizableSpace α] :
    PseudoMetrizableSpace (Compacts α) :=
  letI := pseudoMetrizableSpacePseudoMetric α
  have : (uniformity (Compacts α)).IsCountablyGenerated :=
    (uniformity_basis_dist_inv_nat_succ (α := α)).uniformity_compacts.isCountablyGenerated
  UniformSpace.pseudoMetrizableSpace

/-- **First countability of the space of compact sets is local.** If each compact subset of `X`
lies in an open set `U` such that `Compacts U` is first countable, then `Compacts X` is first
countable for the Vietoris topology. By `TopologicalSpace.Compacts.pseudoMetrizableSpace`, this
holds when each compact subset of `X` lies in a pseudo-metrizable open set. -/
theorem firstCountableTopology_of_forall_isCompact {X : Type*} [TopologicalSpace X]
    (h : ∀ K : Set X, IsCompact K →
      ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ FirstCountableTopology (Compacts U)) :
    FirstCountableTopology (Compacts X) := by
  refine .of_forall_exists_isOpenEmbedding fun K ↦ ?_
  obtain ⟨U, hU, hKU, hc⟩ := h K K.isCompact
  -- `K` is the image of a compact subset of `U` under the open embedding
  -- `Compacts U → Compacts X` induced by the inclusion.
  refine ⟨Compacts U, _, hc, _, hU.isOpenEmbedding_subtypeVal.compacts_map, ?_⟩
  rw [range_map hU.isOpenEmbedding_subtypeVal.isInducing]
  simpa using hKU

/-- **The compact subsets of `X × ∀ i, Y i` form a first countable space** for the Vietoris
topology when `X` is pseudo-metrizable, `ι` is finite, and each `Y i` is regular and every
point of `Y i` has a second countable open neighbourhood. The spaces `Y i` need not be
pseudo-metrizable, but each compact subset lies in an open box `X × ∏ i, U i` with every `U i`
pseudo-metrizable, and `firstCountableTopology_of_forall_isCompact` applies. -/
theorem firstCountableTopology_prod_pi {X ι : Type*} {Y : ι → Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [Finite ι] [∀ i, TopologicalSpace (Y i)] [∀ i, RegularSpace (Y i)]
    (h : ∀ i (y : Y i), ∃ V : Set (Y i), IsOpen V ∧ y ∈ V ∧ SecondCountableTopology V) :
    FirstCountableTopology (Compacts (X × ∀ i, Y i)) := by
  refine firstCountableTopology_of_forall_isCompact fun K hK ↦ ?_
  -- The projection of `K` to each factor `Y i` lies in a pseudo-metrizable open set.
  choose U hUo hKU hUm using fun i ↦ (hK.image ((continuous_apply i).comp
    continuous_snd)).isLindelof.exists_isOpen_superset_pseudoMetrizableSpace fun y _ ↦ h i y
  refine ⟨univ ×ˢ univ.pi U, isOpen_univ.prod (isOpen_set_pi finite_univ fun i _ ↦ hUo i),
    fun p hp ↦ ⟨mem_univ _, fun i _ ↦ hKU i ⟨p, hp, rfl⟩⟩, ?_⟩
  -- The box is homeomorphic to the pseudo-metrizable space `X × ∏ i, U i`.
  have := ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ X).prodCongr
    (Homeomorph.Set.univPi U))).isEmbedding.isInducing.pseudoMetrizableSpace
  infer_instance

/-- **A homeomorphism induces a homeomorphism of the spaces of compact sets**, for the Vietoris
topology, by taking images: `TopologicalSpace.Compacts.equiv` as a homeomorphism. -/
def _root_.Homeomorph.compactsCongr {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α ≃ₜ β) : Compacts α ≃ₜ Compacts β where
  toEquiv := Compacts.equiv f
  continuous_toFun := f.continuous.compacts_map
  continuous_invFun := f.symm.continuous.compacts_map

@[simp]
theorem _root_.Homeomorph.compactsCongr_apply {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α ≃ₜ β) (K : Compacts α) :
    f.compactsCongr K = K.map f f.continuous :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.compactsCongr_symm {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α ≃ₜ β) : f.compactsCongr.symm = f.symm.compactsCongr :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.toEquiv_compactsCongr {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α ≃ₜ β) : f.compactsCongr.toEquiv = Compacts.equiv f :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.compactsCongr_refl (α : Type*) [TopologicalSpace α] :
    (Homeomorph.refl α).compactsCongr = Homeomorph.refl _ :=
  Homeomorph.ext Compacts.map_id

@[simp]
theorem _root_.Homeomorph.compactsCongr_trans {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] (f : α ≃ₜ β) (g : β ≃ₜ γ) :
    (f.trans g).compactsCongr = f.compactsCongr.trans g.compactsCongr :=
  Homeomorph.ext fun K ↦ Compacts.map_comp g f g.continuous f.continuous K

end TopologicalSpace.Compacts

end
