/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module


public import Mathlib.Topology.Maps.Basic
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.Constructions
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Open maps: criteria, and lifting convergent sequences

Let `f : X → Y` be an open map that is continuous at a point `c` with a countable neighbourhood
base. A sequence `x` in `Y` tends to `f c` exactly when, for large `ν`, it is the image under `f` of
a sequence that tends to `c` (`IsOpenMap.tendsto_nhds_iff_exists_lift`).

The fibres of an open map vary lower hemicontinuously with the point of `Y`
(`isOpenMap_iff_lowerHemicontinuous`), and lower hemicontinuity of the fibres at `f c` lets a
sequence that tends to `f c` be followed by points of its fibres that tend to `c`
(`LowerHemicontinuousAt.exists_seq_tendsto`). The converse is continuity of `f` at `c`.

A map `f : X → Y` is open when it induces the topology of `X` together with a second map
`g : X → Z`, and `f` sends the preimage under `g` of each neighbourhood of `g x` to a neighbourhood
of `f x` (`IsOpenMap.of_isInducing_prodMk`). One way to meet the last condition is to lift the
points of `Y` near `f x` to points of `X` whose image under `g` is near `g x`
(`IsOpenMap.of_isInducing_prodMk_of_exists_lift`). There the lifting is given by a map
`p : Z → W` and a continuous map `q : Y → W`: `p` sends neighbourhoods of `g x`, cut down to a set
`T`, to neighbourhoods of `q (f x)`, and every `y : Y` and `z ∈ T` with `p z = q y` are the images
of one point of `X`.

Let the topology of `Y` be finer than the final topology of a family of maps `f i : X i → Y`. If
any two points of the `X i` with the same image come from one point by maps that are defined,
continuous and open on open sets, and compatible with the `f i`, then every `f i` is open
(`IsOpenMap.of_le_iSup_coinduced_of_exists_restrict`). This is the argument shared by
`SymplecticGeometry.Floer.isOpenMap_forgetMarks` and
`SymplecticGeometry.Floer.thickenedModuli.isOpenMap_forgetMarks`.

On a set `D` of a sigma type `Σ i, σ i`, a map is open as soon as its restriction to the part of
`D` in each `σ i` is open (`Set.isOpenMap_domRestrict_sigma`). Mathlib's
`isOpenMap_sigma` is the case where `D` is the whole sigma type.
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [tY : TopologicalSpace Y]

/-- **Sequential lifting along an open map.** Let `f` be an open map that is continuous at `c`,
where `c` has a countable neighbourhood base. A sequence `x` tends to `f c` exactly when there is
a sequence `d` that tends to `c` with `f (d ν) = x ν` for large `ν`. -/
theorem IsOpenMap.tendsto_nhds_iff_exists_lift {f : X → Y} (hf : IsOpenMap f) {c : X}
    (hc : ContinuousAt f c) [(𝓝 c).IsCountablyGenerated] {x : ℕ → Y} :
    Tendsto x atTop (𝓝 (f c)) ↔
      ∃ d : ℕ → X, (∀ᶠ ν in atTop, f (d ν) = x ν) ∧ Tendsto d atTop (𝓝 c) :=
  ⟨fun hx ↦ LowerHemicontinuousAt.exists_seq_tendsto
      (isOpenMap_iff_lowerHemicontinuous.1 hf (f c)) hx rfl,
    fun ⟨_, hdx, hdc⟩ ↦ (hc.tendsto.comp hdc).congr' hdx⟩

/-- **A criterion for open maps.** Let `f : X → Y` and `g : X → Z` be such that
`x ↦ (f x, g x)` is inducing. If, for every `x`, the image under `f` of the preimage under `g` of
each neighbourhood of `g x` is a neighbourhood of `f x`, then `f` is an open map. -/
theorem IsOpenMap.of_isInducing_prodMk {Z : Type*} [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hfg : IsInducing fun x ↦ (f x, g x))
    (h : ∀ x, ∀ s ∈ 𝓝 (g x), f '' (g ⁻¹' s) ∈ 𝓝 (f x)) : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x ↦ le_map fun U hU ↦ ?_
  rw [hfg.nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  obtain ⟨V, hV, S, hS, hVS⟩ := mem_nhds_prod_iff.1 ht
  refine mem_of_superset (inter_mem hV (h x S hS)) ?_
  rintro y ⟨hyV, x', hx', rfl⟩
  exact ⟨x', htU (hVS ⟨hyV, hx'⟩), rfl⟩

/-- **A criterion for open maps by lifting.** Let `f : X → Y` and `g : X → Z` be such that
`x ↦ (f x, g x)` is inducing, and let `p : Z → W` and a continuous `q : Y → W` be such that, for
every `x`, `p` sends each neighbourhood of `g x`, intersected with `T`, to a neighbourhood of
`q (f x)`. If for every `y : Y` and every `z ∈ T` with `p z = q y` there is `x` with `f x = y`
and `g x = z`, then `f` is an open map. -/
theorem IsOpenMap.of_isInducing_prodMk_of_exists_lift {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {f : X → Y} {g : X → Z} {p : Z → W} {q : Y → W} {T : Set Z}
    (hfg : IsInducing fun x ↦ (f x, g x)) (hq : Continuous q)
    (hp : ∀ x, ∀ s ∈ 𝓝 (g x), p '' (s ∩ T) ∈ 𝓝 (q (f x)))
    (hlift : ∀ y, ∀ z ∈ T, p z = q y → ∃ x, f x = y ∧ g x = z) : IsOpenMap f :=
  .of_isInducing_prodMk hfg fun x s hs ↦ mem_of_superset (hq.continuousAt (hp x s hs))
    fun y ⟨z, ⟨hzs, hzT⟩, hzy⟩ ↦ by
      obtain ⟨x', rfl, rfl⟩ := hlift y z hzT hzy
      exact ⟨x', hzs, rfl⟩

/-- **Open maps into a final topology, by common refinements.** Let the topology of `Y` be finer
than the final topology of maps `f i : X i → Y`, so that `U` is open as soon as every `f i ⁻¹' U`
is open. Let there be maps `ρ i k e : S i k e → X i` on open sets `S i k e ⊆ X k`, indexed by
`e : E i k`, that are continuous and open, with `f i (ρ i k e x) = f k x`. If any two points
`c : X i` and `c' : X j` with `f i c = f j c'` are the images `ρ i k e d` and `ρ j k e' d` of one
point `d : X k`, then every `f i` is an open map. -/
theorem IsOpenMap.of_le_iSup_coinduced_of_exists_restrict {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {E : ι → ι → Type*} {f : ∀ i, X i → Y}
    {S : ∀ i k, E i k → Set (X k)} {ρ : ∀ i k (e : E i k), S i k e → X i}
    (hY : tY ≤ ⨆ i, TopologicalSpace.coinduced (f i) inferInstance)
    (hS : ∀ i k e, IsOpen (S i k e)) (hρ : ∀ i k e, Continuous (ρ i k e))
    (hρ' : ∀ i k e, IsOpenMap (ρ i k e)) (hfρ : ∀ i k e x, f i (ρ i k e x) = f k x)
    (hmerge : ∀ i j (c : X i) (c' : X j), f i c = f j c' →
      ∃ (k : ι) (e : E i k) (e' : E j k) (d : X k) (hd : d ∈ S i k e) (hd' : d ∈ S j k e'),
        ρ i k e ⟨d, hd⟩ = c ∧ ρ j k e' ⟨d, hd'⟩ = c')
    (i : ι) : IsOpenMap (f i) := by
  intro U hU
  refine hY _ (isOpen_iSup_iff.2 fun j ↦ isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 ?_))
  rintro c' ⟨c, hcU, hcc'⟩
  obtain ⟨k, e, e', d, hd, hd', hdc, hdc'⟩ := hmerge i j c c' hcc'
  -- The points of `S i k e` that `ρ i k e` sends into `U` form an open set of `X k` around `d`.
  have hT : IsOpen (Subtype.val '' (ρ i k e ⁻¹' U)) :=
    (hS i k e).isOpenMap_subtypeVal _ ((hρ i k e).isOpen_preimage U hU)
  have hdT : (⟨d, hd'⟩ : S j k e') ∈ Subtype.val ⁻¹' (Subtype.val '' (ρ i k e ⁻¹' U)) :=
    ⟨⟨d, hd⟩, by rwa [Set.mem_preimage, hdc], rfl⟩
  have h := (hρ' j k e').image_mem_nhds ((hT.preimage continuous_subtypeVal).mem_nhds hdT)
  rw [hdc'] at h
  refine mem_of_superset h ?_
  rintro _ ⟨d', ⟨d'', hd''U, hd''⟩, rfl⟩
  exact ⟨_, hd''U, by rw [hfρ, hfρ, hd'']⟩

/-- **Open maps on a set of a sigma type, component by component.** Let `D` be a set of
`Σ i, σ i`. If, for each `i`, the map `z ↦ f ⟨i, z⟩` restricted to the points `z` with
`⟨i, z⟩ ∈ D` is open, then `f` restricted to `D` is open. -/
theorem Set.isOpenMap_domRestrict_sigma {ι : Type*} {σ : ι → Type*}
    [∀ i, TopologicalSpace (σ i)] {D : Set (Σ i, σ i)} {f : (Σ i, σ i) → Y}
    (hf : ∀ i, IsOpenMap ((Sigma.mk i ⁻¹' D).domRestrict fun z ↦ f ⟨i, z⟩)) :
    IsOpenMap (D.domRestrict f) := by
  intro W hW
  -- The image of `W` is the union of the images of its slices, each open in its slice.
  have hW' : D.domRestrict f '' W = ⋃ i, (Sigma.mk i ⁻¹' D).domRestrict (fun z ↦ f ⟨i, z⟩) ''
      ((fun z : Sigma.mk i ⁻¹' D ↦ (⟨⟨i, z⟩, z.property⟩ : D)) ⁻¹' W) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.domRestrict_apply]
    constructor
    · rintro ⟨⟨⟨i, z⟩, hz⟩, hzW, rfl⟩
      exact ⟨i, ⟨z, hz⟩, hzW, rfl⟩
    · rintro ⟨i, ⟨z, hz⟩, hzW, rfl⟩
      exact ⟨_, hzW, rfl⟩
  rw [hW']
  exact isOpen_iUnion fun i ↦ hf i _
    (hW.preimage ((continuous_sigmaMk.comp continuous_subtypeVal).subtype_mk _))

end
