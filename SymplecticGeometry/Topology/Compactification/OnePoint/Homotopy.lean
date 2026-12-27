/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Compactification.OnePoint.Collapse
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Homotopies between maps of one-point compactifications

A homotopy `F : I × X → Y` that is a proper map extends, by sending `∞` to `∞` at every time, to
a homotopy relative to `{∞}` between the extensions `OnePoint.map (F (0, ·))` and
`OnePoint.map (F (1, ·))` of its ends (`OnePoint.homotopicRel_of_isProperMap`). For instance, a
homotopy of self-maps of a proper metric space that stays at bounded distance from the identity
is proper, by Tau Ceti's `IsProperMap.of_dist_le`. So is an ambient isotopy of a locally compact
Hausdorff space, which is `Prod.snd` after its total homeomorphism: the extension of its final
homeomorphism to the one-point compactification is homotopic to the identity relative to `{∞}`
(`TauCeti.AmbientIsotopy.homotopicRel_onePointCongr_finalHomeomorph`).

The continuity of the extended homotopy is Tau Ceti's `TauCeti.continuous_onePointCollapse_slice`,
applied to the open embedding `(t, x) ↦ (t, ↑x)` of `I × X` into `I × OnePoint X`: the collapse
of `OnePoint X` along the inclusion `X → OnePoint X` and a map `g : X → Y` is `OnePoint.map g`
(`TauCeti.onePointCollapse_coe`).

## Main results

* `TauCeti.onePointCollapse_coe`: the collapse along the inclusion is the extension by `∞ ↦ ∞`.
* `OnePoint.homotopicRel_of_isProperMap`: a proper homotopy extends to the one-point
  compactifications, as a homotopy relative to `{∞}`.
* `TauCeti.AmbientIsotopy.homotopicRel_onePointCongr_finalHomeomorph`: the extension of the final
  homeomorphism of an ambient isotopy to the one-point compactification is homotopic to the
  identity relative to `{∞}`.
-/

public section

open Set Topology unitInterval

variable {X Y : Type*}

/-- The collapse of `OnePoint X` onto `OnePoint Y` along the inclusion `X → OnePoint X` and a map
`g : X → Y` is the extension `OnePoint.map g` of `g` that sends `∞` to `∞`. -/
theorem TauCeti.onePointCollapse_coe (g : X → Y) :
    TauCeti.onePointCollapse ((↑) : X → OnePoint X) g = OnePoint.map g := by
  funext y
  induction y using OnePoint.rec with
  | infty => exact TauCeti.onePointCollapse_of_notMem_range OnePoint.infty_notMem_range_coe
  | coe x => exact TauCeti.onePointCollapse_apply OnePoint.coe_injective g x

namespace OnePoint

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy `F : I × X → Y` that is a proper map gives a homotopy between the extensions of
its ends to the one-point compactifications, by `∞ ↦ ∞`: if `f` and `g` are `OnePoint.map` of
`F (0, ·)` and of `F (1, ·)`, they are homotopic relative to `{∞}`. -/
theorem homotopicRel_of_isProperMap [T2Space (OnePoint X)] {f g : C(OnePoint X, OnePoint Y)}
    {F : I × X → Y} (hF : IsProperMap F) (hf : ⇑f = OnePoint.map fun x ↦ F (0, x))
    (hg : ⇑g = OnePoint.map fun x ↦ F (1, x)) : f.HomotopicRel g {∞} := by
  have he : IsOpenEmbedding fun q : I × X ↦ (q.1, (q.2 : OnePoint X)) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
  refine ⟨{
    toFun := fun p ↦ TauCeti.onePointCollapse ((↑) : X → OnePoint X) (fun x ↦ F (p.1, x)) p.2
    continuous_toFun :=
      TauCeti.continuous_onePointCollapse_slice (e := fun q : I × X ↦ (q.2 : OnePoint X)) he hF
    map_zero_left := fun y ↦ by simp only [TauCeti.onePointCollapse_coe, hf]
    map_one_left := fun y ↦ by simp only [TauCeti.onePointCollapse_coe, hg]
    prop' := fun t y hy ↦ by
      obtain rfl := hy
      simp [TauCeti.onePointCollapse_coe, hf] }⟩

end OnePoint

open OnePoint in
/-- The extension to `OnePoint Y`, by `∞ ↦ ∞`, of the final homeomorphism of an ambient isotopy
of a locally compact Hausdorff space `Y` is homotopic to the identity relative to `{∞}`. -/
theorem TauCeti.AmbientIsotopy.homotopicRel_onePointCongr_finalHomeomorph [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] (Φ : TauCeti.AmbientIsotopy Y) :
    Φ.finalHomeomorph.onePointCongr.toContinuousMap.HomotopicRel (ContinuousMap.id _) {∞} := by
  -- The isotopy is `Prod.snd` after its total homeomorphism of `I × Y`, so it is proper.
  have hF : IsProperMap (Prod.snd ∘ Φ.totalHomeomorph) :=
    isProperMap_snd_of_compactSpace.comp Φ.totalHomeomorph.isProperMap
  refine (OnePoint.homotopicRel_of_isProperMap hF ?_ ?_).symm
  · funext y
    induction y using OnePoint.rec <;> simp
  · funext y
    induction y using OnePoint.rec <;> simp

end
