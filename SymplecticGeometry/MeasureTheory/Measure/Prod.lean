/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Instances for the product volume

Instance search does not unfold the volume of `α × β` to `volume.prod volume`, so the instances
that Mathlib proves for `Measure.prod μ ν` do not apply to it. This file states some of them for
the volume. Mathlib registers such instances for the volume of `NumberField.mixedSpace` in the
same way.

* If points are null for the volume of one factor, they are null for the volume of the product
  (`MeasureTheory.Measure.prod.instNullSingletonClass_volume_fst` and
  `MeasureTheory.Measure.prod.instNullSingletonClass_volume_snd`), from
  `MeasureTheory.Measure.prod.instNullSingletonClass_fst` and its `snd` version.
* If the volumes of two groups are Haar measures, so is the volume of their product
  (`MeasureTheory.Measure.prod.instIsHaarMeasure_volume`, and the additive
  `MeasureTheory.Measure.prod.instIsAddHaarMeasure_volume`), from
  `MeasureTheory.Measure.prod.instIsHaarMeasure`.

So instance search finds, for instance, `NullSingletonClass (volume : Measure (ℝ × ℝ))` and
`IsAddHaarMeasure (volume : Measure (ℝ × ℝ))`.
-/

public section

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasureSpace α] [MeasureSpace β]

/-- If points are null for the volume of `α`, they are null for the volume of `α × β`. -/
instance prod.instNullSingletonClass_volume_fst [NullSingletonClass (volume : Measure α)] :
    NullSingletonClass (volume : Measure (α × β)) :=
  prod.instNullSingletonClass_fst

/-- If points are null for the volume of `β`, they are null for the volume of `α × β`. -/
instance prod.instNullSingletonClass_volume_snd [NullSingletonClass (volume : Measure β)] :
    NullSingletonClass (volume : Measure (α × β)) :=
  prod.instNullSingletonClass_snd

/-- If the volumes of the groups `G` and `H` are Haar measures, so is the volume of `G × H`. -/
@[to_additive /-- If the volumes of the additive groups `G` and `H` are additive Haar measures,
so is the volume of `G × H`. -/]
instance prod.instIsHaarMeasure_volume {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasureSpace G] [Group H] [TopologicalSpace H] [MeasureSpace H]
    [IsHaarMeasure (volume : Measure G)] [IsHaarMeasure (volume : Measure H)]
    [SFinite (volume : Measure H)] [MeasurableMul G] [MeasurableMul H] :
    IsHaarMeasure (volume : Measure (G × H)) :=
  prod.instIsHaarMeasure volume volume

end MeasureTheory.Measure

end
