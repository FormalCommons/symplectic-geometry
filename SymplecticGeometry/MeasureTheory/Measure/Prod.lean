/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Points are null for the product volume

If points are null for the volume of one factor, they are null for the volume of the product
(`MeasureTheory.Measure.prod.instNullSingletonClass_volume_fst` and
`MeasureTheory.Measure.prod.instNullSingletonClass_volume_snd`). Mathlib proves this for
`Measure.prod μ ν` (`MeasureTheory.Measure.prod.instNullSingletonClass_fst`), but instance search
does not unfold the volume of `α × β` to `volume.prod volume`, so without these instances it does
not find, for instance, `NullSingletonClass (volume : Measure (ℝ × ℝ))`. Mathlib registers such
an instance for the volume of `NumberField.mixedSpace` in the same way.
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

end MeasureTheory.Measure

end
