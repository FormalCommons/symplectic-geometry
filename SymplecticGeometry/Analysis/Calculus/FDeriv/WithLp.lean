/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiability of `WithLp.toLp`, `WithLp.ofLp`, `WithLp.fst` and `WithLp.snd`

The maps `WithLp.toLp p : (Π i, E i) → PiLp p E` and `WithLp.ofLp : PiLp p E → Π i, E i` are
continuous linear equivalences, hence differentiable, and so are their counterparts
`WithLp.toLp p : E × F → WithLp p (E × F)` and `WithLp.ofLp : WithLp p (E × F) → E × F`. This
file records this in the four forms `Differentiable`, `DifferentiableAt`, `DifferentiableOn` and
`DifferentiableWithinAt`, tagged `@[fun_prop]`. It does the same for the projections
`WithLp.fst : WithLp p (E × F) → E` and `WithLp.snd : WithLp p (E × F) → F`, the underlying
maps of the continuous linear maps `WithLp.fstL` and `WithLp.sndL`.

Together with Mathlib's `@[fun_prop]` rules for maps into and out of a product
(`differentiableAt_pi''`, `differentiableAt_apply` and their variants), they let `fun_prop`
prove that `fun x ↦ WithLp.toLp p (fun i ↦ F x i)` is differentiable from the differentiability
of each component `fun x ↦ F x i`, and that `fun x ↦ f x i` is differentiable for a
differentiable `f : H → PiLp p E`. The rules for `WithLp.fst` and `WithLp.snd` let it prove
that `fun x ↦ (f x).fst` and `fun x ↦ (f x).snd` are differentiable for a differentiable
`f : H → WithLp p (E × F)`.

The rules for `toLp` and `ofLp` are the `Differentiable` counterparts of Mathlib's
`PiLp.contDiff_toLp`, `PiLp.contDiff_ofLp`, `WithLp.contDiff_toLp` and `WithLp.contDiff_ofLp`
(`Mathlib/Analysis/Calculus/ContDiff/WithLp.lean`).
-/

public section

open WithLp

namespace PiLp

variable {𝕜 ι : Type*} {E : ι → Type*}
variable [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [Finite ι] {p : ENNReal} [Fact (1 ≤ p)]

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable. -/
@[fun_prop]
theorem differentiable_toLp : Differentiable 𝕜 (toLp p : (Π i, E i) → PiLp p E) := by
  have := Fintype.ofFinite ι
  exact (continuousLinearEquiv p 𝕜 E).symm.differentiable

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable at every point. -/
@[fun_prop]
theorem differentiableAt_toLp {f : Π i, E i} :
    DifferentiableAt 𝕜 (toLp p : (Π i, E i) → PiLp p E) f :=
  Differentiable.differentiableAt differentiable_toLp

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable on every set. -/
@[fun_prop]
theorem differentiableOn_toLp {s : Set (Π i, E i)} :
    DifferentiableOn 𝕜 (toLp p : (Π i, E i) → PiLp p E) s :=
  Differentiable.differentiableOn differentiable_toLp

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable within every set at
every point. -/
@[fun_prop]
theorem differentiableWithinAt_toLp {s : Set (Π i, E i)} {f : Π i, E i} :
    DifferentiableWithinAt 𝕜 (toLp p : (Π i, E i) → PiLp p E) s f :=
  DifferentiableAt.differentiableWithinAt differentiableAt_toLp

/-- The map `WithLp.ofLp` from `PiLp p E` to `Π i, E i` is differentiable. -/
@[fun_prop]
theorem differentiable_ofLp : Differentiable 𝕜 (ofLp : PiLp p E → Π i, E i) := by
  have := Fintype.ofFinite ι
  exact (continuousLinearEquiv p 𝕜 E).differentiable

/-- The map `WithLp.ofLp` from `PiLp p E` to `Π i, E i` is differentiable at every point. -/
@[fun_prop]
theorem differentiableAt_ofLp {f : PiLp p E} :
    DifferentiableAt 𝕜 (ofLp : PiLp p E → Π i, E i) f :=
  Differentiable.differentiableAt differentiable_ofLp

/-- The map `WithLp.ofLp` from `PiLp p E` to `Π i, E i` is differentiable on every set. -/
@[fun_prop]
theorem differentiableOn_ofLp {s : Set (PiLp p E)} :
    DifferentiableOn 𝕜 (ofLp : PiLp p E → Π i, E i) s :=
  Differentiable.differentiableOn differentiable_ofLp

/-- The map `WithLp.ofLp` from `PiLp p E` to `Π i, E i` is differentiable within every set at
every point. -/
@[fun_prop]
theorem differentiableWithinAt_ofLp {s : Set (PiLp p E)} {f : PiLp p E} :
    DifferentiableWithinAt 𝕜 (ofLp : PiLp p E → Π i, E i) s f :=
  DifferentiableAt.differentiableWithinAt differentiableAt_ofLp

end PiLp

namespace WithLp

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {p : ENNReal}

section ToLp

variable [Fact (1 ≤ p)]

/-- The map `WithLp.toLp p` from `E × F` to `WithLp p (E × F)` is differentiable. -/
@[fun_prop]
theorem differentiable_toLp : Differentiable 𝕜 (toLp p : E × F → WithLp p (E × F)) :=
  (prodContinuousLinearEquiv p 𝕜 E F).symm.differentiable

/-- The map `WithLp.toLp p` from `E × F` to `WithLp p (E × F)` is differentiable at every
point. -/
@[fun_prop]
theorem differentiableAt_toLp {x : E × F} :
    DifferentiableAt 𝕜 (toLp p : E × F → WithLp p (E × F)) x :=
  differentiable_toLp.differentiableAt

/-- The map `WithLp.toLp p` from `E × F` to `WithLp p (E × F)` is differentiable on every
set. -/
@[fun_prop]
theorem differentiableOn_toLp {s : Set (E × F)} :
    DifferentiableOn 𝕜 (toLp p : E × F → WithLp p (E × F)) s :=
  differentiable_toLp.differentiableOn

/-- The map `WithLp.toLp p` from `E × F` to `WithLp p (E × F)` is differentiable within every
set at every point. -/
@[fun_prop]
theorem differentiableWithinAt_toLp {s : Set (E × F)} {x : E × F} :
    DifferentiableWithinAt 𝕜 (toLp p : E × F → WithLp p (E × F)) s x :=
  differentiableAt_toLp.differentiableWithinAt

/-- The map `WithLp.ofLp` from `WithLp p (E × F)` to `E × F` is differentiable. -/
@[fun_prop]
theorem differentiable_ofLp : Differentiable 𝕜 (ofLp : WithLp p (E × F) → E × F) :=
  (prodContinuousLinearEquiv p 𝕜 E F).differentiable

/-- The map `WithLp.ofLp` from `WithLp p (E × F)` to `E × F` is differentiable at every
point. -/
@[fun_prop]
theorem differentiableAt_ofLp {x : WithLp p (E × F)} :
    DifferentiableAt 𝕜 (ofLp : WithLp p (E × F) → E × F) x :=
  differentiable_ofLp.differentiableAt

/-- The map `WithLp.ofLp` from `WithLp p (E × F)` to `E × F` is differentiable on every
set. -/
@[fun_prop]
theorem differentiableOn_ofLp {s : Set (WithLp p (E × F))} :
    DifferentiableOn 𝕜 (ofLp : WithLp p (E × F) → E × F) s :=
  differentiable_ofLp.differentiableOn

/-- The map `WithLp.ofLp` from `WithLp p (E × F)` to `E × F` is differentiable within every
set at every point. -/
@[fun_prop]
theorem differentiableWithinAt_ofLp {s : Set (WithLp p (E × F))} {x : WithLp p (E × F)} :
    DifferentiableWithinAt 𝕜 (ofLp : WithLp p (E × F) → E × F) s x :=
  differentiableAt_ofLp.differentiableWithinAt

end ToLp

/-- The first projection `WithLp.fst` from `WithLp p (E × F)` to `E` is differentiable. -/
@[fun_prop]
protected theorem differentiable_fst :
    Differentiable 𝕜 (WithLp.fst : WithLp p (E × F) → E) := by
  rw [← show ⇑(fstL p 𝕜 E F) = WithLp.fst from funext (fstL_apply p 𝕜 E F)]
  exact (fstL p 𝕜 E F).differentiable

/-- The first projection `WithLp.fst` from `WithLp p (E × F)` to `E` is differentiable at every
point. -/
@[fun_prop]
protected theorem differentiableAt_fst {x : WithLp p (E × F)} :
    DifferentiableAt 𝕜 (WithLp.fst : WithLp p (E × F) → E) x :=
  WithLp.differentiable_fst.differentiableAt

/-- The first projection `WithLp.fst` from `WithLp p (E × F)` to `E` is differentiable on every
set. -/
@[fun_prop]
protected theorem differentiableOn_fst {s : Set (WithLp p (E × F))} :
    DifferentiableOn 𝕜 (WithLp.fst : WithLp p (E × F) → E) s :=
  WithLp.differentiable_fst.differentiableOn

/-- The first projection `WithLp.fst` from `WithLp p (E × F)` to `E` is differentiable within
every set at every point. -/
@[fun_prop]
protected theorem differentiableWithinAt_fst {s : Set (WithLp p (E × F))}
    {x : WithLp p (E × F)} :
    DifferentiableWithinAt 𝕜 (WithLp.fst : WithLp p (E × F) → E) s x :=
  WithLp.differentiableAt_fst.differentiableWithinAt

/-- The second projection `WithLp.snd` from `WithLp p (E × F)` to `F` is differentiable. -/
@[fun_prop]
protected theorem differentiable_snd :
    Differentiable 𝕜 (WithLp.snd : WithLp p (E × F) → F) := by
  rw [← show ⇑(sndL p 𝕜 E F) = WithLp.snd from funext (sndL_apply p 𝕜 E F)]
  exact (sndL p 𝕜 E F).differentiable

/-- The second projection `WithLp.snd` from `WithLp p (E × F)` to `F` is differentiable at every
point. -/
@[fun_prop]
protected theorem differentiableAt_snd {x : WithLp p (E × F)} :
    DifferentiableAt 𝕜 (WithLp.snd : WithLp p (E × F) → F) x :=
  WithLp.differentiable_snd.differentiableAt

/-- The second projection `WithLp.snd` from `WithLp p (E × F)` to `F` is differentiable on every
set. -/
@[fun_prop]
protected theorem differentiableOn_snd {s : Set (WithLp p (E × F))} :
    DifferentiableOn 𝕜 (WithLp.snd : WithLp p (E × F) → F) s :=
  WithLp.differentiable_snd.differentiableOn

/-- The second projection `WithLp.snd` from `WithLp p (E × F)` to `F` is differentiable within
every set at every point. -/
@[fun_prop]
protected theorem differentiableWithinAt_snd {s : Set (WithLp p (E × F))}
    {x : WithLp p (E × F)} :
    DifferentiableWithinAt 𝕜 (WithLp.snd : WithLp p (E × F) → F) s x :=
  WithLp.differentiableAt_snd.differentiableWithinAt

end WithLp

end
