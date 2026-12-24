/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# Differences on the fibres of an associated bundle

This file completes Tau Ceti's `TauCeti.AssociatedBundle.mk_add`,
`TauCeti.AssociatedBundle.mk_zero`, `TauCeti.AssociatedBundle.mk_neg`: in a fixed frame `p`, the
class map `v ↦ [p, v]` sends differences in the model fibre to those in the fibre.

## Main results

* `TauCeti.AssociatedBundle.mk_sub`: `[p, v - w] = [p, v] - [p, w]`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (associated bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

section Additive

variable {B G F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [DistribMulAction G F] [ContinuousSMul G F]

/-- Classes in a fixed principal frame respect subtraction. -/
@[simp]
theorem mk_sub {b : B} (p : P b) (v w : F) : mk G p (v - w) = mk G p v - mk G p w :=
  (AddMonoidHom.mk' (mk G p) (mk_add p)).map_sub v w

end Additive

end TauCeti.AssociatedBundle

end
