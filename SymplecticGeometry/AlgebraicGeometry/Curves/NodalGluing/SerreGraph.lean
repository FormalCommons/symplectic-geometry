/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# The Serre graph of flag-pair data

Basic API for Tau Ceti's Serre graph `TauCeti.NodalGluing.serreGraph d` of flag-pair data `d`
that Tau Ceti's file `TauCeti/AlgebraicGeometry/Curves/NodalGluing/SerreGraph.lean` does not
have yet: the target of a half-edge (`TauCeti.NodalGluing.serreGraph_tgt`), beside Tau Ceti's
`TauCeti.NodalGluing.serreGraph_src`, and the decidability of equality of half-edges when it is
decidable for nodes.
-/

public section

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-- The half-edge `p` of the Serre graph ends at the component that carries the other side of its
node. -/
@[simp]
theorem serreGraph_tgt (p : Flag × Bool) : (serreGraph d).tgt p = (flagPoint d (p.1, !p.2)).1 :=
  (rfl)

/-- Equality of the half-edges of the Serre graph is decidable when equality of nodes is. -/
instance [DecidableEq Flag] : DecidableEq (serreGraph d).E :=
  inferInstanceAs (DecidableEq (Flag × Bool))

end TauCeti.NodalGluing

end
