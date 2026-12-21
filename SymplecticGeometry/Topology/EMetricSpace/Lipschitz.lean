/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Continuity of families of Lipschitz maps

A companion to Mathlib's `continuousOn_prod_of_continuousOn_lipschitzOnWith'`: for maps `g a`
that are `K`-Lipschitz on `t` for each `a ∈ s`, and continuous in `a` on `s` at each point of
`t`, the map `(a, b) ↦ (g a b, b)` is continuous on `s ×ˢ t`.

The continuity of right inverses of a family of maps that are antilipschitz with one constant is
Tau Ceti's `TauCeti.continuousOn_rightInvOn_family_of_antilipschitzWith`.
-/

public section

open Set

open scoped NNReal

variable {α β γ : Type*} [TopologicalSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]

/-- If `g a` is `K`-Lipschitz on `t` for every `a ∈ s`, and `a ↦ g a b` is continuous on `s` for
every `b ∈ t`, then `(a, b) ↦ (g a b, b)` is continuous on `s ×ˢ t`. -/
theorem continuousOn_prodMk_of_continuousOn_lipschitzOnWith' {s : Set α} {t : Set β}
    {g : α → β → γ} {K : ℝ≥0} (ha : ∀ a ∈ s, LipschitzOnWith K (g a) t)
    (hb : ∀ b ∈ t, ContinuousOn (fun a ↦ g a b) s) :
    ContinuousOn (fun x : α × β ↦ (g x.1 x.2, x.2)) (s ×ˢ t) :=
  (continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : α × β ↦ g x.1 x.2) K ha
    hb).prodMk continuousOn_snd

end
