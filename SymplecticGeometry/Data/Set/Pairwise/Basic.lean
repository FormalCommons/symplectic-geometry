/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Images of pairwise disjoint families

Supplements to `Mathlib/Data/Set/Pairwise/Basic.lean`.

## Main results

* `Set.PairwiseDisjoint.image_of_subset_of_injective`: if the sets `B i`, `i ∈ s`, are pairwise
  disjoint and `A i ⊆ B i` for `i ∈ s`, then the images `g '' A i` under an injective map `g` are
  pairwise disjoint.
-/

public section

open Function

namespace Set

variable {ι α β : Type*} {s : Set ι} {A B : ι → Set α} {g : α → β}

/-- If the sets `B i`, `i ∈ s`, are pairwise disjoint and `A i ⊆ B i` for every `i ∈ s`, then the
images `g '' A i`, `i ∈ s`, under an injective map `g` are pairwise disjoint. -/
theorem PairwiseDisjoint.image_of_subset_of_injective (hB : s.PairwiseDisjoint B)
    (hAB : ∀ i ∈ s, A i ⊆ B i) (hg : Injective g) : s.PairwiseDisjoint fun i => g '' A i :=
  fun _ hi _ hj hij =>
    (disjoint_image_iff hg).2 <| hB.mono_on (fun i hi => hAB i hi) hi hj hij

end Set

end
