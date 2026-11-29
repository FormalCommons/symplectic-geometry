/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.Quotient
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# The power maps of the torus `Circle × Circle` are coverings

For `n ≠ 0`, the power map `w ↦ w ^ n` of the commutative group `Circle × Circle` is a quotient
covering map for its kernel (`Circle.isQuotientCoveringMap_prod_npow`). It is a continuous
homomorphism of a compact group onto a Hausdorff one, hence a quotient map, and its kernel is
finite (Tau Ceti's `Circle.finite_setOf_pow_eq_one` on each factor), hence discrete, so Mathlib's
`Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom` applies. The proof
follows that of Mathlib's `Circle.isQuotientCoveringMap_zpow`. For `n = 2` the kernel is the
Klein four-group `{±1} × {±1}`.
-/

public section

namespace Circle

/-- The power map `w ↦ w ^ n` of the torus `Circle × Circle`, for `n ≠ 0`, is a quotient covering
map for its kernel. -/
theorem isQuotientCoveringMap_prod_npow (n : ℕ) [NeZero n] :
    IsQuotientCoveringMap (· ^ n : Circle × Circle → _)
      (powMonoidHom (α := Circle × Circle) n).ker := by
  refine Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := powMonoidHom (α := Circle × Circle) n) ?_ (Set.Finite.isDiscrete ?_)
  · refine .of_surjective_continuous (fun w ↦ ?_) (continuous_pow n)
    obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow n).surjective w.1
    obtain ⟨b, hb⟩ := (Circle.isQuotientCoveringMap_npow n).surjective w.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  · have h := finite_setOf_pow_eq_one (NeZero.ne n)
    refine (h.prod h).subset fun w hw ↦ ?_
    have : w ^ n = 1 := by simpa using hw
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end Circle

end
