/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Inversion near a nonzero point, asymptotically

In a normed field, inversion is bi-Lipschitz near a nonzero point `W`. In asymptotic form: if
`p` tends to `W⁻¹` and `M` tends to `W`, then the differences `p⁻¹ - M` and `p - M⁻¹` of the
two families and of their inverses are of the same order, since
`p⁻¹ - M = (p - M⁻¹) * -(M / p)` and `-(M / p)` tends to `-(W / W⁻¹) ≠ 0`.

## Main results

* `Asymptotics.isTheta_inv_sub_sub_inv`: `(fun ν ↦ (p ν)⁻¹ - M ν) =Θ[l] fun ν ↦ p ν - (M ν)⁻¹`.
-/

public section

open Filter Topology

namespace Asymptotics

/-- **Inversion near a nonzero point preserves the order of differences.** If `W ≠ 0`, `p` tends
to `W⁻¹` and `M` tends to `W` along `l`, then `p⁻¹ - M` and `p - M⁻¹` are of the same order
along `l`. -/
theorem isTheta_inv_sub_sub_inv {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α} {p M : α → 𝕜}
    {W : 𝕜} (hW : W ≠ 0) (hp : Tendsto p l (𝓝 W⁻¹)) (hM : Tendsto M l (𝓝 W)) :
    (fun ν ↦ (p ν)⁻¹ - M ν) =Θ[l] fun ν ↦ p ν - (M ν)⁻¹ := by
  have hk : (fun ν ↦ -(M ν / p ν)) =Θ[l] fun _ ↦ (1 : 𝕜) :=
    (isTheta_of_div_tendsto_nhds_ne_zero (f := fun _ ↦ (1 : 𝕜))
      (by simpa using (hM.div hp (inv_ne_zero hW)).neg)
      (neg_ne_zero.2 (div_ne_zero hW (inv_ne_zero hW)))).symm
  have heq : (fun ν ↦ (p ν)⁻¹ - M ν) =ᶠ[l] fun ν ↦ (p ν - (M ν)⁻¹) * -(M ν / p ν) := by
    filter_upwards [hp.eventually_ne (inv_ne_zero hW), hM.eventually_ne hW] with ν hpν hMν
    field_simp
    ring
  simpa using heq.trans_isTheta ((isTheta_refl (fun ν ↦ p ν - (M ν)⁻¹) l).mul hk)

end Asymptotics

end
