/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# The logit clamped to an interval, as a reparametrization of `[0, 1]`

For heights `a < b`, `Real.exists_reparam_eq_clamp_log_div_one_sub` gives a continuous self-map
`ρ` of `[0, 1]` fixing `0` and `1` such that `a + ρ r (b - a)` is the logit `log (r / (1 - r))`
clamped to `[a, b]` at every `r ∈ (0, 1)`. Such a map reparametrizes the time of a homotopy whose
map at the time `r` is read off at the clamped logit of `r`, as for a cylinder clamped to the
heights `[a, b]` and read on `[0, 1]` through the sigmoid.

The map clamps `r` to `[sigmoid a, sigmoid b]` by `Set.projIcc`, applies the logit, which is
continuous and increasing on `(0, 1)` (Tau Ceti's `Real.continuousOn_log_div_one_sub` and
`Real.strictMonoOn_log_div_one_sub`), and moves `[a, b]` affinely onto `[0, 1]`. This follows Tau
Ceti's `logitClamp` and its lemmas `continuous_logitClamp`, `logitClamp_zero`, `logitClamp_one`
and `add_mul_logitClamp` in `TauCeti/Geometry/Symplectic/Floer/Cap/EndArea.lean`, which are
private there.
-/

public section

open scoped unitInterval

namespace Real

/-- **The logit clamped to `[a, b]`, as a reparametrization of `[0, 1]`.** For `a < b`, there is a
continuous self-map `ρ` of `[0, 1]` fixing `0` and `1` such that, at every `r ∈ (0, 1)`, the
height `a + ρ r (b - a)` is the logit `log (r / (1 - r))` clamped to `[a, b]`. It is the logit of
`r` clamped to `[sigmoid a, sigmoid b]`, moved affinely from `[a, b]` to `[0, 1]`. -/
theorem exists_reparam_eq_clamp_log_div_one_sub {a b : ℝ} (hab : a < b) :
    ∃ (ρ : I → I) (_ : Continuous ρ) (_ : ρ 0 = 0) (_ : ρ 1 = 1), ∀ r : I,
      (r : ℝ) ∈ Set.Ioo 0 1 → a + ρ r * (b - a) = max (min (log (r / (1 - r))) b) a := by
  set α := sigmoid a
  set β := sigmoid b
  set L : ℝ → ℝ := fun u ↦ log (u / (1 - u))
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sigmoid_pos a, sigmoid_lt_one a⟩
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sigmoid_pos b, sigmoid_lt_one b⟩
  have hαβ : α ≤ β := sigmoid_le hab.le
  have hLα : L α = a := log_sigmoid_div_one_sub a
  have hLβ : L β = b := log_sigmoid_div_one_sub b
  have hmono : MonotoneOn L (Set.Ioo 0 1) := strictMonoOn_log_div_one_sub.monotoneOn
  -- `f r` is `r` clamped to `[α, β]`.
  set f : I → ℝ := fun r ↦ Set.projIcc α β hαβ r
  have hfmem (r : I) : f r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hα.1.trans_le (Set.projIcc α β hαβ r).property.1,
      (Set.projIcc α β hαβ r).property.2.trans_lt hβ.2⟩
  have hLf (r : I) : a ≤ L (f r) ∧ L (f r) ≤ b :=
    ⟨hLα ▸ hmono hα (hfmem r) (Set.projIcc α β hαβ r).property.1,
      hLβ ▸ hmono (hfmem r) hβ (Set.projIcc α β hαβ r).property.2⟩
  have hba : 0 < b - a := sub_pos.2 hab
  let ρ : I → I := fun r ↦ ⟨(L (f r) - a) / (b - a),
    div_nonneg (sub_nonneg.2 (hLf r).1) hba.le, (div_le_one hba).2 (by linarith [(hLf r).2])⟩
  have hρ : Continuous ρ :=
    (((continuousOn_log_div_one_sub.comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_subtypeVal)) hfmem).sub
      continuous_const).div_const _).subtype_mk _
  have hf₀ : f 0 = α := by simp [f, Set.projIcc_of_le_left _ hα.1.le]
  have hf₁ : f 1 = β := by simp [f, Set.projIcc_of_right_le _ hβ.2.le]
  refine ⟨ρ, hρ, Subtype.ext (by simp [ρ, hf₀, hLα]), Subtype.ext (by simp [ρ, hf₁, hLβ, hba.ne']),
    fun r hr ↦ ?_⟩
  have hmin : min β (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hβ.1 hr.1, (min_le_left _ _).trans_lt hβ.2⟩
  have hLfr : L (f r) = max (min (L r) b) a := by
    rw [show f r = max α (min β r) from Set.coe_projIcc _ _ _ _, hmono.map_max hα hmin,
      hmono.map_min hβ hr, hLα, hLβ, max_comm, min_comm]
  simp only [ρ]
  rw [div_mul_cancel₀ _ hba.ne', ← hLfr]
  ring

end Real

end
