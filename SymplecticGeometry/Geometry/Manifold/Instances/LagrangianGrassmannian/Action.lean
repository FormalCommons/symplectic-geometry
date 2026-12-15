/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian.UnitarySection

/-!
# The unitary group acts smoothly on the Lagrangian Grassmannian

Write `ℒ ι` for the space of Lagrangian subspaces of `(StdSpace ι, ω₀)`, with its graph charts
modelled on the real symmetric matrices. This file shows that the action of the unitary group
`U(n)` on `ℒ ι`, through `U(n) ⊆ Sp(2n)`, is smooth for Tau Ceti's Lie group structure on
`unitary (Matrix ι ι ℂ)` (`TauCeti/Geometry/Manifold/Instances/Unitary.lean`).

On the domain of the chart at `Λ₀`, each `Λ` is the unitary frame of
`s Λ = chartUnitary Λ₀ * graphYUnitary (chartAt Λ₀ Λ)`, which depends smoothly on `Λ`
(`contMDiff_chartUnitary_mul_graphYUnitary`). So near `(U₀, Λ₀)` the action map is
`(U, Λ) ↦ unitaryFrame (U * s Λ)`, a composite of smooth maps (`contMDiff_unitaryFrame`).

As elsewhere, the matrices carry the `ℓ²` operator norm, made a normed `ℝ`-algebra by
`Matrix.l2OpNormedAlgebraReal`, which callers make a local instance.

## Main results

* `SymplecticGeometry.LagrangianGrassmannian.instContMDiffSMulUnitaryGroup`: the instance
  `ContMDiffSMul (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) ∞
  (unitaryGroup ι ℂ) (ℒ ι)`: the action map `(U, Λ) ↦ U • Λ` is smooth.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- **The unitary group acts smoothly on the Lagrangian Grassmannian.** The action map
`(U, Λ) ↦ U • Λ` of `U(n) ⊆ Sp(2n)` on `ℒ ι` is smooth, for Tau Ceti's Lie group structure on
`unitary (Matrix ι ι ℂ)` and the graph charts of `ℒ ι`. -/
instance instContMDiffSMulUnitaryGroup :
    ContMDiffSMul (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) ∞
      (unitaryGroup ι ℂ) (ℒ ι) where
  contMDiff_smul := by
    rintro ⟨U₀, Λ₀⟩
    -- Near `Λ₀`, write `Λ` as the unitary frame of a unitary matrix depending smoothly on `Λ`.
    let c := chartAt (selfAdjoint (Matrix ι ι ℝ)) Λ₀
    have hs : ContMDiffOn ((Unitary.model (Matrix ι ι ℂ)).prod 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)))
        (Unitary.model (Matrix ι ι ℂ)) ∞
        (fun p : unitaryGroup ι ℂ × ℒ ι ↦ p.1 * (chartUnitary Λ₀ * graphYUnitary (c p.2)))
        (Set.univ ×ˢ c.source) :=
      contMDiff_fst.contMDiffOn.mul <|
        ((contMDiff_chartUnitary_mul_graphYUnitary Λ₀).comp_contMDiffOn contMDiffOn_chart).comp
          contMDiff_snd.contMDiffOn fun p hp ↦ hp.2
    have hp : Set.univ ×ˢ c.source ∈ nhds (U₀, Λ₀) :=
      prod_mem_nhds Filter.univ_mem <|
        c.open_source.mem_nhds (mem_chart_source (selfAdjoint (Matrix ι ι ℝ)) Λ₀)
    refine (((contMDiff_unitaryFrame (ι := ι)).contMDiffAt).comp _ (hs.contMDiffAt hp))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hp] with p hp
    rw [Function.comp_apply, unitaryFrame_mul, unitaryFrame_chartUnitary_mul_graphYUnitary,
      c.left_inv hp.2]

end LagrangianGrassmannian

end SymplecticGeometry

end
