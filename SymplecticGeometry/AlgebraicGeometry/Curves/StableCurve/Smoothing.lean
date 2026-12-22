/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing

/-!
# The point of a stable tree of spheres in the space of stable curves

The cross ratios of a stable tree of spheres `C : TreeCurve L` lie in the closure
`moduliSet L` of the cross-ratio vectors of configurations
(`TreeCurve.crossRatios_mem_moduliSet` of `Smooth/Plumbing.lean`): smoothing the nodes of `C`
by plumbing gives configurations whose cross ratios tend to `C.crossRatios` as the gluing
parameters tend to `0`. So `C` defines a point `TreeCurve.toModuli C hC` of `Moduli L`,
which depends only on the isomorphism class of `C` (`TreeCurve.toModuli_eq_of_iso`), is the
cross-ratio vector of the configuration for the curve with one component
(`TreeCurve.toModuli_ofConfig`), and is the plumbing of `C` at parameters `(0, 0)`
(`TreeCurve.plumb_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.toModuli`: the point of the space of stable curves of
  a stable tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_eq_of_iso`: isomorphic stable trees give the
  same point.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb_zero`: the plumbing of a stable tree at
  parameters `(0, 0)` is its point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-- **The point of the space of stable curves of a stable tree of spheres**: its cross
ratios. -/
def toModuli [Fintype L] (hC : C.IsStable) : Moduli L :=
  ⟨C.crossRatios, C.crossRatios_mem_moduliSet hC⟩

/-- The coordinates of the point of a stable tree of spheres are its cross ratios. -/
@[simp]
theorem coe_toModuli [Fintype L] (hC : C.IsStable) :
    (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) = C.crossRatios :=
  (rfl)

/-- Isomorphic stable trees of spheres give the same point of the space of stable curves. -/
theorem toModuli_eq_of_iso [Fintype L] {C' : TreeCurve L} (e : C.Iso C') (hC : C.IsStable)
    (hC' : C'.IsStable) : C.toModuli hC = C'.toModuli hC' :=
  Subtype.ext (crossRatios_eq_of_iso e)

/-- The point of the space of stable curves of the curve of a configuration is the cross-ratio
vector of the configuration. -/
@[simp]
theorem toModuli_ofConfig [Fintype L] (p : L ↪ OnePoint ℂ) (hC : (ofConfig p).IsStable) :
    (ofConfig p).toModuli hC =
      ⟨StableCurve.crossRatios p,
        StableCurve.crossRatios_mem_moduliSet ((isStable_ofConfig_iff p).1 hC) p⟩ :=
  Subtype.ext (crossRatios_ofConfig p)

/-- **At `(0, 0)` the plumbing of a stable tree is its point** of the space of stable curves. -/
theorem plumb_zero [Fintype L] (hC : C.IsStable) : C.plumb hC 0 0 = C.toModuli hC := by
  refine Subtype.ext ?_
  have h := (C.eventually_coe_plumb hC).self_of_nhds
  rw [Prod.fst_zero, Prod.snd_zero] at h
  rw [h, plumbCrossRatios_zero, coe_toModuli]

end TreeCurve

end SymplecticGeometry.StableCurve

end
