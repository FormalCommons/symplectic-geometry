/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Atlas

/-!
# Homological orientations do not depend on the model

Tau Ceti defines the transport of local orientations along path classes of a Hausdorff space `M`
charted on a finite-dimensional real normed space `E` (`TauCeti.localOrientationTransport M E d`)
through the transport of integral local homology (`TauCeti.localHomologyTransport`). The
definition goes through the atlas of `M`, but Tau Ceti shows that the transport of local homology
does not depend on it (`TauCeti.localHomologyTransport_eq_localHomologyTransport`): if `M` is also
charted on a space `F`, by any atlas, the two transports agree, and so do the transports of local
orientations.

So a homological orientation for one atlas is one for the other
(`TauCeti.HomologicalOrientation.changeModel`). This lets a homological orientation of `M` be
compared, through an open embedding, with one of a space charted on another model of the same
dimension. Since the local orientations do not change, neither does what is built from them alone:
the pull-back along an open embedding (`TauCeti.HomologicalOrientation.comap_changeModel`) and the
relative fundamental class (`TauCeti.HomologicalOrientation.fundamentalClassRel_changeModel`),
which is characterized by its restrictions to the local orientations
(`TauCeti.HomologicalOrientation.eq_fundamentalClassRel`).

## Main definitions and results

* `TauCeti.localOrientationTransport_eq_localOrientationTransport`: the transports of local
  orientations for two atlases agree.
* `TauCeti.HomologicalOrientation.changeModel`: a homological orientation for the atlas on `E`,
  as one for the atlas on `F`.
* `TauCeti.HomologicalOrientation.comap_changeModel`: pulling back along an open embedding
  commutes with the change of model.
* `TauCeti.HomologicalOrientation.fundamentalClassRel_changeModel`: the relative fundamental class
  does not depend on the model.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3, where local
  orientations are compared through balls in charts, without reference to an atlas.
-/

public section

noncomputable section

open CategoryTheory Module

universe u v w

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]

/-- **Local orientation transport does not depend on the atlas.** If `M` is charted on two
finite-dimensional real normed spaces `E` and `F`, by any two atlases, the transports of local
orientations along a path class defined through either atlas agree. -/
theorem localOrientationTransport_eq_localOrientationTransport (d : ℕ)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localOrientationTransport M E d f = localOrientationTransport M F d f := by
  ext z : 2
  rw [coe_localOrientationTransport, coe_localOrientationTransport,
    localHomologyTransport_eq_localHomologyTransport (E := E) (E' := F)]

namespace HomologicalOrientation

variable {d : ℕ}

variable (F) in
/-- A homological orientation of `M` for its atlas on `E`, read as one for an atlas on a space
`F`: the local orientations are the same, and they are compatible with the transport for `F`
since it is the transport for `E`
(`TauCeti.localOrientationTransport_eq_localOrientationTransport`). -/
def changeModel (o : HomologicalOrientation M E d) : HomologicalOrientation M F d where
  toFun := o
  localOrientationTransport_toFun' f := by
    rw [← localOrientationTransport_eq_localOrientationTransport (E := E),
      localOrientationTransport_apply]

@[simp]
theorem changeModel_apply (o : HomologicalOrientation M E d) (x : M) : o.changeModel F x = o x :=
  (rfl)

@[simp]
theorem changeModel_neg (o : HomologicalOrientation M E d) :
    (-o).changeModel F = -o.changeModel F :=
  ext fun x ↦ by simp

/-- Reading a homological orientation on its own model does not change it. -/
@[simp]
theorem changeModel_self (o : HomologicalOrientation M E d) : o.changeModel E = o :=
  ext fun x ↦ changeModel_apply o x

/-- Pulling back along an open embedding `j : M' → M` commutes with the change of model. -/
theorem comap_changeModel {M' : Type w} [TopologicalSpace M'] [T2Space M'] [ChartedSpace E M']
    [ChartedSpace F M'] {j : M' → M} (hj : Topology.IsOpenEmbedding j)
    (o : HomologicalOrientation M E d) :
    (o.changeModel F).comap hj = (o.comap hj).changeModel F :=
  ext fun x ↦ by simp only [comap_apply, changeModel_apply]

/-- **The relative fundamental class does not depend on the model.** For a compact Hausdorff space
`X` containing `M` as the open subset `ι(M)` with collared complement, the relative fundamental
class `[X, ∂X]` of a homological orientation `o` of `M` is also that of `o` read on the model
`F`. -/
@[simp]
theorem fundamentalClassRel_changeModel {X M : Type} {N : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace M] [T2Space M] [TopologicalSpace N] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]
    {ι : M → X} {f : N → X} (o : HomologicalOrientation M E d) (h : finrank ℝ E = finrank ℝ F)
    (hF : finrank ℝ F = d) (hι : Topology.IsOpenEmbedding ι)
    (hιf : Set.range ι = (Set.range f)ᶜ) (hf : IsCollared f) :
    (o.changeModel F).fundamentalClassRel hF hι hιf hf =
      o.fundamentalClassRel (h.trans hF) hι hιf hf :=
  ((o.changeModel F).eq_fundamentalClassRel hF hι hιf hf fun x ↦ by
    rw [changeModel_apply,
      o.localHomologyRestriction_fundamentalClassRel (h.trans hF) hι hιf hf]).symm

end HomologicalOrientation

end TauCeti

end
