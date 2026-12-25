/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Over
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# Morphisms into the restriction of a pushforward from an open

Let `W` and `U` be opens of a topological space `X`, and `G` a sheaf on `W`. The sections of the
restriction to `U` of the pushforward `ι_* G` along the inclusion `ι : W → X`, over an open `D` of
`U`, are the sections of `G` over `W ∩ D`; they only depend on `D ∩ W`. So a morphism from a sheaf
on `U` into this restriction is determined by its restriction to `W ⊓ U`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_injective_sheafRestrict_pushforward`), the
restriction from `U` to `W ⊓ U` being Tau Ceti's `TopologicalSpace.Opens.restrictAlongInclusion`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]

/-- For opens `W` and `U` of `X` and a sheaf `G` on `W`, two morphisms from a sheaf on `U` to the
restriction to `U` of the pushforward of `G` along the inclusion `W → X` are equal when their
restrictions to `W ⊓ U` are. -/
theorem restrictAlongInclusion_map_injective_sheafRestrict_pushforward {W U : Opens X}
    {F : (TopCat.of U).Sheaf A} {G : (TopCat.of W).Sheaf A}
    {a a' : F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)}
    (h : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map a =
      (restrictAlongInclusion inf_le_right).map a') :
    a = a' := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  -- the preimage `E` of `D` in `W ⊓ U`, seen again in `U`, has the same intersection with `W`
  let E : Opens (W ⊓ U : Opens X) :=
    (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D
  have hle : (inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E ≤ D := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  have e : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E)) =
      (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hx
      exact ⟨_, hy, hz⟩
    · obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨z, ⟨⟨z.val, (show (z : X) = x from hzx) ▸ x.property, z.property⟩, hz, rfl⟩, hzx⟩
  -- so the restriction map of the target from `D` to that open is invertible
  have hi : (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op = G.obj.map (eqToHom e).op := by
    -- the restriction maps of the restricted pushforward are those of `G` only after unfolding
    -- `Opens.sheafRestrict` and the pushforward
    change G.obj.map _ = _
    exact congrArg (fun f ↦ G.obj.map (Quiver.Hom.op f)) (Subsingleton.elim _ _)
  have : IsIso ((U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op) := by
    rw [hi]
    exact (G.obj.mapIso (eqToIso e).op).isIso_hom
  refine (cancel_mono _).1 ((a.hom.naturality (homOfLE hle).op).symm.trans
    (Eq.trans ?_ (a'.hom.naturality (homOfLE hle).op)))
  exact congrArg (fun f ↦ F.obj.map (homOfLE hle).op ≫ f.hom.app (op E)) h

end TopologicalSpace.Opens

end
