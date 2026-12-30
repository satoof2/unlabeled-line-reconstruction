module

public import Unlabeled.DegreeCount
public import Unlabeled.DegreeLocal
public import Unlabeled.DegreeReal

/-! Proposition 11 on a single open of ordered nine-line data. -/
@[expose] public noncomputable section
namespace Unlabeled.DegreeComplete
open Bundle Boundary BoundaryDimension BoundarySimple Degree DegreeLocal DegreeReal
open scoped MatrixGroups

/-- The chart with invertible derivative represents the given scene class. -/
def SimpleLift (u : InputVec) (t : Nine ℂ) : Prop :=
  ∃ (c : Bundle.Pivot) (s : ParamVec) (v : Nine ℂ)
    (N : Transfer.Normal (v.camera 0) (v.camera 1) (v.camera 2)),
    Solves (baseInput u) (mChart c s) ∧ Lift t (mChart c s) ∧
    v.ordered = baseInput u ∧ Realizes N (leftRow c s) (rightRow c s) (sectionF c s) ∧
    (∃ g : PGL(4,ℂ), g • t = v) ∧
    DegreeLocal.Good c (coords u s) ∧ see c (liftWorld c (coords u s)) ∧
    DegreeLocal.imaging c (coords u s) = u ∧ Function.Bijective (fderiv ℂ (containment c u) s) ∧
    Function.Bijective (fderiv ℂ (worldImaging c) (liftWorld c (coords u s)))

structure Conclusion (h : Input ℂ) : Prop where
  count : DegreeCount.Common h
  charts : ∃ u, baseInput u = h ∧ Uniform u ∧
    (∀ p, Solves h p → Covered u p) ∧ ∀ t : Nine ℂ, t.ordered = h → SimpleLift u t
  real_part : ∀ r : Input ℝ, complexInput r = h →
    Nonempty (Fiber r ≃ Fixed r) ∧ Finite (Fiber r) ∧ Even (Nat.card (Fiber r)) ∧
    ∀ p : Fiber r, ∃ q : Fiber r, q ≠ p

theorem assemble {h : Input ℂ} (hc : DegreeCount.Common h) (hl : LocalResult h) :
    Conclusion h := by
  refine ⟨hc,?_,?_⟩
  · obtain ⟨u,rfl,hu,_,lifts,classes⟩ := hl
    have all := fun p (hp : Solves (baseInput u) p) => cover u hu hc.result hp
    refine ⟨u,rfl,hu,all,fun t ht => ?_⟩
    obtain ⟨p,hp,htp⟩ := lifts t ht
    obtain ⟨c,s,rfl,hs,ha,he,_,hd,hv,v,N,hv',hn⟩ := all p hp
    have same := (classes t v ht hv' _ _ htp ⟨N,realized hn⟩).mp rfl
    have vis : see c (liftWorld c (coords u s)) := hv
    exact ⟨c,s,v,N,hs,htp,hv',hn,same,ha,vis,he,hd,world_bij c ha vis (he.symm ▸ hu)⟩
  · rintro r rfl
    exact ⟨⟨fiberEquiv hc.result (allLifts_of_ordinary hc.ordinary)⟩,
      real_degree hc.result hc.coefficients hc.ordinary⟩

theorem generic_degree :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology {h | Conclusion h} Set.univ := by
  refine (DegreeCount.generic_common.inter (isIrreducible_orderedData 9 (Fin 3))
    DegreeLocal.generic_local).mono ?_
  exact fun _ h => assemble h.2.1 h.2.2

theorem degree :
    ∃ O : Set (Input ℂ), @IsOpen _ (imageAtlas ℂ 9 (Fin 3)).topology O ∧ O.Nonempty ∧
      ∀ h ∈ O, Conclusion h := by
  obtain ⟨O,ho,⟨h,_,hh⟩,sub⟩ := generic_degree
  exact ⟨O,ho,⟨h,hh⟩,fun _ hx => sub ⟨trivial,hx⟩⟩

theorem dominant : orderedVariety ℂ 9 (Fin 3) = Set.univ := DegreeCount.dominant

end Unlabeled.DegreeComplete
