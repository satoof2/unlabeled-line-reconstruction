module

public import Unlabeled.Degree
public import Unlabeled.Push

/-! Complex cardinalities and dominance in Proposition 11. -/
@[expose] public noncomputable section
namespace Unlabeled.DegreeCount
open Bundle Boundary BoundarySimple DegreeFilter

/-- Use the frames, pivot and local finiteness instance of the given restriction. -/
theorem pushOn (u : InputVec) : Degree.PushOn u := by
  intro J h e f hf hs
  have hz : ResidualChart.FiniteSimple e f (zs u) piv h := ⟨hf,hs⟩
  exact Push.specified e f (zs u) piv h hz

theorem push (u : InputVec) (_ : Uniform u) : Degree.PushOn u := pushOn u

theorem generic_count :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ Nat.card {p // Solves h p} = 36 ∧
        h ∈ orderedImage ℂ 9 (Fin 3)} Set.univ :=
  Degree.generic_count push

theorem dominant : orderedVariety ℂ 9 (Fin 3) = Set.univ :=
  Degree.dominant push

theorem generic_camera_classes :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ Degree.CameraClasses h} Set.univ :=
  Degree.generic_camera_classes push

theorem generic_degree :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ Degree.CameraClasses h ∧
        Nat.card (Degree.Fiber h) = 36} Set.univ :=
  Degree.generic_degree push

/-- All counts and all valid lifts refer to the same ordered input. -/
structure Common (h : Input ℂ) : Prop where
  result : Result h
  coefficients : Coefficients h
  ordinary_card : Nat.card {p // Solves h p} = 36
  realized : h ∈ orderedImage ℂ 9 (Fin 3)
  cameras : Degree.CameraClasses h
  fiber_card : Nat.card (Degree.Fiber h) = 36
  ordinary : ∀ s : Nine ℂ, s.ordered = h → ∀ N, Ordinary s N

theorem Common.finite {h : Input ℂ} (hc : Common h) : Finite {p // Solves h p} :=
  (Nat.card_pos_iff.mp (show 0 < Nat.card {p // Solves h p} by
    rw [hc.ordinary_card]; decide)).2

theorem generic_common :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology {h | Common h} Set.univ := by
  have ir := isIrreducible_orderedData (F := ℂ) 9 (Fin 3)
  refine (generic_count.inter ir (generic_degree.inter ir Bundle.generic_ordinary)).mono ?_
  rintro h ⟨_,⟨hr,hc,hn,hi⟩,⟨_,_,ha,hf⟩,ho⟩
  exact ⟨hr,hc,hn,hi,ha,hf,ho⟩

/-- The same open conditions pulled back to valid nine-line generators. -/
theorem generic_source :
    GenericOn (sourceAtlas ℂ 9 (Fin 3)).topology
      {x | ∀ s : Nine ℂ, s.toSource = x → Common s.ordered}
      (validSet ℂ 9 (Fin 3)) := by
  have hg := generic_common
  rw [← dominant] at hg
  refine hg.preimage_ordered.mono ?_
  rintro _ ⟨_,s,hs,rfl⟩ t ht
  exact Scene.toSource_injective ht ▸ (show Common s.ordered from hs)

end Unlabeled.DegreeCount
