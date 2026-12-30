module

public import Unlabeled.GramChart
public import Unlabeled.GramEvaluation
public import Unlabeled.GramConjugacy
import Mathlib.Tactic.FieldSimp

/-! # Separating ordered six-line worlds (Proposition 5)

The first three lines fix the graph coordinates. Matching evaluations and one
additional evaluation recover the conjugacy invariants of the remaining three
graphs. Both worlds are drawn independently from the same open set.
-/

@[expose] public noncomputable section
namespace Unlabeled.Gram
open Topology Det GramChart GramEvaluation SixPerm
open scoped MatrixGroups

/-- The conditions are imposed on one world at a time. -/
def U : Set (World ℂ 6) := {w | SixPosition w ∧ Good six w}

theorem generic_gram_world :
    GenericOn ((lineAtlas ℂ).pi (Fin 6)).topology U Set.univ :=
  generic_normalized_six

variable {x y : Frames ℂ} (N : Normalized x six) (N' : Normalized y six)

theorem out_eq_graphFrames : N.out = graphFrames N.triple :=
  funext fun i => funext fun s => N.columns i s

/-- The determinant polynomial is evaluated on arbitrary representatives.
The two changes of frame contribute separate nonzero factors. -/
theorem normalized_proportional {c : ℂ} (hc : c ≠ 0)
    (he : detPoly y = detPoly x * MvPolynomial.C c) :
    N'.multiplier * c / N.multiplier ≠ 0 ∧
    ∀ h : Reps6 ℂ, (cameraMatrix h (graphFrames N'.triple)).det =
      (cameraMatrix h (graphFrames N.triple)).det * (N'.multiplier * c / N.multiplier) := by
  refine ⟨div_ne_zero (mul_ne_zero N'.multiplier_ne hc) N.multiplier_ne,fun h => ?_⟩
  have ev := congrArg (MvPolynomial.eval (fun j : DetHypersurface.Block => h j.1 j.2)) he
  rw [eval_detPoly,map_mul,eval_detPoly,MvPolynomial.eval_C] at ev
  rw [← out_eq_graphFrames N',← out_eq_graphFrames N,N'.det_eval,N.det_eval]
  change (cameraMatrix h y).det = (cameraMatrix h x).det * c at ev
  rw [ev]
  field_simp [N.multiplier_ne]

theorem trace_data (hs : PairwiseSkew x) (hs' : PairwiseSkew y)
    {c : ℂ} (hc : c ≠ 0) (he : detPoly y = detPoly x * MvPolynomial.C c) :
    GramConjugacy.TraceData (N.triple 0) (N.triple 1) (N.triple 2)
      (N'.triple 0) (N'.triple 1) (N'.triple 2) := by
  have hx : PairwiseSkew (graphFrames N.triple) := by
    rw [← out_eq_graphFrames N]
    exact N.skew hs
  have hy : PairwiseSkew (graphFrames N'.triple) := by
    rw [← out_eq_graphFrames N']
    exact N'.skew hs'
  obtain ⟨ta,da,tb,db,tc,dc,ab,ac,bc,abc⟩ :=
    traces_of_proportional N.triple N'.triple hx hy (normalized_proportional N N' hc he).2
  exact ⟨ta,da,tb,db,tc,dc,ab,ac,bc,abc⟩

theorem ordered_six_equiv_of_worldVariety_eq {w w' : World ℂ 6}
    (hw : w ∈ U) (hw' : w' ∈ U) (he : worldVariety w = worldVariety w') :
    ∃ g : PGL(4,ℂ), ∀ i, g • w i = w' i := by
  obtain ⟨h,x,N,hb,hr⟩ := hw
  obtain ⟨h',y,N',hb',_⟩ := hw'
  obtain ⟨c,hc,ep⟩ := det_proportional h h' hb hb' he
  have ht := trace_data N N' (h.skew hb) (h'.skew hb') hc ep
  obtain ⟨S,hS⟩ := GramConjugacy.exists_conj_triple N.triple N'.triple hr.1 hr.2 ht
  obtain ⟨g,hg⟩ := restore_world N N' hb hb' S hS
  exact ⟨g,fun i => (congrFun hg i).symm⟩

/-- A single dense open for all comparisons, suitable for pullback along
each ordered six-index restriction. -/
theorem exists_open_gram_world :
    ∃ O : Set (World ℂ 6), IsOpen[((lineAtlas ℂ).pi (Fin 6)).topology] O ∧
      O.Nonempty ∧ @closure _ ((lineAtlas ℂ).pi (Fin 6)).topology O = Set.univ ∧
      O ⊆ U ∧ ∀ w ∈ O, ∀ w' ∈ O, worldVariety w = worldVariety w' →
        ∃ g : PGL(4,ℂ), ∀ i, g • w i = w' i := by
  obtain ⟨O,ho,hne,hd,hu⟩ := generic_gram_world.exists_dense_open irreducible_world
  rw [Set.univ_inter] at hne hd hu
  exact ⟨O,ho,hne,Set.eq_univ_of_univ_subset hd,hu,fun _ h _ h' =>
    ordered_six_equiv_of_worldVariety_eq (hu h) (hu h')⟩

end Unlabeled.Gram
