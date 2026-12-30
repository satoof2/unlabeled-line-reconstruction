module

public import Unlabeled.BoundaryPair
public import Unlabeled.LineErrors

/-! §9, The cost of losing the labels. The two assignments share the supplied cameras. -/
@[expose] public noncomputable section
namespace Unlabeled.LabelCost
open CappedErrors DecoderRestriction

variable {n b : ℕ}

/-- Both opens are prescribed before the scenes and the common received word.
Each assignment spends exactly its row budget and at most one error per view. -/
def UnknownBoundary (F : Type) [Field F] (n b : ℕ) : Prop :=
  ∀ {U V : Set (Src F n (m0 n b))}, Prefix.Prescribed U → Prefix.Prescribed V →
    ∃ (s t : Scene F n (Fin (m0 n b))) (R : OrderedData F n (Fin (m0 n b)))
      (A : SceneCappedExplanation s R b 1) (B : SceneCappedExplanation t R b 1),
      s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.world.toClass ≠ t.world.toClass ∧
      t.camera = s.camera ∧ BoundaryPair.Exact A ∧ BoundaryPair.Exact B

theorem unknown_boundary {K : Type} [RCLike K] (hn : 9 ≤ n) (hb : 1 ≤ b)
    (hf : Prefix.Prescribed {p : Src K n (m0 n b) | BoundaryPair.FixFive p.1}) :
    UnknownBoundary K n b := by
  intro U V hu hv
  obtain ⟨s,t,R,A,B,hs,ht,h,hA,hB⟩ :=
    BoundaryPair.boundary hn hb hf hu hv ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 9) hn⟩
  exact ⟨s,t,R,A,B,hs,ht,h.inequivalent,h.cameras,hA,hB⟩

theorem unknown_boundary_complex (hn : 9 ≤ n) (hb : 1 ≤ b) : UnknownBoundary ℂ n b :=
  unknown_boundary hn hb (BoundaryPair.five_complex n _)

theorem unknown_boundary_real (hn : 9 ≤ n) (hb : 1 ≤ b) : UnknownBoundary ℝ n b :=
  unknown_boundary hn hb (BoundaryPair.five_real n _)

end Unlabeled.LabelCost
