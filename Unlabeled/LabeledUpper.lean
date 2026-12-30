module
public import Unlabeled.LineErrors
import Mathlib.Tactic

/-! Section 9. Fixed cameras, with and without known correspondences. -/
@[expose] public noncomputable section
namespace Unlabeled.LabelCost
open Finset CappedErrors LastLine LineErrors
open scoped Classical

variable {F : Type} [Field F] {n m b c : ℕ}

/-- Both explanations use the received occurrences in label order. -/
def KnownSources (F : Type) [Field F] (n m b c : ℕ) :=
  {x | ∀ s : ViewScene F n m, s.toSource = x →
    ∀ R : Word F n m, ∀ A : SceneCappedExplanation s R b c, (∀ j, A.assign j = 1) →
    ∀ t : ViewScene F n m, t.camera = s.camera →
    ∀ B : SceneCappedExplanation t R b c, (∀ j, B.assign j = 1) →
    t.world.toClass = s.world.toClass}

/-- The two explanations may assign received occurrences independently. -/
def UnknownSources (F : Type) [Field F] (n m b c : ℕ) :=
  {x | ∀ s : ViewScene F n m, s.toSource = x →
    ∀ R : Word F n m, SceneCappedExplanation s R b c →
    ∀ t : ViewScene F n m, t.camera = s.camera →
    SceneCappedExplanation t R b c → t.world.toClass = s.world.toClass}

theorem sources_subset_unknown : LineErrors.Sources F n m b c ⊆ UnknownSources F n m b c :=
  fun _ h s hs R A t _ B => h s hs R A t B

private theorem in_plane (s : Scene F n (Fin m)) (j : Fin m) (i : Fin n) :
    (s.world i).space ≤ backproj (s.camera j) (s.ordered j i) :=
  (imageLine_eq_iff_le_backproj ((s.valid j).visible i) _).mp rfl

private theorem two {p q : Camera F} {x y : ImageLine F}
    (hne : backproj p x ≠ backproj q y) {L M : Line F}
    (h : L.space ≤ backproj p x) (k : L.space ≤ backproj q y)
    (h' : M.space ≤ backproj p x) (k' : M.space ≤ backproj q y) : L = M := by
  have key (N : Line F) (a : N.space ≤ backproj p x) (b : N.space ≤ backproj q y) :
      N = backprojLine hne :=
    Line.ext (Submodule.eq_of_le_of_finrank_eq (le_inf a b)
      (N.finrank_eq.trans (backprojLine hne).finrank_eq.symm))
  exact (key L h k).trans (key M h' k').symm

/-- Each label can use its own pair of common uncorrupted views. -/
theorem known_world_eq {s t : ViewScene F n m} (hp : Planes s) (hm : 2*b+2 ≤ m)
    (hc : t.camera = s.camera) {R : Word F n m}
    (A : SceneCappedExplanation s R b c) (ha : ∀ j, A.assign j = 1)
    (B : SceneCappedExplanation t R b c) (hb : ∀ j, B.assign j = 1) :
    t.world = s.world := by
  funext i
  let bad := (univ.filter fun j => i ∈ Occurrences.errors R s.ordered A.assign j) ∪
    (univ.filter fun j => i ∈ Occurrences.errors R t.ordered B.assign j)
  have bound : bad.card ≤ b+b :=
    (card_union_le _ _).trans (Nat.add_le_add (A.budget i) (B.budget i))
  have size : 1 < badᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  have lies (j : Fin m) (hj : j ∈ badᶜ) :
      (t.world i).space ≤ backproj (s.camera j) (s.ordered j i) := by
    simp [bad, Occurrences.errors, ha, hb] at hj
    rw [← hc]
    exact (imageLine_eq_iff_le_backproj ((t.valid j).visible i) _).mp
      (hj.2.symm.trans hj.1)
  obtain ⟨j, hj, k, hk, hne⟩ := one_lt_card.mp size
  exact two (hp j k hne i) (lies j hj) (lies k hk) (in_plane s j i) (in_plane s k i)

theorem known_upper [Infinite F] (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : 2*b+2 ≤ m) :
    Prefix.Prescribed (KnownSources F n m b c) := by
  apply (generic_planes (F := F) hn (show 3 ≤ m by omega)).mono
  intro x hx s hs R A ha t hc B ht
  exact congrArg World.toClass (known_world_eq (hx.2 s hs) hm hc A ha B ht)

end Unlabeled.LabelCost
