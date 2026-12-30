module

public import Unlabeled.DecoderBudget
public import Unlabeled.DecoderOptions
public import Unlabeled.CappedErrors

/-! Fixed-world verification in §9.5. Only the retained views enter the DP.
The returned trace supplies the cameras, not just a feasible vector of costs. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderExplain
open DecoderOptions DecoderBudget
open CappedErrors (CappedExplanation)
open scoped Classical

section Index
variable {J W : Type*} {n : ℕ} (rows : J → List W)

/-- Index the selected records without losing their association to the input rows. -/
private theorem index_choices (default : W) (l : List J) (hl : l.Nodup)
    {ws : List W} (h : Choices (l.map rows) ws) :
    ∃ f : J → W, l.map f = ws ∧ ∀ j ∈ l, f j ∈ rows j := by
  induction l generalizing ws with
  | nil =>
    cases h
    exact ⟨fun _ => default, rfl, by simp⟩
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    cases h with
    | cons hw ht =>
      obtain ⟨f,hf,hm⟩ := ih hl ht
      rename_i w _
      let g := Function.update f j w
      have hg (k) (hk : k ∈ l) : g k = f k :=
        Function.update_of_ne (by rintro rfl; exact hj hk) _ _
      refine ⟨g, ?_, ?_⟩
      · rw [List.map_cons, List.map_congr_left hg, hf]
        simp [g]
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · simpa [g] using hw
        · rw [hg k hk]
          exact hm k hk

private theorem map_choices (f : J → W) (h : ∀ j, f j ∈ rows j) (l : List J) :
    Choices (l.map rows) (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons j l ih => exact .cons (h j) ih

private theorem total_card (mask : W → Finset (Fin n)) (f : J → W) (i : Fin n)
    (l : List J) (hl : l.Nodup) :
    total mask (l.map f) i = (l.toFinset.filter fun j => i ∈ mask (f j)).card := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, total, addCost, ih hl, List.toFinset_cons, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp [hj])]
    · simp

theorem total_views [Fintype J] (mask : W → Finset (Fin n)) (f : J → W) (i : Fin n) :
    total mask (Finset.univ.toList.map f) i =
      (Finset.univ.filter fun j => i ∈ mask (f j)).card := by
  simpa using total_card mask f i Finset.univ.toList Finset.univ.nodup_toList

end Index

variable {F : Type*} [Field F] {n m : ℕ} (w : World F n)
    (R : OrderedData F n (Fin m)) (E : Finset (Fin m)) (b c : ℕ)

abbrev Kept := {j : Fin m // j ∉ E}

/-- All cameras must be valid. Exempt views have no assignment or charge obligations. -/
structure Explanation where
  scene : Scene F n (Fin m)
  world_eq : scene.world = w
  kept : CappedExplanation (fun j : Kept E => R j.val)
    (fun j => scene.ordered j.val) b c

variable [CharZero F]

def options (j : Kept E) := records w (R j.val) c

def run := decode Record.mask b (Finset.univ.toList.map (options w R E c))

/-- A view retained by the trial also supplies a valid camera at exempt indices. -/
def reuse (j₀ : Kept E) (j : Fin m) : Kept E :=
  if h : j ∉ E then ⟨j,h⟩ else j₀

@[simp] theorem reuse_kept (j₀ j : Kept E) : reuse E j₀ j.val = j := by
  simp [reuse,j.property]

theorem selected {ws : List (Record w)} (j₀ : Kept E)
    (h : run w R E b c = some ws) :
    ∃ f : Kept E → Record w, Finset.univ.toList.map f = ws ∧
      (∀ j, f j ∈ options w R E c j) ∧
      ∀ i, (Finset.univ.filter fun j => i ∈ (f j).mask).card ≤ b := by
  obtain ⟨hw,hb⟩ := decode_sound Record.mask b h
  have hn : ws ≠ [] := by
    intro he
    have hl := List.Forall₂.length_eq hw
    have hp : 0 < Fintype.card (Kept E) := Fintype.card_pos_iff.mpr ⟨j₀⟩
    simp [he] at hl hp
    omega
  obtain ⟨f,hf,hm⟩ := index_choices (options w R E c) (ws.head hn)
    Finset.univ.toList Finset.univ.nodup_toList hw
  refine ⟨f,hf,fun j => hm j (by simp),fun i => ?_⟩
  have hi := hb i
  rw [← hf, total_views] at hi
  exact hi

/-- The records in the decoded list are used in view order, including their assignments. -/
def extract (j₀ : Kept E) {ws : List (Record w)}
    (h : run w R E b c = some ws) : Explanation w R E b c := by
  let f := (selected w R E b c j₀ h).choose
  have hm := (selected w R E b c j₀ h).choose_spec.2
  let s : Scene F n (Fin m) := ⟨w,fun j => (f (reuse E j₀ j)).camera,
    fun j => (f (reuse E j₀ j)).valid⟩
  have he (j : Kept E) : Occurrences.errors (fun k : Kept E => R k.val)
      (fun k => s.ordered k.val) (fun k => (f k).assign) j = actual (R j.val) (f j) := by
    simp only [Occurrences.errors, Scene.ordered, s, reuse_kept, actual]
  refine ⟨s,rfl,fun j => (s.valid j.val).ordered_injective,fun j => (f j).assign,?_,?_⟩
  · intro j
    rw [he]
    have hs := DecoderOptions.sound w (R j.val) c (hm.1 j)
    exact (Finset.card_le_card hs.2).trans hs.1
  · intro i
    refine le_trans (Finset.card_le_card ?_) (hm.2 i)
    intro j hj
    rw [Finset.mem_filter,he] at hj
    exact Finset.mem_filter.mpr ⟨hj.1,(DecoderOptions.sound w (R j.val) c (hm.1 j)).2 hj.2⟩

theorem complete (a : Explanation w R E b c) : (run w R E b c).isSome := by
  obtain ⟨s,rfl,A⟩ := a
  have pick (j : Kept E) : ∃ r ∈ options s.world R E c j,
      r.mask = Occurrences.errors (fun k : Kept E => R k.val)
        (fun k => s.ordered k.val) A.assign j :=
    complete_actual s.world (R j.val) c (A.assign j) (s.camera j.val) (s.valid j.val) (A.view j)
  choose f hf he using pick
  apply (decode_iff _ _ _).mpr
  refine ⟨_,map_choices _ f hf Finset.univ.toList,fun i => ?_⟩
  rw [total_views]
  simp only [he]
  exact A.budget i

theorem run_iff (hne : Nonempty (Kept E)) :
    (run w R E b c).isSome ↔ Nonempty (Explanation w R E b c) := by
  constructor
  · intro h
    exact ⟨extract w R E b c (Classical.choice hne) (Option.some_get h).symm⟩
  · exact fun ⟨a⟩ => complete w R E b c a

/-- Reindex the budget on the retained subtype to the full indices of the outer trial. -/
theorem charges_card (err : Fin m → Finset (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun j : Kept E => i ∈ err j.val).card =
      (Finset.univ.filter fun j => j ∉ E ∧ i ∈ err j).card := by
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property,(Finset.mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro j hj
    obtain ⟨_,hj,hi⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

/-- Mixed explanation at a fixed exemption set. Its cardinality bound is checked
by the outer trial. Values of the permutation on E have no effect. -/
def Feasible : Prop :=
  ∃ s : Scene F n (Fin m), s.world = w ∧ ∃ p : Fin m → LinePerm n,
    (∀ i, (Finset.univ.filter fun j => j ∉ E ∧ i ∈ Occurrences.errors R s.ordered p j).card ≤ b) ∧
    ∀ j ∉ E, (Occurrences.errors R s.ordered p j).card ≤ c

omit [CharZero F] in
theorem explanation_iff : Nonempty (Explanation w R E b c) ↔ Feasible w R E b c := by
  constructor
  · rintro ⟨⟨s,hw,A⟩⟩
    let p : Fin m → LinePerm n := fun j => if h : j ∉ E then A.assign ⟨j,h⟩ else 1
    have he (j : Kept E) : Occurrences.errors R s.ordered p j.val =
        Occurrences.errors (fun k : Kept E => R k.val) (fun k => s.ordered k.val) A.assign j := by
      simp [Occurrences.errors,p,j.property]
    refine ⟨s,hw,p,fun i => ?_,fun j hj => ?_⟩
    · rw [← charges_card]
      simp only [he]
      exact A.budget i
    · exact (congrArg Finset.card (he ⟨j,hj⟩)).le.trans (A.view ⟨j,hj⟩)
  · rintro ⟨s,hw,p,hb,hc⟩
    refine ⟨s,hw,fun j => (s.valid j.val).ordered_injective,fun j => p j.val,
      fun j => hc j.val j.property,fun i => ?_⟩
    have h := hb i
    rw [← charges_card] at h
    exact h

theorem run_iff_feasible (hE : E.card < m) :
    (run w R E b c).isSome ↔ Feasible w R E b c := by
  have hn : Nonempty (Kept E) := by
    apply Fintype.card_pos_iff.mp
    simp [hE]
  exact (run_iff w R E b c hn).trans (explanation_iff w R E b c)

end Unlabeled.DecoderExplain
