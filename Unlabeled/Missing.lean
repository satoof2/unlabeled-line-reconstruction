module

public import Unlabeled.Uniform
public import Unlabeled.Pairs
public import Unlabeled.Complete
import Mathlib.Tactic

/-! Theorem 20. The competing visibility pattern is unknown. -/
@[expose] public noncomputable section
namespace Unlabeled.Missing
open PairCompletion Pairs Topology
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {n : ℕ} {s t : S F n} {O Q : Finset (Occ n)}

def Explains (s : S F n) (O : Finset (Occ n)) (t : S F n) (Q : Finset (Occ n)) :=
  Covered Q ∧ observations s.camera s.world O = observations t.camera t.world Q

def CameraUnique (s : S F n) (O : Finset (Occ n)) :=
  ∀ t Q, Explains s O t Q → ∃ g : PGL(4,F), g • s.camera = t.camera

/-- The single renaming sends competing labels to true labels, including at deleted slots. -/
def FullUnique (s : S F n) (O : Finset (Occ n)) :=
  ∀ t Q, Explains s O t Q → ∃! σ : LinePerm n,
    t.ordered = relabel (fun _ => σ) s.ordered ∧
    (∃ g : PGL(4,F), t = g • s.rename σ) ∧
    ∀ j i, (j,i) ∈ Q ↔ (j,σ i) ∈ O

theorem observed (s : S F n) (j : View) (i : Fin n) :
    obs s.camera s.world (j,i) = s.ordered j i :=
  observe_eq ((s.valid j).visible i)

theorem mem_received (s : S F n) (O : Finset (Occ n)) (j : View) (i : Fin n) :
    s.ordered j i ∈ observations s.camera s.world O j ↔ (j,i) ∈ O := by
  rw [observations_iff]
  constructor
  · rintro ⟨l,hl,he⟩
    rw [observed] at he
    exact (s.valid j).ordered_injective he ▸ hl
  · exact fun hi => ⟨i,hi,observed s j i⟩

theorem pictures_eq_iff :
    pictures t.camera t.world = pictures s.camera s.world ↔ t.observation = s.observation := by
  have e (u : S F n) (j : View) (x : ImageLine F) :
      x ∈ pictures u.camera u.world j ↔ x ∈ u.observation j := by
    rw [show u.observation j = (u.valid j).observation from rfl,Valid.mem_observation]
    exact exists_congr fun i => by dsimp only; rw [observed]; rfl
  constructor
  · intro h
    funext j
    ext x
    rw [← e,← e,h]
  · intro h
    funext j
    ext x
    rw [e,e,h]

theorem FullUnique.camera (h : FullUnique s O) : CameraUnique s O := by
  intro t Q ht
  obtain ⟨σ,⟨_,⟨g,rfl⟩,_⟩,_⟩ := h t Q ht
  exact ⟨g,rfl⟩

theorem FullUnique.completions (h : FullUnique s O) : (Completions s O).Subsingleton := by
  have E (y) (hy : y ∈ Completions s O) : y = pictures s.camera s.world := by
    obtain ⟨t,Q,hq,he,rfl⟩ := hy
    obtain ⟨σ,⟨_,⟨g,rfl⟩,_⟩,_⟩ := h t Q ⟨hq,he⟩
    apply pictures_eq_iff.mpr
    rw [Scene.observation_smul,Scene.observation_rename]
  exact fun y hy z hz => (E y hy).trans (E z hz).symm

theorem full_of_completion (hu : Complete.Unique s) (ho : Covered O)
    (hc : (Completions s O).Subsingleton) : FullUnique s O := by
  intro t Q ht
  have he : t.observation = s.observation := pictures_eq_iff.mp
    (hc ⟨t,Q,ht.1,ht.2,rfl⟩ (true_completion s ho))
  obtain ⟨σ,⟨hσ,hg⟩,hs⟩ := (Complete.recover (by decide : 1 ≤ 3) hu he).2.2
  refine ⟨σ,⟨hσ,hg,?_⟩,fun τ hτ => hs τ ⟨hτ.1,hτ.2.1⟩⟩
  intro j i
  rw [← mem_received t,← mem_received s,ht.2,hσ]
  rfl

theorem small_deletions (ho : Covered O) :
    deletions O n ≤ 1 ↔ tracks (TrueParts O) 1 = ∅ ∧ (tracks (TrueParts O) 2).card ≤ 1 := by
  obtain ⟨hp,hn,_⟩ := true_tracking ho
  rw [hp.deletions_eq hn,← Finset.card_eq_zero]
  unfold TrueParts
  omega

def Limits (s : S F n) :=
  ∀ O : Finset (Occ n), Covered O →
    (CameraUnique s O ↔ deletions O n ≤ (n : ℤ) - 10) ∧
    (FullUnique s O ↔ deletions O n ≤ min 1 ((n : ℤ) - 10))

theorem limits {F : Type} [RCLike F] {s : S F n} (h : Good s) (hu : Complete.Unique s)
    (ha : ∀ O : Finset (Occ n), Covered O → excess O n ≤ 9 → Uniform.Alternative O s) :
    Limits s := by
  intro O ho
  have bound := excess_eq_sub_deletions O n
  have cam : CameraUnique s O ↔ deletions O n ≤ (n : ℤ) - 10 := by
    constructor
    · intro hc
      by_contra! he
      obtain ⟨t,Q,hq,hn,eq⟩ := ha O ho (by omega)
      exact hn (hc t Q ⟨hq,eq⟩)
    · intro hd t Q ht
      exact (camera_and_tracks h.1 (by omega) ho ht.1 ht.2).1
  refine ⟨cam,?_⟩
  rw [le_min_iff,small_deletions ho]
  constructor
  · intro hf
    have hd := cam.mp hf.camera
    exact ⟨(completion_unique_iff h.2 h.1 ho (by omega)).mp hf.completions,hd⟩
  · rintro ⟨hc,hd⟩
    exact full_of_completion hu ho ((completion_unique_iff h.2 h.1 ho (by omega)).mpr hc)

def Result (F : Type) [Field F] (n : ℕ) :=
  GenericOn (sourceAtlas F n View).topology
    {x | ∀ s : S F n, s.toSource = x → Limits s} (validSet F n View)

theorem combine {K : Type} [RCLike K]
    (hg : GenericOn (sourceAtlas K n View).topology
      {x | ∀ s : S K n, s.toSource = x → Good s} (validSet K n View))
    (hu : Prefix.Prescribed (Complete.Wins K n 3))
    (ha : Uniform.Simultaneous K n) : Result K n := by
  obtain ⟨U,ho,⟨x,hx⟩,hv,_,hs⟩ := ha
  have H := GenericOn.of_isOpen ho (V := validSet K n View) ⟨x,hv hx,hx⟩
  apply ((hg.inter isIrreducible_validSet hu).inter isIrreducible_validSet H).mono
  rintro _ ⟨_,⟨h,u⟩,a⟩ s rfl
  exact limits (h s rfl) (u s rfl) (hs s a)

theorem complex (hn : 10 ≤ n) : Result ℂ n :=
  combine (Pairs.complex hn) (Complete.complex (by omega) (Complete.large hn).le)
    (Uniform.complex_open n)

theorem real (hn : 10 ≤ n) : Result ℝ n :=
  combine (Pairs.real hn) (Complete.real (by omega) (Complete.large hn).le)
    (Uniform.real_open n)

theorem Limits.ten {u : S F 10} (h : Limits u) {P : Finset (Occ 10)} (hp : Covered P) :
    (CameraUnique u P ↔ deletions P 10 = 0) ∧
    (FullUnique u P ↔ deletions P 10 = 0) := by
  obtain ⟨ht,hn,_⟩ := true_tracking hp
  have hd := ht.deletions_eq hn
  rw [(h P hp).1,(h P hp).2,le_min_iff]
  omega

end Unlabeled.Missing
