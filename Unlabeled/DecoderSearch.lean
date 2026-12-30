module

public import Unlabeled.DecoderTrials
public import Unlabeled.DecoderGeneric
public import Unlabeled.DecoderExplain

/-! Finite search and survival of the true trial in §9.5. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderSearch
open DecoderTrials DecoderGeneric DecoderExplain DecoderOracle
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {ι : F →+* ℂ} {n m : ℕ}

abbrev Word (F : Type) [Field F] (n m : ℕ) := OrderedData F n (Fin m)
abbrev Candidate (F : Type) [Field F] (n : ℕ) := Scene F n (Fin 3)

/-- The trace contains one record for each retained view. -/
structure Hit (F : Type) [Field F] (n m : ℕ) where
  trial : Trial m n
  candidate : Candidate F n
  trace : List (DecoderOptions.Record candidate.world)

variable [CharZero F] (hn : 9 ≤ n) (O : Oracle.{0} ι) (R : Word F n m) (b c t : ℕ)

def check (w : Trial m n) (s : Candidate F n) : Option (Hit F n m) :=
  (run s.world R w.1 b c).map (fun ws => ⟨w,s,ws⟩)

def search : List (Hit F n m) :=
  (trials m n t).toList.flatMap fun w =>
    (candidates hn O (aligned R w)).filterMap (check R b c w)

theorem mem_search (z : Hit F n m) :
    z ∈ search hn O R b c t ↔
      z.trial ∈ trials m n t ∧
      z.candidate ∈ candidates hn O (aligned R z.trial) ∧
      run z.candidate.world R z.trial.1 b c = some z.trace := by
  rw [search,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hz⟩
    obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hz
    obtain ⟨ws,hr,rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨Finset.mem_toList.mp hw,hs,hr⟩
  · rintro ⟨hw,hs,hr⟩
    exact ⟨z.trial,Finset.mem_toList.mpr hw,List.mem_filterMap.mpr
      ⟨z.candidate,hs,by rw [check,hr]; rfl⟩⟩

theorem aligned_hit {z : Hit F n m} (hz : z ∈ search hn O R b c t) :
    z.candidate.ordered = aligned R z.trial ∧
    DecoderLift.IndependentTail z.candidate.camera (aligned R z.trial) := by
  have h := ((mem_search hn O R b c t z).mp hz).2.1
  unfold candidates at h
  rw [DecoderLift.mem_extendAll] at h
  exact h.2

theorem sound (hm : (n+1)*b + 2 + 2*t ≤ m) {z : Hit F n m}
    (hz : z ∈ search hn O R b c t) :
    z.trial.1.card = t ∧ Feasible z.candidate.world R z.trial.1 b c := by
  obtain ⟨hw,_,hr⟩ := (mem_search hn O R b c t z).mp hz
  have he := ((mem_trials z.trial.1 z.trial.2.1 z.trial.2.2).mp hw).1
  exact ⟨he,(run_iff_feasible z.candidate.world R z.trial.1 b c (by omega)).mp (by rw [hr]; rfl)⟩

/-- Recover the actual cameras and assignments saved by this run. -/
def explanation (hm : (n+1)*b + 2 + 2*t ≤ m) {z : Hit F n m}
    (hz : z ∈ search hn O R b c t) : Explanation z.candidate.world R z.trial.1 b c := by
  obtain ⟨hw,_,hr⟩ := (mem_search hn O R b c t z).mp hz
  have he := ((mem_trials z.trial.1 z.trial.2.1 z.trial.2.2).mp hw).1
  have hlt : z.trial.1.card < m := by omega
  have hne : Nonempty (Kept z.trial.1) := Fintype.card_pos_iff.mp (by simp [hlt])
  exact extract _ _ _ _ _ (Classical.choice hne) hr

/-- The adversary may use arbitrary occurrences, including repeated values. -/
def Attack (s : Scene F n (Fin m)) (B : Finset (Fin m)) (p : Fin m → LinePerm n) :=
  B.card ≤ t ∧
  (∀ i, (charges B (Occurrences.errors R s.ordered p) i).card ≤ b) ∧
  ∀ j ∉ B, (Occurrences.errors R s.ordered p j).card ≤ c

theorem survive (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b)
    {s : Scene F n (Fin m)} (hs : Captured hn ι s)
    {B : Finset (Fin m)} {p : Fin m → LinePerm n} (ha : Attack R b c t s B p) :
    ∃ z ∈ search hn O R b c t, B ⊆ z.trial.1 ∧ z.trial.2.2 = p ∘ z.trial.2.1 ∧
      (∀ j i, aligned R z.trial j i = s.ordered (z.trial.2.1 j) i) ∧
      z.candidate.world.toClass = s.world.toClass := by
  obtain ⟨E,hBE,v,hw,hy,hbud⟩ := true_trial hm hb ha.1 ha.2.1
  let w : Trial m n := (E,v,p ∘ v)
  obtain ⟨g,hg,he⟩ := hs O v (aligned R w) hy
  let a : Scene F n (Fin m) := g • s
  have hf : Feasible a.world R E b c := by
    refine ⟨a,rfl,p,?_⟩
    rw [show a.ordered = s.ordered from he]
    exact ⟨hbud,fun j hj => ha.2.2 j (fun h => hj (hBE h))⟩
  have hE := ((mem_trials E v (p ∘ v)).mp hw).1
  have hr := (run_iff_feasible a.world R E b c (by omega)).mpr hf
  let z : Hit F n m := ⟨w,a.restrict v,(run a.world R E b c).get hr⟩
  refine ⟨z,(mem_search hn O R b c t z).mpr ⟨hw,hg,?_⟩,hBE,rfl,hy,?_⟩
  · exact (Option.some_get hr).symm
  · exact (World.toClass_eq_iff.mpr ⟨g,1,rfl⟩).symm

def outputs := (search hn O R b c t).map fun z => z.candidate.world.toClass

def Survives (hn : 9 ≤ n) (ι : F →+* ℂ) (s : Scene F n (Fin m)) : Prop :=
  ∀ (O : Oracle.{0} ι) (R : Word F n m) (b c t : ℕ),
    (n+1)*b + 2 + 2*t ≤ m → 1 ≤ b →
    ∀ B p, Attack R b c t s B p → s.world.toClass ∈ outputs hn O R b c t

theorem of_captured {s : Scene F n (Fin m)} (hs : Captured hn ι s) :
    Survives hn ι s := by
  intro O R b c t hm hb B p ha
  obtain ⟨z,hz,_,_,_,he⟩ := survive hn O R b c t hm hb hs ha
  exact List.mem_map.mpr ⟨z,hz,he⟩

open DecoderRestriction

theorem generic_complex (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (atlas ℂ n m).topology
      {x | ∀ s : Scene ℂ n (Fin m), s.toSource = x → Survives hn (RingHom.id ℂ) s}
      (validSet ℂ n (Fin m)) :=
  (DecoderGeneric.generic_complex hn m).mono fun _ hx s he => of_captured hn (hx.2 s he)

theorem generic_real (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (atlas ℝ n m).topology
      {x | ∀ s : Scene ℝ n (Fin m), s.toSource = x → Survives hn Complex.ofRealHom s}
      (validSet ℝ n (Fin m)) :=
  (DecoderGeneric.generic_real hn m).mono fun _ hx s he => of_captured hn (hx.2 s he)

open DecoderKernel DecoderGrid

def rawGrid (w : World F n) (row : Fin n → ImageLine F) (S : Finset (Fin n))
    (p : LinePerm n) :=
  let x := DecoderOptions.frame w
  let P := tests x (basis x (row ∘ p) S)
  grid (Fin (Module.finrank F (kernel x (row ∘ p) S))) F (bound P)

/-- Include rejected grid points and every table prefix, even the empty one. -/
def VerifyJobs (w : World F n) (R : Word F n m) (E : Finset (Fin m)) (b c : ℕ) : Type :=
  let rows := Finset.univ.toList.map (options w R E c)
  (Σ j : Kept E, (Σ S : Finset (Fin n), Σ p : LinePerm n, ↥(rawGrid w (R j.val) S p))
    ⊕ Fin (options w R E c j).length) ⊕
  (Σ k : Fin (rows.length+1),
    Fin (DecoderBudget.table DecoderOptions.Record.mask b (rows.take k.val).reverse).length ×
      Option (Fin (2^n)))

theorem finite_verify (w : World F n) (E : Finset (Fin m)) :
    Finite (VerifyJobs w R E b c) := by
  unfold VerifyJobs
  infer_instance

/-- List indices distinguish repeated returns. A pivot job exists even if
the oracle returns no roots. -/
def Work : Type :=
  Σ w : {w : Trial m n // w.1.card = t ∧ ∀ j, w.2.1 j ∉ w.1},
    let y := aligned R w.val
    let h := fun j => y j ∘ Fin.castLEEmb hn
    let cs := candidates hn O y
    Unit ⊕ Bundle.Pivot ⊕ Fin (DecoderNine.roots (DecoderNine.input h) O).length ⊕
      Fin (DecoderNine.decode O h).length ⊕
      (Σ i : Fin cs.length, Unit ⊕ VerifyJobs (cs.get i).world R w.val.1 b c)

theorem finite_work : Finite (Work hn O R b c t) := by
  let : Finite {w : Trial m n // w.1.card = t ∧ ∀ j, w.2.1 j ∉ w.1} :=
    (finite_trials m n t).to_subtype
  let := fun (w : World F n) (E : Finset (Fin m)) => finite_verify R b c w E
  unfold Work
  infer_instance

theorem points_subset (w : World F n) (row : Fin n → ImageLine F) (S : Finset (Fin n))
    (p : LinePerm n) : DecoderOptions.points w row S p ⊆ rawGrid w row S p :=
  Finset.filter_subset _ _

theorem verify_bounds (w : World F n) (E : Finset (Fin m)) :
    (∀ j, (options w R E c j).length ≤ 2^n) ∧
    ∀ k : ℕ, (DecoderBudget.table DecoderOptions.Record.mask b
      ((Finset.univ.toList.map (options w R E c)).take k).reverse).length ≤ (b+1)^n :=
  ⟨fun j => DecoderOptions.length_le w (R j.val) c,
   fun _ => DecoderBudget.state_bound _ _ _⟩

omit [CharZero F] in
theorem candidate_bound (w : Trial m n) :
    (candidates hn O (aligned R w)).length ≤
      (DecoderNine.decode O (fun j => aligned R w j ∘ Fin.castLEEmb hn)).length :=
  DecoderLift.length_extendAll hn _ _

theorem output_sound (hm : (n+1)*b + 2 + 2*t ≤ m) {x}
    (hx : x ∈ outputs hn O R b c t) :
    ∃ z ∈ search hn O R b c t, z.candidate.world.toClass = x ∧
      z.trial.1.card = t ∧ Feasible z.candidate.world R z.trial.1 b c := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact ⟨z,hz,rfl,sound hn O R b c t hm hz⟩

end Unlabeled.DecoderSearch
