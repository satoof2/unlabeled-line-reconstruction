module

public import Mathlib.Data.List.Sigma
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Budget DP for §9.5. A record carries its own witness, with no equality
test needed on witnesses. Internally the latest view comes first. -/
@[expose] public section
namespace Unlabeled.DecoderBudget

abbrev State (n : ℕ) := Fin n → ℕ
abbrev Trace (n : ℕ) (W : Type*) := List (State n × W)
abbrev Entry (n : ℕ) (W : Type*) := Σ _ : State n, Trace n W

variable {n : ℕ} {W V : Type*} (mask : W → Finset (Fin n)) (b : ℕ)

def addCost (d : State n) (w : W) : State n :=
  fun i => d i + if i ∈ mask w then 1 else 0

def total : List W → State n
  | [] => fun _ => 0
  | w :: ws => addCost mask (total ws) w

def Fits (b : ℕ) (d : State n) : Prop := ∀ i, d i ≤ b

instance (d : State n) : Decidable (Fits b d) := by unfold Fits; infer_instance

def extend (e : Entry n W) (w : W) : Entry n W :=
  ⟨addCost mask e.1 w, (e.1,w) :: e.2⟩

def candidates (t : List (Entry n W)) (r : List W) :=
  (t.flatMap fun e => r.map (extend mask e)).filter fun e => decide (Fits b e.1)

def table : List (List W) → List (Entry n W)
  | [] => [⟨fun _ => 0, []⟩]
  | r :: rs => (candidates mask b (table rs) r).dedupKeys

theorem unique_keys (rs : List (List W)) : (table mask b rs).NodupKeys := by
  cases rs with
  | nil => simp [table, List.NodupKeys, List.keys]
  | cons => exact List.nodupKeys_dedupKeys _

theorem step {rs : List (List W)} {r : List W} {e : Entry n W}
    (h : e ∈ table mask b (r :: rs)) :
    Fits b e.1 ∧ ∃ p ∈ table mask b rs, ∃ w ∈ r, extend mask p w = e := by
  obtain ⟨d,t⟩ := e
  have hl := List.mem_dlookup (unique_keys mask b (r :: rs)) h
  rw [table, List.dlookup_dedupKeys] at hl
  obtain ⟨hm,hf⟩ := List.mem_filter.mp (List.of_mem_dlookup hl)
  obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp hm
  exact ⟨of_decide_eq_true hf,p,hp,List.mem_map.mp hw⟩

/-- Each link saves a genuine previous state and a record from this view. -/
inductive Valid : List (List W) → State n → Trace n W → Prop
  | nil : Valid [] (fun _ => 0) []
  | cons {rs r d t w} : Valid rs d t → w ∈ r → Fits b (addCost mask d w) →
      Valid (r :: rs) (addCost mask d w) ((d,w) :: t)

theorem sound {rs : List (List W)} {e : Entry n W} (h : e ∈ table mask b rs) :
    Valid mask b rs e.1 e.2 := by
  induction rs generalizing e with
  | nil =>
    rw [table,List.mem_singleton] at h
    subst e
    exact .nil
  | cons r rs ih =>
    obtain ⟨hf,p,hp,w,hw,rfl⟩ := step mask b h
    exact .cons (ih hp) hw hf

def Choices (rs : List (List W)) (ws : List W) :=
  List.Forall₂ (fun r w => w ∈ r) rs ws

theorem trace_spec {rs : List (List W)} {d : State n} {t : Trace n W}
    (h : Valid mask b rs d t) :
    Fits b d ∧ Choices rs (t.map Prod.snd) ∧ total mask (t.map Prod.snd) = d := by
  induction h with
  | nil => exact ⟨fun _ => Nat.zero_le _, .nil, rfl⟩
  | cons _ hw hf ih =>
    refine ⟨hf, .cons hw ih.2.1, ?_⟩
    rw [List.map_cons,total,ih.2.2]

theorem complete {rs : List (List W)} {ws : List W} (h : Choices rs ws)
    (hf : Fits b (total mask ws)) : total mask ws ∈ (table mask b rs).keys := by
  unfold Choices at h
  induction h with
  | nil => exact List.mem_keys.mpr ⟨[], List.mem_cons_self⟩
  | @cons r w rs ws hw _ ih =>
    have hp : Fits b (total mask ws) := fun i =>
      le_trans (Nat.le_add_right _ _) (hf i)
    obtain ⟨t,ht⟩ := List.mem_keys.mp (ih hp)
    rw [table, ← List.dlookup_isSome, List.dlookup_dedupKeys, List.dlookup_isSome]
    apply List.mem_keys_of_mem (s := extend mask ⟨total mask ws,t⟩ w)
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨_,ht,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,decide_eq_true hf⟩

theorem reachable_iff (rs : List (List W)) (d : State n) :
    d ∈ (table mask b rs).keys ↔ Fits b d ∧ ∃ ws, Choices rs ws ∧ total mask ws = d := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := List.mem_keys.mp h
    obtain ⟨hf,hw⟩ := trace_spec mask b (sound mask b ht)
    exact ⟨hf,_,hw⟩
  · rintro ⟨hf,ws,hw,rfl⟩
    exact complete mask b hw hf

theorem state_bound (rs : List (List W)) : (table mask b rs).length ≤ (b+1)^n := by
  let box := (Finset.univ : Finset (Fin n → Fin (b+1))).image
    (fun f i => (f i).val)
  have hs : (table mask b rs).keys.toFinset ⊆ box := by
    intro d hd
    have h := ((reachable_iff mask b rs d).mp (List.mem_toFinset.mp hd)).1
    exact Finset.mem_image.mpr ⟨fun i => ⟨d i,Nat.lt_succ_of_le (h i)⟩,
      Finset.mem_univ _,rfl⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (unique_keys mask b rs)] at hc
  simpa [List.keys, Fintype.card_fun] using hc

theorem total_append (xs ys : List W) (i : Fin n) :
    total mask (xs ++ ys) i = total mask xs i + total mask ys i := by
  induction xs with
  | nil => simp [total]
  | cons w xs ih =>
    simp only [List.cons_append,total,addCost,ih]
    omega

theorem total_reverse (xs : List W) : total mask xs.reverse = total mask xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    funext i
    rw [List.reverse_cons,total_append,ih]
    simp [total,addCost]

/-- Process the input views in order and read the saved links backwards. -/
def decode (rs : List (List W)) : Option (List W) :=
  (table mask b rs.reverse).head?.map fun e => (e.2.map Prod.snd).reverse

theorem decode_sound {rs : List (List W)} {ws : List W}
    (h : decode mask b rs = some ws) : Choices rs ws ∧ Fits b (total mask ws) := by
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
  have hm : e ∈ table mask b rs.reverse := List.mem_of_mem_head? he
  obtain ⟨hf,hw,ht⟩ := trace_spec mask b (sound mask b hm)
  constructor
  · apply List.forall₂_reverse_iff.mp
    rw [List.reverse_reverse]
    exact hw
  · rw [total_reverse,ht]
    exact hf

theorem decode_iff (rs : List (List W)) :
    (decode mask b rs).isSome ↔ ∃ ws, Choices rs ws ∧ Fits b (total mask ws) := by
  constructor
  · intro h
    exact ⟨_,decode_sound mask b (Option.some_get h).symm⟩
  · rintro ⟨ws,hw,hf⟩
    have hr : Choices rs.reverse ws.reverse := List.forall₂_reverse_iff.mpr hw
    have hm := complete mask b hr (by rwa [total_reverse])
    obtain ⟨t,ht⟩ := List.mem_keys.mp hm
    unfold decode
    cases he : table mask b rs.reverse with
    | nil => rw [he] at ht; contradiction
    | cons => rfl

/-- A finite set of surviving views supplies a repetition-free order. -/
theorem view_order (views : Finset V) :
    views.toList.Nodup ∧ ∀ v, v ∈ views.toList ↔ v ∈ views :=
  ⟨views.nodup_toList, fun _ => Finset.mem_toList⟩

theorem prefix_iff (records : V → List W) (order : List V) (k : ℕ) (d : State n) :
    let rs := (order.take k).map records
    d ∈ (table mask b rs.reverse).keys ↔
      Fits b d ∧ ∃ ws, Choices rs ws ∧ total mask ws = d := by
  intro rs
  rw [reachable_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ws,hw,rfl⟩
    refine ⟨ws.reverse, List.forall₂_reverse_iff.mp ?_, total_reverse mask ws⟩
    rwa [List.reverse_reverse]
  · rintro ⟨ws,hw,rfl⟩
    exact ⟨ws.reverse,List.forall₂_reverse_iff.mpr hw,total_reverse mask ws⟩

end Unlabeled.DecoderBudget
