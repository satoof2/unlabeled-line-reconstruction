module

public import Unlabeled.WeightedErrors
public import Unlabeled.CameraDistance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.CappedWeight
open Finset CappedErrors
open Occurrences (errors)
open scoped Classical MatrixGroups

variable {n m b c d : ℕ}
section Counting
variable {V : Type*} {R C D : Fin m → Fin n → V}
  (A : CappedExplanation R C b c) (B : CappedExplanation R D b d)

def fee (i : Fin n) (j : Fin m) : ℕ :=
  (errors R C A.assign j).card + if i ∈ errors R C A.assign j then 1 else 0

def weight (i : Fin n) := ∑ j, (fee A i j + fee B i j)

theorem side_bound (i : Fin n) : ∑ j, fee A i j ≤ (n+1)*b := by
  have h := total A
  simp only [charged_card] at h
  have hi := A.budget i
  rw [card_filter] at hi
  unfold fee
  rw [sum_add_distrib,add_mul,one_mul]
  exact Nat.add_le_add h hi

theorem upper (i : Fin n) : weight A B i ≤ 2*((n+1)*b) := by
  rw [weight,sum_add_distrib,two_mul]
  exact Nat.add_le_add (side_bound A i) (side_bound B i)

theorem actual_cap (j : Fin m) :
    deficit A B j ≤ (errors R C A.assign j).card + (errors R D B.assign j).card := by
  rw [← charged_card A,← charged_card B]
  exact card_union_le _ _

theorem deficit_fee (i : Fin n) (j : Fin m) :
    deficit A B j ≤ fee A i j + fee B i j := by
  have := actual_cap A B j
  unfold fee; omega

theorem clean_range {j : Fin m} (h : (errors R C A.assign j).card = 0) :
    R j ∘ A.assign j = C j := by
  funext k
  by_contra hn
  have hh : k ∈ errors R C A.assign j := mem_filter.mpr ⟨mem_univ _,hn⟩
  rw [card_eq_zero.mp h] at hh
  exact notMem_empty _ hh

theorem forced {i : Fin n} {j : Fin m}
    (fix : ∀ k, k ≠ i → C j k = D j k) (ne : C j i ≠ D j i)
    (h : (errors R C A.assign j).card = 0) : i ∈ errors R D B.assign j := by
  obtain ⟨k,hk⟩ := (A.assign j).surjective (B.assign j i)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have e : R j (A.assign j k) = C j k := congrFun (clean_range A h) k
  rw [← hk,e]
  by_cases hi : k = i
  · exact hi ▸ ne
  · rw [fix k hi]
    exact (B.clean j).ne hi

theorem forced_cost {i : Fin n} {j : Fin m} (h : i ∈ errors R C A.assign j) :
    2 ≤ fee A i j := by
  have := card_pos.mpr (show (errors R C A.assign j).Nonempty from ⟨_,h⟩)
  rw [fee,ite_eq_left h]; omega

theorem local_lower {i : Fin n} {j : Fin m}
    (fix : ∀ k, k ≠ i → C j k = D j k) (ne : C j i ≠ D j i) :
    2 ≤ fee A i j + fee B i j := by
  by_cases ha : (errors R C A.assign j).card = 0
  · exact (forced_cost B (forced A B fix ne ha)).trans (Nat.le_add_left _ _)
  by_cases hb : (errors R D B.assign j).card = 0
  · exact (forced_cost A (forced B A (fun k hk => (fix k hk).symm) ne.symm hb)).trans
      (Nat.le_add_right _ _)
  unfold fee; omega

theorem cap_one {i : Fin n} {j : Fin m}
    (fix : ∀ k, k ≠ i → C j k = D j k)
    (eq : (if C j i = D j i then 0 else 2) = fee A i j + fee B i j) :
    (errors R C A.assign j).card ≤ 1 := by
  by_contra! ha
  have hb : (errors R D B.assign j).card = 0 := by unfold fee at eq; split at eq <;> omega
  by_cases he : C j i = D j i
  · rw [ite_eq_left he] at eq; unfold fee at eq; omega
  have hi := forced B A (fun k hk => (fix k hk).symm) (Ne.symm he) hb
  rw [ite_eq_right he,fee,ite_eq_left hi] at eq
  omega

end Counting

variable {K : Type*} [Field K] {s t : Scene K n (Fin m)}
  {R : OrderedData K n (Fin m)} {i : Fin n}

structure LocalGeometry (s t : Scene K n (Fin m)) (i : Fin n) : Prop where
  fixed : ∀ k, k ≠ i → s.world k = t.world k
  identify : ∀ (j : Fin m) (u v : Fin 6 ↪ Fin n), (∀ k, v k ≠ i) →
    (∀ k, s.ordered j (u k) = t.ordered j (v k)) → s.camera j = t.camera j
  few : (univ.filter fun j => s.camera j = t.camera j ∧
    s.ordered j i = t.ordered j i).card ≤ 1

theorem image_eq {s t : Scene K n (Fin m)} {j : Fin m} {k : Fin n}
    (hc : s.camera j = t.camera j) (hw : s.world k = t.world k) :
    s.ordered j k = t.ordered j k := by
  unfold Scene.ordered Valid.ordered
  congr 1

variable (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b d)

theorem identify_low (hn : 9 ≤ n) (G : LocalGeometry s t i)
    (j : Fin m) (h : deficit A B j ≤ 2) : s.camera j = t.camera j := by
  let T := (matched A B j).erase ((partner A B j).symm i)
  have ht : 6 ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    have he := matched_card_eq A B j
    unfold T
    by_cases hi : (partner A B j).symm i ∈ matched A B j
    · rw [card_erase_of_mem hi]; omega
    · rw [erase_eq_of_notMem hi]; omega
  let u : Fin 6 ↪ Fin n := ((Fin.castLEEmb ht).trans
    (Fintype.equivFin T).symm.toEmbedding).trans (Function.Embedding.subtype _)
  have hu (k) : u k ∈ T := ((Fintype.equivFin T).symm (Fin.castLEEmb ht k)).property
  refine G.identify j u (u.trans (partner A B j).toEmbedding) ?_ ?_
  · intro k he
    exact (mem_erase.mp (hu k)).1 ((partner A B j).eq_symm_apply.mpr he)
  · intro k
    exact agree A B j ⟨u k,(mem_erase.mp (hu k)).2⟩


def exceptional (s t : Scene K n (Fin m)) (i : Fin n) :=
  univ.filter fun j => s.camera j = t.camera j ∧ s.ordered j i = t.ordered j i

def floorFee (s t : Scene K n (Fin m)) (i : Fin n) (j : Fin m) : ℕ :=
  if j ∈ exceptional s t i then 0 else 2

theorem view_bound (hn : 9 ≤ n) (G : LocalGeometry s t i) (j : Fin m) :
    floorFee s t i j ≤ fee A i j + fee B i j := by
  have h := deficit_fee A B i j
  unfold floorFee
  split
  · exact Nat.zero_le _
  · next he =>
    by_cases hd : deficit A B j ≤ 2
    · have hc := identify_low A B hn G j hd
      exact local_lower A B (fun k hk => image_eq hc (G.fixed k hk))
        (fun eq => he (mem_filter.mpr ⟨mem_univ _,hc,eq⟩))
    · omega

theorem floor_sum (s t : Scene K n (Fin m)) (i : Fin n) :
    (∑ j, floorFee s t i j) + 2*(exceptional s t i).card = 2*m := by
  have he : (univ.filter fun j => j ∈ exceptional s t i) = exceptional s t i := by ext; simp
  rw [← he,card_filter,mul_sum,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, 2 := sum_congr rfl fun j _ => by unfold floorFee; split <;> simp_all
    _ = _ := by simp [Nat.mul_comm]

theorem bounds (hn : 9 ≤ n) (G : LocalGeometry s t i) :
    2*(m-1) ≤ weight A B i ∧ weight A B i ≤ 2*((n+1)*b) := by
  have h : (∑ j, floorFee s t i j) ≤ weight A B i :=
    sum_le_sum fun j _ => view_bound A B hn G j
  have he := floor_sum s t i
  have hf : (exceptional s t i).card ≤ 1 := G.few
  exact ⟨by omega,upper A B i⟩

theorem equality (hn : 9 ≤ n) (G : LocalGeometry s t i) (hm : m = m0 n b) :
    (exceptional s t i).card = 1 ∧
    ∀ j, floorFee s t i j = fee A i j + fee B i j := by
  have le : ∀ j ∈ univ, floorFee s t i j ≤ fee A i j + fee B i j :=
    fun j _ => view_bound A B hn G j
  have h := sum_le_sum le
  have he := floor_sum s t i
  have hf : (exceptional s t i).card ≤ 1 := G.few
  have hu := upper A B i
  unfold weight at hu
  unfold m0 at hm
  exact ⟨by omega,fun j => (sum_eq_sum_iff_of_le le).mp (by omega) j (mem_univ _)⟩

structure Boundary (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b d)
    (i : Fin n) : Prop where
  cameras : s.camera = t.camera
  left : ∀ j, (errors R s.ordered A.assign j).card ≤ 1
  right : ∀ j, (errors R t.ordered B.assign j).card ≤ 1
  fixed : ∀ j k, k ≠ i → s.ordered j k = t.ordered j k
  one : Occurrences.coincidences s.ordered t.ordered i = 1
  exact_cost : ∀ j, (if s.ordered j i = t.ordered j i then 0 else 2) = fee A i j + fee B i j

theorem boundary (hn : 9 ≤ n) (G : LocalGeometry s t i) (hm : m = m0 n b) :
    Boundary A B i := by
  obtain ⟨h1,h⟩ := equality A B hn G hm
  have hc (j) : s.camera j = t.camera j := by
    apply identify_low A B hn G j
    apply (deficit_fee A B i j).trans
    rw [← h,floorFee]; split <;> decide
  have fix (j k) (hk : k ≠ i) := image_eq (hc j) (G.fixed k hk)
  have eq (j) : (if s.ordered j i = t.ordered j i then 0 else 2) = fee A i j + fee B i j := by
    simpa [floorFee,exceptional,hc j] using h j
  refine ⟨funext hc,fun j => cap_one A B (fix j) (eq j),?_,fix,?_,eq⟩
  · intro j
    apply cap_one B A (i := i) (fun k hk => (fix j k hk).symm)
    rw [eq_comm (a := t.ordered j i),add_comm]
    exact eq j
  · simpa [Occurrences.coincidences,exceptional,funext hc] using h1


theorem sharp (H : Boundary A B i) (hm : m = m0 n b) :
    (∀ k, Occurrences.uses (A.toExplanation H.left) k = b) ∧
    (∀ k, Occurrences.uses (B.toExplanation H.right) k = b) ∧
    ∀ j, Function.Injective (R j) ∧
      ((errors R s.ordered A.assign j).Nonempty →
        Set.range (R j) \ Set.range (s.ordered j) = {t.ordered j i}) := by
  let L := A.toExplanation H.left
  let M := B.toExplanation H.right
  obtain ⟨_,hl,hr,eq⟩ := Occurrences.sharp L M H.fixed H.one.le
    ((Fintype.card_fin m).trans hm)
  exact ⟨hl,hr,fun j => ⟨Occurrences.received_injective L M H.fixed (eq j),
    Occurrences.new_values L M H.fixed (eq j)⟩⟩

theorem rows (H : Boundary A B i) (hm : m = m0 n b) :
    let L := errors R s.ordered A.assign
    let M := errors R t.ordered B.assign
    (univ.filter fun j => L j = ∅ ∧ M j = ∅).card = 1 ∧
    (univ.filter fun j => L j = {i} ∧ M j = ∅).card = b ∧
    (univ.filter fun j => L j = ∅ ∧ M j = {i}).card = b ∧
    ∀ k, k ≠ i → (univ.filter fun j => L j = {k} ∧ M j = {k}).card = b :=
  Occurrences.row_counts (A.toExplanation H.left) (B.toExplanation H.right)
    H.fixed H.one.le ((Fintype.card_fin m).trans hm)

/-- Equality of multisets means equality after permuting the occurrence slots. -/
def Changed (R C : OrderedData K n (Fin m)) (j : Fin m) :=
  ¬ ∃ π : LinePerm n, R j ∘ π = C j

def changed (R C : OrderedData K n (Fin m)) :=
  univ.filter (Changed R C)

theorem minimum (j : Fin m) :
    (if Changed R s.ordered j then 1 else 0) ≤ (charged A j).card := by
  rw [charged_card]
  split
  · next h =>
    by_contra! he
    exact h ⟨A.assign j,clean_range A (by omega)⟩
  · exact Nat.zero_le _

include A in
theorem changed_le : (changed R s.ordered).card ≤ n*b := by
  rw [changed,card_filter]
  exact (sum_le_sum fun j _ => minimum A j).trans (total A)

theorem changed_count (H : Boundary A B i) (hm : m = m0 n b) :
    (changed R s.ordered).card = n*b ∧
    ∀ j ∈ changed R s.ordered, Set.range (R j) \ Set.range (s.ordered j) = {t.ordered j i} := by
  obtain ⟨hc,hv⟩ := Occurrences.changed_count (A.toExplanation H.left)
    (B.toExplanation H.right) H.fixed H.one.le ((Fintype.card_fin m).trans hm)
  let T := univ.filter fun j => Set.range (R j) ≠ Set.range (s.ordered j)
  have sub : T ⊆ changed R s.ordered := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨π,hπ⟩
    exact (mem_filter.mp hj).2 (by rw [← hπ,Set.range_comp,π.surjective.range_eq,Set.image_univ])
  have eq := eq_of_subset_of_card_le sub ((changed_le A).trans_eq hc.symm)
  rw [← eq]
  exact ⟨hc,fun j hj => hv j (mem_filter.mp hj).2⟩

theorem charged_exact (hc : (changed R s.ordered).card = n*b) (j : Fin m) :
    (if Changed R s.ordered j then 1 else 0) = (charged A j).card := by
  have le := fun j (_ : j ∈ (univ : Finset (Fin m))) => minimum A j
  apply (sum_eq_sum_iff_of_le le).mp _ j (mem_univ _)
  rw [changed,card_filter] at hc
  exact le_antisymm (sum_le_sum le) ((total A).trans_eq hc.symm)

section Third
variable {u : Scene K n (Fin m)} {e : ℕ}
    (T : SceneCappedExplanation u R b e)

include A in
theorem change_cost (hw : u.world = s.world)
    (hr : ∀ j, CameraDistance.Rigid (s.valid j)) (j : Fin m)
    (hd : u.camera j ≠ s.camera j) :
    n-5 ≤ (charged A j).card + (charged T j).card := by
  have h : n-5 ≤ deficit A T j :=
    CameraDistance.cost (A.weakenCap (le_max_left c e)) (T.weakenCap (le_max_right c e))
      hw j (hr j) hd
  exact h.trans (card_union_le _ _)

include A in
theorem third_cost (hw : u.world = s.world)
    (hr : ∀ j, CameraDistance.Rigid (s.valid j))
    (hc : (changed R s.ordered).card = n*b)
    (j : Fin m) (hd : u.camera j ≠ s.camera j) :
    (if Changed R s.ordered j then n-6 else n-5) ≤ (charged T j).card := by
  have H := change_cost A T hw hr j hd
  rw [← charged_exact A hc] at H
  split <;> split at H <;> first | contradiction | omega

include A in
theorem third_lower (hn : 9 ≤ n) (hw : u.world = s.world)
    (hr : ∀ j, CameraDistance.Rigid (s.valid j))
    (hc : (changed R s.ordered).card = n*b) (j : Fin m) :
    (if Changed R s.ordered j then 1 else 0) + (if u.camera j ≠ s.camera j then 1 else 0)
      ≤ (charged T j).card := by
  by_cases hd : u.camera j = s.camera j
  · have eq : u.ordered j = s.ordered j := funext fun k =>
      image_eq hd (congrFun hw k)
    simpa [hd,eq,Changed] using minimum T j
  · have h := third_cost A T hw hr hc j hd
    split_ifs at * <;> omega

include A T in
theorem same_cameras (hn : 9 ≤ n) (hw : u.world = s.world)
    (hr : ∀ j, CameraDistance.Rigid (s.valid j))
    (hc : (changed R s.ordered).card = n*b) : u.camera = s.camera := by
  have h := (sum_le_sum (s := univ) fun j _ => third_lower A T hn hw hr hc j).trans (total T)
  rw [sum_add_distrib,← card_filter,← card_filter] at h
  rw [changed] at hc
  rw [hc] at h
  have he : (univ.filter fun j => u.camera j ≠ s.camera j) = ∅ :=
    card_eq_zero.mp (by omega)
  funext j
  by_contra hn'
  have hm : j ∈ univ.filter (fun k => u.camera k ≠ s.camera k) := mem_filter.mpr ⟨mem_univ j,hn'⟩
  rw [he] at hm
  exact notMem_empty _ hm

include A T in
theorem third (hn : 9 ≤ n) (hg : CameraDistance.Good s)
    (hc : (changed R s.ordered).card = n*b)
    (hw : u.world.toClass = s.world.toClass) :
    ∃! a, CameraDistance.Align s u a ∧ (a.1 • u.rename a.2).camera = s.camera := by
  obtain ⟨a,ha,hu⟩ := CameraDistance.unique_alignment hg.1 hw
  refine ⟨a,⟨ha,?_⟩,fun y hy => hu _ hy.1⟩
  have E : SceneCappedExplanation (a.1 • u.rename a.2) R b e := by
    unfold SceneCappedExplanation
    rw [Scene.ordered_smul,Scene.ordered_rename]
    exact T.renameLabels a.2
  exact same_cameras A E hn ha.symm hg.2 hc

include A B T in
theorem third_at_boundary (hn : 9 ≤ n) (hg : CameraDistance.Good s)
    (G : LocalGeometry s t i) (hm : m = m0 n b)
    (hw : u.world.toClass = s.world.toClass) :
    ∃! a, CameraDistance.Align s u a ∧ (a.1 • u.rename a.2).camera = s.camera := by
  exact third A T hn hg (changed_count A B (boundary A B hn G hm) hm).1 hw

end Third
end Unlabeled.CappedWeight

