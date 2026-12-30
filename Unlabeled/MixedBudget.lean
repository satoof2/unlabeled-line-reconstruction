module

public import Unlabeled.Errors
public import Unlabeled.CappedErrors
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.MixedBudget
open Finset Errors Occurrences CappedErrors Complete DecoderRestriction
open scoped Classical

variable {F : Type} [Field F] {n m k t b c : ℕ}
abbrev Received (F : Type) [Field F] (n m : ℕ) := Fin m → Fin n → ImageLine F
variable {s u : Clean F n m} {R : Received F n m}

def charges (s : Clean F n m) (R : Received F n m) (E : Finset (Fin m))
    (p : Fin m → LinePerm n) (i : Fin n) :=
  univ.filter fun j => j ∉ E ∧ i ∈ errors R s.ordered p j

structure Mixed (s : Clean F n m) (R : Received F n m) (b c t : ℕ) where
  E : Finset (Fin m)
  size : E.card ≤ t
  assign : Fin m → LinePerm n
  view : ∀ j ∉ E, (errors R s.ordered assign j).card ≤ c
  budget : ∀ i, (charges s R E assign i).card ≤ b

def pull (d : Fin k ↪ Fin m) (E : Finset (Fin m)) := univ.filter fun j => d j ∈ E

@[simp] theorem mem_pull (d : Fin k ↪ Fin m) (E : Finset (Fin m)) (j) :
    j ∈ pull d E ↔ d j ∈ E := by simp [pull]

theorem pull_le (d : Fin k ↪ Fin m) (E : Finset (Fin m)) : (pull d E).card ≤ E.card := by
  rw [← card_map (f := d) (s := pull d E)]
  exact card_le_card (by rintro _ h; obtain ⟨j,hj,rfl⟩ := mem_map.mp h; exact (mem_pull ..).mp hj)

theorem charges_pull (d : Fin k ↪ Fin m) (E : Finset (Fin m)) (p : Fin m → LinePerm n)
    (i : Fin n) : charges (s.restrict d) (R ∘ d) (pull d E) (p ∘ d) i =
      pull d (charges s R E p i) := by
  ext j
  simp only [charges,mem_filter,mem_univ,true_and,mem_pull]
  rfl

def Mixed.restrict (A : Mixed s R b c t) (d : Fin k ↪ Fin m) :
    Mixed (s.restrict d) (R ∘ d) b c t where
  E := pull d A.E
  size := (pull_le d _).trans A.size
  assign := A.assign ∘ d
  view j hj := A.view _ (fun h => hj ((mem_pull ..).mpr h))
  budget i := by rw [charges_pull]; exact (pull_le d _).trans (A.budget i)

def Mixed.capped (A : Mixed s R b c t) (d : Fin k ↪ Fin m) (h : ∀ j, d j ∉ A.E) :
    SceneCappedExplanation (s.restrict d) (R ∘ d) b c := by
  refine CappedErrors.ofScene _ _ (A.assign ∘ d) (fun j => A.view _ (h j)) ?_
  intro i
  have H := (A.restrict d).budget i
  change (charges _ _ (pull d A.E) (A.assign ∘ d) i).card ≤ b at H
  apply le_trans _ H
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun e => h j ((mem_pull ..).mp e),(mem_filter.mp hj).2⟩

theorem common (A : Mixed s R b c t) (B : Mixed u R b c t) (hm : k + 2*t ≤ m) :
    ∃ d : Fin k ↪ Fin m, (∀ j, d j ∉ A.E ∧ d j ∉ B.E) ∧
      Nonempty (SceneCappedExplanation (s.restrict d) (R ∘ d) b c) ∧
      Nonempty (SceneCappedExplanation (u.restrict d) (R ∘ d) b c) := by
  let S := univ \ (A.E ∪ B.E)
  have hs : k ≤ S.card := by
    rw [show S = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le A.E B.E
    have := A.size
    have := B.size
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥S by simpa using hs)
  let d := e.trans (Function.Embedding.subtype (· ∈ S))
  have h (j) : d j ∉ A.E ∧ d j ∉ B.E :=
    not_or.mp fun h => (mem_sdiff.mp (e j).property).2 (mem_union.mpr h)
  exact ⟨d,h,⟨A.capped d fun j => (h j).1⟩,⟨B.capped d fun j => (h j).2⟩⟩

def bag (x : Fin n → ImageLine F) := (univ : Finset (Fin n)).val.map x

theorem bag_iff (x y : Fin n → ImageLine F) (hy : Function.Injective y) :
    bag x = bag y ↔ ∃ p : LinePerm n, ∀ i, x (p i) = y i := by
  constructor
  · intro h
    have H (i) : ∃ j, x j = y i := by
      have he : y i ∈ bag x := h.symm ▸ (show y i ∈ bag y from
        Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
      obtain ⟨j,_,e⟩ := Multiset.mem_map.mp he
      exact ⟨j,e⟩
    choose p hp using H
    have hi : Function.Injective p := fun i j e => hy ((hp i).symm.trans
      ((congrArg x e).trans (hp j)))
    exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩
  · rintro ⟨p,h⟩
    rw [show y = x ∘ p from (funext h).symm,bag,bag,← Multiset.map_map,
      Multiset.map_univ_val_equiv]

theorem Mixed.exact (A : Mixed s R 0 c t) (j) (hj : j ∉ A.E) (i) :
    R j (A.assign j i) = s.ordered j i := by
  by_contra h
  have H : j ∈ charges s R A.E A.assign i :=
    mem_filter.mpr ⟨mem_univ _,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact (Nat.not_lt_of_ge (A.budget i)) (card_pos.mpr ⟨_,H⟩)

theorem zero_iff : Nonempty (Mixed s R 0 c t) ↔
    ∃ E : Finset (Fin m), E.card ≤ t ∧ ∀ j ∉ E, bag (R j) = bag (s.ordered j) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨A.E,A.size,fun j hj => (bag_iff _ _ (s.valid j).ordered_injective).mpr
      ⟨A.assign j,A.exact j hj⟩⟩
  rintro ⟨E,he,H⟩
  have aux (j) : ∃ p : LinePerm n, j ∉ E → ∀ i, R j (p i) = s.ordered j i := by
    by_cases h : j ∈ E
    · exact ⟨1,fun e => (e h).elim⟩
    obtain ⟨p,hp⟩ := (bag_iff _ _ (s.valid j).ordered_injective).mp (H j h)
    exact ⟨p,fun _ => hp⟩
  choose p hp using aux
  have emp (j) (hj : j ∉ E) : errors R s.ordered p j = ∅ := by
    ext i; simp [errors,hp j hj i]
  refine ⟨⟨E,he,p,fun j hj => by simp [emp j hj],fun i => ?_⟩⟩
  suffices charges s R E p i = ∅ by simp [this]
  exact eq_empty_of_forall_notMem fun j h => by
    obtain ⟨_,hj,hi⟩ := mem_filter.mp h
    simp [emp j hj] at hi

def forget (R : Received F n m) : Word F m := fun j => (bag (R j)).toFinset

theorem forget_clean (s : Clean F n m) : forget s.ordered = s.observation := by
  funext j
  ext x
  rw [forget,Multiset.mem_toFinset,bag,Multiset.mem_map]
  change _ ↔ x ∈ (s.valid j).observation
  rw [Valid.mem_observation]
  simp [Scene.ordered]

theorem Mixed.distance (A : Mixed s R 0 c t) :
    hammingDist s.observation (forget R) ≤ t := by
  rw [← Errors.distance]
  apply le_trans _ A.size
  apply card_le_card
  intro j hj
  by_contra h
  have he := (bag_iff (R j) _ (s.valid j).ordered_injective).mpr ⟨A.assign j,A.exact j h⟩
  apply (mem_changed.mp hj)
  rw [← forget_clean]
  exact congrArg Multiset.toFinset he.symm

theorem zero_of_distance (hinj : ∀ j, Function.Injective (R j))
    (h : hammingDist s.observation (forget R) ≤ t) : Nonempty (Mixed s R 0 c t) := by
  rw [← Errors.distance] at h
  refine zero_iff.mpr ⟨_,h,fun j hj => ?_⟩
  have e := not_ne_iff.mp (mt mem_changed.mpr hj)
  have H : (forget R j).val = bag (R j) := by
    exact Multiset.dedup_eq_self.mpr (Multiset.Nodup.map (hinj j) univ.nodup)
  rw [← H,← e]
  rfl

theorem lift_mix {W : Word F m} (hw : ∀ j, W j = s.observation j ∨ W j = u.observation j)
    (hs : hammingDist s.observation W ≤ t) (hu : hammingDist u.observation W ≤ t) :
    ∃ R : Received F n m, forget R = W ∧ Nonempty (Mixed s R 0 c t) ∧
      Nonempty (Mixed u R 0 c t) := by
  let R : Received F n m := fun j => if W j = s.observation j then s.ordered j else u.ordered j
  have hi (j) : Function.Injective (R j) := by
    unfold R
    split
    · exact (s.valid j).ordered_injective
    · exact (u.valid j).ordered_injective
  have e : forget R = W := by
    funext j
    by_cases h : W j = s.observation j
    · change (bag (R j)).toFinset = _
      rw [show R j = s.ordered j by simp [R,h],h]
      exact congrFun (forget_clean s) j
    · change (bag (R j)).toFinset = _
      rw [show R j = u.ordered j by simp [R,h],(hw j).resolve_left h]
      exact congrFun (forget_clean u) j
  exact ⟨R,e,zero_of_distance hi (by rwa [e]),zero_of_distance hi (by rwa [e])⟩

abbrev length (k t : ℕ) := k + 2*t
def front (k t : ℕ) := Fin.castLEEmb (show k ≤ length k t by unfold length; omega)

def append (k t : ℕ) (R : Received F n k) (S T : Received F n (length k t)) :
    Received F n (length k t) := fun j =>
  if h : j.val < k then R ⟨j.val,h⟩ else if j.val < k+t then S j else T j

def pad {a : Clean F n (length k t)} {X : Received F n k}
    (A : SceneCappedExplanation (a.restrict (front k t)) X b c)
    (Y : Received F n (length k t)) (E : Finset (Fin (length k t))) (he : E.card ≤ t)
    (hp : ∀ j : Fin k, Y (front k t j) = X j)
    (hc : ∀ j ∉ E, k ≤ j.val → Y j = a.ordered j) : Mixed a Y b c t := by
  let p : Fin (length k t) → LinePerm n := fun j =>
    if h : j.val < k then A.assign ⟨j.val,h⟩ else 1
  have old (j : Fin k) : errors Y a.ordered p (front k t j) =
      errors X (a.restrict (front k t)).ordered A.assign j := by
    have e : p (front k t j) = A.assign j := dite_eq_left j.isLt
    unfold errors
    rw [hp,e]
    rfl
  have new (j) (hj : j ∉ E) (h : ¬j.val < k) : errors Y a.ordered p j = ∅ := by
    have e : p j = 1 := dite_eq_right h
    unfold errors
    rw [hc j hj (le_of_not_gt h),e]
    exact eq_empty_of_forall_notMem fun i hi => (mem_filter.mp hi).2 rfl
  refine ⟨E,he,p,?_,?_⟩
  · intro j hj
    by_cases h : j.val < k
    · exact (congrArg Finset.card (old ⟨j.val,h⟩)).le.trans (A.view _)
    · simp [new j hj h]
  · intro i
    apply le_trans _ (A.budget i)
    rw [← card_map (f := front k t)]
    apply card_le_card
    intro j hj
    obtain ⟨_,hn,hi⟩ := mem_filter.mp hj
    by_cases h : j.val < k
    · refine mem_map.mpr ⟨⟨j.val,h⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rw [← old]
      exact hi
    · simp [new j hn h] at hi

def middle (k t : ℕ) := (univ : Finset (Fin (length k t))).filter fun j =>
  k ≤ j.val ∧ j.val < k+t
def last (k t : ℕ) := (univ : Finset (Fin (length k t))).filter fun j => k+t ≤ j.val

theorem append_pair {a z : Clean F n (length k t)} {X : Received F n k}
    (A : SceneCappedExplanation (a.restrict (front k t)) X b c)
    (B : SceneCappedExplanation (z.restrict (front k t)) X b c) :
    let Y := append k t X a.ordered z.ordered
    Nonempty (Mixed a Y b c t) ∧ Nonempty (Mixed z Y b c t) := by
  let Y := append k t X a.ordered z.ordered
  have hp (j : Fin k) : Y (front k t j) = X j := dite_eq_left j.isLt
  have hm : (middle k t).card ≤ t := interval_bound k fun _ h => (mem_filter.mp h).2
  have hl : (last k t).card ≤ t := interval_bound (k+t) fun j h =>
    ⟨(mem_filter.mp h).2,by have := j.isLt; unfold length at this; omega⟩
  refine ⟨⟨pad A Y _ hl hp ?_⟩,⟨pad B Y _ hm hp ?_⟩⟩
  · intro j hj h
    have e : j.val < k+t := lt_of_not_ge fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [Y,append,not_lt.mpr h,e]
  · intro j hj h
    have e : ¬j.val < k+t := fun he => hj (mem_filter.mpr ⟨mem_univ _,h,he⟩)
    simp [Y,append,not_lt.mpr h,e]

def IndividualPairs (F : Type) [Field F] (n k b c : ℕ) :=
  ∀ {U V : Set (Src F n k)}, Prefix.Prescribed U → Prefix.Prescribed V →
    ∃ (a z : Clean F n k) (X : Received F n k), a.toSource ∈ U ∧ z.toSource ∈ V ∧
      a.world.toClass ≠ z.world.toClass ∧ Nonempty (SceneCappedExplanation a X b c) ∧
      Nonempty (SceneCappedExplanation z X b c)

def Collision (b c t : ℕ) (U V : Set (Src F n m)) :=
  ∃ (a z : Clean F n m) (X : Received F n m), a.toSource ∈ U ∧ z.toSource ∈ V ∧
    a.world.toClass ≠ z.world.toClass ∧ Nonempty (Mixed a X b c t) ∧ Nonempty (Mixed z X b c t)

theorem extend_pair (hp : IndividualPairs F n k b c)
    {U V : Set (Src F n (length k t))} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Collision b c t U V := by
  obtain ⟨a,z,X,⟨_,⟨⟨s,rfl⟩,hs⟩,ha⟩,⟨_,⟨⟨u,rfl⟩,hi⟩,hz⟩,hne,⟨A⟩,⟨B⟩⟩ :=
    hp (project_open (front k t) hu) (project_open (front k t) hv)
  have ea : s.restrict (front k t) = a := Scene.toSource_injective ha
  have ez : u.restrict (front k t) = z := Scene.toSource_injective hz
  subst a z
  exact ⟨s,u,_,hs,hi,hne,append_pair (a := s) (z := u) A B⟩

theorem shorten [Infinite F] (hp : IndividualPairs F n k b c)
    (hm : 1 ≤ m) (hle : m ≤ k + 2*t)
    {U V : Set (Src F n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Collision b c t U V := by
  let d := Fin.castLEEmb hle
  obtain ⟨a,z,X,ha,hz,hne,⟨A⟩,⟨B⟩⟩ := extend_pair (t := t) hp
    (generic_cut d ⟨0,hm⟩ hu) (generic_cut d ⟨0,hm⟩ hv)
  exact ⟨a.restrict d,z.restrict d,X ∘ d,ha,hz,hne,⟨A.restrict d⟩,⟨B.restrict d⟩⟩

def cleanCapped (s : Clean F n m) : SceneCappedExplanation s s.ordered b c := by
  refine CappedErrors.ofScene _ _ (fun _ => 1) ?_ ?_
  · intro j
    have h : errors s.ordered s.ordered (fun _ => 1) j = ∅ :=
      eq_empty_of_forall_notMem fun i hi => (mem_filter.mp hi).2 rfl
    rw [h,card_empty]; exact Nat.zero_le _
  · intro i
    have h : (univ.filter fun j => i ∈ errors s.ordered s.ordered (fun _ => 1) j) = ∅ :=
      eq_empty_of_forall_notMem fun j hj => (mem_filter.mp (mem_filter.mp hj).2).2 rfl
    rw [h,card_empty]; exact Nat.zero_le _

theorem zero_pairs (hp : PrefixPairs F n) : IndividualPairs F n (Prefix.k n) 0 c := by
  intro U V hu hv
  obtain ⟨a,z,ha,hz,he,hne⟩ := hp hu hv
  refine ⟨a,z,a.ordered,ha,hz,hne,⟨cleanCapped a⟩,?_⟩
  rw [he]
  exact ⟨cleanCapped z⟩

theorem zero_collision [Infinite F] (hp : PrefixPairs F n)
    (hm : 1 ≤ m) (hlt : m < q n + 2*t)
    {U V : Set (Src F n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Collision 0 c t U V := by
  apply shorten (zero_pairs hp) hm _ hu hv
  unfold q at hlt
  omega

end Unlabeled.MixedBudget
