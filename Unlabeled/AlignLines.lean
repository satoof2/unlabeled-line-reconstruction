module

public import Unlabeled.OneCharge
import Mathlib.Tactic

/-! # Agreement on all but one line (Lemma 16)

For the final two labels we use the two-view bound with six fixed lines
from Appendix B. Counting the remaining nonaligned views with weight
3 minus the deficit avoids choosing a third center.
-/
@[expose] public noncomputable section
namespace Unlabeled.AlignLines
open OneCharge (Aligned Safe Tests choose_views)
open Finset CappedErrors PartialFiber FiveRigid Occurrences
open scoped Classical MatrixGroups

variable {n m s r b c c' : ℕ}

/-- The direction of all partial injections is competitor to true. -/
structure Rows (t u : Scene ℂ n (Fin m)) where
  kept : Fin m → Finset (Fin n)
  map : ∀ j, Matching (kept j) n
  agree : ∀ j i, t.ordered j (map j i) = u.ordered j i

variable {t u : Scene ℂ n (Fin m)}

def Rows.loss (M : Rows t u) (j : Fin m) := n - (M.kept j).card

theorem Rows.card (M : Rows t u) (j) : (M.kept j).card = n - M.loss j := by
  have h := card_le_univ (M.kept j)
  rw [Fintype.card_fin] at h
  unfold loss
  omega

def ofCapped {R : OrderedData ℂ n (Fin m)}
    (A : CappedExplanation R t.ordered b c) (B : CappedExplanation R u.ordered b c') :
    Rows t u where
  kept := matched B A
  map j := ⟨fun i => common B A j i,fun _ _ h =>
    (common B A j).injective (Subtype.ext h)⟩
  agree j i := (CappedErrors.agree B A j i).symm

def table (M : Rows t u) (d : Fin s ↪ Fin m) : Finset (Fin s × Fin n × Fin n) :=
  univ.filter fun r => ∃ h : r.2.2 ∈ M.kept (d r.1), M.map (d r.1) ⟨r.2.2,h⟩ = r.2.1

def entry (M : Rows t u) (d : Fin s ↪ Fin m) (j : Fin s)
    (i : ↥(M.kept (d j))) : ↥(table M d) :=
  ⟨(j,M.map (d j) i,i),mem_filter.mpr ⟨mem_univ _,i.property,rfl⟩⟩

theorem common_five (M : Rows t u) (d : Fin s ↪ Fin m)
    (j k : Fin s) (h : j ≠ k) (hb : 5 ≤ (M.kept (d j) ∩ M.kept (d k)).card) :
    CommonFive (leftRows (table M d)) (rightRows (table M d)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 5) (β := ↥(M.kept (d j) ∩ M.kept (d k) : Finset (Fin n)))
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact hb)
  let a : Fin 5 ↪ ↥(M.kept (d j)) :=
    ⟨fun i => ⟨e i,(mem_inter.mp (e i).property).1⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : ↥(M.kept (d j)) => z.val) h))⟩
  let b : Fin 5 ↪ ↥(M.kept (d k)) :=
    ⟨fun i => ⟨e i,(mem_inter.mp (e i).property).2⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : ↥(M.kept (d k)) => z.val) h))⟩
  exact ⟨j,k,⟨fun i => e i,fun _ _ h => e.injective (Subtype.ext h)⟩,
    a.trans (M.map _),b.trans (M.map _),fun i => entry M d j (a i),
    fun i => entry M d k (b i),h,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem table_selected (M : Rows t u) (d : Fin s ↪ Fin m) :
    selected d (leftRows (table M d)) (rightRows (table M d))
      t.toSource (OneCharge.restrict u d).toSource := by
  refine ⟨(OneCharge.restrict t d).ordered,(OneCharge.restrict u d).ordered,⟨OneCharge.restrict t d,rfl⟩,
    ⟨OneCharge.restrict u d,rfl⟩,?_⟩
  rintro ⟨⟨j,a,b⟩,h⟩
  obtain ⟨hb,ha⟩ := (mem_filter.mp h).2
  change M.map (d j) ⟨b,hb⟩ = a at ha
  change t.ordered (d j) a = u.ordered (d j) b
  rw [← ha]
  exact M.agree (d j) ⟨b,hb⟩

theorem align_of_excluded (M : Rows t u) {E : rel n m s} {e : Fin r ↪ Fin m}
    {k : ℕ} (hc : ∀ j, max 6 k ≤ (M.kept (e j)).card)
    (h : Excluded E e t.toSource) (y : Src n s) (hy : E t.toSource y)
    (hw : y.1 = u.world) : OneCharge.Aligned t.world u.world k := by
  by_contra hn
  apply h t rfl y hy
  intro j
  rw [hw]
  exact ⟨_,M.map (e j),u.camera (e j),u.valid (e j),(max_le_iff.mp (hc j)).1,
    M.agree (e j),fun ⟨g,hg⟩ => hn ⟨_,_,g,(max_le_iff.mp (hc j)).2,hg⟩⟩

def observed (M : Rows t u) (j : Fin m) : Finset (Fin n) := univ.map (M.map j)

theorem observed_compl (M : Rows t u) (j) :
    (observed M j)ᶜ.card = M.loss j := by
  simp [observed,Rows.loss,card_compl]

theorem missing (M : Rows t u) (d : Fin s ↪ Fin m) :
    Nat.card {i // i ∉ Set.range (leftRows (table M d))} ≤ ∑ j, M.loss (d j) := by
  let A := univ.sigma fun j => (observed M (d j))ᶜ
  have he : A.card = ∑ j, M.loss (d j) := by simp [A,card_sigma,observed_compl]
  rw [← he,show A.card = Nat.card ↥A by simp [Nat.card_eq_fintype_card]]
  let f : {i // i ∉ Set.range (leftRows (table M d))} → ↥A :=
    fun i => ⟨⟨i.val.1,i.val.2⟩,mem_sigma.mpr ⟨mem_univ _,mem_compl.mpr (by
      intro h
      obtain ⟨k,_,hk⟩ := mem_map.mp h
      exact i.property ⟨entry M d i.val.1 k,Prod.ext rfl hk⟩)⟩⟩
  apply Nat.card_le_card_of_injective f
  intro i j h
  exact Subtype.ext (congrArg (fun a : ↥A => (a.val.1,a.val.2)) h)

variable {R : OrderedData ℂ n (Fin m)}

theorem loss_eq (A : CappedExplanation R t.ordered b c)
    (B : CappedExplanation R u.ordered b c') :
    (ofCapped A B).loss = deficit B A := by
  funext j
  change n - (matched B A j).card = _
  rw [matched_card_eq,Nat.sub_sub_self (deficit_le_n B A j)]

theorem initial (M : Rows t u) (hn : 9 ≤ n) (hb : 2 ≤ b) (hm : m = m0 n b)
    (hg : Safe t.toSource) (hsum : ∑ j, M.loss j ≤ 2*n*b) :
    Aligned t.world u.world (n-2) := by
  have hcard : Fintype.card (Fin m) = m0 n b := by rw [Fintype.card_fin,hm]
  obtain ⟨a,ha,hs,_,_,_,hga,_⟩ := exists_monotone_equiv hcard M.loss
  have hsum' : ∑ j, (M.loss ∘ a) j ≤ 2*n*b := by
    simp only [Function.comp_apply,hs]; exact hsum
  obtain ⟨hD,_,hr⟩ := lemma16_b_ge_two hn hb ha hsum'
  rw [hga] at hr
  have hm3 : 3 ≤ m0 n b := by unfold m0; nlinarith
  let d := (Fin.castLEEmb hm3).trans a.toEmbedding
  have heq : ∑ j, M.loss (d j) = minThreeSum hm3 (M.loss ∘ a) := by
    simp [Fin.sum_univ_succ,d,minThreeSum,add_assoc]
    rfl
  have h5 : 5 ≤ (M.kept (d 0) ∩ M.kept (d 1)).card := by
    have h := FreeThree.overlap (M.kept (d 0)) (M.kept (d 1))
    rw [M.card,M.card] at h
    rw [Fin.sum_univ_three] at heq
    omega
  let U := univ.filter fun i => M.loss i ≤ 2
  let D := univ.image d
  have hd : D.card ≤ 3 := card_image_le.trans (by simp)
  have hU : U.card = gCount M.loss := rfl
  obtain ⟨e,he⟩ := choose_views (s := gCount M.loss - 3) (U \ D)
    (by have := le_card_sdiff D U; omega)
  have hde (j i) : d j ≠ e i :=
    fun h => (mem_sdiff.mp (he i)).2 (mem_image.mpr ⟨j,mem_univ _,h⟩)
  have cost : 4*n + 11*3 < PartialFiber.rank (leftRows (table M d)) +
      (gCount M.loss - 3) + 15 := by
    apply three_view_cost _ hn ((missing_rows _).trans (Nat.mul_le_mul_left 2 (missing M d)))
    omega
  have hh := hg 3 _ (d,e,table M d) hde (common_five M d 0 1 (by decide) h5) cost
  apply align_of_excluded M _ hh _ (table_selected M d) rfl
  intro i
  have hl : M.loss (e i) ≤ 2 := (mem_filter.mp (mem_sdiff.mp (he i)).1).2
  change max 6 (n-2) ≤ (M.kept (e i)).card
  rw [M.card]
  omega

def Fits (M : Rows t u) (j : Fin m) :=
  ∃ g : PGL(4,ℂ), Realizes t.world u.world (M.map j) g

def bad (M : Rows t u) := univ.filter fun j => M.loss j ≤ 2 ∧ ¬ Fits M j
def alignedViews (M : Rows t u) := univ.filter fun j => M.loss j ≤ 2 ∧ Fits M j

theorem bad_bound (M : Rows t u) (hn : 9 ≤ n) (hg : Tests r t.toSource)
    (ha : Aligned t.world u.world (n-2)) (i j : Fin m) (hne : i ≠ j)
    (hl : 2 * (M.loss i + M.loss j) < r) : (bad M).card < r + 2 := by
  obtain ⟨L,P,g,hL,hg'⟩ := ha
  obtain ⟨f,hf⟩ := choose_views L (show 6 ≤ L.card by omega)
  let F : Fin 6 ↪ ↥L := ⟨fun i => ⟨f i,hf i⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  let d : Fin 2 ↪ Fin m := ⟨![i,j],by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hne,hne.symm]⟩
  by_contra! h
  have hc : r ≤ (bad M \ {i,j}).card := by
    have := le_card_sdiff ({i,j} : Finset (Fin m)) (bad M)
    rw [card_pair hne] at this
    omega
  obtain ⟨l,hh⟩ := choose_views _ hc
  have sep (k z) : d k ≠ l z := by
    have ht := (mem_sdiff.mp (hh z)).2
    intro h0
    apply ht
    rw [← h0]
    fin_cases k <;> simp [d] <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hm := missing M d
  rw [Fin.sum_univ_two] at hm
  change _ ≤ M.loss i + M.loss j at hm
  have ex := hg ⟨d,l,table M d⟩ (F.trans P) f sep
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hm) hl)
  let v := g • OneCharge.restrict u d
  apply ex t rfl v.toSource
  · refine ⟨?_,funext fun i => (hg' (F i)).symm⟩
    obtain ⟨x,y,hx,⟨z,hz⟩,hy⟩ := table_selected M d
    obtain ⟨hz₁,hz₂⟩ := Prod.mk.inj hz
    have ez : z = OneCharge.restrict u d := Scene.toSource_injective hz₁
    subst z
    exact ⟨x,y,hx,⟨v,Prod.ext rfl ((Scene.ordered_smul _ _).trans hz₂)⟩,hy⟩
  · intro k
    obtain ⟨hloss,hnot⟩ := (mem_filter.mp (mem_sdiff.mp (hh k)).1).2
    refine ⟨_,M.map (l k),g • u.camera (l k),(u.valid (l k)).smul g,?_,?_,?_⟩
    · rw [M.card]; omega
    · intro a
      exact (M.agree _ a).trans (congrFun ((u.valid (l k)).ordered_smul g).symm a.val)
    · rintro ⟨z,hz⟩
      apply hnot
      refine ⟨z*g,fun a => ?_⟩
      rw [mul_smul]
      exact hz a

theorem low_pair (M : Rows t u) (hs : 4 ≤ surplus M.loss) :
    ∃ i j, i ≠ j ∧ M.loss i ≤ 1 ∧ M.loss j ≤ 1 := by
  let S := univ.filter fun i => M.loss i ≤ 1
  have eq : surplus M.loss = ∑ i ∈ S, (2 - M.loss i) := by
    unfold surplus
    symm
    refine sum_subset (subset_univ S) ?_
    intro i _ hi
    have h : ¬ M.loss i ≤ 1 := fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
    omega
  have hle : (∑ i ∈ S, (2 - M.loss i)) ≤ S.card * 2 :=
    (sum_le_sum (g := fun _ => 2) (fun _ _ => Nat.sub_le _ _)).trans (by simp)
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  exact ⟨i,j,hne,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

/-- Two low-loss views cost at most four dimensions. If one is complete
they cost at most two. The pair itself is included in the bound. -/
theorem bad_weight (M : Rows t u) (hn : 9 ≤ n) (hs : 4 ≤ surplus M.loss)
    (h3 : Tests 3 t.toSource) (h5 : Tests 5 t.toSource)
    (ha : Aligned t.world u.world (n-2)) :
    ∑ j ∈ bad M, (3 - M.loss j) ≤ 12 := by
  obtain ⟨i,j,hne,hi,hj⟩ := low_pair M hs
  by_cases hz : ∃ l, M.loss l = 0
  · obtain ⟨l,hl⟩ := hz
    have hc : (bad M).card < 3 + 2 := by
      by_cases he : l = i
      · exact bad_bound M hn h3 ha i j hne (by rw [← he,hl]; omega)
      · exact bad_bound M hn h3 ha l i he (by omega)
    refine le_trans (sum_le_sum (g := fun _ => 3) (fun _ _ => Nat.sub_le _ _)) ?_
    rw [sum_const,smul_eq_mul]
    omega
  · have hc := bad_bound M hn h5 ha i j hne (by omega)
    refine le_trans (sum_le_sum (g := fun _ => 2) ?_) ?_
    · intro l _
      have h : M.loss l ≠ 0 := fun h => hz ⟨l,h⟩
      omega
    · rw [sum_const,smul_eq_mul]
      omega

theorem same_domains (M : Rows t u) (hn : 9 ≤ n) (hw : FiveRigid.Good t.world)
    (hnone : ¬ Aligned t.world u.world (n-1))
    {L : Finset (Fin n)} {P : Matching L n} {g : PGL(4,ℂ)}
    (hL : L.card = n-2) (hp : Realizes t.world u.world P g)
    {j : Fin m} (hj : j ∈ alignedViews M) :
    M.kept j = L ∧ observed M j = univ.map P ∧ M.loss j = 2 := by
  obtain ⟨_,h₂,z,hz⟩ := mem_filter.mp hj
  have hc := M.card j
  have ho := FreeThree.overlap L (M.kept j)
  have hinter : 5 ≤ (L ∩ M.kept j).card := by omega
  have inj := (u.valid j).world_injective
  obtain ⟨_,Q,hQ,_⟩ := FiveRigid.extend_union hw
    (fun _ _ h => Subtype.ext (inj h)) hp hz hinter
  have hmax : (L ∪ M.kept j).card ≤ n-2 := by
    by_contra! h
    exact hnone ⟨_,Q,g,by omega,hQ⟩
  have hsub : M.kept j ⊆ L := by
    have e : L = L ∪ M.kept j := eq_of_subset_of_card_le subset_union_left (by omega)
    exact fun i h => e.symm ▸ (mem_union_right L h)
  have eq := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨eq,?_,by rw [eq,hL] at hc; omega⟩
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact mem_map.mpr ⟨⟨a.val,hsub a.property⟩,mem_univ _,
      (FiveRigid.overlap hw hp hz hinter).2 a.val _ _⟩
  · simp [observed,eq]

theorem budget_on {C : OrderedData ℂ n (Fin m)} (A : CappedExplanation R C b c)
    (J : Finset (Fin m)) (L : Finset (Fin n))
    (hL : ∀ j ∈ J, errors R C A.assign j ⊆ L) :
    ∑ j ∈ J, (charged A j).card ≤ L.card * b := by
  calc
    _ = ∑ j ∈ J, (L.filter fun i => i ∈ errors R C A.assign j).card := by
      refine sum_congr rfl fun j hj => ?_
      rw [charged_card]
      congr 1
      ext i
      exact ⟨fun h => mem_filter.mpr ⟨hL j hj h,h⟩,fun h => (mem_filter.mp h).2⟩
    _ = ∑ i ∈ L, (J.filter fun j => i ∈ errors R C A.assign j).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ L, b := by
      refine sum_le_sum fun i _ => (card_le_card ?_).trans (A.budget i)
      exact filter_subset_filter _ (subset_univ J)
    _ = _ := by simp

theorem aligned_weight (hn : 9 ≤ n) (hw : FiveRigid.Good t.world)
    (A : CappedExplanation R t.ordered b c) (B : CappedExplanation R u.ordered b c')
    (ha : Aligned t.world u.world (n-2)) (hnone : ¬ Aligned t.world u.world (n-1)) :
    ∑ j ∈ alignedViews (ofCapped A B), (3 - (ofCapped A B).loss j) ≤ 2*b := by
  obtain ⟨L,P,g,hL,hp⟩ := ha
  have hL' : L.card = n-2 := by
    by_contra h
    exact hnone ⟨_,P,g,by omega,hp⟩
  let M := ofCapped A B
  let J := alignedViews M
  let K := univ.map P
  have same (j) (hj : j ∈ J) := same_domains M hn hw hnone hL' hp hj
  have hb := budget_on B J Lᶜ (by
    intro j hj i hi
    apply mem_compl.mpr
    rw [← (same j hj).1]
    exact (unmatched B A j i).mpr (Or.inl hi))
  have ha := budget_on A J Kᶜ (by
    intro j hj i hi
    apply mem_compl.mpr
    change i ∉ univ.map P
    rw [← (same j hj).2.1]
    intro h
    obtain ⟨a,_,he⟩ := mem_map.mp h
    have hm : i ∈ matched A B j := he ▸ (common B A j a).property
    exact (unmatched A B j i).mpr (Or.inl hi) hm)
  have hK : K.card = n-2 := by simp [K,hL']
  rw [card_compl,Fintype.card_fin,hK] at ha
  rw [card_compl,Fintype.card_fin,hL'] at hb
  rw [show n - (n - 2) = 2 by omega] at ha hb
  have he (j) (hj : j ∈ J) : M.loss j = 2 := (same j hj).2.2
  have hsum : J.card * 2 ≤ 2*b + 2*b := by
    apply le_trans _ (Nat.add_le_add hb ha)
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj => ?_
    have h := he j hj
    unfold M at h
    rw [loss_eq] at h
    exact h.ge.trans (card_union_le _ _)
  calc
    _ = ∑ _j ∈ J, 1 := sum_congr rfl fun j hj => by
      change 3 - M.loss j = 1
      rw [he j hj]
    _ ≤ _ := by simp; omega

theorem weight_lower (M : Rows t u) (hm : m = m0 n b)
    (hs : ∑ j, M.loss j ≤ 2*n*b) :
    (n+3)*b+3 ≤ (∑ j ∈ bad M, (3-M.loss j)) +
      ∑ j ∈ alignedViews M, (3-M.loss j) := by
  have he : (∑ j, (3-M.loss j)) = (∑ j ∈ bad M, (3-M.loss j)) +
      ∑ j ∈ alignedViews M, (3-M.loss j) := by
    unfold bad alignedViews
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : M.loss j ≤ 2
    · by_cases ha : Fits M j <;> simp [h,ha]
    · simp [h,show 3-M.loss j = 0 by omega]
  rw [← he]
  have hl : 3*m ≤ (∑ j, (3-M.loss j)) + ∑ j, M.loss j := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j : Fin m, 3 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun j _ => by omega
  unfold m0 at hm
  nlinarith

def Ready (x : Src n m) :=
  OneCharge.Good x ∧ Tests 3 x ∧ FiveRigid.Good x.1

theorem generic_ready (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (SA n (Fin m)).topology {x | Ready x} (validSet ℂ n (Fin m)) := by
  apply ((OneCharge.generic_good hn m).inter isIrreducible_validSet
    ((OneCharge.generic_tests (n := n) (by omega) 3 m).inter isIrreducible_validSet
      (generic_worlds n m))).mono
  exact fun _ h => ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩

theorem align_at_threshold (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m = m0 n b)
    (ht : Ready t.toSource) (A : CappedExplanation R t.ordered b c)
    (B : CappedExplanation R u.ordered b c') :
    Aligned t.world u.world (n-1) := by
  have hs : ∑ j, (ofCapped A B).loss j ≤ 2*n*b := by
    rw [loss_eq]
    exact sum_deficit_le B A
  have ha : Aligned t.world u.world (n-2) := by
    rcases hb.eq_or_lt with h|h
    · subst b
      exact OneCharge.oneCharge_capped hn (by simpa [m0] using hm) ht.1 A B
    · exact initial _ hn h hm ht.1.1 hs
  by_contra hnone
  have he : 4 ≤ surplus (ofCapped A B).loss :=
    le_trans (by omega : 4 ≤ 2*b+2) (two_mul_b_add_two_le_surplus
      (by rw [Fintype.card_fin,hm]) hs)
  have h₁ := bad_weight _ hn he ht.2.1 ht.1.2.2 ha
  have h₂ := aligned_weight hn ht.2.2 A B ha hnone
  have h₃ := weight_lower _ hm hs
  nlinarith

/-- All received occurrence tables and both assignments are quantified after
choosing the generic true source. No genericity is assumed of the competitor. -/
def Agreement (b : ℕ) (x : Src n m) :=
  ∀ (t : Scene ℂ n (Fin m)), t.toSource = x → ∀ (u : Scene ℂ n (Fin m))
    (R : OrderedData ℂ n (Fin m)) (c c' : ℕ), CappedExplanation R t.ordered b c →
    CappedExplanation R u.ordered b c' → Aligned t.world u.world (n-1)

theorem generic_agreement (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m) :
    GenericOn (SA n (Fin m)).topology {x | Agreement b x} (validSet ℂ n (Fin m)) := by
  let d := Fin.castLEEmb hm
  have hg := generic_cut d ⟨0,by unfold m0; omega⟩ (generic_ready hn _)
  apply hg.mono
  rintro _ ⟨_,ht⟩ t rfl u R c c' A B
  exact align_at_threshold (t := OneCharge.restrict t d) (u := OneCharge.restrict u d)
    hn hb rfl ht (A.restrict d d.injective) (B.restrict d d.injective)

/-- Reindex the competitor in the true order, with a single exceptional
true label. For distinct world classes the exception is a genuine difference. -/
theorem rename_except {w v : World ℂ n} (hn : 1 ≤ n) (ha : Aligned w v (n-1)) :
    ∃ (g : PGL(4,ℂ)) (σ : LinePerm n) (a : Fin n),
      (∀ i, i ≠ a → g • v (σ i) = w i) ∧
      (v.toClass ≠ w.toClass → g • v (σ a) ≠ w a) := by
  obtain ⟨L,P,g,hL,hg⟩ := ha
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair P (fun i : ↥L => i.val)
    P.injective Subtype.val_injective
  let K := univ.map P
  have hk : Kᶜ.card ≤ 1 := by
    rw [card_compl,Fintype.card_fin]
    have h : K.card = L.card := by simp [K]
    omega
  obtain ⟨a,ha⟩ : ∃ a : Fin n, ∀ i, i ≠ a → i ∈ K := by
    rcases Kᶜ.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨⟨0,hn⟩,fun i _ => by by_contra h'; have := mem_compl.mpr h'; simp [h] at this⟩
    · refine ⟨a,fun i hi => by_contra fun h => hi ?_⟩
      exact card_le_one_iff.mp hk (mem_compl.mpr h) ha
  have key (i) (hi : i ≠ a) : g • v (σ i) = w i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp (ha i hi)
    rw [hσ]
    exact hg j
  refine ⟨g,σ,a,key,fun h he => h (World.toClass_eq_iff.mpr ⟨g,σ,?_⟩)⟩
  funext i
  by_cases hi : i = a
  · subst i; exact he.symm
  · exact (key i hi).symm

end Unlabeled.AlignLines
