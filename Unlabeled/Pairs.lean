module

public import Unlabeled.Complete
public import Unlabeled.Ten
public import Unlabeled.PairCompletion
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.Pairs
open PairCompletion Finset
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {n : ℕ}
abbrev S (F : Type) [Field F] (n : ℕ) := Scene F n View
abbrev TrueParts (O : Finset (Occ n)) := groupBy O Prod.snd

def Test (s : S F n) : Prop :=
  ∀ (e : Ten.Picks n) (t : S F 10), t.ordered = (fun j i => s.ordered j (e j i)) →
    (∀ j, e j = e 0) ∧ ∃ g : PGL(4,F), g • s.camera = t.camera

theorem test_of_recognizes {s : S ℂ n} (hr : Ten.Recognizes s) : Test s := by
  intro e t ht
  obtain ⟨he,g,hg⟩ := hr e t ht
  exact ⟨he,g,congrArg Scene.camera hg⟩

theorem generic_test (n : ℕ) :
    GenericOn (Ten.B n).topology {p | ∀ s : S ℂ n, s.toSource = p → Test s}
      (validSet ℂ n View) :=
  (Ten.generic_recognizes n).mono fun _ h s hs => test_of_recognizes (h.2 s hs)

variable {O Q : Finset (Occ n)} {s t : S F n}

private theorem obs_ordered (s : S F n) (j : View) (i : Fin n) :
    obs s.camera s.world (j,i) = s.ordered j i :=
  observe_eq ((s.valid j).visible i)

private theorem full {P : Finpartition O} (hp : IsTracking Prod.fst P)
    (B : ↥(tracks P 3)) (j : View) : ∃ i, (j,i) ∈ B.val := by
  obtain ⟨hb,hc⟩ := mem_tracks.mp B.property
  have he : B.val.image Prod.fst = univ := eq_univ_of_card _ (by
    rw [card_image_of_injOn (hp _ hb),hc]; decide)
  obtain ⟨⟨k,i⟩,hi,rfl⟩ := mem_image.mp (he.symm ▸ mem_univ j :
    j ∈ B.val.image Prod.fst)
  exact ⟨i,hi⟩

private theorem ten_cover {α : Type} [Fintype α] (ha : 10 ≤ Fintype.card α) (x : α) :
    ∃ e : Fin 10 ↪ α, e 0 = x := by
  let b := (Fin.castLEEmb ha).trans (Fintype.equivFin α).symm.toEmbedding
  exact ⟨b.trans (Equiv.swap (b 0) x).toEmbedding,Equiv.swap_apply_left _ _⟩

theorem force_triples (hs : Test s) (hk : 10 ≤ excess O n)
    (f : Occ n → Fin n) (hp : IsTracking Prod.fst (groupBy O f))
    (hn : (groupBy O f).parts.card = n)
    (hf : ∀ o ∈ O, obs s.camera s.world o = obs t.camera t.world (o.1,f o)) :
    (∃ g : PGL(4,F), g • s.camera = t.camera) ∧
      tracks (groupBy O f) 3 ⊆ tracks (TrueParts O) 3 := by
  let T := tracks (groupBy O f) 3
  have ht : 10 ≤ T.card := by
    have h := hk.trans (hp.excess_le hn)
    exact_mod_cast h
  choose x hx using full hp
  have fiber (B : ↥T) : ∃ l, B.val = O.filter (f · = l) := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (mem_tracks.mp B.property).1
    exact ⟨l,hl.symm⟩
  choose l hl using fiber
  have li : Function.Injective l := fun B C h =>
    Subtype.ext (by rw [hl B,hl C,h])
  have xi (j) : Function.Injective (fun B : ↥T => x B j) := by
    intro B C h
    have hB := hx B j
    have hC := hx C j
    change x B j = x C j at h
    rw [hl B,h] at hB
    rw [hl C] at hC
    exact li ((mem_filter.mp hB).2.symm.trans (mem_filter.mp hC).2)
  have key (B : ↥T) : (∀ j, x B j = x B 0) ∧ ∃ g : PGL(4,F), g • s.camera = t.camera := by
    obtain ⟨e,he⟩ := ten_cover (α := ↥T) (by simpa using ht) B
    let a : Ten.Picks n := fun j => e.trans ⟨_,xi j⟩
    let b : Fin 10 ↪ Fin n := e.trans ⟨l,li⟩
    have ee : (t.select b).ordered = fun j i => s.ordered j (a j i) := by
      funext j i
      have h := hx (e i) j
      rw [hl] at h
      obtain ⟨ho,ho'⟩ := mem_filter.mp h
      have eq := hf _ ho
      dsimp only at eq
      rw [ho',obs_ordered,obs_ordered] at eq
      exact eq.symm
    obtain ⟨ha,hg⟩ := hs a _ ee
    refine ⟨fun j => ?_,hg⟩
    rw [← he]
    exact DFunLike.congr_fun (ha j) 0
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨(key ⟨B,hB⟩).2,?_⟩
  intro A hA
  let D : ↥T := ⟨A,hA⟩
  have e : A = O.filter (Prod.snd · = x D 0) := by
    apply eq_of_subset_of_card_le
    · rintro ⟨j,i⟩ hi
      have hb := (mem_tracks.mp hA).1
      have eq := hp _ hb hi (hx D j) rfl
      exact mem_filter.mpr ⟨(groupBy O f).subset hb hi,
        (congrArg Prod.snd eq).trans ((key D).1 j)⟩
    · rw [(mem_tracks.mp hA).2]
      have hi : Set.InjOn Prod.fst ((O.filter (Prod.snd · = x D 0)) : Set (Occ n)) := by
        intro u hu v hv h
        simp only [mem_coe,mem_filter] at hu hv
        exact Prod.ext h (hu.2.trans hv.2.symm)
      rw [← card_image_of_injOn hi]
      exact (card_le_univ _).trans (by decide)
  refine mem_tracks.mpr ⟨?_,(mem_tracks.mp hA).2⟩
  rw [e]
  exact mem_image.mpr ⟨_,mem_image.mpr ⟨_,(groupBy O f).subset
    (mem_tracks.mp hA).1 (hx D 0),rfl⟩,rfl⟩

theorem camera_and_tracks (hs : Test s) (hk : 10 ≤ excess O n) (ho : Covered O)
    (hq : Covered Q) (he : observations s.camera s.world O = observations t.camera t.world Q) :
    (∃ g : PGL(4,F), g • s.camera = t.camera) ∧
    ∃ f : Occ n → Fin n,
      (∀ o ∈ O, (o.1,f o) ∈ Q ∧ obs s.camera s.world o = obs t.camera t.world (o.1,f o)) ∧
      (∀ j l, (j,l) ∈ Q → ∃! o, o ∈ O ∧ o.1 = j ∧ f o = l) ∧
      (∀ l, ∃ o ∈ O, f o = l) ∧ IsTracking Prod.fst (groupBy O f) ∧
      (groupBy O f).parts.card = n ∧ tracks (groupBy O f) 3 ⊆ tracks (TrueParts O) 3 ∧
      (tracks (TrueParts O) 1 = ∅ →
        tracks (groupBy O f) 3 = tracks (TrueParts O) 3 ∧ tracks (groupBy O f) 1 = ∅ ∧
        (tracks (groupBy O f) 2).card = (tracks (TrueParts O) 2).card) := by
  obtain ⟨f,hf,hu,hl,hp,hn⟩ := assignments s.valid t.valid hq he
  obtain ⟨hg,ht⟩ := force_triples (t := t) hs hk f hp hn (fun o h => (hf o h).2)
  refine ⟨hg,f,hf,hu,hl,hp,hn,ht,fun h => ?_⟩
  obtain ⟨ha,hb,_⟩ := true_tracking ho
  obtain ⟨e₃,e₁⟩ := ha.triples_eq_of_subset hp (hn.trans hb.symm) h ht
  refine ⟨e₃,e₁,?_⟩
  have ea := ha.card_parts_eq
  have eb := hp.card_parts_eq
  rw [e₃,e₁,hn] at eb
  rw [hb,h] at ea
  simp only [TrueParts] at *
  omega

theorem generic_camera_and_triples (n : ℕ) :
    GenericOn (Ten.B n).topology
      {p | ∀ s : S ℂ n, s.toSource = p → ∀ O Q : Finset (Occ n), Covered O → Covered Q →
        10 ≤ excess O n → ∀ t : S ℂ n,
        observations s.camera s.world O = observations t.camera t.world Q →
        (∃ g : PGL(4,ℂ), g • s.camera = t.camera) ∧
        ∃ f : Occ n → Fin n, (∀ o ∈ O, (o.1,f o) ∈ Q ∧
          obs s.camera s.world o = obs t.camera t.world (o.1,f o)) ∧
          tracks (groupBy O f) 3 ⊆ tracks (TrueParts O) 3}
      (validSet ℂ n View) := by
  apply (generic_test n).mono
  intro p hp s hs O Q ho hq hk t he
  obtain ⟨g,f,hf,_,_,_,_,ht,_⟩ := camera_and_tracks (hp.2 s hs) hk ho hq he
  exact ⟨g,f,hf,ht⟩

section Counting
open scoped Nat

theorem counts_unique {u v w i j k : ℕ}
    (h₀ : u + v = i + j) (h₁ : u + w = i + k) (h₂ : v + w = j + k) :
    u = i ∧ v = j ∧ w = k := by omega

variable {A B C : Type} {u v w : ℕ}

/-- Each observed end is used once. Indices on edges of the same type
are auxiliary and are forgotten by taking the three ranges. -/
abbrev Roles (A B C : Type) (u v w : ℕ) :=
  ((Fin u ⊕ Fin v) ≃ A) × ((Fin u ⊕ Fin w) ≃ B) × ((Fin v ⊕ Fin w) ≃ C)

abbrev Edges (A B C : Type) := Set (A × B) × Set (A × C) × Set (B × C)

def edges (r : Roles A B C u v w) : Edges A B C :=
  (Set.range fun i => (r.1 (.inl i),r.2.1 (.inl i)),
   Set.range fun j => (r.1 (.inr j),r.2.2 (.inl j)),
   Set.range fun k => (r.2.1 (.inr k),r.2.2 (.inr k)))

abbrev Labels (u v w : ℕ) := Equiv.Perm (Fin u) × Equiv.Perm (Fin v) × Equiv.Perm (Fin w)

def number (r : Roles A B C u v w) (g : Labels u v w) : Roles A B C u v w :=
  ((Equiv.sumCongr g.1 g.2.1).trans r.1,(Equiv.sumCongr g.1 g.2.2).trans r.2.1,
    (Equiv.sumCongr g.2.1 g.2.2).trans r.2.2)

theorem edges_number (r : Roles A B C u v w) (g : Labels u v w) :
    edges (number r g) = edges r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact g.1.surjective.range_comp (fun i => (r.1 (.inl i),r.2.1 (.inl i)))
  · exact g.2.1.surjective.range_comp (fun j => (r.1 (.inr j),r.2.2 (.inl j)))
  · exact g.2.2.surjective.range_comp (fun k => (r.2.1 (.inr k),r.2.2 (.inr k)))

private theorem perm_of_range {α β : Type} {f g : α → β}
    (hf : Function.Injective f) (hg : Function.Injective g) (e : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm α, ∀ i, f (σ i) = g i := by
  choose a ha using fun i => show g i ∈ Set.range f by rw [e]; exact ⟨i,rfl⟩
  have hi : Function.Injective a := fun i j h => hg ((ha i).symm.trans
    ((congrArg f h).trans (ha j)))
  have hs : Function.Surjective a := by
    intro i
    obtain ⟨j,hj⟩ := (show f i ∈ Set.range g by rw [← e]; exact ⟨i,rfl⟩)
    exact ⟨j,hf ((ha j).trans hj)⟩
  exact ⟨Equiv.ofBijective a ⟨hi,hs⟩,ha⟩

theorem number_bijective (r : Roles A B C u v w) :
    Function.Bijective (fun g : Labels u v w =>
      (⟨number r g,edges_number r g⟩ : {t // edges t = edges r})) := by
  constructor
  · intro g h e
    have he : number r g = number r h := congrArg Subtype.val e
    have ex := congrArg Prod.fst he
    have ey := congrArg (fun t => t.2.1) he
    refine Prod.ext (Equiv.ext fun i => ?_) (Prod.ext (Equiv.ext fun j => ?_)
      (Equiv.ext fun k => ?_))
    · exact Sum.inl.inj (r.1.injective (DFunLike.congr_fun ex (.inl i)))
    · exact Sum.inr.inj (r.1.injective (DFunLike.congr_fun ex (.inr j)))
    · exact Sum.inr.inj (r.2.1.injective (DFunLike.congr_fun ey (.inr k)))
  · rintro ⟨t,ht⟩
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj ht.symm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
    obtain ⟨a,ha⟩ := perm_of_range
      (fun _ _ e => Sum.inl.inj (r.1.injective (congrArg Prod.fst e)))
      (fun _ _ e => Sum.inl.inj (t.1.injective (congrArg Prod.fst e))) h₀
    obtain ⟨b,hb⟩ := perm_of_range
      (fun _ _ e => Sum.inr.inj (r.1.injective (congrArg Prod.fst e)))
      (fun _ _ e => Sum.inr.inj (t.1.injective (congrArg Prod.fst e))) h₁
    obtain ⟨c,hc⟩ := perm_of_range
      (fun _ _ e => Sum.inr.inj (r.2.1.injective (congrArg Prod.fst e)))
      (fun _ _ e => Sum.inr.inj (t.2.1.injective (congrArg Prod.fst e))) h₂
    refine ⟨(a,b,c),Subtype.ext (Prod.ext (Equiv.ext ?_) (Prod.ext (Equiv.ext ?_)
      (Equiv.ext ?_)))⟩
    · exact Sum.rec (fun i => congrArg Prod.fst (ha i)) (fun j => congrArg Prod.fst (hb j))
    · exact Sum.rec (fun i => congrArg Prod.snd (ha i)) (fun k => congrArg Prod.fst (hc k))
    · exact Sum.rec (fun j => congrArg Prod.snd (hb j)) (fun k => congrArg Prod.snd (hc k))

abbrev Partitions (A B C : Type) (u v w : ℕ) :=
  ↥(Set.range (edges (A := A) (B := B) (C := C) (u := u) (v := v) (w := w)))

variable [Fintype A] [Fintype B] [Fintype C]

theorem pair_count (ha : Fintype.card A = u+v) (hb : Fintype.card B = u+w)
    (hc : Fintype.card C = v+w) :
    Nat.card (Partitions A B C u v w) =
      (Fintype.card A)! * (Fintype.card B)! * (Fintype.card C)! / ((u)! * (v)! * (w)!) := by
  let f : Roles A B C u v w → Partitions A B C u v w := Set.rangeFactorization edges
  let e (p : Partitions A B C u v w) : Labels u v w ≃ {t // f t = p} := by
    let r := p.property.choose
    have hr : edges r = p.val := p.property.choose_spec
    exact (Equiv.ofBijective _ (number_bijective r)).trans
      (Equiv.subtypeEquivRight fun t => by
        rw [hr]; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  have eq : Nat.card (Roles A B C u v w) =
      Nat.card (Partitions A B C u v w) * Nat.card (Labels u v w) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun p => (e p).symm).trans (Equiv.sigmaEquivProd _ _)))
  have h₀ : (Fin u ⊕ Fin v) ≃ A := Fintype.equivOfCardEq (by simp [ha])
  have h₁ : (Fin u ⊕ Fin w) ≃ B := Fintype.equivOfCardEq (by simp [hb])
  have h₂ : (Fin v ⊕ Fin w) ≃ C := Fintype.equivOfCardEq (by simp [hc])
  simp only [Roles,Labels,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_equiv h₀,
    Fintype.card_equiv h₁,Fintype.card_equiv h₂,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_sum,← mul_assoc] at eq
  rw [ha,hb,hc,eq]
  rw [Nat.card_eq_fintype_card]
  rw [mul_assoc (Fintype.card _) _ _,mul_assoc (Fintype.card _) _ _]
  exact (Nat.mul_div_cancel _ (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))).symm

private theorem swap_ne {X Y : Type} [Fintype X] (r : X ≃ Y) (h : 2 ≤ Fintype.card X)
    : ∃ g : Equiv.Perm X, g.trans r ≠ r := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  refine ⟨Equiv.swap x y,fun e => hxy.symm (r.injective ?_)⟩
  simpa using DFunLike.congr_fun e x

omit [Fintype A] [Fintype B] [Fintype C] in
theorem exchange (r : Roles A B C u v w) (hp : 2 ≤ u+v+w) :
    ∃ t : Roles A B C u v w, edges t ≠ edges r ∧
      ((t.2 = r.2) ∨ (t.1 = r.1 ∧ t.2.2 = r.2.2) ∨
        (t.1 = r.1 ∧ t.2.1 = r.2.1)) := by
  have fixed {i j : ℕ} {Y : Type} (a : Equiv.Perm (Fin i)) (b : Equiv.Perm (Fin j))
      (e : (Fin i ⊕ Fin j) ≃ Y) (h : (Equiv.sumCongr a b).trans e = e) :
      a = 1 ∧ b = 1 := by
    exact ⟨Equiv.ext fun k => Sum.inl.inj (e.injective (DFunLike.congr_fun h (.inl k))),
      Equiv.ext fun k => Sum.inr.inj (e.injective (DFunLike.congr_fun h (.inr k)))⟩
  have aux (t : Roles A B C u v w) (he : edges t = edges r) : ∃ g, number r g = t := by
    obtain ⟨g,hg⟩ := (number_bijective r).2 ⟨t,he⟩
    exact ⟨g,congrArg Subtype.val hg⟩
  rcases (show 2 ≤ u+v ∨ 2 ≤ u+w ∨ 2 ≤ v+w by omega) with h|h|h
  · obtain ⟨g,hg⟩ := swap_ne r.1 (by simpa using h)
    refine ⟨(g.trans r.1,r.2),fun he => ?_,Or.inl rfl⟩
    obtain ⟨⟨a,b,c⟩,e⟩ := aux _ he
    obtain ⟨ha,hc⟩ := fixed a c r.2.1 (congrArg (fun t => t.2.1) e)
    obtain ⟨hb,_⟩ := fixed b c r.2.2 (congrArg (fun t => t.2.2) e)
    subst a b
    exact hg (congrArg Prod.fst e.symm |>.trans (Equiv.ext fun x => by cases x <;> rfl))
  · obtain ⟨g,hg⟩ := swap_ne r.2.1 (by simpa using h)
    refine ⟨(r.1,g.trans r.2.1,r.2.2),fun he => ?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    obtain ⟨⟨a,b,c⟩,e⟩ := aux _ he
    obtain ⟨ha,hb⟩ := fixed a b r.1 (congrArg Prod.fst e)
    obtain ⟨_,hc⟩ := fixed b c r.2.2 (congrArg (fun t => t.2.2) e)
    subst a c
    exact hg ((congrArg (fun t => t.2.1) e.symm).trans (Equiv.ext fun x => by cases x <;> rfl))
  · obtain ⟨g,hg⟩ := swap_ne r.2.2 (by simpa using h)
    refine ⟨(r.1,r.2.1,g.trans r.2.2),fun he => ?_,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    obtain ⟨⟨a,b,c⟩,e⟩ := aux _ he
    obtain ⟨ha,hb⟩ := fixed a b r.1 (congrArg Prod.fst e)
    obtain ⟨_,hc⟩ := fixed a c r.2.1 (congrArg (fun t => t.2.1) e)
    subst b c
    exact hg ((congrArg (fun t => t.2.2) e.symm).trans (Equiv.ext fun x => by cases x <;> rfl))

end Counting

section Geometry
open Transfer Filter Topology
variable [Infinite F] {d c : Cameras F}
private theorem proper (hc : Distinct c) : ((variety c)ᶜ).Nonempty := by
  let N := normal c
  obtain ⟨x,hx,hv⟩ := N.actual_nonzero (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
  obtain ⟨y,hy⟩ := different (x 2 0)
  refine ⟨fun j _ => ![x 0 0,x 1 0,y] j,fun he => hy ?_⟩
  exact
    ((N.graph_of_X he hv).choose_spec.symm.trans (N.value_image hx hv))

private theorem mixed (hd : Distinct d) (l : View → Fin n) (H : ¬ ∀ j, l j = l 0) :
    ∀ᶠ w in worlds F n, sample d (fun i => (i,l i)) w ∉ variety d := by
  let := (atlas F 3).topology
  have ho : IsOpen (variety d)ᶜ := isClosed_closure.isOpen_compl
  let s := fun i => (i,l i)
  have sp : Sparse s := by
    refine ⟨fun _ _ e => congrArg Prod.fst e,fun k => ?_⟩
    have : ∃ j, l j ≠ k := by
      by_contra! h
      exact H fun j => (h j).trans (h 0).symm
    obtain ⟨j,hj⟩ := this
    exact ⟨j.succAbove 0,j.succAbove 1,j.succAbove_right_injective.ne (by decide),
      fun i hi => by
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (show i ≠ j by rintro rfl; exact hj hi)
        change i = _ ∨ i = _
        fin_cases r
        · exact .inl hr.symm
        · exact .inr hr.symm⟩
  exact (free_sample hd sp ho (proper hd)).mono fun _ hw => hw.2

theorem predicted_ne (hd : Distinct d) (s : Slot n) (l : Fin n)
    (h : ¬ (s.2.1 = l ∧ s.2.2 = l)) :
    ∀ᶠ w in worlds F n, ∀ L, Realizes d d s w L → observe (d s.1) L ≠ obs d w (s.1,l) := by
  let t : View → Fin n := ![s.2.1,s.2.2,l]
  let r := t ∘ (order s.1).symm
  have hn : ¬ ∀ j, r j = r 0 := by
    intro H
    apply h
    have e (j) : t j = t 2 := by
      simpa only [r,Function.comp_apply,Equiv.symm_apply_apply] using
        (H (order s.1 j)).trans (H (order s.1 2)).symm
    exact ⟨e 0,e 1⟩
  filter_upwards [mixed hd r hn] with w hw L hL he
  apply hw
  apply (reorder_iff d _ (order s.1)).mp
  let := (atlas F 3).topology
  apply subset_closure
  have eq : cams (d (order s.1 0)) (d (order s.1 1)) (d (order s.1 2)) = d ∘ order s.1 := by
    funext j; fin_cases j <;> rfl
  refine ⟨L,?_⟩
  change ∀ j, ∃ h : Visible (cams ((d ∘ order s.1) 0) ((d ∘ order s.1) 1) ((d ∘ order s.1) 2) j) L, _
  change cams ((d ∘ order s.1) 0) ((d ∘ order s.1) 1) ((d ∘ order s.1) 2) = _ at eq
  rw [eq]
  intro j
  refine ⟨hL.1 _,(observe_eq (hL.1 _)).symm.trans ?_⟩
  change observe (d (order s.1 j)) L = obs d w (order s.1 j,r (order s.1 j))
  simp only [r,Function.comp_apply,Equiv.symm_apply_apply]
  fin_cases j
  · exact hL.2.1
  · exact hL.2.2
  · simpa [t] using he

structure Regular (d : Cameras F) (w : World F n) : Prop where
  valid : ∀ j, Valid (d j) w
  lift : ∀ s : Slot n, ∃ L, Realizes d d s w L
  avoid : ∀ s : Slot n, ∀ l, ¬ (s.2.1 = l ∧ s.2.2 = l) →
    ∀ L, Realizes d d s w L → observe (d s.1) L ≠ obs d w (s.1,l)
  pred : ∀ s t : Slot n, s.1 = t.1 → Separate s t →
    ∀ L M, Realizes d d s w L → Realizes d d t w M →
      observe (d s.1) L ≠ observe (d t.1) M
  clear : ∀ i j : View, i ≠ j → ∀ l : Fin n, ¬ (d j).center ≤ backproj (d i) (obs d w (i,l))

theorem regular (hd : Distinct d) : ∀ᶠ w in worlds F n, Regular d w := by
  have h₁ : ∀ᶠ w in worlds F n, ∀ s : Slot n, ∃ L, Realizes d d s w L :=
    eventually_all.2 fun s => (pair_lift hd hd s).mono fun _ h => h.2
  have h₂ := eventually_all.2 fun s : Slot n => eventually_all.2 fun l =>
    eventually_all.2 fun e => predicted_ne hd s l e
  have h₃ := eventually_all.2 fun s : Slot n => eventually_all.2 fun t : Slot n =>
    eventually_all.2 fun e => eventually_all.2 fun f => avoid_prediction hd hd
      (s := s) (t := t) e f
  have h₄ : ∀ᶠ w in worlds F n, ∀ i j : View, i ≠ j → ∀ l : Fin n,
      ¬ (d j).center ≤ backproj (d i) (obs d w (i,l)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun he =>
      eventually_all.2 fun l => ?_
    have hne := hd.ne he
    have hs := two_sparse (i,l) (j,l) (fun e => he (congrArg Prod.fst e))
    exact (free_sample hd hs (isOpen_twoViewLiftable (d i) (d j))
      (twoViewLiftable_nonempty hne)).mono fun _ h => h.2.2.2.1 0
  filter_upwards [clear_true hd (fun _ => ∅),h₁,h₂,h₃,h₄] with w h a b c e
  exact ⟨h.1,a,b,c,e⟩

variable {w : World F n} {L M : Line F}

omit [Infinite F] in
theorem Regular.unique (h : Regular d w) {i j : View} (hne : i ≠ j) {l : Fin n}
    (hl : ∀ k, Visible (d k) L) (hm : ∀ k, Visible (d k) M)
    (ha : observe (d i) L = obs d w (i,l)) (hb : observe (d i) M = obs d w (i,l))
    (he : observe (d j) L = observe (d j) M) : L = M := by
  let P := backprojLine (x₂ := observe (d j) M)
    (backproj_ne_of_not_center_le (c₂ := d j) (h.clear i j hne l))
  have eq (X : Line F) (hx : ∀ k, Visible (d k) X)
      (hi : observe (d i) X = obs d w (i,l)) (hj : observe (d j) X = observe (d j) M) :
      X = P := by
    apply Line.ext
    apply Submodule.eq_of_le_of_finrank_eq _ (X.finrank_eq.trans P.finrank_eq.symm)
    exact le_inf ((imageLine_eq_iff_le_backproj (hx i) _).mp ((observe_eq (hx i)).symm.trans hi))
      ((imageLine_eq_iff_le_backproj (hx j) _).mp ((observe_eq (hx j)).symm.trans hj))
  exact (eq L hl ha he).trans (eq M hm hb rfl).symm

omit [Infinite F] in
theorem Regular.pred_injective (h : Regular d w) {s t : Slot n} (he : s.1 = t.1)
    (hl : Realizes d d s w L) (hm : Realizes d d t w M)
    (eq : observe (d s.1) L = observe (d t.1) M) : s = t := by
  by_cases hs : Separate s t
  · exact (h.pred s t he hs L M hl hm eq).elim
  unfold Separate at hs
  push Not at hs
  obtain ⟨i,j,hij⟩ := hs
  have hn : (inputs s i).1 ≠ s.1 := by
    have a := (order s.1).injective.ne (show (0 : View) ≠ 2 by decide)
    have b := (order s.1).injective.ne (show (1 : View) ≠ 2 by decide)
    rw [order_last] at a b
    fin_cases i
    · exact a
    · exact b
  have hm' := match_input hm j
  rw [← hij] at hm'
  rw [← he] at eq
  obtain rfl := h.unique hn hl.1 hm.1 (match_input hl i) hm' eq
  obtain ⟨a,x,y⟩ := s
  obtain ⟨b,z,k⟩ := t
  change a = b at he
  subst b
  have e₀ := obs_inj h.valid (order a 0) (hl.2.1.symm.trans hm.2.1)
  have e₁ := obs_inj h.valid (order a 1) (hl.2.2.symm.trans hm.2.2)
  exact Prod.ext rfl (Prod.ext e₀ e₁)

omit [Infinite F]
def Thin (O : Finset (Occ n)) := ∀ l, ¬ ∀ j, (j,l) ∈ O
def Uses (O : Finset (Occ n)) (s : Slot n) := ∀ i, inputs s i ∈ O

theorem Uses.not_full {s : Slot n} (hs : Uses O s) (ho : Thin O)
    {l : Fin n} (hl : (s.1,l) ∈ O) : ¬ (s.2.1 = l ∧ s.2.2 = l) := by
  rintro ⟨h₀,h₁⟩
  apply ho l
  intro j
  obtain ⟨k,rfl⟩ := (order s.1).surjective j
  fin_cases k
  · rw [← h₀]; exact hs 0
  · rw [← h₁]; exact hs 1
  · change (order s.1 2,l) ∈ O; rwa [order_last]

theorem classify (s : Slot n) (j : View) : j = s.1 ∨ ∃ i, (inputs s i).1 = j := by
  obtain ⟨i,rfl⟩ := (order s.1).surjective j
  fin_cases i
  · exact .inr ⟨0,rfl⟩
  · exact .inr ⟨1,rfl⟩
  · exact .inl (order_last _)

def lifted (h : Regular d w) (s : Slot n) := (h.lift s).choose

theorem lifted_spec (h : Regular d w) (s : Slot n) :
    Realizes d d s w (lifted h s) := (h.lift s).choose_spec

def output (h : Regular d w) (s : Slot n) (j : View) := observe (d j) (lifted h s)

theorem fresh (h : Regular d w) (ho : Thin O) {s : Slot n} (hs : Uses O s) :
    output h s s.1 ∉ observations d w O s.1 := by
  intro he
  obtain ⟨l,hl,e⟩ := observations_iff.mp he
  exact h.avoid s l (hs.not_full ho hl) _ (lifted_spec h s) e.symm

theorem existing (h : Regular d w) {s : Slot n} (hs : Uses O s) {j : View}
    (hj : j ≠ s.1) : output h s j ∈ observations d w O j := by
  obtain ⟨i,rfl⟩ := (classify s j).resolve_left hj
  exact observations_iff.mpr ⟨_,hs i,(match_input (lifted_spec h s) i).symm⟩

theorem disjoint_outputs (h : Regular d w) (ho : Thin O) {s t : Slot n}
    (hs : Uses O s) (ht : Uses O t) (he : Separate s t) (j : View) :
    output h s j ≠ output h t j := by
  intro eq
  by_cases ha : j = s.1
  · subst j
    by_cases hb : s.1 = t.1
    · exact h.pred s t hb he _ _ (lifted_spec h s) (lifted_spec h t)
        (eq.trans (congrArg (output h t) hb))
    exact fresh h ho hs (eq.symm ▸ existing h ht hb)
  by_cases hb : j = t.1
  · subst j
    exact fresh h ho ht (eq ▸ existing h hs ha)
  obtain ⟨i,hi⟩ := (classify s j).resolve_left ha
  obtain ⟨k,hk⟩ := (classify t j).resolve_left hb
  have e := (match_input (lifted_spec h s) i).symm.trans
    ((congrArg (output h s) hi).trans (eq.trans ((congrArg (output h t) hk.symm).trans
      (match_input (lifted_spec h t) k))))
  apply he i k
  refine Prod.ext (hi.trans hk.symm) (obs_inj h.valid j ?_)
  change obs d w (j,(inputs s i).2) = obs d w (j,(inputs t k).2)
  conv_lhs => rw [← hi]
  conv_rhs => rw [← hk]
  exact e

def Completed (h : Regular d w) (X : Set (Slot n)) (j : View) :=
  (fun s => output h s j) '' X

theorem completed_injective (h : Regular d w) (ho : Thin O)
    {X Y : Set (Slot n)} (hx : ∀ s ∈ X, Uses O s) (hy : ∀ s ∈ Y, Uses O s)
    (he : Completed h X = Completed h Y) : X = Y := by
  have sub (U V : Set (Slot n)) (hu : ∀ s ∈ U, Uses O s) (hv : ∀ s ∈ V, Uses O s)
      (e : Completed h U = Completed h V) : U ⊆ V := by
    intro s hs
    have hm : output h s s.1 ∈ Completed h V s.1 := by
      rw [← e]; exact ⟨s,hs,rfl⟩
    obtain ⟨t,ht,eq⟩ := hm
    have et : s.1 = t.1 := by
      by_contra hn
      exact fresh h ho (hu s hs) (eq ▸ existing h (hv t ht) hn)
    have est := h.pred_injective et (lifted_spec h s) (lifted_spec h t)
      (eq.symm.trans (congrArg (output h t) et))
    exact est.symm ▸ ht
  exact Set.Subset.antisymm (sub X Y hx hy he) (sub Y X hy hx he.symm)

theorem simultaneous (h : Regular d w) (ho : Thin O) {r : ℕ} (a : Fin r → Slot n)
    (hu : ∀ i, Uses O (a i)) (he : ∀ i k, i ≠ k → Separate (a i) (a k)) :
    ∀ j, Valid (d j) (fun i => lifted h (a i)) := by
  intro j
  refine ⟨fun i => (lifted_spec h (a i)).1 j,fun i k e => ?_⟩
  by_contra hn
  apply disjoint_outputs h ho (hu i) (hu k) (he i k hn) j
  unfold output
  rw [observe_eq ((lifted_spec h (a i)).1 j),observe_eq ((lifted_spec h (a k)).1 j)]
  exact e

end Geometry

section Layout
variable {u v z : ℕ} {d : Cameras F} {w : World F n}
abbrev Ends (O : Finset (Occ n)) (j : View) := {l : Fin n // (j,l) ∈ O}
abbrev Layout (O : Finset (Occ n)) (u v z : ℕ) :=
  Roles (Ends O 0) (Ends O 1) (Ends O 2) u v z
abbrev Index (u v z : ℕ) := Fin u ⊕ Fin v ⊕ Fin z

def layout (r : Layout O u v z) : Index u v z → Slot n
  | .inl i => (2,r.1 (.inl i),r.2.1 (.inl i))
  | .inr (.inl j) => (1,r.1 (.inr j),r.2.2 (.inl j))
  | .inr (.inr k) => (0,r.2.2 (.inr k),r.2.1 (.inr k))

theorem layout_uses (r : Layout O u v z) (i : Index u v z) : Uses O (layout r i) := by
  intro j
  rcases i with i|j'|k <;> fin_cases j
  · exact (r.1 (.inl i)).property
  · exact (r.2.1 (.inl i)).property
  · exact (r.1 (.inr j')).property
  · exact (r.2.2 (.inl j')).property
  · exact (r.2.2 (.inr k)).property
  · exact (r.2.1 (.inr k)).property

def owner (r : Layout O u v z) (j : View) (l : Ends O j) : Index u v z :=
  match j with
  | 0 => Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) (r.1.symm l)
  | 1 => Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) (r.2.1.symm l)
  | 2 => Sum.inr (r.2.2.symm l)

def ownerOf (r : Layout O u v z) (o : ↥O) := owner r o.val.1 ⟨o.val.2,o.property⟩

theorem owner_input (r : Layout O u v z) (i : Index u v z) (j : Fin 2) :
    ownerOf r ⟨inputs (layout r i) j,layout_uses r i j⟩ = i := by
  rcases i with i|k|l <;> fin_cases j
  · change owner r 0 (r.1 (.inl i)) = _; simp [owner]
  · change owner r 1 (r.2.1 (.inl i)) = _; simp [owner]
  · change owner r 0 (r.1 (.inr k)) = _; simp [owner]
  · change owner r 2 (r.2.2 (.inl k)) = _; simp [owner]
  · change owner r 2 (r.2.2 (.inr l)) = _; simp [owner]
  · change owner r 1 (r.2.1 (.inr l)) = _; simp [owner]

theorem layout_separate (r : Layout O u v z) {i j : Index u v z} (h : i ≠ j) :
    Separate (layout r i) (layout r j) := by
  intro a b e
  exact h ((owner_input r i a).symm.trans
    ((congrArg (ownerOf r) (Subtype.ext e)).trans (owner_input r j b)))

theorem layout_covers (r : Layout O u v z) (j : View) (l : Ends O j) :
    ∃ i k, inputs (layout r i) k = (j,l.val) := by
  fin_cases j
  · obtain ⟨i|i,rfl⟩ := r.1.surjective l
    · exact ⟨.inl i,0,rfl⟩
    · exact ⟨.inr (.inl i),0,rfl⟩
  · obtain ⟨i|i,rfl⟩ := r.2.1.surjective l
    · exact ⟨.inl i,1,rfl⟩
    · exact ⟨.inr (.inr i),1,rfl⟩
  · obtain ⟨i|i,rfl⟩ := r.2.2.surjective l
    · exact ⟨.inr (.inl i),1,rfl⟩
    · exact ⟨.inr (.inr i),0,rfl⟩

private theorem layout_subset (r t : Layout O u v z)
    (h : Set.range (layout r) ⊆ Set.range (layout t)) :
    (edges r).1 ⊆ (edges t).1 ∧ (edges r).2.1 ⊆ (edges t).2.1 ∧
    (edges r).2.2 ⊆ (edges t).2.2 := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j|j|j,e⟩ := h ⟨.inl i,rfl⟩
    · exact ⟨j,Prod.ext (Subtype.ext (congrArg (fun x => x.2.1) e))
        (Subtype.ext (congrArg (fun x => x.2.2) e))⟩
    · exact absurd (congrArg Prod.fst e) (by decide : (1 : View) ≠ 2)
    · exact absurd (congrArg Prod.fst e) (by decide : (0 : View) ≠ 2)
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j|j|j,e⟩ := h ⟨.inr (.inl i),rfl⟩
    · exact absurd (congrArg Prod.fst e) (by decide : (2 : View) ≠ 1)
    · exact ⟨j,Prod.ext (Subtype.ext (congrArg (fun x => x.2.1) e))
        (Subtype.ext (congrArg (fun x => x.2.2) e))⟩
    · exact absurd (congrArg Prod.fst e) (by decide : (0 : View) ≠ 1)
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j|j|j,e⟩ := h ⟨.inr (.inr i),rfl⟩
    · exact absurd (congrArg Prod.fst e) (by decide : (2 : View) ≠ 0)
    · exact absurd (congrArg Prod.fst e) (by decide : (1 : View) ≠ 0)
    · exact ⟨j,Prod.ext (Subtype.ext (congrArg (fun x => x.2.2) e))
        (Subtype.ext (congrArg (fun x => x.2.1) e))⟩

theorem layout_valid (h : Regular d w) (ho : Thin O) (r : Layout O u v z)
    (e : Fin (u+v+z) ≃ Index u v z) :
    ∀ j, Valid (d j) (fun i => lifted h (layout r (e i))) :=
  simultaneous h ho (layout r ∘ e) (fun _ => layout_uses _ _)
    (fun _ _ he => layout_separate r (e.injective.ne he))

theorem layout_distinct (h : Regular d w) (ho : Thin O) {r t : Layout O u v z}
    (he : Completed h (Set.range (layout r)) = Completed h (Set.range (layout t))) :
    edges r = edges t := by
  have eq := completed_injective h ho (X := Set.range (layout r)) (Y := Set.range (layout t))
    (by rintro _ ⟨i,rfl⟩; exact layout_uses _ _) (by rintro _ ⟨i,rfl⟩; exact layout_uses _ _) he
  obtain ⟨a,b,c⟩ := layout_subset r t eq.le
  obtain ⟨x,y,z⟩ := layout_subset t r eq.ge
  exact Prod.ext (a.antisymm x) (Prod.ext (b.antisymm y) (c.antisymm z))

theorem layout_range {r t : Layout O u v z} (he : edges r = edges t) :
    Set.range (layout r) = Set.range (layout t) := by
  obtain ⟨⟨a,b,c⟩,e⟩ := (number_bijective t).2 ⟨r,he⟩
  have er : number t (a,b,c) = r := congrArg Subtype.val e
  rw [← er]
  let g := Equiv.sumCongr a (Equiv.sumCongr b c)
  have hg : layout (number t (a,b,c)) = layout t ∘ g := by
    funext i; rcases i with i|i|i <;> rfl
  rw [hg,g.surjective.range_comp]

abbrev Pairings (O : Finset (Occ n)) (u v z : ℕ) :=
  Partitions (Ends O 0) (Ends O 1) (Ends O 2) u v z

def Images (h : Regular d w) (O : Finset (Occ n)) (u v z : ℕ) :=
  Set.range (fun r : Layout O u v z => Completed h (Set.range (layout r)))

def pairingEquiv (h : Regular d w) (ho : Thin O) (u v z : ℕ) :
    Pairings O u v z ≃ ↥(Images h O u v z) where
  toFun p := ⟨_,p.property.choose,rfl⟩
  invFun y := ⟨_,y.property.choose,rfl⟩
  left_inv p := by
    apply Subtype.ext
    let r : Layout O u v z := p.property.choose
    let y : ↥(Images h O u v z) := ⟨_,r,rfl⟩
    exact (layout_distinct h ho (r := y.property.choose) (t := r)
      y.property.choose_spec).trans p.property.choose_spec
  right_inv y := by
    apply Subtype.ext
    let t := y.property.choose
    let p : Pairings O u v z := ⟨_,t,rfl⟩
    exact (congrArg (Completed h) (layout_range (r := p.property.choose) (t := t)
      p.property.choose_spec)).trans y.property.choose_spec

open scoped Nat in
theorem image_count (h : Regular d w) (ho : Thin O)
    (ha : Fintype.card (Ends O 0) = u+v) (hb : Fintype.card (Ends O 1) = u+z)
    (hc : Fintype.card (Ends O 2) = v+z) :
    Nat.card ↥(Images h O u v z) =
      (Fintype.card (Ends O 0))! * (Fintype.card (Ends O 1))! * (Fintype.card (Ends O 2))! /
        ((u)! * (v)! * (z)!) := by
  rw [← Nat.card_congr (pairingEquiv h ho u v z)]
  exact pair_count ha hb hc

theorem exchange_images (h : Regular d w) (ho : Thin O) (hp : 2 ≤ u+v+z)
    (r : Layout O u v z) :
    ∃ t : Layout O u v z, Completed h (Set.range (layout t)) ≠
      Completed h (Set.range (layout r)) := by
  obtain ⟨t,ht,_⟩ := exchange r hp
  exact ⟨t,fun he => ht (layout_distinct h ho he)⟩

theorem forced (r t : Layout O u v z) (hp : u+v+z ≤ 1) : r = t := by
  have h₀ : Subsingleton (Fin u ⊕ Fin v) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
  have h₁ : Subsingleton (Fin u ⊕ Fin z) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
  have h₂ : Subsingleton (Fin v ⊕ Fin z) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
  have aux {X Y : Type} [Subsingleton X] (a b : X ≃ Y) : a = b :=
    Equiv.ext fun i => b.symm.injective (Subsingleton.elim _ _)
  exact Prod.ext (aux _ _) (Prod.ext (aux _ _) (aux _ _))

def pattern (r : Layout O u v z) (e : Fin (u+v+z) ≃ Index u v z) : Finset (Occ (u+v+z)) :=
  univ.filter fun o => o.1 ≠ (layout r (e o.2)).1

theorem pattern_covered (r : Layout O u v z) (e : Fin (u+v+z) ≃ Index u v z) :
    Covered (pattern r e) := by
  intro i
  obtain ⟨j,hj⟩ := exists_ne (layout r (e i)).1
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem layout_observations (h : Regular d w) (r : Layout O u v z)
    (e : Fin (u+v+z) ≃ Index u v z) :
    observations d (fun i => lifted h (layout r (e i))) (pattern r e) = observations d w O := by
  funext j
  ext y
  rw [observations_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact existing h (layout_uses r (e i)) (mem_filter.mp hi).2
  · intro hy
    obtain ⟨l,hl,rfl⟩ := observations_iff.mp hy
    obtain ⟨i,k,hk⟩ := layout_covers r j ⟨l,hl⟩
    obtain ⟨a,rfl⟩ := e.surjective i
    have hn (s : Slot n) (b : Fin 2) : (inputs s b).1 ≠ s.1 := by
      have h0 := (order s.1).injective.ne (show (0 : View) ≠ 2 by decide)
      have h1 := (order s.1).injective.ne (show (1 : View) ≠ 2 by decide)
      rw [order_last] at h0 h1
      fin_cases b
      · exact h0
      · exact h1
    have hn' := hn (layout r (e a)) k
    have he := match_input (lifted_spec h (layout r (e a))) k
    rw [hk] at hn' he
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hn'⟩,he⟩

end Layout

section Descent
open Complete DecoderRestriction Matrix

theorem test_real {s : S ℝ n} {t : S ℂ n} (h : Complexifies s.toSource t.toSource)
    (hu : Ten.Recognizes t) (hd : (t.camera 0).center ≠ (t.camera 1).center) :
    Test s := by
  intro e a ha
  obtain ⟨b,hb⟩ := lift_scene a
  have he : b.ordered = Ten.pick e t.ordered := by
    funext j i
    rw [← lift_image hb,ha]
    exact lift_image h j (e j i)
  obtain ⟨hh,g,hg⟩ := hu e b he
  obtain ⟨r,_,hr⟩ := RealLocus.descend (s := t.select (e 0)) (t := b)
    (i := 0) (j := 1) hd (lift_camera h 0).real (lift_camera h 1).real
    (lift_camera hb 0).real (lift_camera hb 1).real hg
  refine ⟨hh,r,?_⟩
  induction r using ProjGenLinGroup.induction_on with
  | mk G =>
    rw [ProjGenLinGroup.map_mk] at hr
    funext j
    exact (lift_camera h j).reflect (lift_camera hb j) G (congrFun (congrArg Scene.camera hr) j)

theorem generic_test_real (hn : 10 ≤ n) :
    GenericOn (sourceAtlas ℝ n View).topology {p | ∀ s : S ℝ n, s.toSource = p → Test s}
      (validSet ℝ n View) := by
  have hg := (Ten.generic_recognizes n).inter isIrreducible_validSet
    (genericOn_distinct_centers_all_pairs (show 5 ≤ n by omega)).preimage_ordered
  apply (real_pullback hg).mono
  rintro _ ⟨_,_,hc,_,hu,t,ht,rfl⟩ s rfl
  apply test_real hc (hu t rfl)
  intro e
  exact ht 0 1 (by decide) 1 (homographyRelated_of_center_eq (t.valid 0) (t.valid 1) e)
end Descent

section Singleton
open scoped Matrix
open Projectivization
variable {d : Cameras F} {w : World F n}

/-- An affine two-parameter chart of image lines avoiding a given center. -/
theorem affine_chart {a b : Camera F} {x : ImageLine F}
    (hn : ¬ a.center ≤ backproj b x) :
    ∃ y : (Fin 2 → F) ↪ ImageLine F, ∀ z, ¬ a.center ≤ backproj b (y z) := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp
    (show ¬ (a.center : Set (Fin 4 → F)) ⊆ (backproj b x : Set (Fin 4 → F)) from hn)
  let e := b.matrix *ᵥ v
  have hx : x.rep ⬝ᵥ e ≠ 0 := fun h => he ((mem_backproj_iff _ _ _).mpr h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show e ≠ 0 from fun h => hx (by rw [h,dotProduct_zero]))
  change e j ≠ 0 at hj
  let u (z : Fin 2 → F) := Fin.insertNth (α := fun _ => F) j 0 z
  let p (z : Fin 2 → F) := u z + ((1 - u z ⬝ᵥ e) / e j) • (Pi.single j (1:F) : Fin 3 → F)
  have hp (z) : p z ⬝ᵥ e = 1 := by
    simp [p,add_dotProduct,smul_dotProduct,div_mul_cancel₀ _ hj]
  have nz (z) : p z ≠ 0 := fun h => zero_ne_one
    ((by rw [h,zero_dotProduct] : p z ⬝ᵥ e = 0).symm.trans (hp z))
  let y (z) := mk F _ (nz z)
  have hi : Function.Injective y := by
    intro z t eq
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp eq
    have h : c = 1 := by
      have h := congrArg (· ⬝ᵥ e) hc
      simpa [smul_dotProduct,hp] using h
    rw [h,one_smul] at hc
    funext i
    simpa [p,u,Pi.single_apply,Fin.succAbove_ne] using congrFun hc.symm (j.succAbove i)
  refine ⟨⟨y,hi⟩,fun z h => ?_⟩
  have hz : (y z).rep ⬝ᵥ e = 0 := (mem_backproj_iff _ _ _).mp (h hv)
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep _ (nz z) (K := F)
  unfold y at hz
  rw [← hc,Units.smul_def,smul_dotProduct,hp,smul_eq_mul,mul_one] at hz
  exact c.ne_zero hz

theorem singleton_lines (h : Regular d w) (i : View) (l : Fin n) :
    ∃ L : (Fin 2 → F) ↪ Line F, (∀ z j, Visible (d j) (L z)) ∧
      (∀ z, observe (d i) (L z) = obs d w (i,l)) ∧
      ∀ j, i ≠ j → Function.Injective (fun z => observe (d j) (L z)) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨y,hy⟩ := affine_chart (h.clear j i hj l)
  have aux (z) : ∃ L, (∀ k, Visible (d k) L) ∧
      observe (d i) L = obs d w (i,l) ∧ observe (d j) L = y z := by
    obtain ⟨L,⟨hi,hb,ei,eb⟩,_⟩ := existsUnique_line_of_distinct_centers
      (h.clear i j hj.symm l) (hy z)
    refine ⟨L,fun k => ?_,(observe_eq hi).trans ei,(observe_eq hb).trans eb⟩
    by_cases hk : i = k
    · exact hk ▸ hi
    rw [visible_iff_disjoint_center,disjoint_iff]
    by_contra he
    have hp := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr he)
    rw [finrank_bot] at hp
    have eq : L.space ⊓ (d k).center = (d k).center :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right) (by rw [(d k).finrank_center]; omega))
    exact h.clear i k hk l (eq ▸ (inf_le_left.trans ((imageLine_eq_iff_le_backproj hi _).mp ei)))
  choose L hv ha hb using aux
  have hi : Function.Injective L := fun z t e => y.injective
    ((hb z).symm.trans ((congrArg (observe (d j)) e).trans (hb t)))
  exact ⟨⟨L,hi⟩,hv,ha,fun _ hk z t e => hi (h.unique hk (hv z) (hv t) (ha z) (ha t) e)⟩

theorem singleton_family (h : Regular d w) {i : View} {l : Fin n}
    (hs : ∀ j, (j,l) ∈ O → j = i) :
    ∃ (L : (Fin 2 → F) ↪ Line F) (E : Set (Fin 2 → F)), E.Finite ∧
      (∀ j, i ≠ j → Function.Injective (fun z => observe (d j) (L z))) ∧
      ∀ z ∉ E, (∀ j, Valid (d j) (Function.update w l (L z))) ∧
        observations d (Function.update w l (L z)) O = observations d w O := by
  obtain ⟨L,hv,ha,hi⟩ := singleton_lines h i l
  let E (j : {j : View // i ≠ j}) :=
    (fun z => observe (d j.val) (L z)) ⁻¹' Set.range (fun k => obs d w (j.val,k))
  refine ⟨L,⋃ j, E j,Set.finite_iUnion fun j =>
    (Set.finite_range _).preimage (hi _ j.property).injOn,hi,fun z hz => ?_⟩
  let v := Function.update w l (L z)
  have vis (j k) : Visible (d j) (v k) := by
    by_cases hk : k = l
    · simpa [v,hk] using hv z j
    simpa [v,hk] using (h.valid j).visible k
  have eq (j k) (hk : k ≠ l ∨ j = i) : obs d v (j,k) = obs d w (j,k) := by
    by_cases e : k = l
    · subst k
      obtain rfl := hk.resolve_left (not_not.mpr rfl)
      simpa [obs,v] using ha z
    simp [obs,v,e]
  have avoid (j k) (hk : k ≠ l) : obs d v (j,l) ≠ obs d v (j,k) := by
    rw [eq _ _ (.inl hk)]
    by_cases hj : j = i
    · rw [eq _ _ (.inr hj)]
      exact (obs_inj h.valid j).ne hk.symm
    intro he
    exact hz (Set.mem_iUnion.mpr ⟨⟨j,Ne.symm hj⟩,k,by simpa [v,obs] using he.symm⟩)
  constructor
  · intro j
    refine ⟨vis j,fun a b he => ?_⟩
    have e : obs d v (j,a) = obs d v (j,b) :=
      (observe_eq (vis j a)).trans (he.trans (observe_eq (vis j b)).symm)
    by_cases ha : a = l
    · subst a
      by_contra hn
      exact avoid j b (Ne.symm hn) e
    by_cases hb : b = l
    · subst b
      exact (avoid j a ha e.symm).elim
    rw [eq _ _ (.inl ha),eq _ _ (.inl hb)] at e
    exact obs_inj h.valid j e
  · funext j
    apply Finset.image_congr
    rintro ⟨k,a⟩ hm
    exact eq k a (or_iff_not_imp_left.mpr fun hn =>
      hs _ (not_ne_iff.mp hn ▸ (mem_filter.mp hm).1))

end Singleton

section Packing

def ends (s : Slot n) := ({first s,second s} : Finset (Occ n))

theorem mem_ends {s : Slot n} {o : Occ n} : o ∈ ends s ↔ ∃ k, inputs s k = o := by
  simp [ends,Fin.exists_fin_two,inputs,eq_comm]

structure Packing (O : Finset (Occ n)) (X : Set (Slot n)) : Prop where
  uses : ∀ s ∈ X, Uses O s
  once : ∀ s ∈ X, ∀ t ∈ X, ∀ o, o ∈ ends s → o ∈ ends t → s = t
  covers : ∀ o ∈ O, ∃ s ∈ X, o ∈ ends s

theorem layout_packing {u v z : ℕ} (r : Layout O u v z) :
    Packing O (Set.range (layout r)) := by
  constructor
  · rintro _ ⟨i,rfl⟩; exact layout_uses r i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ o ha hb
    obtain ⟨a,rfl⟩ := mem_ends.mp ha
    obtain ⟨b,hb⟩ := mem_ends.mp hb
    by_cases h : i = j
    · rw [h]
    exact (layout_separate r h a b hb.symm).elim
  · rintro ⟨j,l⟩ hl
    obtain ⟨i,k,e⟩ := layout_covers r j ⟨l,hl⟩
    exact ⟨_,⟨i,rfl⟩,mem_ends.mpr ⟨k,e⟩⟩

variable {X : Set (Slot n)}
abbrev Kind (X : Set (Slot n)) (j : View) := {p : Fin n × Fin n // (j,p) ∈ X}
def size (X : Set (Slot n)) (j : View) := Fintype.card (Kind X j)
def label (X : Set (Slot n)) (j : View) : Fin (size X j) ≃ Kind X j :=
  (Fintype.equivFin _).symm

private theorem in_ends {s : Slot n} {j : View} {i : Fin n} (hp : Packing O X)
    (hs : s ∈ X) (he : (j,i) ∈ ends s) : (j,i) ∈ O := by
  obtain ⟨k,hk⟩ := mem_ends.mp he
  rw [← hk]
  exact hp.uses _ hs k

private theorem endpoint_bijective (hp : Packing O X) {j : View}
    {a b : View} (hab : a ≠ b)
    (f : Fin (size X a) → Ends O j) (g : Fin (size X b) → Ends O j)
    (hf : ∀ i, (j,(f i).val) ∈ ends (a,(label X a i).val))
    (hg : ∀ i, (j,(g i).val) ∈ ends (b,(label X b i).val))
    (hc : ∀ s ∈ X, ∀ l, (j,l) ∈ ends s →
      (∃ i, (f i).val = l) ∨ ∃ i, (g i).val = l) :
    Function.Bijective (Sum.elim f g) := by
  constructor
  · rintro (i|i) (k|k) he
    · change f i = f k at he
      have eq := hp.once _ (label X a i).property _ (label X a k).property _ (hf i)
        (by rw [he]; exact hf k)
      exact congrArg Sum.inl ((label X a).injective (Subtype.ext (congrArg Prod.snd eq)))
    · change f i = g k at he
      exact (hab (congrArg Prod.fst (hp.once _ (label X a i).property _
        (label X b k).property _ (hf i) (by rw [he]; exact hg k)))).elim
    · change g i = f k at he
      exact (hab.symm (congrArg Prod.fst (hp.once _ (label X b i).property _
        (label X a k).property _ (hg i) (by rw [he]; exact hf k)))).elim
    · change g i = g k at he
      have eq := hp.once _ (label X b i).property _ (label X b k).property _ (hg i)
        (by rw [he]; exact hg k)
      exact congrArg Sum.inr ((label X b).injective (Subtype.ext (congrArg Prod.snd eq)))
  · intro l
    obtain ⟨s,hs,he⟩ := hp.covers _ l.property
    rcases hc s hs l.val he with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨.inl i,Subtype.ext hi⟩
    · exact ⟨.inr i,Subtype.ext hi⟩

theorem packing_layout (hp : Packing O X) :
    ∃ r : Layout O (size X 2) (size X 1) (size X 0), Set.range (layout r) = X := by
  let a := label X 2
  let b := label X 1
  let c := label X 0
  have fst (j : View) (x : Kind X j) : (order j 0,x.val.1) ∈ O :=
    hp.uses _ x.property 0
  have snd (j : View) (x : Kind X j) : (order j 1,x.val.2) ∈ O :=
    hp.uses _ x.property 1
  let f : Fin (size X 2) → Ends O 0 := fun i => ⟨(a i).val.1,fst 2 _⟩
  let g : Fin (size X 1) → Ends O 0 := fun i => ⟨(b i).val.1,fst 1 _⟩
  let p : Fin (size X 2) → Ends O 1 := fun i => ⟨(a i).val.2,snd 2 _⟩
  let q : Fin (size X 0) → Ends O 1 := fun i => ⟨(c i).val.2,snd 0 _⟩
  let u : Fin (size X 1) → Ends O 2 := fun i => ⟨(b i).val.2,snd 1 _⟩
  let v : Fin (size X 0) → Ends O 2 := fun i => ⟨(c i).val.1,fst 0 _⟩
  have h₀ : Function.Bijective (Sum.elim f g) := by
    apply endpoint_bijective hp (show (2 : View) ≠ 1 by decide) f g
      (fun _ => mem_insert_self _ _) (fun _ => mem_insert_self _ _)
    rintro ⟨j,x⟩ hx l he
    obtain ⟨i,hi⟩ := (label X j).surjective ⟨x,hx⟩
    have e := congrArg Subtype.val hi
    fin_cases j <;> simp [ends,first,second,order,Equiv.swap_apply_def] at he
    · exact .inr ⟨i,(congrArg Prod.fst e).trans he.symm⟩
    · exact .inl ⟨i,(congrArg Prod.fst e).trans he.symm⟩
  have h₁ : Function.Bijective (Sum.elim p q) := by
    apply endpoint_bijective hp (show (2 : View) ≠ 0 by decide) p q
      (fun _ => mem_insert_of_mem (mem_singleton_self _))
      (fun _ => mem_insert_of_mem (mem_singleton_self _))
    rintro ⟨j,x⟩ hx l he
    obtain ⟨i,hi⟩ := (label X j).surjective ⟨x,hx⟩
    have e := congrArg Subtype.val hi
    fin_cases j <;> simp [ends,first,second,order,Equiv.swap_apply_def] at he
    · exact .inr ⟨i,(congrArg Prod.snd e).trans he.symm⟩
    · exact .inl ⟨i,(congrArg Prod.snd e).trans he.symm⟩
  have h₂ : Function.Bijective (Sum.elim u v) := by
    apply endpoint_bijective hp (show (1 : View) ≠ 0 by decide) u v
      (fun _ => mem_insert_of_mem (mem_singleton_self _)) (fun _ => mem_insert_self _ _)
    rintro ⟨j,x⟩ hx l he
    obtain ⟨i,hi⟩ := (label X j).surjective ⟨x,hx⟩
    have e := congrArg Subtype.val hi
    fin_cases j <;> simp [ends,first,second,order,Equiv.swap_apply_def] at he
    · exact .inr ⟨i,(congrArg Prod.fst e).trans he.symm⟩
    · exact .inl ⟨i,(congrArg Prod.snd e).trans he.symm⟩
  refine ⟨(Equiv.ofBijective _ h₀,Equiv.ofBijective _ h₁,Equiv.ofBijective _ h₂),?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨i|i|i,rfl⟩
    · exact (a i).property
    · exact (b i).property
    · exact (c i).property
  · rintro ⟨j,x⟩ hx
    obtain ⟨i,hi⟩ := (label X j).surjective ⟨x,hx⟩
    fin_cases j
    · exact ⟨.inr (.inr i),Prod.ext rfl (congrArg Subtype.val hi)⟩
    · exact ⟨.inr (.inl i),Prod.ext rfl (congrArg Subtype.val hi)⟩
    · exact ⟨.inl i,Prod.ext rfl (congrArg Subtype.val hi)⟩

theorem equations {u v z : ℕ} (r : Layout O u v z) :
    Fintype.card (Ends O 0) = u+v ∧ Fintype.card (Ends O 1) = u+z ∧
    Fintype.card (Ends O 2) = v+z := by
  exact ⟨by simpa using Fintype.card_congr r.1.symm,
    by simpa using Fintype.card_congr r.2.1.symm,by simpa using Fintype.card_congr r.2.2.symm⟩

def AllImages {d : Cameras F} {w : World F n} (h : Regular d w) (O : Finset (Occ n)) :=
  {y | ∃ X, Packing O X ∧ Completed h X = y}

theorem all_images {d : Cameras F} {w : World F n} (h : Regular d w) (hp : Packing O X) :
    AllImages h O = Images h O (size X 2) (size X 1) (size X 0) := by
  ext y
  constructor
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨r,hr⟩ := packing_layout hp
    obtain ⟨t,ht⟩ := packing_layout hy
    obtain ⟨a,b,c⟩ := equations r
    obtain ⟨p,q,k⟩ := equations t
    obtain ⟨e,f,g⟩ := counts_unique (a.symm.trans p) (b.symm.trans q) (c.symm.trans k)
    rw [e,f,g]
    exact ⟨t,congrArg (Completed h) ht⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,layout_packing r,rfl⟩

open scoped Nat in
theorem formula {d : Cameras F} {w : World F n} (h : Regular d w) (ho : Thin O)
    (hp : Packing O X) :
    Nat.card ↥(AllImages h O) =
      (Fintype.card (Ends O 0))! * (Fintype.card (Ends O 1))! * (Fintype.card (Ends O 2))! /
        ((size X 2)! * (size X 1)! * (size X 0)!) := by
  obtain ⟨r,_⟩ := packing_layout hp
  obtain ⟨a,b,c⟩ := equations r
  rw [all_images h hp]
  exact image_count h ho a b c

def remainder (P : Finpartition O) :=
  O.filter fun o => ¬ ∃ B ∈ tracks P 3, o ∈ B

theorem remainder_eq {P Q : Finpartition O} (e : tracks P 3 = tracks Q 3) :
    remainder P = remainder Q := by unfold remainder; rw [e]

theorem true_thin (O : Finset (Occ n)) : Thin (remainder (TrueParts O)) := by
  intro l hl
  let B := O.filter (Prod.snd · = l)
  have hb : B ∈ (TrueParts O).parts :=
    mem_image.mpr ⟨l,mem_image.mpr ⟨_,(mem_filter.mp (hl 0)).1,rfl⟩,rfl⟩
  have he : B = univ.image (fun j : View => (j,l)) := by
    ext ⟨j,k⟩
    simp [B]
    exact ⟨fun h => h.2.symm,by rintro rfl; exact ⟨(mem_filter.mp (hl j)).1,rfl⟩⟩
  have hc : B.card = 3 := by
    rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    decide
  exact (mem_filter.mp (hl 0)).2
    ⟨B,mem_tracks.mpr ⟨hb,hc⟩,mem_filter.mpr ⟨(mem_filter.mp (hl 0)).1,rfl⟩⟩

private theorem encode_pair {P : Finpartition O} (hp : IsTracking Prod.fst P)
    (B : ↥(tracks P 2)) : ∃ s : Slot n, ends s = B.val := by
  obtain ⟨ha,hc⟩ := mem_tracks.mp B.property
  obtain ⟨⟨i,x⟩,⟨j,y⟩,hne,he⟩ := card_eq_two.mp hc
  have hd : i ≠ j := fun e => hne (hp _ ha (by rw [mem_coe,he]; simp)
    (by rw [mem_coe,he]; simp) e)
  rw [he]
  fin_cases i <;> fin_cases j <;> first
    | exact (hd rfl).elim
    | exact ⟨(0,x,y),rfl⟩
    | exact ⟨(1,x,y),rfl⟩
    | exact ⟨(2,x,y),rfl⟩
    | exact ⟨(0,y,x),Finset.pair_comm _ _⟩
    | exact ⟨(1,y,x),Finset.pair_comm _ _⟩
    | exact ⟨(2,y,x),Finset.pair_comm _ _⟩

theorem packing_of_tracking {P : Finpartition O} (hp : IsTracking Prod.fst P)
    (hs : tracks P 1 = ∅) :
    ∃ X, Packing (remainder P) X ∧ ends '' X = (tracks P 2 : Set (Finset (Occ n))) := by
  choose a ha using encode_pair hp
  refine ⟨Set.range a,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨B,rfl⟩ k
    have h : inputs (a B) k ∈ ends (a B) := mem_ends.mpr ⟨k,rfl⟩
    rw [ha] at h
    obtain ⟨hb,hc⟩ := mem_tracks.mp B.property
    refine mem_filter.mpr ⟨P.subset hb h,?_⟩
    rintro ⟨C,hC,he⟩
    obtain ⟨h₁,h₂⟩ := mem_tracks.mp hC
    have eq := (P.part_eq_of_mem hb h).symm.trans (P.part_eq_of_mem h₁ he)
    rw [eq,h₂] at hc
    contradiction
  · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ o hA hB
    rw [ha] at hA hB
    exact congrArg a (Subtype.ext ((P.part_eq_of_mem (mem_tracks.mp A.property).1 hA).symm.trans
      (P.part_eq_of_mem (mem_tracks.mp B.property).1 hB)))
  · intro o ho
    obtain ⟨hm,ht⟩ := mem_filter.mp ho
    obtain ⟨B,hb,he⟩ := P.exists_mem hm
    rcases hp.card_mem hb with h|h|h
    · exact (ht ⟨_,mem_tracks.mpr ⟨hb,h⟩,he⟩).elim
    · exact ⟨_,⟨⟨B,mem_tracks.mpr ⟨hb,h⟩⟩,rfl⟩,by rw [ha]; exact he⟩
    · exact (notMem_empty B (hs ▸ mem_tracks.mpr ⟨hb,h⟩)).elim
  · ext B
    constructor
    · rintro ⟨_,⟨C,rfl⟩,rfl⟩
      rw [ha]; exact C.property
    · exact fun h => ⟨_,⟨⟨B,h⟩,rfl⟩,ha _⟩

end Packing

section Source
open Transfer MvPolynomial Filter Topology
open scoped Matrix
abbrev SV (n : ℕ) := SourceVar n View
abbrev SP (n : ℕ) := SourcePivot n View
abbrev Pivot4 := Equiv.Perm (Fin 4)

def Safe (s : S F n) :=
  ∀ i j : View, i ≠ j → ∀ l, ¬ (s.camera j).center ≤ backproj (s.camera i) (s.ordered i l)

theorem generic_safe [Infinite F] (hn : 10 ≤ n) :
    GenericOn (sourceAtlas F n View).topology {x | ∀ s : S F n, s.toSource = x → Safe s}
      (validSet F n View) := by
  have aux (l : Fin n) : GenericOn (sourceAtlas F n View).topology
      {x | ∀ s : S F n, s.toSource = x → ∀ i j, i ≠ j →
        ¬ (s.camera j).center ≤ backproj (s.camera i) (s.ordered i l)} (validSet F n View) := by
    obtain ⟨a,ha⟩ := ten_cover (α := Fin n) (by simpa using hn) l
    let e := (Fin.castLEEmb (by decide : 9 ≤ 10)).trans a
    let j := Function.Embedding.refl View
    apply (DecoderRestriction.generic_project e j
      (DecoderRestriction.generic_regular (F := F))).mono
    rintro _ ⟨_,h⟩ s rfl i k hik
    let t := (s.restrict j).select e
    have ht := (h t rfl).2 (normalizeTriple _ _ _)
    rw [← ha]
    exact Bundle.Clear.not_le (ht.2.1 (⟨(i,k),hik⟩,0))
  apply (GenericOn.iInter isIrreducible_validSet aux).mono
  exact fun _ h s hs i j e l => Set.mem_iInter.mp h.2 l s hs i j e

theorem Safe.lifts (h : Safe s) (b : Slot n) :
    ∃ L, Realizes s.camera s.camera b s.world L := by
  let a := (first b).1
  let c := (second b).1
  have hn : a ≠ c := (order b.1).injective.ne (by decide : (0 : View) ≠ 1)
  obtain ⟨L,⟨hp,hb,ep,eb⟩,_⟩ := existsUnique_line_of_distinct_centers
    (h a c hn (first b).2) (h c a hn.symm (second b).2)
  refine ⟨L,fun k => ?_,(observe_eq hp).trans (ep.trans (obs_ordered s _ _).symm),
    (observe_eq hb).trans (eb.trans (obs_ordered s _ _).symm)⟩
  by_cases hk : a = k
  · exact hk ▸ hp
  rw [visible_iff_disjoint_center,disjoint_iff]
  by_contra he
  have ht := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr he)
  rw [finrank_bot] at ht
  have eq : L.space ⊓ (s.camera k).center = (s.camera k).center :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) (by rw [(s.camera k).finrank_center]; omega))
  exact h a k hk _ (eq ▸ (inf_le_left.trans ((imageLine_eq_iff_le_backproj hp _).mp ep)))

variable {R : Type} [CommRing R]

def plane (a : SP n) (x : SV n → R) (o : Occ n) :=
  (chartMat a x o.1)ᵀ *ᵥ chartImage a x o.1 o.2

def minor (p : Pivot4) (u v : Fin 4 → R) :=
  u (p 2) * v (p 3) - u (p 3) * v (p 2)

def frame (p : Pivot4) (u v : Fin 4 → R) (i : Fin 4) (k : Fin 4) :=
  ![if i = 0 then minor p u v else 0,if i = 1 then minor p u v else 0,
    u (p 3)*v (p i)-u (p i)*v (p 3),u (p i)*v (p 2)-u (p 2)*v (p i)] (p.symm k)

def vec (a : SP n) (x : SV n → R) (b : Slot n) (p : Pivot4) :=
  let f := frame p (plane a x (first b)) (plane a x (second b))
  (chartMat a x b.1 *ᵥ f 0) ⨯₃ (chartMat a x b.1 *ᵥ f 1)

theorem eval_plane (a : SP n) (x : SV n → F) (o : Occ n) :
    eval x ∘ plane a X o = plane a x o := by
  funext i
  unfold plane
  rw [Function.comp_apply,RingHom.map_mulVec,eval_chartImage]
  have hm : (chartMat a X o.1).map (eval x) = chartMat a x o.1 := by
    rw [map_chartMat,eval_comp_X]
  rw [← hm]; rfl

theorem eval_frame (p : Pivot4) (x : SV n → F)
    (u v : Fin 4 → MvPolynomial (SV n) F) (i : Fin 4) :
    eval x ∘ frame p u v i = frame p (eval x ∘ u) (eval x ∘ v) i := by
  funext k
  obtain ⟨j,rfl⟩ := p.surjective k
  fin_cases j <;> simp [frame,minor,apply_ite (eval x)]

theorem eval_vec (a : SP n) (x : SV n → F) (b : Slot n) (p : Pivot4) :
    eval x ∘ vec a X b p = vec a x b p := by
  have hm (i : Fin 4) :
      eval x ∘ (chartMat a X b.1 *ᵥ frame p (plane a X (first b)) (plane a X (second b)) i) =
      chartMat a x b.1 *ᵥ frame p (plane a x (first b)) (plane a x (second b)) i := by
    funext k
    rw [Function.comp_apply,RingHom.map_mulVec,map_chartMat,eval_comp_X,
      eval_frame,eval_plane,eval_plane]
  unfold vec
  rw [map_cross,hm,hm]

variable {a : SP n} {x : SV n → F} {b : Slot n} {L : Line F}
open Projectivization

private theorem plane_spec (hs : s.toSource = (sourceAtlas F n View).chart a x) (o : Occ n) :
    plane a x o ≠ 0 ∧ backproj (s.camera o.1) (obs s.camera s.world o) =
      LinearMap.ker (dotProductBilin F F (plane a x o)) := by
  have hr := (chart_mem_validSet_iff a x).mp ⟨s,hs⟩
  have hc : s.camera o.1 = Camera.mk' _ (hr o.1).1 :=
    Camera.ext (congrFun (congrArg Prod.snd hs) o.1)
  obtain ⟨hu,he⟩ := ordered_chart hs o.1 o.2
  refine ⟨transpose_mulVec_ne_zero (hr o.1).1 hu,?_⟩
  change backproj _ (obs _ _ (o.1,o.2)) = _
  rw [obs_ordered,he,hc,backproj_mk]; rfl

private theorem space_eq (hs : s.toSource = (sourceAtlas F n View).chart a x)
    (h : Safe s) (hl : Realizes s.camera s.camera b s.world L) :
    let P := LinearMap.ker (dotProductBilin F F (plane a x (first b)))
    let Q := LinearMap.ker (dotProductBilin F F (plane a x (second b)))
    P ≠ Q ∧ L.space = P ⊓ Q := by
  dsimp only
  rw [← (plane_spec hs _).2,← (plane_spec hs _).2]
  have ne : (first b).1 ≠ (second b).1 := (order b.1).injective.ne (by decide : (0:View) ≠ 1)
  have hn := h _ _ ne (first b).2
  rw [← obs_ordered] at hn
  have e := backproj_ne_of_not_center_le (x₂ := obs s.camera s.world (second b)) hn
  refine ⟨e,Submodule.eq_of_le_of_finrank_eq ?_ (L.finrank_eq.trans (backprojLine e).finrank_eq.symm)⟩
  exact le_inf ((imageLine_eq_iff_le_backproj (hl.1 _) _).mp
    ((observe_eq (hl.1 _)).symm.trans hl.2.1))
    ((imageLine_eq_iff_le_backproj (hl.1 _) _).mp ((observe_eq (hl.1 _)).symm.trans hl.2.2))

private theorem frame_zero (p : Pivot4) (u v : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    u ⬝ᵥ frame p u v i = 0 ∧ v ⬝ᵥ frame p u v i = 0 := by
  have e (t : Fin 4 → F) : t ⬝ᵥ frame p u v i =
      ∑ j, t (p j) * frame p u v i (p j) := (Equiv.sum_comp p _).symm
  rw [e,e]
  rcases hi with rfl|rfl <;> simp [Fin.sum_univ_four,frame,minor] <;> constructor <;> ring

theorem vec_rep (hs : s.toSource = (sourceAtlas F n View).chart a x)
    (h : Safe s) (hl : Realizes s.camera s.camera b s.world L)
    (p : Pivot4) (hn : vec a x b p ≠ 0) :
    mk F _ hn = observe (s.camera b.1) L := by
  let f := frame p (plane a x (first b)) (plane a x (second b))
  have mem (i : Fin 4) (hi : i = 0 ∨ i = 1) : f i ∈ L.space := by
    rw [(space_eq hs h hl).2]
    exact frame_zero _ _ _ hi
  have hr := ((chart_mem_validSet_iff a x).mp ⟨s,hs⟩ b.1).1
  have hc : s.camera b.1 = Camera.mk' _ hr := Camera.ext (congrFun (congrArg Prod.snd hs) b.1)
  have hv : Visible (Camera.mk' _ hr) L := hc ▸ hl.1 b.1
  obtain ⟨u,v,hu⟩ := L.exists_isBasis
  rw [hc,observe_eq hv,imageLine_mk _ hu]
  apply (mk_eq_mk_iff' F _ _ _ _).mpr
  apply exists_smul_cross
  rw [← hu.map_eq]
  apply Submodule.span_le.mpr
  rintro _ (rfl|hx)
  · exact ⟨_,mem 0 (.inl rfl),rfl⟩
  · rw [Set.mem_singleton_iff] at hx
    subst_vars
    exact ⟨_,mem 1 (.inr rfl),rfl⟩

theorem vec_exists (hs : s.toSource = (sourceAtlas F n View).chart a x)
    (h : Safe s) (hl : Realizes s.camera s.camera b s.world L) :
    ∃ p, vec a x b p ≠ 0 := by
  obtain ⟨p,y,rfl⟩ := (lineAtlas F).cover L
  let u := plane a x (first b)
  let v := plane a x (second b)
  obtain ⟨hne,he⟩ := space_eq hs h hl
  obtain ⟨hd,h₀,h₁,h₂,h₃⟩ := lineInPlane_cramer (plane_spec hs (first b)).1
    (plane_spec hs (second b)).1 hne
    ((lineChart_le_ker_iff u p y).mp (he.le.trans inf_le_left))
    ((lineChart_le_ker_iff v p y).mp (he.le.trans inf_le_right))
  have hD : minor p u v ≠ 0 := hd
  have hU : frame p u v 0 = minor p u v • lineU p y := by
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    fin_cases i <;> simp [frame,lineU,h₀,h₁,minor,u,v,mul_div_cancel₀ _ hd]
  have hV : frame p u v 1 = minor p u v • lineV p y := by
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    fin_cases i <;> simp [frame,lineV,h₂,h₃,minor,u,v,mul_div_cancel₀ _ hd]
  have hr := ((chart_mem_validSet_iff a x).mp ⟨s,hs⟩ b.1).1
  have hc : s.camera b.1 = Camera.mk' _ hr := Camera.ext (congrFun (congrArg Prod.snd hs) b.1)
  have hv : Visible (Camera.mk' _ hr) (lineChart p y) := hc ▸ hl.1 b.1
  have hn := (visible_mk'_iff _ (lineChart_isBasis p y)).mp hv
  refine ⟨p,?_⟩
  change imageVec _ (frame p u v 0) (frame p u v 1) ≠ 0
  simp only [hU,hV,imageVec,Matrix.mulVec_smul,map_smul,LinearMap.smul_apply]
  exact smul_ne_zero hD (smul_ne_zero hD hn)

private theorem near_ne (x : SV n → F) (f : Fin 3 → MvPolynomial (SV n) F)
    (hx : eval x ∘ f ≠ 0) : ∀ᶠ y in @nhds _ (zariski F (SV n)) x, eval y ∘ f ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let := zariski F (SV n)
  exact Filter.Eventually.mono ((isOpen_ne_zero (f i)).eventually_mem hi)
    fun _ he eq => he (congrFun eq i)

private theorem mk_ne {v w : V3 F} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk F v hv ≠ Projectivization.mk F w hw ↔ v ⨯₃ w ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent,← Projectivization.independent_pair_iff_ne,
    Projectivization.independent_mk_iff_LinearIndependent]

theorem near_regular (hs : s.toSource = (sourceAtlas F n View).chart a x)
    (h : Regular s.camera s.world) :
    ∀ᶠ y in @nhds _ (zariski F (SV n)) x,
      ∀ t : S F n, t.toSource = (sourceAtlas F n View).chart a y →
        Safe t → Regular t.camera t.world := by
  let := zariski F (SV n)
  have hs' : Safe s := fun i j e l => by rw [← obs_ordered]; exact h.clear i j e l
  choose p hp using fun b => vec_exists hs hs' (lifted_spec h b)
  have hv : ∀ᶠ y in 𝓝 x, ∀ b, vec a y b (p b) ≠ 0 := by
    refine eventually_all.2 fun b => ?_
    simpa only [eval_vec] using near_ne x (vec a X b (p b)) (by rw [eval_vec]; exact hp b)
  have ha : ∀ᶠ y in 𝓝 x, ∀ b l, ¬ (b.2.1 = l ∧ b.2.2 = l) →
      vec a y b (p b) ⨯₃ chartImage a y b.1 l ≠ 0 := by
    refine eventually_all.2 fun b => eventually_all.2 fun l => eventually_all.2 fun e => ?_
    have e₀ : vec a x b (p b) ⨯₃ chartImage a x b.1 l ≠ 0 := by
      obtain ⟨hu,he⟩ := ordered_chart hs b.1 l
      rw [← mk_ne (hp b) hu,vec_rep hs hs' (lifted_spec h b),← he,← obs_ordered]
      exact h.avoid b l e _ (lifted_spec h b)
    simpa only [map_cross,eval_vec,eval_chartImage] using
      near_ne x (vec a X b (p b) ⨯₃ chartImage a X b.1 l)
        (by rw [map_cross,eval_vec,eval_chartImage]; exact e₀)
  have hb : ∀ᶠ y in 𝓝 x, ∀ b c : Slot n, b.1 = c.1 → Separate b c →
      vec a y b (p b) ⨯₃ vec a y c (p c) ≠ 0 := by
    refine eventually_all.2 fun b => eventually_all.2 fun c => eventually_all.2 fun e =>
      eventually_all.2 fun f => ?_
    have e₀ : vec a x b (p b) ⨯₃ vec a x c (p c) ≠ 0 := by
      rw [← mk_ne (hp b) (hp c),vec_rep hs hs' (lifted_spec h b),
        vec_rep hs hs' (lifted_spec h c)]
      exact h.pred b c e f _ _ (lifted_spec h b) (lifted_spec h c)
    simpa only [map_cross,eval_vec] using near_ne x (vec a X b (p b) ⨯₃ vec a X c (p c))
      (by rw [map_cross,eval_vec,eval_vec]; exact e₀)
  filter_upwards [hv,ha,hb] with y hy he hf t ht ht'
  refine ⟨t.valid,ht'.lifts,?_,?_,fun i j e l => by rw [obs_ordered]; exact ht' i j e l⟩
  · intro b l e L hl
    obtain ⟨hu,hu'⟩ := ordered_chart ht b.1 l
    rw [← vec_rep ht ht' hl _ (hy b),obs_ordered,hu',mk_ne]
    exact he b l e
  · intro b c e f L M hl hm
    rw [← vec_rep ht ht' hl _ (hy b),← vec_rep ht ht' hm _ (hy c),mk_ne]
    exact hf b c e f

theorem generic_regular [Infinite F] (hn : 10 ≤ n) :
    GenericOn (sourceAtlas F n View).topology
      {x | ∀ s : S F n, s.toSource = x → Regular s.camera s.world} (validSet F n View) := by
  let A := sourceAtlas F n View
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := (generic_safe (F := F) hn).nonempty
  have hd : Distinct s.camera := by
    intro i j e
    by_contra hij
    apply hs s rfl i j hij ⟨0,by omega⟩
    change (s.camera i).center = (s.camera j).center at e
    rw [← e]
    exact center_le_backproj _ _
  obtain ⟨w,_,hw⟩ := GenericOn.nonempty
    (show GenericOn (WA F n).topology {w | Regular s.camera w} Set.univ from regular hd)
  let t : S F n := ⟨w,s.camera,hw.valid⟩
  obtain ⟨a,x,hx⟩ := A.cover t.toSource
  let := zariski F (SV n)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp (near_regular (s := t) hx.symm hw)
  have hg := GenericOn.of_isOpen (V := validSet F n View) (A.isOpen_chart_image a ho)
    ⟨t.toSource,⟨t,rfl⟩,x,hm,hx⟩
  apply ((generic_safe hn).inter isIrreducible_validSet hg).mono
  rintro _ ⟨_,he,y,hy,rfl⟩ u h
  exact hu hy u h (he u h)

end Source

section Retained

def kept (O : Finset (Occ n)) (l : Fin n) := ∀ j, (j,l) ∈ O
abbrev Kept (O : Finset (Occ n)) := {l : Fin n // kept O l}
abbrev rest (O : Finset (Occ n)) := remainder (TrueParts O)
def block (O : Finset (Occ n)) (l : Fin n) := O.filter (Prod.snd · = l)

theorem kept_iff {l : Fin n} : kept O l ↔ block O l ∈ tracks (TrueParts O) 3 := by
  constructor
  · intro h
    have he : block O l = univ.image (fun j : View => (j,l)) := by
      ext ⟨j,k⟩
      simp [block]
      exact ⟨fun e => e.2.symm,by rintro rfl; exact ⟨h j,rfl⟩⟩
    refine mem_tracks.mpr ⟨mem_image.mpr ⟨l,mem_image.mpr ⟨_,h 0,rfl⟩,rfl⟩,?_⟩
    rw [he,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
    decide
  · intro h j
    obtain ⟨k,hk⟩ := full (P := TrueParts O)
      (isTracking_groupBy (fun _ _ _ _ e f => Prod.ext f e)) ⟨_,h⟩ j
    change (j,k) ∈ O.filter (Prod.snd · = l) at hk
    obtain ⟨hm,hkl⟩ := mem_filter.mp hk
    exact (show k = l from hkl) ▸ hm

theorem mem_rest {j : View} {l : Fin n} : (j,l) ∈ rest O ↔ (j,l) ∈ O ∧ ¬ kept O l := by
  rw [rest,remainder,mem_filter]
  refine and_congr_right fun hm => not_congr ⟨?_,?_⟩
  · rintro ⟨B,hb,he⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp (mem_tracks.mp hb).1
    subst B
    have hkl : l = k := (mem_filter.mp he).2
    subst k
    exact kept_iff.mpr hb
  · exact fun h => ⟨_,kept_iff.mp h,mem_filter.mpr ⟨hm,rfl⟩⟩

theorem kept_card (O : Finset (Occ n)) :
    Fintype.card (Kept O) = (tracks (TrueParts O) 3).card := by
  let f : Kept O → ↥(tracks (TrueParts O) 3) := fun l => ⟨_,kept_iff.mp l.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro l k e
      have he : block O l = block O k := congrArg Subtype.val e
      have h : (0,l.val) ∈ block O l := mem_filter.mpr ⟨l.property 0,rfl⟩
      rw [he] at h
      exact Subtype.ext (mem_filter.mp h).2
    · rintro ⟨B,hb⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp (mem_tracks.mp hb).1
      subst B
      exact ⟨⟨k,kept_iff.mpr hb⟩,rfl⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f hf)

theorem ends_card (O : Finset (Occ n)) (j : View) :
    Fintype.card (Ends O j) = (O.filter (Prod.fst · = j)).card := by
  let e : Ends O j ≃ ↥(O.filter (Prod.fst · = j)) :=
    { toFun := fun l => ⟨(j,l.val),mem_filter.mpr ⟨l.property,rfl⟩⟩
      invFun := fun o => ⟨o.val.2,by
        obtain ⟨⟨k,i⟩,h⟩ := o
        obtain ⟨hm,he⟩ := mem_filter.mp h
        change k = j at he
        subst k; exact hm⟩
      left_inv := fun _ => rfl
      right_inv := fun o => Subtype.ext (Prod.ext (mem_filter.mp o.property).2.symm rfl) }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem ends_split (O : Finset (Occ n)) (j : View) :
    Fintype.card (Ends O j) = Fintype.card (Kept O) + Fintype.card (Ends (rest O) j) := by
  let f : Kept O ⊕ Ends (rest O) j → Ends O j :=
    Sum.elim (fun l => ⟨l.val,l.property j⟩) (fun l => ⟨l.val,(mem_rest.mp l.property).1⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (i|i) (k|k) e
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : Ends O j => x.val) e))
      · have h : i.val = k.val := congrArg (fun x : Ends O j => x.val) e
        exact ((mem_rest.mp k.property).2 (h ▸ i.property)).elim
      · have h : k.val = i.val := congrArg (fun x : Ends O j => x.val) e.symm
        exact ((mem_rest.mp i.property).2 (h ▸ k.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : Ends O j => x.val) e))
    · intro l
      by_cases h : kept O l
      · exact ⟨.inl ⟨l,h⟩,rfl⟩
      · exact ⟨.inr ⟨l,mem_rest.mpr ⟨l.property,h⟩⟩,rfl⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f hf).symm

theorem number_pairs (ho : Covered O) (hs : tracks (TrueParts O) 1 = ∅)
    {u v z : ℕ} (r : Layout (rest O) u v z) :
    (tracks (TrueParts O) 2).card = u+v+z ∧ Fintype.card (Kept O) + (u+v+z) = n := by
  obtain ⟨a,b,c⟩ := equations r
  have e := card_eq_sum_views Prod.fst O
  rw [Fin.sum_univ_three,← ends_card,← ends_card,← ends_card,
    ends_split,ends_split O 1,ends_split O 2,a,b,c] at e
  obtain ⟨hp,hn,_⟩ := true_tracking ho
  have hm := hp.card_parts_eq
  have hk := hp.card_eq
  have ht := kept_card O
  simp only [TrueParts] at *
  rw [hs,card_empty] at hm hk
  omega

variable {d : Cameras F} {w : World F n}
abbrev Pics (F : Type) [Field F] := View → Set (ImageLine F)

def retain (d : Cameras F) (w : World F n) (O : Finset (Occ n)) (y : Pics F) : Pics F :=
  fun j => Set.range (fun l : Kept O => obs d w (j,l.val)) ∪ y j

theorem output_not_kept (h : Regular d w) {b : Slot n} (hb : Uses (rest O) b)
    (j : View) (l : Kept O) : output h b j ≠ obs d w (j,l.val) := by
  by_cases e : j = b.1
  · subst j
    exact h.avoid _ _ (fun he => (mem_rest.mp (hb 0)).2
      (show kept O b.2.1 from he.1.symm ▸ l.property)) _ (lifted_spec h b)
  intro he
  have hm := existing h hb e
  rw [he] at hm
  obtain ⟨k,hk,hkl⟩ := observations_iff.mp hm
  exact (mem_rest.mp hk).2 ((obs_inj h.valid j hkl).symm ▸ l.property)

theorem retain_inj (h : Regular d w) :
    Set.InjOn (retain d w O) (AllImages h (rest O)) := by
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩ he
  have aux (X Y : Set (Slot n)) (hx : Packing (rest O) X)
      (e : retain d w O (Completed h X) = retain d w O (Completed h Y)) (j : View) :
      Completed h X j ⊆ Completed h Y j := by
    rintro _ ⟨b,hb,rfl⟩
    have hm : output h b j ∈ retain d w O (Completed h Y) j := by
      rw [← e]; exact .inr ⟨_,hb,rfl⟩
    exact hm.resolve_left fun ⟨l,hl⟩ => output_not_kept h (hx.uses _ hb) j l hl.symm
  exact funext fun j => (aux X Y hx he j).antisymm (aux Y X hy he.symm j)

def pictures (d : Cameras F) (w : World F n) : Pics F :=
  fun j => Set.range fun l => obs d w (j,l)

def Completions (s : S F n) (O : Finset (Occ n)) : Set (Pics F) :=
  {y | ∃ (t : S F n) (Q : Finset (Occ n)), Covered Q ∧
    observations s.camera s.world O = observations t.camera t.world Q ∧
    pictures t.camera t.world = y}

theorem layout_full (h : Regular s.camera s.world) (ho : Covered O)
    (hs : tracks (TrueParts O) 1 = ∅) {u v z : ℕ} (r : Layout (rest O) u v z) :
    retain s.camera s.world O (Completed h (Set.range (layout r))) ∈ Completions s O := by
  let I := Kept O ⊕ Index u v z
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by
    simp only [I,Index,Fintype.card_sum,Fintype.card_fin,← add_assoc]
    have hn := (number_pairs ho hs r).2
    omega)
  let W : I → Line F := Sum.elim (fun l => s.world l.val) (fun i => lifted h (layout r i))
  let v' : World F n := W ∘ e
  have vis (j : View) (i : I) : Visible (s.camera j) (W i) := by
    rcases i with l|i
    · exact (s.valid j).visible l.val
    · exact (lifted_spec h (layout r i)).1 j
  have inj (j : View) : Function.Injective (fun i => observe (s.camera j) (W i)) := by
    rintro (l|i) (k|m) he
    · exact congrArg Sum.inl (Subtype.ext (obs_inj h.valid j he))
    · exact (output_not_kept h (layout_uses r m) j l he.symm).elim
    · exact (output_not_kept h (layout_uses r i) j k he).elim
    · by_cases hi : i = m
      · rw [hi]
      exact (disjoint_outputs h (true_thin O) (layout_uses r i) (layout_uses r m)
        (layout_separate r hi) j he).elim
  have hv (j : View) : Valid (s.camera j) v' := by
    refine ⟨fun i => vis j (e i),fun i k he => e.injective (inj j ?_)⟩
    exact (observe_eq (vis j (e i))).trans (he.trans (observe_eq (vis j (e k))).symm)
  let Q : Finset (Occ n) := univ.filter fun o =>
    obs s.camera v' o ∈ observations s.camera s.world O o.1
  refine ⟨⟨v',s.camera,hv⟩,Q,?_,?_,?_⟩
  · intro i
    have aux (k : I) : ∃ j, observe (s.camera j) (W k) ∈ observations s.camera s.world O j := by
      rcases k with l|k
      · exact ⟨0,observations_iff.mpr ⟨l.val,l.property 0,rfl⟩⟩
      · let b := layout r k
        exact ⟨(first b).1,observations_iff.mpr ⟨(first b).2,
          (mem_rest.mp (layout_uses r k 0)).1,(lifted_spec h b).2.1.symm⟩⟩
    obtain ⟨j,hj⟩ := aux (e i)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · change observations s.camera s.world O = observations s.camera v' Q
    funext j
    ext y
    constructor
    · intro hy
      have aux : ∃ k : I, observe (s.camera j) (W k) = y := by
        obtain ⟨l,hl,rfl⟩ := observations_iff.mp hy
        by_cases hk : kept O l
        · exact ⟨.inl ⟨l,hk⟩,rfl⟩
        obtain ⟨i,b,hb⟩ := layout_covers r j ⟨l,mem_rest.mpr ⟨hl,hk⟩⟩
        have he := match_input (lifted_spec h (layout r i)) b
        rw [hb] at he
        exact ⟨.inr i,he⟩
      obtain ⟨k,hk⟩ := aux
      obtain ⟨i,rfl⟩ := e.surjective k
      exact observations_iff.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [← hk] at hy; exact hy⟩,hk⟩
    · intro hy
      obtain ⟨l,hl,rfl⟩ := observations_iff.mp hy
      exact (mem_filter.mp hl).2
  · funext j
    change Set.range ((fun k => observe (s.camera j) (W k)) ∘ e) = _
    rw [e.surjective.range_comp]
    ext y
    constructor
    · rintro ⟨l|k,rfl⟩
      · exact .inl ⟨l,rfl⟩
      · exact .inr ⟨_,⟨k,rfl⟩,rfl⟩
    · rintro (⟨l,rfl⟩|⟨_,⟨k,rfl⟩,rfl⟩)
      · exact ⟨.inl l,rfl⟩
      · exact ⟨.inr k,rfl⟩

theorem pics_card (s : S F n) (j : View) :
    (pictures s.camera s.world j).ncard = n := by
  rw [pictures,Set.ncard_range_of_injective (obs_inj s.valid j)]
  simp

theorem normalize_competitor (g : PGL(4,F)) (hg : g • s.camera = t.camera) :
    ∃ v : World F n, (∀ j, Valid (s.camera j) v) ∧
      ∀ j i, obs s.camera v (j,i) = obs t.camera t.world (j,i) := by
  let a := g⁻¹ • t
  have ha : a.camera = s.camera := by rw [Scene.smul_camera,← hg,inv_smul_smul]
  refine ⟨a.world,fun j => by rw [← ha]; exact a.valid j,fun j i => ?_⟩
  rw [← ha,obs_ordered,obs_ordered,Scene.ordered_smul]

theorem retained_mem (h : Regular s.camera s.world) (ho : Covered O)
    (hs : tracks (TrueParts O) 1 = ∅) :
    retain s.camera s.world O '' AllImages h (rest O) ⊆ Completions s O := by
  rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := packing_layout hx
  rw [← hr]
  exact layout_full h ho hs r

theorem completions_eq (h : Regular s.camera s.world) (ht : Test s)
    (ho : Covered O) (hk : 10 ≤ excess O n) (hs : tracks (TrueParts O) 1 = ∅) :
    Completions s O = retain s.camera s.world O '' AllImages h (rest O) := by
  refine Set.Subset.antisymm ?_ (retained_mem h ho hs)
  rintro _ ⟨t,Q,hq,he,rfl⟩
  obtain ⟨⟨g,hg⟩,f,hf,_,_,hp,_,_,hr⟩ := camera_and_tracks ht hk ho hq he
  obtain ⟨v,hv,ev⟩ := normalize_competitor g hg
  obtain ⟨et,es,_⟩ := hr hs
  obtain ⟨X,hx,ex⟩ := packing_of_tracking hp es
  rw [remainder_eq et] at hx
  have data (B : Finset (Occ n)) (hb : B ∈ (groupBy O f).parts) :
      ∃ l, ∀ o ∈ B, observe (s.camera o.1) (v l) = obs s.camera s.world o := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    refine ⟨l,fun o h' => ?_⟩
    obtain ⟨hm,ef⟩ := mem_filter.mp h'
    rw [← ef]
    exact (ev _ _).trans (hf o hm).2.symm
  have sub (j : View) : retain s.camera s.world O (Completed h X) j ⊆
      pictures t.camera t.world j := by
    rintro _ (⟨i,rfl⟩|⟨b,hb,rfl⟩)
    · have hm := kept_iff.mp i.property
      rw [← et] at hm
      obtain ⟨l,hl⟩ := data _ (mem_tracks.mp hm).1
      exact ⟨l,(ev j l).symm.trans (hl _ (mem_filter.mpr ⟨i.property j,rfl⟩))⟩
    · have hm : ends b ∈ tracks (groupBy O f) 2 := by
        rw [← mem_coe,← ex]; exact ⟨b,hb,rfl⟩
      obtain ⟨l,hl⟩ := data _ (mem_tracks.mp hm).1
      have h₀ := hl (first b) (mem_insert_self _ _)
      have h₁ := hl (second b) (mem_insert_of_mem (mem_singleton_self _))
      have hr := lifted_spec h b
      have hn : (first b).1 ≠ (second b).1 :=
        (order b.1).injective.ne (by decide : (0 : View) ≠ 1)
      have eq := h.unique hn (fun k => (hv k).visible l) hr.1 h₀ hr.2.1
        (h₁.trans hr.2.2.symm)
      exact ⟨l,(ev j l).symm.trans (congrArg (observe (s.camera j)) eq)⟩
  have hy : Completed h X ∈ AllImages h (rest O) := ⟨X,hx,rfl⟩
  obtain ⟨u,_,_,_,hu⟩ := retained_mem h ho hs ⟨_,hy,rfl⟩
  refine ⟨_,hy,funext fun j => Set.eq_of_subset_of_ncard_le (sub j) ?_
    (Set.finite_range _)⟩
  rw [← hu,pics_card,pics_card]

open scoped Nat in
theorem eq_pair (h : Regular s.camera s.world) (ht : Test s)
    (ho : Covered O) (hk : 10 ≤ excess O n) (hs : tracks (TrueParts O) 1 = ∅)
    {X : Set (Slot n)} (hp : Packing (rest O) X) :
    Nat.card ↥(Completions s O) =
      (Fintype.card (Ends (rest O) 0))! * (Fintype.card (Ends (rest O) 1))! *
      (Fintype.card (Ends (rest O) 2))! / ((size X 2)! * (size X 1)! * (size X 0)!) := by
  rw [completions_eq h ht ho hk hs]
  exact (Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (retain_inj (O := O) h)).symm).trans
    (formula h (true_thin O) hp)

theorem true_completion (s : S F n) (ho : Covered O) :
    pictures s.camera s.world ∈ Completions s O := ⟨s,O,ho,rfl,rfl⟩

theorem singleton_infinite [Infinite F] (h : Regular s.camera s.world)
    (ho : Covered O) (hs : tracks (TrueParts O) 1 ≠ ∅) :
    (Completions s O).Infinite := by
  obtain ⟨B,hb⟩ := nonempty_iff_ne_empty.mpr hs
  obtain ⟨hp,hc⟩ := mem_tracks.mp hb
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨i,k⟩,he⟩ := card_eq_one.mp hc
  have single (j) (hj : (j,l) ∈ O) : j = i := by
    have hm : (j,l) ∈ O.filter (Prod.snd · = l) := mem_filter.mpr ⟨hj,rfl⟩
    rw [he] at hm
    exact congrArg Prod.fst (mem_singleton.mp hm)
  obtain ⟨L,E,hE,hi,hv⟩ := singleton_family (O := O) h single
  obtain ⟨j,hj⟩ := exists_ne i
  let y (z) := pictures s.camera (Function.update s.world l (L z))
  have hy : ∀ z ∉ E, y z ∈ Completions s O := fun z hz =>
    ⟨⟨_,_,(hv z hz).1⟩,O,ho,(hv z hz).2.symm,rfl⟩
  intro hf
  have fin : (⋃ p ∈ Completions s O, p j).Finite := by
    refine hf.biUnion fun p hp => ?_
    obtain ⟨t,_,_,_,rfl⟩ := hp
    exact Set.finite_range _
  apply hE.infinite_compl
  apply (fin.preimage (hi j hj.symm).injOn).subset
  intro z hz
  refine Set.mem_iUnion₂.mpr ⟨_,hy z hz,l,?_⟩
  simp [obs]


theorem completion_unique_iff [Infinite F] (h : Regular s.camera s.world) (ht : Test s)
    (ho : Covered O) (hk : 10 ≤ excess O n) :
    (Completions s O).Subsingleton ↔ tracks (TrueParts O) 1 = ∅ ∧
      (tracks (TrueParts O) 2).card ≤ 1 := by
  by_cases hs : tracks (TrueParts O) 1 = ∅
  · obtain ⟨X,hx,_⟩ := packing_of_tracking (true_tracking ho).1 hs
    obtain ⟨r,hr⟩ := packing_layout hx
    have hn := (number_pairs ho hs r).1
    rw [completions_eq h ht ho hk hs,all_images h hx]
    constructor
    · intro hu
      refine ⟨hs,?_⟩
      by_contra hp
      obtain ⟨t,he⟩ := exchange_images h (true_thin O) (by omega) r
      have eq := hu (Set.mem_image_of_mem _ (show Completed h (Set.range (layout t)) ∈
        Images h (rest O) (size X 2) (size X 1) (size X 0) from ⟨t,rfl⟩))
        (Set.mem_image_of_mem _ ⟨r,rfl⟩)
      exact he (retain_inj (O := O) h ⟨_,layout_packing t,rfl⟩ ⟨_,layout_packing r,rfl⟩ eq)
    · rintro ⟨_,hp⟩ _ ⟨_,⟨t,rfl⟩,rfl⟩ _ ⟨_,⟨u,rfl⟩,rfl⟩
      rw [forced t u (by omega)]
  · exact iff_of_false (fun hu => singleton_infinite h ho hs hu.finite) (fun e => hs e.1)

theorem residual_size (O : Finset (Occ n)) (j : View) :
    Fintype.card (Ends (rest O) j) =
      (O.filter (Prod.fst · = j)).card - (tracks (TrueParts O) 3).card := by
  have h := ends_split O j
  rw [kept_card,ends_card O] at h
  omega

open scoped Nat in
theorem pair_formula (h : Regular s.camera s.world) (ht : Test s)
    (ho : Covered O) (hk : 10 ≤ excess O n) (hs : tracks (TrueParts O) 1 = ∅) :
    ∃ X, Packing (rest O) X ∧ ends '' X = (tracks (TrueParts O) 2 : Set (Finset (Occ n))) ∧
      Fintype.card (Ends (rest O) 0) = size X 2 + size X 1 ∧
      Fintype.card (Ends (rest O) 1) = size X 2 + size X 0 ∧
      Fintype.card (Ends (rest O) 2) = size X 1 + size X 0 ∧
      (tracks (TrueParts O) 2).card = size X 2 + size X 1 + size X 0 ∧
      Nat.card ↥(Completions s O) =
        (Fintype.card (Ends (rest O) 0))! * (Fintype.card (Ends (rest O) 1))! *
        (Fintype.card (Ends (rest O) 2))! / ((size X 2)! * (size X 1)! * (size X 0)!) := by
  obtain ⟨X,hx,he⟩ := packing_of_tracking (true_tracking ho).1 hs
  obtain ⟨r,_⟩ := packing_layout hx
  obtain ⟨a,b,c⟩ := equations r
  exact ⟨X,hx,he,a,b,c,(number_pairs ho hs r).1,eq_pair h ht ho hk hs hx⟩

end Retained

def Good (s : S F n) := Test s ∧ Regular s.camera s.world

theorem complex (hn : 10 ≤ n) :
    GenericOn (sourceAtlas ℂ n View).topology {x | ∀ s : S ℂ n, s.toSource = x → Good s}
      (validSet ℂ n View) :=
  ((generic_test n).inter isIrreducible_validSet (generic_regular hn)).mono
    fun _ h s hs => ⟨h.2.1 s hs,h.2.2 s hs⟩

theorem real (hn : 10 ≤ n) :
    GenericOn (sourceAtlas ℝ n View).topology {x | ∀ s : S ℝ n, s.toSource = x → Good s}
      (validSet ℝ n View) :=
  ((generic_test_real hn).inter isIrreducible_validSet (generic_regular hn)).mono
    fun _ h s hs => ⟨h.2.1 s hs,h.2.2 s hs⟩

theorem ten_le_lines (ho : Covered O) (hk : 10 ≤ excess O n) : 10 ≤ n := by
  obtain ⟨hp,hn,_⟩ := true_tracking ho
  have h := hp.card_parts_eq
  rw [hp.excess_eq hn] at hk
  omega

end Unlabeled.Pairs
