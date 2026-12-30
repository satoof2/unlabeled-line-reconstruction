module

public import Unlabeled.Extend
public import Unlabeled.Real
public import Unlabeled.RelativeBasis
import Mathlib.Tactic

/-! Uniform completion via an auxiliary nine-track cover. -/
@[expose] public noncomputable section
namespace Unlabeled.Uniform
open MvPolynomial Zariski Extend PairCompletion Topology
open Filter hiding join
open scoped Classical MatrixGroups

section Projection
variable {K A B C : Type} [Field K] [Infinite K] [Finite A] [Finite B] [Finite C]

def left (x : A ⊕ B → K) := x ∘ Sum.inl
def right (x : A ⊕ B → K) := x ∘ Sum.inr

theorem basis {T : Set (A ⊕ B → K)} (ht : IsIrred T) :
    ∃ J : Finset (A ⊕ B), J.card + zdim (left '' T) = zdim T ∧
      (∀ i, Sum.inl i ∉ J) ∧
      ∀ p : MvPolynomial (A ⊕ J) K,
        (∀ x ∈ T, eval (Sum.elim (left x) (fun j : J => x j)) p = 0) →
        ∀ x ∈ T, ∀ u : J → K, eval (Sum.elim (left x) u) p = 0 := by
  let n : A → MvPolynomial (A ⊕ B) K := fun i => X (.inl i)
  let d : A → MvPolynomial (A ⊕ B) K := fun _ => 1
  have E : ratMap n d = left := by ext; simp [ratMap,n,d,left]
  obtain ⟨J,_,_,hc,_,hi,_⟩ := exists_relative_basis (num := n) (den := d) ht
    (by simp [d])
  rw [zdim_zClosure,E] at hc
  have H (p : MvPolynomial (A ⊕ J) K)
      (h : ∀ x ∈ T, eval (Sum.elim (left x) (fun j : J => x j)) p = 0)
      (x) (hx : x ∈ T) (u : J → K) : eval (Sum.elim (left x) u) p = 0 := by
    have hp : p ∈ vanishingIdeal K (prodAffine (zClosure (ratMap n d '' T)) J) := by
      rw [← hi]
      apply mem_vanishingIdeal.mpr
      rintro _ ⟨y,hy,rfl⟩
      rw [ratMap_aug_eq_sumElim,E]
      exact h y hy
    rw [E] at hp
    exact mem_vanishingIdeal.mp hp _ (sumElim_mem_prodAffine_iff.mpr
      (subset_zClosure _ ⟨x,hx,rfl⟩))
  refine ⟨J,hc,?_,H⟩
  intro i h
  obtain ⟨x,hx⟩ := ht.nonempty
  have he := H (X (.inl i) - X (.inr ⟨.inl i,h⟩)) (by simp [left]) x hx
    (fun _ => left x i + 1)
  simp at he

theorem full_right {T : Set (A ⊕ B → K)} (ht : IsIrred T)
    (hd : zdim (left '' T) + Nat.card B ≤ zdim T) (x) (hx : x ∈ T) (v : B → K) :
    Sum.elim (left x) v ∈ zClosure T := by
  obtain ⟨J,hc,hl,H⟩ := basis ht
  let := Fintype.ofFinite B
  have eq : J = Finset.univ.map (Function.Embedding.inr : B ↪ A ⊕ B) := by
    apply Finset.eq_of_subset_of_card_le
    · rintro (i|i) hi
      · exact (hl i hi).elim
      · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · rw [Finset.card_map,Finset.card_univ,← Nat.card_eq_fintype_card]; omega
  let f : A ⊕ B → A ⊕ J := Sum.elim Sum.inl fun j =>
    Sum.inr ⟨Sum.inr j,by rw [eq]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  intro p hp
  rw [aeval_eq_eval]
  have h := H (rename f p) (by
    intro y hy
    rw [eval_rename]
    have e : Sum.elim (left y) (fun j : J => y j) ∘ f = y := by
      funext i; cases i <;> rfl
    rw [e]; exact mem_vanishingIdeal.mp hp y hy) x hx
    (fun j => Sum.elim (left x) v j.val)
  rw [eval_rename] at h
  convert h using 2
  apply congrArg eval
  funext i; cases i <;> rfl

theorem joint_bound {T : Set (A ⊕ B → K)} (ht : IsIrred T)
    {n d : C → MvPolynomial A K} {m e : C → MvPolynomial B K}
    (hn : ∀ x ∈ T, ∀ i, eval (left x) (d i) ≠ 0)
    (hm : ∀ x ∈ T, ∀ i, eval (right x) (e i) ≠ 0)
    (he : ∀ x ∈ T, ratMap n d (left x) = ratMap m e (right x))
    (hd : Nat.card B ≤ zdim (ratMap m e '' (right '' T))) :
    zdim T ≤ Nat.card A := by
  obtain ⟨J,hc,hl,H⟩ := basis ht
  suffices J = ∅ by
    rw [this,Finset.card_empty,zero_add] at hc
    exact hc.ge.trans (zdim_le_card _)
  by_contra hj
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hj
  rcases i with i|i
  · exact hl i hi
  let j : J := ⟨.inr i,hi⟩
  have hr : IsIrred (right '' T) := (pullsBackZeros_comp Sum.inr T).isIrred_image ht
  obtain ⟨p,hp,hz⟩ := exists_fiber_relation (num := m) (den := e) hr
    (by rintro _ ⟨x,hx,rfl⟩; exact hm x hx) ((zdim_le_card _).trans hd) (X i)
  let P := p.eval₂
    (rename Sum.inl : MvPolynomial C K →ₐ[K] MvPolynomial (C ⊕ J) K).toRingHom (X (Sum.inr j))
  have eq (y : C → K) (u : J → K) :
      eval (Sum.elim y u) P = (p.map (eval y)).eval (u j) := by
    have E : (eval (Sum.elim y u)).comp
        (rename Sum.inl : MvPolynomial C K →ₐ[K] MvPolynomial (C ⊕ J) K).toRingHom =
        eval y := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => by simp)
    unfold P
    rw [Polynomial.hom_eval₂,E,Polynomial.eval_map,eval_X]
    rfl
  let N : C ⊕ J → MvPolynomial (A ⊕ J) K :=
    Sum.elim (fun i => rename Sum.inl (n i)) (fun i => X (.inr i))
  let D : C ⊕ J → MvPolynomial (A ⊕ J) K :=
    Sum.elim (fun i => rename Sum.inl (d i)) (fun _ => 1)
  let U := {z : A ⊕ J → K | left z ∈ left '' T}
  have hu : ∀ z ∈ U, ∀ i, eval z (D i) ≠ 0 := by
    rintro z ⟨x,hx,h⟩ (k|k)
    · simp only [D,Sum.elim_inl,eval_rename]
      change eval (left z) _ ≠ 0
      rw [← h]; exact hn x hx k
    · simp [D]
  obtain ⟨q,hq⟩ := pullsBackZeros_ratMap (num := N) hu P
  have E (x) (hx : x ∈ T) (u : J → K) :
      eval (Sum.elim (left x) u) q = 0 ↔
        (p.map (eval (ratMap m e (right x)))).eval (u j) = 0 := by
    rw [hq _ ⟨x,hx,rfl⟩,← he x hx,← eq]
    have h : ratMap N D (Sum.elim (left x) u) = Sum.elim (ratMap n d (left x)) u := by
      ext (k|k) <;> simp [N,D,ratMap,eval_rename,Function.comp_def]
    rw [h]
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,hpx⟩ := notMem_vanishingIdeal.mp hp
  have hzero : p.map (eval (ratMap m e (right x))) = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_zero]
    apply (E x hx (fun _ => a)).mp
    apply H q _ x hx
    intro y hy
    apply (E y hy _).mpr
    simpa only [eval_X] using! hz _ ⟨y,hy,rfl⟩
  exact hpx (by rw [Polynomial.leadingCoeff,← Polynomial.coeff_map,hzero,Polynomial.coeff_zero])

variable {R : Type} [Finite R]

def forget (x : (A ⊕ B) ⊕ R → K) : A ⊕ R → K :=
  x ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

theorem exclude (T : Set ((A ⊕ B) ⊕ R → K))
    (bound : ∀ U ⊆ T, IsIrred U → vanishingIdeal K (forget '' U) = ⊥ →
      zdim (left '' U) ≤ Nat.card A)
    (escape : ∀ x ∈ T, ∃ v : R → K, Sum.elim (left x) v ∉ zClosure T) :
    GenericIn (forget '' T)ᶜ Set.univ := by
  obtain ⟨C,hc,hi,he⟩ := exists_irred_cover T
  have := hc.to_subtype
  have H (U : C) : GenericIn (forget '' U.val)ᶜ Set.univ := by
    have hu := (hi U U.property).1
    have sub : U.val ⊆ T := by rw [(hi U U.property).2]; exact Set.inter_subset_left
    suffices vanishingIdeal K (forget '' U.val) ≠ ⊥ by
      obtain ⟨p,hp,hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr this)
      exact genericIn_compl_of_relation hp (by rwa [vanishingIdeal_univ])
    intro h
    have hd := bound _ sub hu h
    let f : A ⊕ R → MvPolynomial ((A ⊕ B) ⊕ R) K :=
      fun i => X (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr i)
    have eq : polyMap f = forget := by ext; simp [polyMap,f,forget]
    have hh : Nat.card (A ⊕ R) ≤ zdim U.val := by
      rw [← zdim_univ (K := K)]
      apply le_trans _ (zdim_image_polyMap_le f U.val)
      rw [eq]
      exact zdim_le_of_vanishingIdeal_le (h.trans_le bot_le)
    rw [Nat.card_sum] at hh
    obtain ⟨x,hx⟩ := hu.nonempty
    obtain ⟨v,hv⟩ := escape x (sub hx)
    exact hv (zClosure_mono sub (full_right hu (by omega) x hx v))
  refine (GenericIn.iInter isIrred_univ H).mono ?_
  rintro _ ⟨hx,_⟩ ⟨x,hxt,rfl⟩
  rw [he] at hxt
  obtain ⟨U,hu,hxu⟩ := Set.mem_sUnion.mp hxt
  exact Set.mem_iInter.mp hx ⟨U,hu⟩ ⟨x,hxu,rfl⟩

end Projection

section Lift
open scoped Matrix
open Matrix
variable {K : Type} [Field K] {h r n : ℕ}

abbrev Piv := Equiv.Perm (Fin 4)
abbrev Four := Fin 2 × Fin 2
abbrev W (r : ℕ) := Fin r × Four
abbrev A := SourceVar 9 J
abbrev Z (r : ℕ) := (A ⊕ SV 9) ⊕ W r
abbrev AP := SourcePivot 9 J

def piv (a : AP) (b : Fin r → Piv) : SourcePivot r J := (b,a.2)
def coords {D : Type} (x : A → D) (w : W r → D) : SourceVar r J → D :=
  Sum.elim w (x ∘ Sum.inr)

def plane {D : Type} [CommRing D] (a : AP) (b : Fin r → Piv) (p : SP 9)
    (z : Z r → D) (o : Occ r) :=
  (chartMat (sourcePivotOfSlice p) (sliceEmbed p (right (left z))) o.1)ᵀ *ᵥ
    chartImage (piv a b) (coords (left (left z)) (right z)) o.1 o.2

theorem plane_eval (a : AP) (b : Fin r → Piv) (p : SP 9)
    (z : Z r → K) (o : Occ r) :
    eval z ∘ plane a b p X o = plane a b p z o := by
  unfold plane
  have H (M : Matrix (Fin 3) (Fin 4) (MvPolynomial (Z r) K)) (v : Fin 3 → MvPolynomial (Z r) K) :
      eval z ∘ (Mᵀ *ᵥ v) = (M.map (eval z))ᵀ *ᵥ (eval z ∘ v) :=
    funext fun i => (eval z).map_mulVec Mᵀ v i
  rw [H,map_chartMat,map_sliceEmbed,map_chartImage]
  have e : eval z ∘ right (left X) = right (left z) := by
    ext; simp [right,left]
  have f : eval z ∘ coords (left (left X)) (right X) =
      coords (left (left z)) (right z) := by
    ext (i|i) <;> simp [coords,right,left]
  rw [e,f]

def delta {D : Type} [CommRing D] (p : Piv) (a c : Fin 4 → D) :=
  a (p 2) * c (p 3) - a (p 3) * c (p 2)
def num {D : Type} [CommRing D] (p : Piv) (a c : Fin 4 → D) (k : Four) :=
  let j : Fin 4 := if k.2 = 0 then 0 else 1
  if k.1 = 0 then a (p 3) * c (p j) - a (p j) * c (p 3)
  else a (p j) * c (p 2) - a (p 2) * c (p j)

def solve (p : Piv) (a c : Fin 4 → K) := fun k => num p a c k / delta p a c

theorem solve_spec (p : Piv) (a c : Fin 4 → K) (hd : delta p a c ≠ 0) :
    lineInPlane a p (solve p a c) ∧ lineInPlane c p (solve p a c) := by
  have h := lineInPlane_of_cramer (a := a) (c := c) (p_w := p) hd
  dsimp only at h
  convert h using 2 <;> funext ⟨i,j⟩ <;> fin_cases i <;> fin_cases j <;> rfl

theorem camera_eq {a : SourcePivot n J} {x : SourceVar n J → K} {s : S K n}
    (hs : s.toSource = (sourceAtlas K n J).chart a x) (j : J) :
    ∃ h, s.camera j = Camera.mk' (chartMat a x j) h := by
  refine ⟨((chart_mem_validSet_iff a x).mp ⟨s,hs⟩ j).1,Camera.ext ?_⟩
  exact congrFun (congrArg Prod.snd hs) j

structure Point (a : AP) (b : Fin r → Piv) (p : SP 9) (z : Z r → K)
    (s t : S K 9) : Prop where
  src : s.toSource = (sourceAtlas K 9 J).chart a (left (left z))
  alt : t.toSource = sliceSource p (right (left z))
  vis : ∀ j, Valid (s.camera j) ((WA K r).chart b (right z))

abbrev res (b : Fin r → Piv) (z : Z r → K) := (WA K r).chart b (right z)
variable {a : AP} {b : Fin r → Piv} {p : SP 9} {z : Z r → K} {s t : S K 9}

theorem Point.ker (H : Point a b p z s t) (o : Occ r) :
    backproj (t.camera o.1) (obs s.camera (res b z) o) =
      LinearMap.ker (dotProductBilin K K (plane a b p z o)) := by
  let u : S K r := ⟨_,_,H.vis⟩
  have hu : u.toSource = (sourceAtlas K r J).chart (piv a b)
      (coords (left (left z)) (right z)) := Prod.ext rfl (by have e := congrArg Prod.snd H.src; exact e)
  obtain ⟨hn,he⟩ := ordered_chart hu o.1 o.2
  obtain ⟨ht,et⟩ := camera_eq H.alt o.1
  rw [obs,observe_eq ((H.vis o.1).visible o.2),et]
  change backproj _ (u.ordered o.1 o.2) = _
  rw [he,backproj_mk]
  rfl

theorem Point.eq (H : Point a b p z s t) (o : Occ r) (q : Piv) (y : Four → K)
    (hv : Visible (t.camera o.1) (lineChart q y)) :
    observe (t.camera o.1) (lineChart q y) = obs s.camera (res b z) o ↔
      lineInPlane (plane a b p z o) q y := by
  rw [observe_eq hv,imageLine_eq_iff_le_backproj,H.ker,lineChart_le_ker_iff]

def cat {D : Type} (x : Fin h → D) (y : Fin n → D) : Fin (h+n) → D :=
  Fin.addCases (motive := fun _ => D) x y

def combined (c : SourcePivot h J) (q : Fin n → Piv) : SourcePivot (h+n) J :=
  (cat c.1 q,c.2)
def append {D : Type} (x : SourceVar h J → D) (y : Fin n → Four → D) :
    SourceVar (h+n) J → D :=
  Sum.elim (fun ik => cat (fun i k => x (.inl (i,k))) y ik.1 ik.2) (x ∘ Sum.inr)

theorem combined_chart {c : SourcePivot h J} {x : SourceVar h J → K} {u : S K h}
    (hu : u.toSource = (sourceAtlas K h J).chart c x)
    (q : Fin n → Piv) (y : Fin n → Four → K) :
    (sourceAtlas K (h+n) J).chart (combined c q) (append x y) =
      (join u.world (fun i => lineChart (q i) (y i)),fun j => (u.camera j).point) := by
  apply Prod.ext
  · have e := congrArg Prod.fst hu
    change u.world = _ at e
    rw [sourceAtlas_chart] at e ⊢
    simp only [e]
    funext i
    induction i using Fin.addCases <;> simp [combined,cat,append,join]
  · have e := congrArg Prod.snd hu
    exact e.symm

theorem valid_iff (w : World K n) (c : Cameras K) :
    (w,fun j => (c j).point) ∈ validSet K n J ↔ ∀ j, Valid (c j) w := by
  constructor
  · rintro ⟨u,he⟩
    have ew : u.world = w := congrArg Prod.fst he
    have ec : u.camera = c := funext fun j => Camera.ext (congrFun (congrArg Prod.snd he) j)
    rw [← ew,← ec]
    exact u.valid
  · exact fun v => ⟨⟨w,c,v⟩,rfl⟩

theorem transfer {σ τ : Type} [Fintype τ] {T : Set (σ → K)} {x : σ → K}
    (hx : x ∈ zClosure T) (N D : τ → MvPolynomial σ K)
    (hd : ∀ i, eval x (D i) ≠ 0) {U : Set (τ → K)}
    (ho : IsOpen[zariski K τ] U) (hu : ratMap N D x ∈ U) :
    ∃ y ∈ T, (∀ i, eval y (D i) ≠ 0) ∧ ratMap N D y ∈ U := by
  obtain ⟨g,hg,hs⟩ := exists_ne_zero_of_isOpen ho hu
  obtain ⟨q,hq⟩ := pullsBackZeros_ratMap (num := N) (den := D)
    (S := {z | ∀ i, eval z (D i) ≠ 0}) (fun _ h => h) g
  by_contra! h
  have hm : q * ∏ i, D i ∈ vanishingIdeal K T := by
    apply mem_vanishingIdeal.mpr
    intro y hy
    rw [map_mul,map_prod]
    by_cases e : ∀ i, eval y (D i) ≠ 0
    · exact mul_eq_zero.mpr (.inl ((hq y e).mpr (by
        by_contra hn
        exact h y hy e (hs _ hn))))
    · push Not at e
      obtain ⟨i,hi⟩ := e
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero]
  have he := mem_vanishingIdeal.mp (show q * ∏ i, D i ∈ vanishingIdeal K (zClosure T)
    by rwa [vanishingIdeal_zClosure]) x hx
  rw [map_mul,map_prod] at he
  exact mul_ne_zero (mt (hq x hd).mp hg) (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) he

def Success (s t : S K 9) (w : World K r) (l : Fin n → Slot r) :=
  ∃ v : World K n, (∀ j, Valid (t.camera j) (join t.world v)) ∧
    ∀ i, Realizes s.camera t.camera (l i) w (v i)

def sol (a : AP) (b : Fin r → Piv) (p : SP 9) (l : Fin n → Slot r)
    (q : Fin n → Piv) (z : Z r → K) (i : Fin n) :=
  solve (q i) (plane a b p z (first (l i))) (plane a b p z (second (l i)))

def Det (a : AP) (b : Fin r → Piv) (p : SP 9) (l : Fin n → Slot r)
    (q : Fin n → Piv) (z : Z r → K) :=
  ∀ i, delta (q i) (plane a b p z (first (l i))) (plane a b p z (second (l i))) ≠ 0

theorem Point.success (H : Point a b p z s t) {l : Fin n → Slot r} {q : Fin n → Piv}
    (hd : Det a b p l q z)
    (hv : ∀ j, Valid (t.camera j) (join t.world (fun i => lineChart (q i) (sol a b p l q z i)))) :
    Success s t (res b z) l := by
  refine ⟨_,hv,fun i => ?_⟩
  have vis (j) : Visible (t.camera j) (lineChart (q i) (sol a b p l q z i)) := by
    simpa [join] using (hv j).visible (Fin.natAdd 9 i)
  have E := solve_spec _ _ _ (hd i)
  exact ⟨vis,(H.eq _ _ _ (vis _)).mpr E.1,(H.eq _ _ _ (vis _)).mpr E.2⟩

theorem propagate {T : Set (Z r → K)} (hz : z ∈ zClosure T)
    (H : Point a b p z s t) {l : Fin n → Slot r} {q : Fin n → Piv}
    (hd : Det a b p l q z)
    (hv : ∀ j, Valid (t.camera j) (join t.world (fun i => lineChart (q i) (sol a b p l q z i)))) :
    ∃ y ∈ T, ∀ s' t', Point a b p y s' t' → Success s' t' (res b y) l := by
  let L (i) := plane a b p (X : Z r → MvPolynomial (Z r) K) (first (l i))
  let M (i) := plane a b p (X : Z r → MvPolynomial (Z r) K) (second (l i))
  let N := append (sliceEmbed p (right (left (X : Z r → MvPolynomial (Z r) K))))
    (fun i => num (q i) (L i) (M i))
  let D := append (h := 9) (fun _ => (1 : MvPolynomial (Z r) K))
    (fun i _ => delta (q i) (L i) (M i))
  have el (y : Z r → K) (i k) : eval y (L i k) = plane a b p y (first (l i)) k :=
    congrFun (plane_eval a b p y _) k
  have em (y : Z r → K) (i k) : eval y (M i k) = plane a b p y (second (l i)) k :=
    congrFun (plane_eval a b p y _) k
  have de (y : Z r → K) : (∀ k, eval y (D k) ≠ 0) ↔ Det a b p l q y := by
    constructor
    · intro h i
      simpa [D,append,cat,delta,el,em] using h (.inl (Fin.natAdd 9 i,(0,0)))
    · rintro h (⟨i,k⟩|j)
      · induction i using Fin.addCases with
        | left i => simp [D,append,cat]
        | right i => simpa [D,append,cat,delta,el,em] using h i
      · simp [D,append]
  have eq (y : Z r → K) : ratMap N D y =
      append (sliceEmbed p (right (left y))) (sol a b p l q y) := by
    have e : eval y ∘ sliceEmbed p (right (left X)) = sliceEmbed p (right (left y)) := by
      rw [map_sliceEmbed]
      congr 1
      ext; simp [left,right]
    have ee (k) := congrFun e k
    simp only [Function.comp_apply] at ee
    ext (⟨i,k⟩|j)
    · induction i using Fin.addCases with
      | left i => simp [ratMap,N,D,append,cat,ee]
      | right i =>
        simp [ratMap,N,D,append,cat,sol,solve,num,delta,apply_ite (eval y),el,em]
    · simp [ratMap,N,D,append,ee]
  let c := combined (sourcePivotOfSlice p) q
  have E (y : Z r → K) (u v) (P : Point a b p y u v) :
      ratMap N D y ∈ (sourceAtlas K (9+n) J).chart c ⁻¹' validSet K (9+n) J ↔
        ∀ j, Valid (v.camera j) (join v.world (fun i => lineChart (q i) (sol a b p l q y i))) := by
    rw [Set.mem_preimage,eq,combined_chart P.alt,valid_iff]
  obtain ⟨y,hy,he,hu⟩ := transfer hz N D ((de z).mpr hd)
    ((sourceAtlas K (9+n) J).isOpen_iff.mp isOpen_validSet c) ((E z s t H).mpr hv)
  exact ⟨y,hy,fun u v P => P.success ((de y).mp he) ((E y u v P).mp hu)⟩

theorem plane_ne (H : Point a b p z s t) (o : Occ r) : plane a b p z o ≠ 0 := by
  intro e
  have h := finrank_backproj (t.camera o.1) (obs s.camera (res b z) o)
  rw [H.ker,e,map_zero,LinearMap.ker_zero] at h
  simp at h

theorem solution (H : Point a b p z s t) (l : Slot r) (v : Line K)
    (hv : Realizes s.camera t.camera l (res b z) v)
    (hn : ¬ (t.camera (second l).1).center ≤
      backproj (t.camera (first l).1) (obs s.camera (res b z) (first l))) :
    ∃ q : Piv, delta q (plane a b p z (first l)) (plane a b p z (second l)) ≠ 0 ∧
      lineChart q (solve q (plane a b p z (first l)) (plane a b p z (second l))) = v := by
  obtain ⟨q,y,rfl⟩ := (lineAtlas K).cover v
  have e := backproj_ne_of_not_center_le (x₂ := obs s.camera (res b z) (second l)) hn
  rw [H.ker,H.ker] at e
  obtain ⟨hd,h1,h2,h3,h4⟩ := lineInPlane_cramer (plane_ne H _) (plane_ne H _) e
    ((H.eq _ q y (hv.1 _)).mp hv.2.1) ((H.eq _ q y (hv.1 _)).mp hv.2.2)
  refine ⟨q,hd,congrArg (lineChart q) ?_⟩
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact h1.symm
  · exact h3.symm
  · exact h2.symm
  · exact h4.symm

def Bad (K : Type) [Field K] (a : AP) (b : Fin r → Piv) (p : SP 9)
    (l : Fin n → Slot r) : Set (Z r → K) :=
  {z | ∃ s t : S K 9, Point a b p z s t ∧ Distinct s.camera ∧ Distinct t.camera ∧
    (¬ ∃ g : PGL(4,K), g • s.camera = t.camera) ∧ t.ordered = s.ordered ∧
    (∃ y, s.ordered = (imageAtlas K 9 J).chart (fun _ _ => 0) y) ∧
    ¬ Success s t (res b z) l}

theorem escape [Infinite K] {l : Fin n → Slot r}
    (hl : ∀ i j, i ≠ j → Separate (l i) (l j)) (hz : z ∈ Bad K a b p l) :
    ∃ v : W r → K, Sum.elim (left z) v ∉ zClosure (Bad K a b p l) := by
  obtain ⟨s,t,H,hs,ht,hn,_⟩ := hz
  have hg : ∀ᶠ w in worlds K r, ∀ i, ¬ (t.camera (second (l i)).1).center ≤
      backproj (t.camera (first (l i)).1) (obs s.camera w (first (l i))) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨_,hi⟩ := inverse_domain hs ht (l i)
    exact hi.mono fun _ h => h.2.1.1.2.2.1 0
  have hb : ∀ᶠ w in worlds K r, w ∈ Set.range ((WA K r).chart b) :=
    GenericOn.of_isOpen ((WA K r).isOpen_range_chart b) ⟨_,trivial,0,rfl⟩
  have E := (hg.and hb).and (pairs hs ht hn (reserved t.camera t.world) l hl)
  obtain ⟨_,_,⟨hi,⟨v,rfl⟩⟩,hw,u,hu,he⟩ := GenericOn.nonempty
    (show GenericOn (WA K r).topology _ Set.univ from E)
  let x := Sum.elim (left z) v
  have P : Point a b p x s t := ⟨H.src,H.alt,hw.1⟩
  choose q hd hq using fun i => solution P (l i) (u i) (he i) (hi i)
  refine ⟨v,fun hc => ?_⟩
  have hv : ∀ j, Valid (t.camera j) (join t.world
      (fun i => lineChart (q i) (sol a b p l q x i))) := by
    rw [show (fun i => lineChart (q i) (sol a b p l q x i)) = u from funext hq]
    exact valid_join t.valid hu
  obtain ⟨y,⟨s',t',P',_,_,_,_,_,hf⟩,hy⟩ := propagate hc P (l := l) (q := q) hd hv
  exact hf (hy s' t' P')
end Lift

section Nine
variable {K : Type} [Field K] [Infinite K] {r n : ℕ} {a : AP} {b : Fin r → Piv}
    {p : SP 9} {l : Fin n → Slot r}

def zeroPivot : IP 9 := fun _ _ => 0

theorem data_bound (dom : orderedVariety K 9 J = Set.univ)
    {U : Set (Z r → K)} (hs : U ⊆ Bad K a b p l)
    (hd : vanishingIdeal K (forget '' U) = ⊥) :
    Nat.card (SV 9) ≤ zdim (ratMap (sliceNum p zeroPivot) (sliceDen p zeroPivot) ''
      (right '' (left '' U))) := by
  let T := ratMap (sliceNum p zeroPivot) (sliceDen p zeroPivot) '' (right '' (left '' U))
  let I := imageAtlas K 9 J
  let B := sourceAtlas K 9 J
  by_contra! h
  have ht : zdim T < zdim (Set.univ : Set (IV 9 → K)) := by
    rw [zdim_univ]
    convert h using 1
    symm
    rw [Nat.card_eq_fintype_card,card_sliceVar (by decide : (0:J) ≠ 1), Nat.card_eq_fintype_card]
    simp [J]
  have hg : GenericOn I.topology (I.chart zeroPivot '' T)ᶜ (orderedVariety K 9 J) := by
    rw [dom]
    apply I.genericOn_of_chart_genericIn zeroPivot
    rw [Set.preimage_univ,Set.preimage_compl,Set.preimage_image_eq _ (I.injective _)]
    exact genericIn_compl_of_zdim_lt ht
  obtain ⟨f,hf,hh⟩ := B.genericIn_preimage_chart a isIrreducible_source
    ⟨0,trivial⟩ hg.preimage_ordered_source
  apply hf
  have hn : rename (Sum.inl : A → A ⊕ W r) f ∈ vanishingIdeal K (forget '' U) := by
    apply mem_vanishingIdeal.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [eval_rename]
    obtain ⟨s,t,H,_,_,_,he,⟨y,hy⟩,_⟩ := hs hx
    by_contra hne
    obtain ⟨w,hw,ew⟩ := hh (left (left x)) trivial hne
    have e := Scene.toSource_injective (ew.trans H.src.symm)
    subst w
    obtain ⟨_,eq⟩ := (ordered_eq_chart_iff_slice p zeroPivot H.alt y).mp (he.trans hy)
    exact hw ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,eq⟩,hy.symm⟩
  rw [hd,Ideal.mem_bot] at hn
  apply mem_vanishingIdeal.mpr
  intro x _
  have e := congrArg (eval (Sum.elim x (fun _ : W r => 0))) hn
  rw [eval_rename,map_zero] at e
  exact e

theorem uniform_chart (dom : orderedVariety K 9 J = Set.univ)
    (a : AP) (b : Fin r → Piv) (p : SP 9) (hl : ∀ i j, i ≠ j → Separate (l i) (l j)) :
    GenericIn (forget '' Bad K a b p l)ᶜ Set.univ := by
  refine exclude _ ?_ (fun _ => escape hl)
  intro U hs hi hd
  let N : IV 9 → MvPolynomial A K := fun v =>
    chartImage a X v.1 v.2.1 ((0 : Fin 3).succAbove v.2.2)
  let D : IV 9 → MvPolynomial A K := fun v => chartImage a X v.1 v.2.1 0
  have H (x) (hx : x ∈ U) :
      (∀ i, eval (left (left x)) (D i) ≠ 0) ∧
      (∀ i, eval (right (left x)) (sliceDen p zeroPivot i) ≠ 0) ∧
      ratMap N D (left (left x)) =
        ratMap (sliceNum p zeroPivot) (sliceDen p zeroPivot) (right (left x)) := by
    obtain ⟨s,t,P,_,_,_,he,⟨y,hy⟩,_⟩ := hs hx
    obtain ⟨hu,eq⟩ := (ordered_eq_chart_iff_slice p zeroPivot P.alt y).mp (he.trans hy)
    have E := (ordered_eq_chart_iff P.src zeroPivot y).mp hy
    have ev (j i k) := congrFun (eval_chartImage a (left (left x)) j i) k
    simp only [Function.comp_apply] at ev
    refine ⟨fun i => by unfold D; rw [ev]; exact (E _ _).1,eval_sliceDen_ne_zero _ _ hu,?_⟩
    rw [eq]
    ext ⟨j,i,k⟩
    simp only [ratMap,N,D,ev]
    exact (eq_div_iff (E j i).1).mpr ((E j i).2 k) |>.symm
  apply joint_bound ((pullsBackZeros_comp Sum.inl U).isIrred_image hi)
    (n := N) (d := D) _ _ _ (data_bound dom hs hd)
  · rintro _ ⟨x,hx,rfl⟩; exact (H x hx).1
  · rintro _ ⟨x,hx,rfl⟩; exact (H x hx).2.1
  · rintro _ ⟨x,hx,rfl⟩; exact (H x hx).2.2

omit [Infinite K] in
theorem pull_inj {α β : Type} {U : Set (α → K)} (h : GenericIn U Set.univ)
    (g : α → β) (hg : Function.Injective g) :
    GenericIn {x : β → K | x ∘ g ∈ U} Set.univ := by
  obtain ⟨p,hp,hu⟩ := h
  refine ⟨rename g p,?_,fun x _ hx => hu _ trivial (by rwa [eval_rename] at hx)⟩
  obtain ⟨x,_,hx⟩ := notMem_vanishingIdeal.mp hp
  refine notMem_vanishingIdeal.mpr ⟨Function.extend g x 0,trivial,?_⟩
  rw [eval_rename,show Function.extend g x 0 ∘ g = x from funext fun i => hg.extend_apply x 0 i]; exact hx

theorem general_source {K : Type} [RCLike K] {m : ℕ} {P : S K m → Prop} (h : General P) (c : SourcePivot m J) :
    GenericIn {x | ∃ s : S K m, s.toSource = (sourceAtlas K m J).chart c x ∧ P s}
      Set.univ := by
  obtain ⟨O,ho,⟨x,hx,hO⟩,hs⟩ := h
  let := (sourceAtlas K m J).topology
  have H : GenericOn (sourceAtlas K m J).topology
      (Scene.toSource '' {s : S K m | P s}) Set.univ := by
    refine ⟨_,isOpen_validSet.inter ho,⟨x,trivial,hx,hO⟩,?_⟩
    rintro _ ⟨_,⟨s,rfl⟩,he⟩
    exact ⟨s,hs ⟨⟨s,rfl⟩,he⟩ s rfl,rfl⟩
  apply ((sourceAtlas K m J).genericIn_preimage_chart c isIrreducible_source ⟨0,trivial⟩ H).mono
  rintro x ⟨⟨s,hs,he⟩,_⟩
  exact ⟨s,he,hs⟩

def Works (a : AP) (b : Fin r → Piv) (l : Fin n → Slot r) (x : A ⊕ W r → K) :=
  ∃ s t : S K 9, s.toSource = (sourceAtlas K 9 J).chart a (left x) ∧
    t.ordered = s.ordered ∧ (¬ ∃ g : PGL(4,K), g • s.camera = t.camera) ∧
    Success s t ((WA K r).chart b (right x)) l

end Nine
section All
variable {K : Type} {n r : ℕ} {l : Fin n → Slot r}
theorem works [RCLike K] (dom : orderedVariety K 9 J = Set.univ)
    (ready9 : General (Ready (K := K) (n := 9)))
    (a : AP) (b : Fin r → Piv) (hl : ∀ i j, i ≠ j → Separate (l i) (l j)) :
    GenericIn {x | Works (K := K) a b l x} Set.univ := by
  let I := imageAtlas K 9 J
  have H : GenericOn I.topology
      (Set.range (I.chart zeroPivot) ∩ {y | ∀ s : S K 9, s.ordered = y → Nice s})
      (orderedVariety K 9 J) := by
    rw [dom]
    exact (GenericOn.of_isOpen (I.isOpen_range_chart _) ⟨_,trivial,0,rfl⟩).inter
      (isIrreducible_orderedData 9 J) nice_target
  have hg : General (fun s : S K 9 => Ready s ∧ s.ordered ∈ Set.range (I.chart zeroPivot) ∧
      ∀ t : S K 9, t.ordered = s.ordered → Nice t) := by
    apply (GenericOn.inter isIrreducible_validSet ready9 H.preimage_ordered).mono
    rintro _ ⟨_,h,s,hs,rfl⟩ t ht
    rw [Scene.toSource_injective ht]
    exact ⟨h s rfl,hs⟩
  let := (sourceAtlas K r J).topology
  have hv : General (fun _ : S K r => True) :=
    ⟨Set.univ,isOpen_univ,by simpa using (validSet_nonempty (F := K) (n := r) (ι := J)),
      fun _ _ _ _ => trivial⟩
  let g : SourceVar r J → A ⊕ W r := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have gi : Function.Injective g := by rintro (i|i) (j|j) <;> simp [g]
  have ha := pull_inj (general_source hg a) (Sum.inl : A → A ⊕ W r) Sum.inl_injective
  have hb := pull_inj (general_source hv (piv a b)) g gi
  have hc := GenericIn.iInter isIrred_univ fun p => uniform_chart dom a b p hl
  apply ((ha.inter isIrred_univ hb).inter isIrred_univ hc).mono
  rintro x ⟨⟨⟨⟨s,hs,hr,⟨y,hy⟩,hn⟩,⟨u,hu,_⟩⟩,hx⟩,_⟩
  obtain ⟨t,he,ht,hne⟩ := hr.2
  obtain ⟨p,v,k,hk⟩ := exists_sliceSource_of_distinct_centers (by decide : (0:J) ≠ 1)
    (s := t) (ht.ne (by decide))
  have eq := (Scene.ordered_smul k t).trans he
  have ne : ¬ ∃ g : PGL(4,K), g • s.camera = (k • t : S K 9).camera := by
    rintro ⟨g,hg⟩
    exact hne ⟨k⁻¹ * g,by rw [mul_smul,hg,Scene.smul_camera,inv_smul_smul]⟩
  refine ⟨s,k • t,hs,eq,ne,?_⟩
  by_contra hf
  let z : Z r → K := Sum.elim (Sum.elim (left x) v) (right x)
  have hz : forget z = x := by ext (i|i) <;> rfl
  apply Set.mem_iInter.mp hx p
  refine ⟨z,⟨s,k • t,⟨hs,hk,?_⟩,hr.1.1.1,(hn _ eq).1,ne,eq,⟨y,hy.symm⟩,hf⟩,hz⟩
  have ew : u.world = res b z := congrArg Prod.fst hu
  have ec : u.camera = s.camera := by
    have e := congrArg Prod.snd hu
    exact funext fun j => Camera.ext (congrFun (e.trans (congrArg Prod.snd hs).symm) j)
  change ∀ j, Valid (s.camera j) (res b z)
  rw [← ew,← ec]
  exact u.valid
end All

section Pattern
variable {n h r : ℕ}

def tail (O : Finset (Occ n)) (e : Fin h ⊕ Fin r ≃ Fin n) :=
  Finset.univ.filter fun o : Occ r => (o.1,e (.inr o.2)) ∈ O

theorem split (O : Finset (Occ n)) (ho : Covered O) (hk : excess O n ≤ 9) :
    ∃ h r : ℕ, ∃ e : Fin h ⊕ Fin r ≃ Fin n, h ≤ 9 ∧
      (∀ j i, (j,e (.inl i)) ∈ O) ∧ Covered (tail O e) ∧ excess (tail O e) r ≤ 0 := by
  let F := Finset.univ.filter fun i : Fin n => ∀ j : J, (j,i) ∈ O
  have lower : O.card ≤ 2*n + F.card := by
    have H (i : Fin n) : (O.filter fun o => o.2 = i).card ≤ 2 + if i ∈ F then 1 else 0 := by
      let s := O.filter fun o => o.2 = i
      let f : J ↪ Occ n := ⟨fun j => (j,i),fun _ _ h => congrArg Prod.fst h⟩
      have sub : s ⊆ Finset.univ.map f := by
        rintro ⟨j,l⟩ h
        exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,Prod.ext rfl (Finset.mem_filter.mp h).2.symm⟩
      by_cases hi : i ∈ F
      · simpa [hi,J] using Finset.card_le_card sub
      have ne : s ≠ Finset.univ.map f := by
        intro eq
        apply hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
        have hm : (j,i) ∈ s := eq.symm ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
        exact (Finset.mem_filter.mp hm).1
      have lt := Finset.card_lt_card (show s ⊂ Finset.univ.map f from ⟨sub,fun h => ne (le_antisymm sub h)⟩)
      simp [J] at lt
      simp only [hi,ite_false]
      change s.card ≤ _
      omega
    have E := Finset.sum_le_sum (s := Finset.univ) fun i _ => H i
    rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)] at E
    simpa [Finset.sum_add_distrib,mul_comm,F] using E
  let h := (excess O n).toNat
  obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq (s := F) (n := h)
    (by unfold h excess; omega)
  let r := Fintype.card {i : Fin n // i ∉ T}
  let e : Fin h ⊕ Fin r ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFinOfCardEq (show Fintype.card ↥T = h by simpa using hc)).symm
      (Fintype.equivFin {i : Fin n // i ∉ T}).symm).trans (Equiv.sumCompl (· ∈ T))
  have hf (j : J) (i : Fin h) : (j,e (.inl i)) ∈ O := by
    have he : e (.inl i) ∈ T := (Fintype.equivFinOfCardEq
      (show Fintype.card ↥T = h by simpa using hc)).symm i |>.property
    exact (Finset.mem_filter.mp (ht he)).2 j
  refine ⟨h,r,e,by unfold h; omega,hf,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := ho (e (.inr i))
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  · let f : Occ h ⊕ Occ r → Occ n := Sum.elim
      (fun o => (o.1,e (.inl o.2))) (fun o => (o.1,e (.inr o.2)))
    have fi : Function.Injective f := by
      rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;> simp [f]
    have sub : (Finset.univ.disjSum (tail O e)).map ⟨f,fi⟩ ⊆ O := by
      intro o ho'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ho'
      cases x with
      | inl x => exact hf _ _
      | inr x => exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)).2
    have he := Finset.card_le_card sub
    simp [Occ,View] at he
    have en : h + r = n := by simpa using Fintype.card_congr e
    have hh : excess O n ≤ h := by unfold h; omega
    unfold excess at *
    omega
end Pattern

section Forget
variable {K : Type} [RCLike K] {n h r : ℕ}

theorem project {α β : Type} {U : Set (α → K)} (hU : GenericIn U Set.univ)
    (g : β → α) (hi : Function.Injective g) :
    GenericIn {y | ∃ x ∈ U, x ∘ g = y} Set.univ := by
  obtain ⟨p,hp,hs⟩ := hU
  obtain ⟨x,_,hx⟩ := notMem_vanishingIdeal.mp hp
  let f : α → MvPolynomial β K := Function.extend g X (C ∘ x)
  have e (z) : polyMap f z ∘ g = z := by ext i; simp [polyMap,f,hi.extend_apply]
  have E : polyMap f (x ∘ g) = x := by
    ext i
    by_cases h : ∃ j, g j = i
    · obtain ⟨j,rfl⟩ := h; exact congrFun (e _) j
    · simp [polyMap,f,h]
  refine ⟨aeval f p,notMem_vanishingIdeal.mpr ⟨x ∘ g,trivial,?_⟩,?_⟩
  · rwa [← eval_polyMap,E]
  · intro y _ hy
    exact ⟨_,hs _ trivial (by rwa [eval_polyMap]),e y⟩

theorem source_of_chart {P : S K n → Prop} (c : SourcePivot n J)
    (hp : GenericIn {x | ∀ s : S K n, s.toSource = (sourceAtlas K n J).chart c x → P s}
      Set.univ) : General P := by
  let B := sourceAtlas K n J
  let := B.topology
  have h : GenericOn B.topology {u | ∀ s : S K n, s.toSource = u → P s} Set.univ :=
    B.genericOn_of_chart_genericIn c hp
  obtain ⟨O,ho,hn,hs⟩ := h
  obtain ⟨x,_,hv,he⟩ := isIrreducible_source.isPreirreducible _ _
    (isOpen_validSet (F := K) (n := n) (ι := J)) ho
    (by simpa using (validSet_nonempty (F := K) (n := n) (ι := J))) hn
  exact ⟨O,ho,⟨x,hv,he⟩,fun _ hx => hs ⟨trivial,hx.2⟩⟩

def index (e : Fin h ⊕ Fin r ≃ Fin n) (hh : h ≤ 9) :
    SourceVar n J → A ⊕ W (r+r) :=
  Sum.elim (fun ik => Sum.elim (fun i => Sum.inl (.inl (Fin.castLE hh i,ik.2)))
    (fun i => Sum.inr (Fin.castAdd r i,ik.2)) (e.symm ik.1)) (Sum.inl ∘ Sum.inr)

theorem index_inj (e : Fin h ⊕ Fin r ≃ Fin n) (hh : h ≤ 9) :
    Function.Injective (index e hh) := by
  rintro (⟨i,k⟩|i) (⟨j,l⟩|j)
  · obtain ⟨i|i,rfl⟩ := e.surjective i <;> obtain ⟨j|j,rfl⟩ := e.surjective j <;>
      simp [index]
  · obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [index]
  · obtain ⟨j|j,rfl⟩ := e.surjective j <;> simp [index]
  · simp [index]

def Alternative (O : Finset (Occ n)) (s : S K n) :=
  ∃ (t : S K n) (Q : Finset (Occ n)), Covered Q ∧
    (¬ ∃ g : PGL(4,K), g • s.camera = t.camera) ∧
    observations s.camera s.world O = observations t.camera t.world Q

def keepIndex (e : Fin h ⊕ Fin r ≃ Fin n) (hh : h ≤ 9) : Fin n ↪ Fin (9+r) :=
  ⟨fun i => Sum.elim (fun k => Fin.castAdd r (Fin.castLE hh k)) (Fin.natAdd 9) (e.symm i),
    by
      intro i j
      obtain ⟨i|i,rfl⟩ := e.surjective i <;> obtain ⟨j|j,rfl⟩ := e.surjective j <;>
        simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;>
        intro H <;> have E := congrArg Fin.val H <;> simp at E ⊢ <;> omega⟩

theorem separate_obs (e : Fin h ⊕ Fin r ≃ Fin n) (O : Finset (Occ n))
    (hf : ∀ j i, (j,e (.inl i)) ∈ O) (d : Cameras K) (w : World K n) (j : J) :
    observations d w O j =
      reserved d (fun i => w (e (.inl i))) j ∪
      observations d (fun i => w (e (.inr i))) (tail O e) j := by
  ext x
  rw [observations_iff,Finset.mem_union,observations_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨i|i,rfl⟩ := e.surjective i
    · exact .inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    · exact .inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he⟩
  · rintro (hx|⟨i,hi,he⟩)
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
      exact ⟨_,hf j i,he⟩
    · exact ⟨_,(Finset.mem_filter.mp hi).2,he⟩

def basic (m : ℕ) : SourcePivot m J := (fun _ => 1,fun _ => 0)

theorem assemble (O : Finset (Occ n)) (e : Fin h ⊕ Fin r ≃ Fin n) (hh : h ≤ 9)
    (hf : ∀ j i, (j,e (.inl i)) ∈ O)
    {P : Finpartition (tail O e)} (hp : IsTracking Prod.fst P) (ht : tracks P 3 = ∅)
    (f : Fin r ≃ ↥P.parts) (x : A ⊕ W (r+r) → K)
    (hx : Works (basic 9) (fun _ => 1) (ofTracking hp ht f).slot x)
    (u : S K n) (hu : u.toSource =
      (sourceAtlas K n J).chart (basic n) (x ∘ index e hh)) : Alternative O u := by
  let B := ofTracking hp ht f
  obtain ⟨s,t,hs,he,hne,v,hv,hr⟩ := hx
  let w := (WA K (r+r)).chart (fun _ => 1) (right x)
  have hm : Matches s.camera t.camera B (w ∘ Fin.castAdd r) v := by
    intro i o ho
    obtain ⟨k,hk⟩ := B.covers ho
    have H := match_input (hr i) k
    rw [hk] at H
    exact H
  let t' : S K (9+r) := ⟨_,_,hv⟩
  let y := t'.select (keepIndex e hh)
  let Q := Finset.univ.filter fun o : Occ n =>
    Sum.elim (fun _ => True) (fun i => (o.1,i) ∈ B.pattern) (e.symm o.2)
  have hq (j : J) (i : Fin h) : (j,e (.inl i)) ∈ Q := by simp [Q]
  have htail : tail Q e = B.pattern := by ext ⟨j,i⟩; simp [tail,Q]
  have hc : u.camera = s.camera := by
    have E := congrArg Prod.snd hu
    have F := congrArg Prod.snd hs
    exact funext fun j => Camera.ext (congrFun (E.trans F.symm) j)
  refine ⟨y,Q,?_,by rw [hc]; exact hne,?_⟩
  · intro i
    obtain ⟨i|i,rfl⟩ := e.surjective i
    · exact ⟨0,hq 0 i⟩
    · obtain ⟨j,hj⟩ := B.covered i
      exact ⟨j,by simpa [Q] using hj⟩
  have uw := congrArg Prod.fst hu
  have sw := congrArg Prod.fst hs
  change u.world = _ at uw
  change s.world = _ at sw
  have ul (i : Fin h) : u.world (e (.inl i)) = s.world (Fin.castLE hh i) := by
    rw [uw,sw,sourceAtlas_chart,sourceAtlas_chart]
    simp [index,basic,left]
  have ur : (fun i => u.world (e (.inr i))) = w ∘ Fin.castAdd r := by
    funext i
    rw [uw,sourceAtlas_chart]
    simp [index,basic]
    rfl
  have yl (i : Fin h) : y.world (e (.inl i)) = t.world (Fin.castLE hh i) := by
    simp [y,Scene.select,t',keepIndex,join]
  have yr : (fun i => y.world (e (.inr i))) = v := by
    funext i
    simp [y,Scene.select,t',keepIndex,join]
  funext j
  rw [separate_obs e O hf,separate_obs e Q hq,htail,hc,ur,yr,observations_eq hp ht f hm]
  congr 1
  unfold reserved
  apply congrArg (fun g => Finset.univ.image g)
  funext i
  dsimp only
  rw [ul,yl]
  change observe (s.camera j) _ = observe (t.camera j) _
  rw [observe_eq ((s.valid j).visible _),observe_eq ((t.valid j).visible _)]
  exact congrFun (congrFun he.symm j) _

theorem general (dom : orderedVariety K 9 J = Set.univ)
    (ready9 : General (Ready (K := K) (n := 9)))
    {O : Finset (Occ n)} (ho : Covered O) (hk : excess O n ≤ 9) :
    General (Alternative (K := K) O) := by
  obtain ⟨h,r,e,hh,hf,ht,hk'⟩ := split O ho hk
  obtain ⟨P,hp,hn,he⟩ := split_true ht (T := ∅) (Finset.empty_subset _) (by simpa)
  have hc : Fintype.card P.parts = r := by
    rw [Fintype.card_coe,hp.card_parts_eq,hn]
    simp at he ⊢
    exact he
  let f := (Fintype.equivFinOfCardEq hc).symm
  let B := ofTracking hp hn f
  have H := works dom ready9 (basic 9) (fun _ => 1) B.separate
  apply source_of_chart (basic n)
  apply (project H _ (index_inj e hh)).mono
  rintro _ ⟨⟨x,hx,rfl⟩,_⟩
  exact assemble O e hh hf hp hn f x hx

theorem complex {O : Finset (Occ n)} (ho : Covered O) (hk : excess O n ≤ 9) :
    General (Alternative (K := ℂ) O) :=
  general DegreeComplete.dominant (Extend.complex le_rfl) ho hk

theorem real {O : Finset (Occ n)} (ho : Covered O) (hk : excess O n ≤ 9) :
    General (Alternative (K := ℝ) O) :=
  general Prefix.dominant_real (Extend.real le_rfl) ho hk

theorem Alternative.tracking {O : Finset (Occ n)} {s : S K n} (H : Alternative O s) :
    ∃ (t : S K n) (Q : Finset (Occ n)), Covered Q ∧
      (¬ ∃ g : PGL(4,K), g • s.camera = t.camera) ∧
      observations s.camera s.world O = observations t.camera t.world Q ∧
      ∃ f : Occ n → Fin n,
        (∀ o ∈ O, (o.1,f o) ∈ Q ∧ obs s.camera s.world o =
          obs t.camera t.world (o.1,f o)) ∧
        (∀ j l, (j,l) ∈ Q → ∃! o, o ∈ O ∧ o.1 = j ∧ f o = l) ∧
        (∀ l, ∃ o ∈ O, f o = l) ∧ IsTracking Prod.fst (groupBy O f) ∧
        (groupBy O f).parts.card = n := by
  obtain ⟨t,Q,hq,hn,he⟩ := H
  exact ⟨t,Q,hq,hn,he,assignments s.valid t.valid hq he⟩

/-- One open in the original source, simultaneously for every eligible pattern. -/
def Simultaneous (K : Type) [RCLike K] (n : ℕ) :=
  ∃ U : Set (Source K n J), IsOpen[(sourceAtlas K n J).topology] U ∧
    U.Nonempty ∧ U ⊆ validSet K n J ∧
    validSet K n J ⊆ @closure _ (sourceAtlas K n J).topology U ∧
    ∀ s : S K n, s.toSource ∈ U →
      ∀ O : Finset (Occ n), Covered O → excess O n ≤ 9 → Alternative O s

theorem simultaneous (H : ∀ O : Finset (Occ n), Covered O → excess O n ≤ 9 →
    General (Alternative (K := K) O)) : Simultaneous K n := by
  let := (sourceAtlas K n J).topology
  let I := {O : Finset (Occ n) // Covered O ∧ excess O n ≤ 9}
  have hg := GenericOn.iInter isIrreducible_validSet fun i : I => H i.val i.property.1 i.property.2
  obtain ⟨U,ho,hn,hd,hs⟩ := hg.exists_dense_open isIrreducible_validSet
  refine ⟨_,isOpen_validSet.inter ho,hn,Set.inter_subset_left,hd,?_⟩
  intro s h O hc hk
  exact Set.mem_iInter.mp (hs h) ⟨O,hc,hk⟩ s rfl

theorem complex_open (n : ℕ) : Simultaneous ℂ n :=
  simultaneous fun _ => complex

theorem real_open (n : ℕ) : Simultaneous ℝ n :=
  simultaneous fun _ => real

end Forget
end Unlabeled.Uniform
