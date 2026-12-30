module

public import Unlabeled.KoszulHead
public import Unlabeled.KoszulDegree
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section
noncomputable section
namespace Unlabeled.KoszulQuotient
open KoszulHead KoszulSlice KoszulDegree MvPolynomial

variable {S B A : Type*} [CommRing S] [CommRing B] [CommRing A] {n v : ℕ}
  {T : Type*} [Zero T]

abbrev RowOver (S : Type*) [CommRing S] (n : ℕ) := Module.Dual S (Fin n → S)

def change (π : S →+* B) (z : E S n) : E B n :=
  (coords B n).equivFun.symm fun s => π ((coords S n).repr z s)

theorem change_coord (π : S →+* B) (z : E S n) (s : Finset (Fin n)) :
    (coords B n).repr (change π z) s = π ((coords S n).repr z s) :=
  congrFun ((coords B n).equivFun.apply_symm_apply _) s

def reduceRow (π : S →+* B) (F : RowOver S n) : RowOver B n :=
  (Pi.basisFun B (Fin n)).constr B fun i => π (F (unit S i))

theorem change_chain (π : S →+* B) (F : RowOver S n) (z : E S n) :
    change π (boundary F z) = boundary (reduceRow π F) (change π z) := by
  apply (coords B n).ext_elem
  intro s
  rw [change_coord]
  have hr (i : Fin n) : reduceRow π F (unit B i) = π (F (unit S i)) :=
    Module.Basis.constr_basis _ _ _ _
  unfold coords
  rw [boundary_repr, boundary_repr]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show reduceRow π F ((Pi.basisFun B (Fin n)) i) = _ from hr i]
  exact congrArg (_ * ·) (change_coord π z (insert i s)).symm

def dropHead (π : S →+* B) (z : E S (n+1)) := change π (splitHead S n z).1

theorem dropHead_chain (π : S →+* B) (F : RowOver S (n+1))
    (hf : π (F (unit S 0)) = 0) (z : E S (n+1)) :
    dropHead π (boundary F z) = boundary (reduceRow π (tail F)) (dropHead π z) := by
  unfold dropHead
  rw [splitHead_boundary, ← change_chain]
  apply (coords B n).ext_elem
  intro s
  simp [change_coord, cone, smul_eq_mul]
  simp [unit] at hf
  rw [hf, zero_mul]

def Term (G : ℕ → AddSubgroup S) (t : ℕ) (z : E S n) : Prop :=
  z ∈ part S n t ∧ ∀ s, (coords S n).repr z s ∈ G t

structure Aug (G : ℕ → AddSubgroup S) (F : RowOver S n) (ε : E S n → T) : Prop where
  onto : ∀ y, ∃ z, Term G 0 z ∧ ε z = y
  kill : ∀ z, Term G 1 z → ε (boundary F z) = 0
  lift : ∀ t z, Term G t z → boundary F z = 0 → (t = 0 → ε z = 0) →
    ∃ u, Term G (t+1) u ∧ boundary F u = z

abbrev ExactAug (F : RowOver S n) (ε : E S n → T) := Aug (fun _ => ⊤) F ε

private theorem combine {G : ℕ → AddSubgroup S} {t : ℕ} {a b : E S n}
    (ha : Term G t a) (hb : b = 0 ∨ ∃ k, t = k+1 ∧ b ∈ part S n k)
    (hg : ∀ s, (coords S n).repr b s ∈ G t) :
    Term G t ((splitHead S n).symm (a,b)) := by
  constructor
  · cases t with
    | zero =>
      rw [mem_part_zero_iff, LinearEquiv.apply_symm_apply]
      exact ⟨ha.1, hb.resolve_right (by simp)⟩
    | succ k =>
      rw [mem_part_succ_iff, LinearEquiv.apply_symm_apply]
      refine ⟨ha.1, ?_⟩
      rcases hb with rfl | ⟨j,hj,h⟩
      · exact Submodule.zero_mem _
      · exact Nat.succ.inj hj |>.symm ▸ h
  · intro s
    obtain ⟨s,rfl⟩ := (splitSet n).surjective s
    cases s with
    | inl r => rw [splitSet_inl, repr_without, LinearEquiv.apply_symm_apply]; exact ha.2 r
    | inr r => rw [splitSet_inr, repr_withHead, LinearEquiv.apply_symm_apply]; exact hg r

private theorem step (G : ℕ → AddSubgroup S) (H : ℕ → AddSubgroup B)
    (π : S →+* B) (F : RowOver S (n+1)) (ε : E B n → T)
    (hf : π (F (unit S 0)) = 0)
    (reg : Function.Injective (fun x : S => F (unit S 0) * x))
    (send : ∀ t x, x ∈ G t → π x ∈ H t)
    (up : ∀ t y, y ∈ H t → ∃ x, x ∈ G t ∧ π x = y)
    (divide : ∀ t x, x ∈ G t → π x = 0 →
      ∃ c, c ∈ G (t+1) ∧ x = F (unit S 0) * c)
    (deg : ∀ t u, Term G (t+1) u → Term G t (boundary (tail F) u))
    (ih : Aug H (reduceRow π (tail F)) ε) : Aug G F (ε ∘ dropHead π) := by
  have down (t) (z : E S (n+1)) (hz : Term G t z) :
      Term G t (splitHead S n z).1 := by
    constructor
    · intro s hs
      rw [← repr_without]
      exact hz.1 _ (by rwa [card_without])
    · intro s
      rw [← repr_without]
      exact hz.2 _
  have proj (t) (z : E S (n+1)) (hz : Term G t z) : Term H t (dropHead π z) := by
    have h := down t z hz
    unfold dropHead
    constructor
    · intro s hs
      rw [change_coord, h.1 s hs, map_zero]
    · intro s
      rw [change_coord]
      exact send _ _ (h.2 s)
  have lift (t) (y : E B n) (hy : Term H t y) :
      ∃ u, Term G t u ∧ change π u = y := by
    classical
    have aux (s : Finset (Fin n)) : ∃ x, x ∈ G t ∧ π x = (coords B n).repr y s ∧
        (s.card ≠ t → x = 0) := by
      by_cases h : s.card = t
      · obtain ⟨x,hx,e⟩ := up _ _ (hy.2 s)
        exact ⟨x,hx,e,fun hn => (hn h).elim⟩
      · exact ⟨0,(G t).zero_mem,by rw [map_zero, hy.1 s h],fun _ => rfl⟩
    choose x hx e h using aux
    let u := (coords S n).equivFun.symm x
    have hu (s) : (coords S n).repr u s = x s :=
      congrFun ((coords S n).equivFun.apply_symm_apply x) s
    exact ⟨u,⟨fun s hs => (hu s).trans (h s hs), fun s => by rw [hu]; exact hx s⟩,
      (coords B n).ext_elem fun s => by rw [change_coord, hu, e]⟩
  constructor
  · intro y
    obtain ⟨z,hz,rfl⟩ := ih.onto y
    obtain ⟨u,hu,rfl⟩ := lift _ _ hz
    refine ⟨_,combine (b := 0) hu (.inl rfl) (by simp), ?_⟩
    simp [Function.comp, dropHead]
  · intro z hz
    rw [Function.comp_apply, dropHead_chain π F hf]
    exact ih.kill _ (proj _ _ hz)
  · intro t z hz cyc aug
    have hc : boundary (reduceRow π (tail F)) (dropHead π z) = 0 := by
      rw [← dropHead_chain π F hf, cyc]
      apply (coords B n).ext_elem
      intro s
      simp [dropHead, change_coord]
    obtain ⟨u,hu,eu⟩ := ih.lift _ _ (proj t z hz) hc aug
    obtain ⟨w,hw,rfl⟩ := lift _ _ hu
    rw [← change_chain] at eu
    let a := (splitHead S n z).1
    let r := a - boundary (tail F) w
    have ha := down _ _ hz
    have hd := deg _ _ hw
    have hr : r ∈ part S n t := (part S n t).sub_mem ha.1 hd.1
    have aux (s : Finset (Fin n)) : ∃ c, c ∈ G (t+1) ∧
        (coords S n).repr r s = F (unit S 0) * c := by
      apply divide
      · simp only [r, map_sub, Finsupp.sub_apply]
        exact (G t).sub_mem (ha.2 s) (hd.2 s)
      · have e := congrArg (fun p => (coords B n).repr p s) eu
        unfold dropHead at e
        simp only [change_coord] at e
        simp only [r, a, map_sub, Finsupp.sub_apply, e, sub_self]
    choose c hg he using aux
    let b := (coords S n).equivFun.symm c
    have hb (s) : (coords S n).repr b s = c s :=
      congrFun ((coords S n).equivFun.apply_symm_apply c) s
    have bp : b ∈ part S n t := by
      intro s hs
      rw [hb]
      apply reg
      change F (unit S 0) * c s = F (unit S 0) * 0
      rw [← he, hr s hs, mul_zero]
    refine ⟨_,combine hw (.inr ⟨t,rfl,bp⟩) (fun s => by rw [hb]; exact hg s), ?_⟩
    apply (splitHead S n).injective
    rw [splitHead_boundary, LinearEquiv.apply_symm_apply]
    have inj : Function.Injective (fun p : E S n => F (unit S 0) • p) := by
      intro x y h
      apply (coords S n).ext_elem
      intro s
      apply reg
      simpa [smul_eq_mul] using congrArg (fun p => (coords S n).repr p s) h
    have h := congrArg (fun p => (splitHead S n p).1) cyc
    rw [splitHead_boundary, map_zero] at h
    apply liftBoundary _ (square _) _ inj _ _ _ _ h
    change r = _
    apply (coords S n).ext_elem
    intro s
    rw [he, map_smul, Finsupp.smul_apply, hb, smul_eq_mul]

theorem exactAug_of_regularHead (π : S →+* B) (F : RowOver S (n+1)) (ε : E B n → T)
    (surj : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ F (unit S 0) ∣ x)
    (reg : Function.Injective (fun x : S => F (unit S 0) * x))
    (ih : ExactAug (reduceRow π (tail F)) ε) : ExactAug F (ε ∘ dropHead π) := by
  apply step (fun _ => ⊤) (fun _ => ⊤) π F ε ((ker _).2 dvd_rfl) reg _ _ _ _ ih
  · exact fun _ _ _ => trivial
  · intro _ y _
    obtain ⟨x,h⟩ := surj y
    exact ⟨x,trivial,h⟩
  · intro _ x _ hx
    obtain ⟨c,h⟩ := (ker x).1 hx
    exact ⟨c,trivial,h⟩
  · exact fun _ _ h => ⟨boundary_part _ h.1,fun _ => trivial⟩

abbrev P (A : Type*) [CommRing A] (v : ℕ) := MvPolynomial (Fin v) A

def grade (A : Type*) [CommRing A] (v d t : ℕ) : AddSubgroup (P A v) :=
  if t ≤ d then (homogeneousSubmodule (Fin v) A (d-t)).toAddSubgroup else ⊥

abbrev FixedExact (F : Row A v n) (d : ℕ) (ε : Ext A v n → T) :=
  Aug (grade A v d) F ε

theorem term_fixed {d t : ℕ} {z : Ext A v n} :
    Term (grade A v d) t z ↔ z ∈ fixedTerm A v n d t := by
  by_cases h : t ≤ d
  · rw [fixedTerm_of_le h, mem_pieceAt]
    unfold Term grade
    rw [ite_eq_left h]
    constructor
    · exact fun hz => ⟨fun s _ => hz.2 s,hz.1⟩
    · intro hz
      refine ⟨hz.2, fun s => ?_⟩
      by_cases hs : s.card = t
      · exact hz.1 s hs
      · change coord s z ∈ _
        rw [hz.2 s hs]
        exact AddSubgroup.zero_mem _
  · rw [fixedTerm_of_lt (Nat.lt_of_not_ge h), Submodule.mem_bot]
    unfold Term grade
    rw [ite_eq_right h]
    constructor
    · intro hz
      apply (coords (P A v) n).ext_elem
      intro s
      rw [map_zero, Finsupp.zero_apply]
      exact hz.2 s
    · rintro rfl
      exact ⟨Submodule.zero_mem _, by simp⟩

def eraseVar (A : Type*) [CommRing A] (v : ℕ) : P A (v+1) →ₐ[A] P A v where
  toRingHom := Polynomial.constantCoeff.comp (finSuccEquiv A v).toAlgHom.toRingHom
  commutes' r := by
    change Polynomial.constantCoeff (finSuccEquiv A v (C r)) = C r
    simp [finSuccEquiv_apply]

theorem erase_zero : eraseVar A v (X 0) = 0 := by
  change Polynomial.constantCoeff (finSuccEquiv A v (X 0)) = 0
  simp [finSuccEquiv_X_zero]

theorem erase_succ (i : Fin v) : eraseVar A v (X i.succ) = X i := by
  change Polynomial.constantCoeff (finSuccEquiv A v (X i.succ)) = X i
  simp [finSuccEquiv_X_succ]

theorem erase_rename (x : P A v) : eraseVar A v (rename Fin.succ x) = x := by
  have e : (eraseVar A v).comp (rename Fin.succ) = AlgHom.id A _ := by
    ext i
    simp [erase_succ]
  exact DFunLike.congr_fun e x

private theorem map_grade {w d t : ℕ} {φ : P A v →ₐ[A] P A w}
    (h : LinearSub φ) {x : P A v} (hx : x ∈ grade A v d t) :
    φ x ∈ grade A w d t := by
  unfold grade at *
  split at hx <;> rename_i ht
  · rw [ite_eq_left ht]
    exact h.apply (m := d-t) hx
  · rw [ite_eq_right ht]
    rw [AddSubgroup.mem_bot] at hx ⊢
    rw [hx, map_zero]

theorem divide_variable {d t : ℕ} (x : P A (v+1)) (hx : x ∈ grade A (v+1) d t)
    (hz : eraseVar A v x = 0) : ∃ c, c ∈ grade A (v+1) d (t+1) ∧ x = X 0 * c := by
  have hd : Polynomial.X ∣ finSuccEquiv A v x := Polynomial.X_dvd_iff.mpr hz
  obtain ⟨p,hp⟩ := hd
  obtain ⟨c,rfl⟩ := (finSuccEquiv A v).surjective p
  have e : x = X 0 * c := by
    apply (finSuccEquiv A v).injective
    rw [map_mul, finSuccEquiv_X_zero, hp]
  refine ⟨c,?_,e⟩
  have key (q : Fin (v+1) →₀ ℕ) (hq : c.coeff q ≠ 0) : q.degree + (t+1) = d := by
    have hn : x.coeff (Finsupp.single 0 1 + q) ≠ 0 := by rw [e, coeff_X_mul]; exact hq
    unfold grade at hx
    split at hx
    · change x.IsHomogeneous (d-t) at hx
      have eq : (Finsupp.single (0 : Fin (v+1)) 1 + q).degree = d-t := by
        by_contra h
        exact hn (hx.coeff_eq_zero h)
      rw [map_add, Finsupp.degree_single] at eq
      omega
    · rw [AddSubgroup.mem_bot] at hx
      exact (hn (by simp [hx])).elim
  unfold grade
  split
  · change c.IsHomogeneous (d-(t+1))
    intro q hq
    change Finsupp.weight (fun _ => 1) q = _
    rw [← Finsupp.degree_eq_weight_one]
    have := key q hq
    omega
  · rw [AddSubgroup.mem_bot]
    ext q
    change c.coeff q = 0
    by_contra h
    have := key q h
    omega

theorem fixedExact_of_variable (F : Row A (v+1) (n+1)) (d : ℕ) (ε : Ext A v n → T)
    (lin : LinearRow F) (headVar : F (unit (P A (v+1)) 0) = X 0)
    (ih : FixedExact (reduceRow (eraseVar A v).toRingHom (tail F)) d ε) :
    FixedExact F d (ε ∘ dropHead (eraseVar A v).toRingHom) := by
  have hl : LinearRow (tail F) := by
    intro i
    have eq : tail F (gen A (v+1) i) = F (gen A (v+1) i.succ) := by
      simpa [gen, unit] using tail_unit F i
    rw [eq]
    exact lin i.succ
  have he : LinearSub (eraseVar A v) := by
    intro i
    cases i using Fin.cases with
    | zero => rw [erase_zero]; exact isHomogeneous_zero _ _ _
    | succ j => rw [erase_succ]; exact isHomogeneous_X _ _
  have hr : LinearSub (rename Fin.succ : P A v →ₐ[A] P A (v+1)) := by
    intro i
    rw [rename_X]
    exact isHomogeneous_X _ _
  apply step (grade A (v+1) d) (grade A v d) (eraseVar A v).toRingHom F ε _ _ _ _ _ _ ih
  · rw [headVar]
    exact erase_zero
  · rw [headVar]
    exact fun _ _ h => X_mul_cancel_left_iff.mp h
  · exact fun _ _ h => map_grade he h
  · exact fun _ y h => ⟨_,map_grade hr h,erase_rename y⟩
  · rw [headVar]
    exact fun _ x h hx => divide_variable x h hx
  · exact fun _ _ h => term_fixed.mpr (boundary_fixed hl (term_fixed.mp h))

end Unlabeled.KoszulQuotient
