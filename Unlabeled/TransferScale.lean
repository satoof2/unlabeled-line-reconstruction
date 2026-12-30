module

public import Unlabeled.Transfer
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Unlabeled.Transfer
open MvPolynomial

abbrev Vec (F : Type*) := Fin 3 → F
abbrev Form (F : Type*) [Field F] := Vec F →ₗ[F] F
abbrev Op (F : Type*) [Field F] := Vec F →ₗ[F] Vec F
abbrev Bi (F : Type*) [Field F] := MvPolynomial (Fin 3 ⊕ Fin 3) F

variable {F : Type*} [Field F] {A D B E : Op F} {q r s t : Form F}

def Represents (P : Fin 3 → Bi F) (A D : Op F) (q r : Form F) : Prop :=
  ∀ x y i, eval (Sum.elim x y) (P i) = T A D q r x y i

private def lin (q : Form F) : MvPolynomial (Fin 3) F :=
  ∑ i, C (q (Pi.single i 1)) * X i

private theorem lin_eval (q : Form F) (x : Vec F) : eval x (lin q) = q x := by
  have e : ∑ i, x i • (Pi.single i 1 : Vec F) = x := by
    ext j
    simp [Pi.single_apply]
  simpa [lin, mul_comm] using congrArg q e

private theorem lin_degree (q : Form F) : (lin q).totalDegree ≤ 1 :=
  (IsHomogeneous.sum _ _ 1 (fun _ _ => isHomogeneous_C_mul_X _ _)).totalDegree_le

private def fixL (x : Vec F) : Bi F →+* MvPolynomial (Fin 3) F :=
  eval₂Hom C (Sum.elim (C ∘ x) X)

private def fixR (y : Vec F) : Bi F →+* MvPolynomial (Fin 3) F :=
  eval₂Hom C (Sum.elim X (C ∘ y))

private theorem evL (x y : Vec F) (p : Bi F) :
    eval y (fixL x p) = eval (Sum.elim x y) p := by
  have e : (eval y).comp (fixL x) = eval (Sum.elim x y) := by
    ext i
    · simp [fixL]
    · cases i <;> simp [fixL]
  exact DFunLike.congr_fun e p

private theorem evR (x y : Vec F) (p : Bi F) :
    eval x (fixR y p) = eval (Sum.elim x y) p := by
  have e : (eval x).comp (fixR y) = eval (Sum.elim x y) := by
    ext i
    · simp [fixR]
    · cases i <;> simp [fixR]
  exact DFunLike.congr_fun e p

private theorem witness (hq : q ≠ 0) : ∃ u, q u = 1 := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hq
  change q x ≠ 0 at hx
  exact ⟨(q x)⁻¹ • x, by simp [hx]⟩

theorem left_nonzero (hr : r ≠ 0) (hd : Wide D r)
    (inj : ∀ x, q x = 0 → A x = 0 → x = 0) {x : Vec F} (hx : x ≠ 0) :
    ∃ y, T A D q r x y ≠ 0 := by
  by_contra! h
  have e := (left_slice A D q r hd x).mp ⟨0,fun y => ⟨0,by simp [h]⟩⟩
  obtain ⟨v,hv⟩ := witness hr
  exact hx (inj x e (by simpa [T,e,hv] using h v))

theorem right_nonzero (hq : q ≠ 0) (ha : Wide A q)
    (inj : ∀ y, r y = 0 → D y = 0 → y = 0) {y : Vec F} (hy : y ≠ 0) :
    ∃ x, T A D q r x y ≠ 0 := by
  by_contra! h
  have e := (right_slice A D q r ha y).mp ⟨0,fun x => ⟨0,by simp [h]⟩⟩
  obtain ⟨u,hu⟩ := witness hq
  exact hy (inj y e (by simpa [T,e,hu] using h u))

variable [Infinite F] {P Q : Fin 3 → Bi F}

omit [Infinite F] in
private theorem slice_const (L : Vec F →ₗ[F] Vec F)
    (wide : ¬ ∃ w : Vec F, ∀ x, ∃ c : F, L x = c • w)
    (p : MvPolynomial (Fin 3) F) (h : ∀ i, p ∣ lin ((LinearMap.proj i).comp L)) :
    ∃ c, c ≠ 0 ∧ ∀ x, eval x p = c := by
  choose g hg using h
  have nz : p ≠ 0 := by
    intro e
    apply wide
    refine ⟨0,fun x => ⟨0,?_⟩⟩
    ext i
    have a := lin_eval ((LinearMap.proj i).comp L) x
    rw [hg,e,zero_mul,map_zero] at a
    simpa using a.symm
  by_cases hp : p.totalDegree = 0
  · have e := totalDegree_eq_zero_iff_eq_C.mp hp
    refine ⟨p.coeff 0,fun h0 => nz (e.trans (by rw [h0,map_zero])),fun x => ?_⟩
    exact (congrArg (eval x) e).trans (eval_C _)
  exfalso
  apply wide
  refine ⟨fun i => (g i).coeff 0,fun x => ⟨eval x p,?_⟩⟩
  ext i
  have deg : (g i).totalDegree = 0 := by
    by_cases z : g i = 0
    · simp [z]
    have b := lin_degree ((LinearMap.proj i).comp L)
    rw [hg,totalDegree_mul_of_isDomain nz z] at b
    omega
  have a := lin_eval ((LinearMap.proj i).comp L) x
  rw [hg,map_mul,totalDegree_eq_zero_iff_eq_C.mp deg,eval_C] at a
  exact a.symm

private theorem dense_eq (hq : q ≠ 0) (p : MvPolynomial (Fin 3) F) (c : F)
    (h : ∀ x, q x ≠ 0 → eval x p = c) : p = C c := by
  have nz : lin q ≠ 0 := by
    obtain ⟨u,hu⟩ := witness hq
    intro e
    have a := lin_eval q u
    rw [e,map_zero,hu] at a
    exact zero_ne_one a
  apply mul_left_cancel₀ nz
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_mul,lin_eval,eval_C]
  by_cases hx : q x = 0
  · simp [hx]
  rw [h x hx]

theorem transfer_primitive (hq : q ≠ 0) (hr : r ≠ 0) (ha : Wide A q) (hd : Wide D r)
    (rep : Represents P A D q r) (p : Bi F) (hp : ∀ i, p ∣ P i) :
    ∃ c : F, c ≠ 0 ∧ p = C c := by
  have l (x : Vec F) (hx : q x ≠ 0) : ∃ c, c ≠ 0 ∧ ∀ y, eval (Sum.elim x y) p = c := by
    let L : Op F := r.smulRight (A x) - q x • D
    have h : ∀ y, L y = T A D q r x y := fun _ => rfl
    have w : ¬ ∃ z : Vec F, ∀ y, ∃ c : F, L y = c • z := by
      simp only [h,left_slice A D q r hd]
      exact hx
    simp_rw [← evL]
    apply slice_const L w
    intro i
    have e : lin ((LinearMap.proj i).comp L) = fixL x (P i) := by
      apply MvPolynomial.funext
      intro y
      rw [lin_eval,evL,rep]
      rfl
    rw [e]
    exact map_dvd _ (hp i)
  have b (y : Vec F) (hy : r y ≠ 0) : ∃ c, c ≠ 0 ∧ ∀ x, eval (Sum.elim x y) p = c := by
    let L : Op F := r y • A - q.smulRight (D y)
    have h : ∀ x, L x = T A D q r x y := fun _ => rfl
    have w : ¬ ∃ z : Vec F, ∀ x, ∃ c : F, L x = c • z := by
      simp only [h,right_slice A D q r ha]
      exact hy
    simp_rw [← evR]
    apply slice_const L w
    intro i
    have e : lin ((LinearMap.proj i).comp L) = fixR y (P i) := by
      apply MvPolynomial.funext
      intro x
      rw [lin_eval,evR,rep]
      rfl
    rw [e]
    exact map_dvd _ (hp i)
  obtain ⟨v,hv⟩ := witness hr
  obtain ⟨c,hc,e⟩ := b v (by simp [hv])
  refine ⟨c,hc,MvPolynomial.funext fun z => ?_⟩
  let y := z ∘ Sum.inr
  have f : fixR y p = C c := by
    apply dense_eq hq
    intro x hx
    obtain ⟨a,_,g⟩ := l x hx
    rw [evR,g,← g v,e]
  have a := evR (z ∘ Sum.inl) y p
  rw [f,eval_C,show Sum.elim (z ∘ Sum.inl) y = z by funext i; cases i <;> rfl] at a
  rw [eval_C]
  exact a.symm

omit [Infinite F] in
theorem represented (A D : Op F) (q r : Form F) : ∃ P, Represents P A D q r := by
  let l := rename (R := F) (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
  let b := rename (R := F) (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)
  refine ⟨fun i => b (lin r) * l (lin ((LinearMap.proj i).comp A)) -
    l (lin q) * b (lin ((LinearMap.proj i).comp D)), ?_⟩
  intro x y i
  have el (f : Form F) : eval (Sum.elim x y) (l (lin f)) = f x := by
    simpa [lin,l] using lin_eval f x
  have eb (f : Form F) : eval (Sum.elim x y) (b (lin f)) = f y := by
    simpa [lin,b] using lin_eval f y
  rw [map_sub,map_mul,map_mul,eb,el,el,eb]
  rfl

theorem proportional_of_minors
    (hq : q ≠ 0) (hr : r ≠ 0) (ha : Wide A q) (hd : Wide D r)
    (hs : s ≠ 0) (ht : t ≠ 0) (hb : Wide B s) (he : Wide E t)
    (rep : Represents P A D q r) (rep' : Represents Q B E s t)
    (minors : ∀ i j, Q i * P j = P i * Q j) :
    ∃ k : F, k ≠ 0 ∧ ∀ i, Q i = C k * P i := by
  classical
  have prim := transfer_primitive hq hr ha hd rep
  have prim' := transfer_primitive hs ht hb he rep'
  obtain ⟨i,hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra! h
    obtain ⟨c,hc,e⟩ := prim 0 (fun j => by rw [h])
    exact hc (by simpa using e.symm)
  obtain ⟨a,b,g,cop,ea,eb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (Q i) (P i) hi
  have ng : g ≠ 0 := fun e => hi (by rw [← eb,e,zero_mul])
  have eq (j) : a * P j = b * Q j := by
    apply mul_left_cancel₀ ng
    rw [← mul_assoc,← mul_assoc,ea,eb,minors]
  obtain ⟨u,hu,eu⟩ := prim' a fun j =>
    cop.dvd_of_dvd_mul_left ⟨P j,(eq j).symm⟩
  obtain ⟨v,hv,ev⟩ := prim b fun j =>
    cop.symm.dvd_of_dvd_mul_left ⟨Q j,eq j⟩
  refine ⟨u/v,div_ne_zero hu hv,fun j => ?_⟩
  apply mul_left_cancel₀ (show C v ≠ (0 : Bi F) by simpa using hv)
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,← eu,← ev,eq]

omit [Infinite F] in
private theorem row_scale (hq : q ≠ 0) (hs : s ≠ 0) (h : ∀ x, q x = 0 → s x = 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ x, s x = a * q x := by
  obtain ⟨u,hu⟩ := witness hq
  have e (x) : s x = s u * q x := by
    have a := h (x - q x • u) (by simp [hu])
    simpa [sub_eq_zero,mul_comm] using a
  refine ⟨s u,fun hn => hs ?_,e⟩
  apply LinearMap.ext
  intro x
  rw [e,hn,zero_mul]
  rfl

def block (k : F) (hk : k ≠ 0) (w : Vec F) : (Vec F × F) ≃ₗ[F] (Vec F × F) where
  toFun z := (k • z.1 + z.2 • w,z.2)
  invFun z := (k⁻¹ • (z.1 - z.2 • w),z.2)
  left_inv z := by simp [inv_smul_smul₀ hk]
  right_inv z := by simp [smul_inv_smul₀ hk]
  map_add' x y := by simp [smul_add,add_smul,add_add_add_comm]
  map_smul' a z := by
    apply Prod.ext
    · change k • (a • z.1) + (a * z.2) • w = a • (k • z.1 + z.2 • w)
      module
    · rfl

omit [Infinite F] in
theorem aligned_residual
    (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hb : Wide B s) (he : Wide E t)
    (k : F) (hk : k ≠ 0) (h : ∀ x y, T B E s t x y = k • T A D q r x y) :
    ∃ (a b l : F) (hl : l ≠ 0) (w : Vec F), a ≠ 0 ∧ b ≠ 0 ∧ k = a*b*l ∧
      (∀ x, (B x,s x) = a • block l hl w (A x,q x)) ∧
      (∀ y, (E y,t y) = b • block l hl w (D y,r y)) ∧
      ∀ z, (z,(0 : F)) = l⁻¹ • block l hl w (z,0) := by
  obtain ⟨a,ha,ea⟩ := row_scale hq hs (by
    intro x hx
    apply (left_slice B E s t he x).mp
    exact ⟨A x,fun y => ⟨k*r y,by rw [h]; simp [T,hx,mul_smul]⟩⟩)
  obtain ⟨b,hb',eb⟩ := row_scale hr ht (by
    intro y hy
    apply (right_slice B E s t hb y).mp
    exact ⟨D y,fun x => ⟨k*(-q x),by rw [h]; simp [T,hy,mul_smul]⟩⟩)
  obtain ⟨u,hu⟩ := witness hq
  obtain ⟨v,hv⟩ := witness hr
  let l := k/(a*b)
  have hl : l ≠ 0 := div_ne_zero hk (mul_ne_zero ha hb')
  have eq : k = a*b*l := (mul_div_cancel₀ k (mul_ne_zero ha hb')).symm
  have e (x y) : T (a⁻¹ • B) (b⁻¹ • E) q r x y = l • T A D q r x y := by
    apply (smul_right_injective _ (mul_ne_zero ha hb'))
    dsimp only
    rw [← mul_smul,← eq,← h]
    simp only [T,ea,eb,LinearMap.smul_apply,smul_sub,← mul_smul]
    congr 2 <;> field_simp
  obtain ⟨w,ew,fw⟩ := (residual A D q r _ _ l u v hu hv).mp e
  refine ⟨a,b,l,hl,w,ha,hb',eq,?_,?_,?_⟩
  · intro x
    refine Prod.ext ?_ (ea x)
    change B x = a • (l • A x + q x • w)
    rw [← ew,LinearMap.smul_apply,smul_inv_smul₀ ha]
  · intro y
    refine Prod.ext ?_ (eb y)
    change E y = b • (l • D y + r y • w)
    rw [← fw,LinearMap.smul_apply,smul_inv_smul₀ hb']
  · intro z
    simp [block,inv_smul_smul₀ hl,Prod.smul_mk]

/-- The normalized dual cameras differ by one invertible block map and three scales. -/
theorem block_of_minors
    (hq : q ≠ 0) (hr : r ≠ 0) (ha : Wide A q) (hd : Wide D r)
    (hs : s ≠ 0) (ht : t ≠ 0) (hb : Wide B s) (he : Wide E t)
    (rep : Represents P A D q r) (rep' : Represents Q B E s t)
    (minors : ∀ i j, Q i * P j = P i * Q j) :
    ∃ (a b l : F) (hl : l ≠ 0) (w : Vec F), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x, (B x,s x) = a • block l hl w (A x,q x)) ∧
      (∀ y, (E y,t y) = b • block l hl w (D y,r y)) ∧
      ∀ z, (z,(0 : F)) = l⁻¹ • block l hl w (z,0) := by
  obtain ⟨k,hk,e⟩ := proportional_of_minors hq hr ha hd hs ht hb he rep rep' minors
  have h (x y) : T B E s t x y = k • T A D q r x y := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,← rep',← rep,e,map_mul,eval_C]
  obtain ⟨a,b,l,hl,w,na,nb,_,f,g,j⟩ := aligned_residual hq hr hs ht hb he k hk h
  exact ⟨a,b,l,hl,w,na,nb,f,g,j⟩

theorem block_of_pointwise_minors
    (hq : q ≠ 0) (hr : r ≠ 0) (ha : Wide A q) (hd : Wide D r)
    (hs : s ≠ 0) (ht : t ≠ 0) (hb : Wide B s) (he : Wide E t)
    (h : ∀ x y i j, T B E s t x y i * T A D q r x y j =
      T A D q r x y i * T B E s t x y j) :
    ∃ (a b l : F) (hl : l ≠ 0) (w : Vec F), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x, (B x,s x) = a • block l hl w (A x,q x)) ∧
      (∀ y, (E y,t y) = b • block l hl w (D y,r y)) ∧
      ∀ z, (z,(0 : F)) = l⁻¹ • block l hl w (z,0) := by
  obtain ⟨P,hP⟩ := represented A D q r
  obtain ⟨Q,hQ⟩ := represented B E s t
  apply block_of_minors hq hr ha hd hs ht hb he hP hQ
  intro i j
  apply MvPolynomial.funext
  intro z
  have e : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by funext a; cases a <;> rfl
  rw [e,map_mul,map_mul,hP,hQ,hP,hQ,h]

end Unlabeled.Transfer
