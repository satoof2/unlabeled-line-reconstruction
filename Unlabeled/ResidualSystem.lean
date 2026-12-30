module

public import Mathlib.Algebra.Polynomial.Derivative
public import Unlabeled.Bundle
public import Unlabeled.KernelComplex
public import Unlabeled.KoszulHead

/-!
# Restricted residual equations and the augmented complex for Proposition 11

The index m counts fiber degree. Thus the exterior degree at term m is d - m.
The target is the shifted module of the finite projective solution set, including
the empty case. Exactness of this second sequence is a separate local question.

Use `Restricted.param` for the two annihilator spaces, `Restricted.first_large`
for the first sequence and `Restricted.second` for the second. The comparison
with exterior contraction is `System.exterior_step`.
-/

@[expose] public noncomputable section
namespace Unlabeled.ResidualSystem
open Bigraded EventualExact KernelComplex MvPolynomial
variable {k m : ℕ}

abbrev Index (J : Finset (Fin 9)) := {i // i ∉ J} × Fin 2

def numbering (J : Finset (Fin 9)) (h : J.card ≤ 2) :
    Fin (14 + 2 * (2-J.card)) ≃ Index J := (Fintype.equivFinOfCardEq (Bundle.residual_count J h)).symm

structure Base (k : ℕ) where
  q : Bundle.Row (R k)
  r : Bundle.Row (R k)
  qdeg : ∀ i, q i ∈ piece k (1,0)
  rdeg : ∀ i, r i ∈ piece k (0,1)

namespace Base
variable (b : Base k)

def cols : Columns k where
  c := Bundle.direction b.q b.r
  left s i := by
    obtain ⟨⟨l,j⟩,rfl⟩ := Bundle.ix.surjective i
    rw [Bundle.direction_left]
    split
    · exact b.rdeg j
    · exact Submodule.zero_mem _
  right s i := by
    obtain ⟨⟨l,j⟩,rfl⟩ := Bundle.ix.surjective i
    rw [Bundle.direction_right]
    split
    · exact b.qdeg j
    · exact Submodule.zero_mem _

theorem frame (A : Type*) [CommRing A] [Algebra (R k) A] {i j : Fin 3}
    (hi : IsUnit (algebraMap (R k) A (b.q i))) (hj : IsUnit (algebraMap (R k) A (b.r j))) :
    Nonempty (Frame (over A b.cols.c) (Fin 15)) := by
  obtain ⟨M,N,hM,hN,h⟩ := Bundle.frame_matrices
    (q := algebraMap (R k) A ∘ b.q) (r := algebraMap (R k) A ∘ b.r) (i := i) (j := j) hi hj
  refine ⟨M,N,hM,hN,fun s g => ?_⟩
  rw [h]
  change _ = algebraMap _ _ (Bundle.direction b.q b.r s g)
  rcases g with a|a <;> obtain ⟨⟨l,u⟩,rfl⟩ := Bundle.ix.surjective a
  · rw [Bundle.direction_left, Bundle.direction_left]; by_cases e : l = s <;> simp [e]
  · rw [Bundle.direction_right, Bundle.direction_right]; by_cases e : l = s <;> simp [e]

def row (J : Finset (Fin 9)) (x y z : Bundle.Tracks (R k)) (p : Fin 9 → Fin 3)
    (a : Index J) : Module.Dual (R k) (G → R k) :=
  (LinearMap.proj a.2).comp ((LinearMap.proj a.1).comp
    (Bundle.linearResidual J b.q b.r x y z p))

theorem row_zero (J : Finset (Fin 9)) (x y z : Bundle.Tracks (R k)) (p : Fin 9 → Fin 3)
    (a : Index J) (s : Fin 3) : b.row J x y z p a (b.cols.c s) = 0 := by
  exact congrFun (congrFun (Bundle.linearResidual_direction J b.q b.r x y z p s) a.1) a.2

end Base

variable {A : Type*} [CommRing A]
abbrev Dual (A : Type*) [CommRing A] := Module.Dual A (G → A)

def form (L : Dual A) : MvPolynomial G A := ∑ g, L (Pi.single g 1) • X g

theorem form_degree (L : Dual A) : (form L).IsHomogeneous 1 := by
  unfold form
  apply IsHomogeneous.sum
  intro g _
  rw [smul_eq_C_mul]
  exact isHomogeneous_C_mul_X _ _

theorem expand (L : Dual A) (v : G → A) :
    (∑ g, L (Pi.single g 1) * v g) = L v := by
  have e : ∑ g, v g • (Pi.single g 1 : G → A) = v := by
    funext j
    simp [Pi.single_apply]
  simpa [mul_comm] using congrArg L e

theorem form_dir (L : Dual A) (v : G → A) :
    dir v (form L) = C (L v) := by
  rw [form,← expand L v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [Derivation.map_smul,dir_X,smul_eq_C_mul,map_mul]

theorem form_eval (L : Dual A) (v : G → A) : MvPolynomial.eval v (form L) = L v := by
  simp only [form,smul_eq_C_mul,map_sum,map_mul,eval_C,eval_X,expand]

variable (c : Fin 3 → G → A)
abbrev K (c : Fin 3 → G → A) (m : ℕ) := LinearMap.ker (grad (dirs c m 0))

def read (m : ℕ) : K c m →ₗ[A] MvPolynomial G A :=
  (poly A m 0).comp (K c m).subtype

theorem read_inj : Function.Injective (read c m) :=
  poly_injective.comp Subtype.val_injective

theorem read_deg (x : K c m) : (read c m x).IsHomogeneous m :=
  mem_hom_zero.mp (poly_mem x.val)

theorem read_dir (x : K c m) (s : Fin 3) : dir (c s) (read c m x) = 0 :=
  (mem_kernel c x.val).mp x.property s

def times (L : Dual A) (hL : ∀ s, L (c s) = 0) (m : ℕ) : K c m →ₗ[A] K c (m+1) :=
  ((vec A (m+1) 0).comp ((LinearMap.mulLeft A (form L)).comp (read c m))).codRestrict
    (K c (m+1)) (by
      intro x
      apply (mem_kernel c _).mpr
      intro s
      change dir _ (poly _ _ _ (vec _ _ _ (form L * read c m x))) = 0
      rw [poly_vec (mem_hom_zero.mpr (by
        rw [Nat.add_comm]
        exact (form_degree L).mul (read_deg c x))),Derivation.leibniz,form_dir,hL,read_dir]
      simp)

theorem read_times (L : Dual A) (hL : ∀ s, L (c s) = 0) (x : K c m) :
    read c (m+1) (times c L hL m x) = form L * read c m x := by
  apply poly_vec
  rw [mem_hom_zero,Nat.add_comm]
  exact (form_degree L).mul (read_deg c x)

theorem times_comm (L M : Dual A) (hL : ∀ s, L (c s) = 0) (hM : ∀ s, M (c s) = 0)
    (x : K c m) :
    times c L hL _ (times c M hM m x) = times c M hM _ (times c L hL m x) := by
  apply read_inj
  rw [read_times,read_times,read_times,read_times,mul_left_comm]

structure System (k d : ℕ) where
  cols : Columns k
  L : Fin d → Dual (R k)
  zero : ∀ i s, L i (cols.c s) = 0
  degree : ∀ i g, L i (Pi.single g 1) ∈ piece k (deg (Finsupp.single g 1 : Exp 8))

namespace System
variable {d : ℕ} (S : System k d)

def mul (m : ℕ) (i : Fin d) : S.cols.kernel m →ₗ[R k] S.cols.kernel (m+1) :=
  times _ (S.L i) (S.zero i) m

theorem mul_part (i : Fin d) {u : D} {x : S.cols.kernel m}
    (hx : x ∈ (S.cols.kernel m).part u) :
    S.mul m i x ∈ (S.cols.kernel (m+1)).part u := by
  have h : ∀ e, (read S.cols.c m x).coeff e ∈ piece k (u + deg (k := 8) e) := by
    intro e
    have eq : (read S.cols.c m x).coeff e = if he : e.degree + 0 = m then x.val ⟨e,he⟩ else 0 := coeff_poly _ _
    rw [eq]
    split
    next he => simpa only [Int.natCast_zero,show ((0,0) : D) = 0 from rfl,add_zero] using (Columns.mem_P.mp (show x.val ∈ (P k m 0).part u from hx) ⟨e,he⟩)
    next => exact Submodule.zero_mem _
  change (S.mul m i x).val ∈ (P k (m+1) 0).part u
  apply Columns.mem_P.mpr
  intro e
  change (form (S.L i) * read S.cols.c m x).coeff e.val ∈ _
  rw [form,Finset.sum_mul,coeff_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [smul_mul_assoc,coeff_smul,smul_eq_mul,coeff_X_mul']
  split
  next hg =>
    have le : Finsupp.single g 1 ≤ e.val := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hg)
    have eq := deg_add (k := 8) (Finsupp.single g 1) (e.val - Finsupp.single g 1)
    rw [add_tsub_cancel_of_le le] at eq
    have a := piece_mul (S.degree i g) (h (e.val - Finsupp.single g 1))
    rw [eq]
    convert a using 2
    simp [add_left_comm,add_comm]
  next => rw [mul_zero]; exact Submodule.zero_mem _

abbrev Faces (d m : ℕ) := {s : Finset (Fin d) // s.card + m = d}

def term (m : ℕ) : GMod k := GMod.pi fun _ : Faces d m => S.cols.kernel m

def enlarge (s : Faces d (m+1)) (i : Fin d) (hi : i ∉ s.val) : Faces d m :=
  ⟨insert i s.val,by rw [Finset.card_insert_of_notMem hi]; have := s.property; omega⟩

def step (m : ℕ) : S.term m →ₗ[R k] S.term (m+1) :=
  LinearMap.pi fun s : Faces d (m+1) =>
    ∑ i : Fin d, if h : i ∉ s.val then
      ((-1 : R k) ^ KoszulHead.position s.val i) •
        ((S.mul m i).comp (LinearMap.proj (enlarge s i h))) else 0

theorem step_apply (x : Faces d m → S.cols.kernel m) (s : Faces d (m+1)) :
    S.step m x s = ∑ i : Fin d, if h : i ∉ s.val then
      ((-1 : R k) ^ KoszulHead.position s.val i) •
        S.mul m i (x (enlarge s i h)) else 0 := by
  change (∑ i : Fin d, if h : i ∉ s.val then
      ((-1 : R k) ^ KoszulHead.position s.val i) •
        ((S.mul m i).comp (LinearMap.proj (enlarge s i h))) else 0) x = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

theorem step_part (m : ℕ) : Homogeneous (S.step m) := by
  apply homogeneous_of_part
  intro u x hx s _
  change (S.step m x) s ∈ (S.cols.kernel (m+1)).part u
  rw [S.step_apply (m := m) x s]
  refine Submodule.sum_mem _ fun i _ => ?_
  split
  next hi =>
    have a := S.mul_part (m := m) (u := u) (x := x (enlarge s i hi)) i (hx _ trivial)
    rcases neg_one_pow_eq_or (R k) (KoszulHead.position s.val i) with e|e
    · rw [e,one_smul]; exact a
    · rw [e,neg_one_smul]; exact Submodule.neg_mem _ a
  next => exact Submodule.zero_mem _

end System

/-- Clearing (st)^m on a degree m polynomial replaces U by t u and V by s v. -/
def cleared (u : G → ℂ) : G → T :=
  Sum.elim (fun i => u (.inl i) • t) (fun i => u (.inr i) • s)

def value (z : Point k) (u : G → ℂ) : MvPolynomial G (R k) →+* T :=
  eval₂Hom (Bigraded.eval z).toRingHom (cleared u)

theorem value_C (z : Point k) (u : G → ℂ) (a : R k) :
    value z u (C a) = Bigraded.eval z a := by simp [value]

theorem value_X (z : Point k) (u : G → ℂ) (g : G) :
    value z u (X g) = cleared u g := by simp [value]

def complement (e : Exp 8) : D := ((e.degree : ℤ),(e.degree : ℤ)) - deg e

theorem value_mono (z : Point k) (u : G → ℂ) (e : Exp 8) :
    value z u (monomial e 1) ∈ piece 0 (complement e) := by
  have single (g : G) : value z u (monomial (Finsupp.single g 1) 1) ∈
      piece 0 (complement (Finsupp.single g 1)) := by
    change value z u (X g) ∈ _
    rw [value_X]
    rcases g with i|i
    · apply Submodule.smul_mem
      have h := monomial_mem (k := 0) (Finsupp.single (.inr 0) 1) 1
      simpa [complement,deg_eq,Finsupp.single_apply,t,X] using h
    · apply Submodule.smul_mem
      have h := monomial_mem (k := 0) (Finsupp.single (.inl 0) 1) 1
      simpa [complement,deg_eq,Finsupp.single_apply,s,X] using h
  have zero : value z u (monomial 0 1) ∈ piece 0 (complement 0) := by
    simpa [complement,deg_eq,show ((0,0) : D) = 0 from rfl] using monomial_mem (k := 0) 0 1
  have add (a b : Exp 8)
      (ha : value z u (monomial a 1) ∈ piece 0 (complement a))
      (hb : value z u (monomial b 1) ∈ piece 0 (complement b)) :
      value z u (monomial (a+b) 1) ∈ piece 0 (complement (a+b)) := by
    have h : complement (a+b) = complement a + complement b := by
      simp only [complement,deg_add,map_add,Nat.cast_add]
      apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> abel
    rw [h,← one_mul (1 : R k),← monomial_mul_monomial,map_mul]
    exact piece_mul ha hb
  induction e using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single g n =>
    induction n with
    | zero => simpa using zero
    | succ n ih => rw [Finsupp.single_add]; exact add _ _ ih (single g)

theorem value_part (z : Point k) (u : G → ℂ) {w : D} {x : J m 0 → R k}
    (hx : x ∈ (P k m 0).part w) :
    value z u (poly (R k) m 0 x) ∈ piece 0 (w + ((m : ℤ),(m : ℤ))) := by
  simp only [poly,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [← mul_one (x e),← C_mul_monomial,map_mul,value_C]
  have a := piece_mul (eval_piece z (Columns.mem_P.mp hx e)) (value_mono z u e.val)
  have h := e.property
  simp only [Nat.add_zero] at h
  simp only [complement,h,Nat.cast_zero,show ((0,0) : D) = 0 from rfl,add_zero] at a
  rw [show w + deg (k := 8) e.val + (((m : ℤ),(m : ℤ)) - deg (k := 8) e.val) =
    w + ((m : ℤ),(m : ℤ)) by abel] at a
  exact a

namespace System
variable {d : ℕ} (S : System k d) {Z : Type} [Finite Z]
  (z : Z → Point k) (u : Z → G → ℂ)

def lastFace (d : ℕ) : Faces d d := ⟨∅,by simp⟩

def decode (m : ℕ) : S.cols.kernel m →ₗ[R k] MvPolynomial G (R k) := read S.cols.c m

theorem decode_mul (i : Fin d) (y : S.cols.kernel m) :
    S.decode _ (S.mul m i y) = form (S.L i) * S.decode m y := read_times _ _ _ _

def augment : S.term d →ₗ[R k] GMod.points z d where
  toFun x j := value (z j) (u j) (S.decode d (x (lastFace d)))
  map_add' x y := by
    funext j
    change value _ _ (S.decode d (x _ + y _)) = _ + _
    rw [map_add,map_add]
  map_smul' a x := by
    funext j
    change value _ _ (S.decode d (a • x _)) = Bigraded.eval (z j) a * _
    rw [map_smul,smul_eq_C_mul,map_mul,value_C]

theorem augment_part : Homogeneous (S.augment z u) := by
  apply homogeneous_of_part
  intro w x hx j _
  exact value_part (z j) (u j) (x := (x (lastFace d)).val) (hx _ trivial)

def obj (i : ℕ) := if i ≤ d then S.term i else GMod.points z d

def arrow (i : Fin (d+1)) :
    {f : S.obj z i.val →ₗ[R k] S.obj z (i.val+1) // Homogeneous f} := by
  by_cases h : i.val = d
  · rw [h,obj,obj,ite_eq_left le_rfl,ite_eq_right (by omega)]
    exact ⟨_,S.augment_part z u⟩
  · rw [obj,obj,ite_eq_left (by omega),ite_eq_left (by omega)]
    exact ⟨_,S.step_part _⟩

def seq : Seq k d where
  obj i := S.obj z i.val
  map i := (S.arrow z u i).val
  homogeneous i := (S.arrow z u i).property

theorem augment_step (h : ∀ j i, value (z j) (u j) (form (S.L i)) = 0)
    (hd : d = m+1) (x : S.term m) :
    S.augment z u (hd.symm ▸ S.step m x) = 0 := by
  subst d
  funext j
  change value (z j) (u j) (S.decode _ (S.step m x (lastFace _))) = 0
  rw [S.step_apply (m := m) x (lastFace _)]
  have a (i : Fin (m+1)) (y : S.cols.kernel m) :
      value (z j) (u j) (S.decode _ (S.mul m i y)) = 0 := by
    rw [decode_mul,map_mul,h,zero_mul]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  next hi =>
    rw [map_smul,smul_eq_C_mul,map_mul,a,mul_zero]
  next => simp

end System

section Finite
open scoped LinearAlgebra.Projectivization
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem proportional [Finite (ℙ ℂ W)] (v : W) (hv : v ≠ 0) (w : W) :
    ∃ a : ℂ, a • v = w := by
  by_contra hn
  have nz (a : ℂ) : w + a • v ≠ 0 := by
    intro e
    exact hn ⟨-a,by rw [neg_smul,← eq_neg_of_add_eq_zero_left e]⟩
  let f := fun a : ℂ => Projectivization.mk ℂ _ (nz a)
  have inj : Function.Injective f := by
    intro a b e
    obtain ⟨l,hl⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (nz a) (nz b)).mp e
    have eq : (l-1) • w = (a-l*b) • v := by
      rw [smul_add,smul_smul] at hl
      rw [sub_smul,one_smul,sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hl)
    have h : l = 1 := by
      by_contra h
      exact hn ⟨(l-1)⁻¹ * (a-l*b),by rw [mul_smul,← eq,inv_smul_smul₀ (sub_ne_zero.mpr h)]⟩
    rw [h,one_smul] at hl
    exact (smul_left_injective ℂ hv (add_left_cancel hl)).symm
  have := Finite.of_injective f inj
  exact not_finite ℂ

theorem kernel_dim [Finite (ℙ ℂ W)] : Module.finrank ℂ W ≤ 1 := by
  by_cases h : ∃ v : W, v ≠ 0
  · obtain ⟨v,hv⟩ := h
    exact finrank_le_one v (proportional v hv)
  push Not at h
  exact finrank_le_one (0 : W) fun w => ⟨0,by rw [zero_smul,h w]⟩

theorem kernel_unique [Finite (ℙ ℂ W)] : Subsingleton (ℙ ℂ W) := by
  constructor
  intro x y
  induction x using Projectivization.ind with
  | h v hv =>
    induction y using Projectivization.ind with
    | h w hw => exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr (proportional w hw v)

end Finite

open scoped LinearAlgebra.Projectivization

/-- A finite total projective kernel has at most one point above each base point. -/
theorem finite_projection {B : Type*} (W : B → Type*) [∀ b, AddCommGroup (W b)]
    [∀ b, Module ℂ (W b)] [Finite (Σ b, ℙ ℂ (W b))] :
    (∀ b, Module.finrank ℂ (W b) ≤ 1) ∧
      Function.Injective (Sigma.fst : (Σ b, ℙ ℂ (W b)) → B) := by
  have fin (b : B) : Finite (ℙ ℂ (W b)) :=
    Finite.of_injective (fun x : ℙ ℂ (W b) => (⟨b,x⟩ : Σ a, ℙ ℂ (W a))) (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  constructor
  · intro b
    have := fin b
    exact kernel_dim
  · rintro ⟨b,x⟩ ⟨b',y⟩ h
    change b = b' at h
    subst b'
    have := fin b
    exact congrArg (Sigma.mk b) (kernel_unique.elim x y)

namespace Base

def tracks (x : Bundle.Tracks ℂ) : Bundle.Tracks (R k) := fun i l => C (x i l)

variable (b : Base k) (J₀ : Finset (Fin 9)) (x y z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3)

private theorem const_mul {a : R k} {w : D} (ha : a ∈ piece k w) (c : ℂ) :
    C c * a ∈ piece k w := by
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ ha

theorem row_degree (a : Index J₀) (g : G) :
    b.row J₀ (tracks x) (tracks y) (tracks z) p a (Pi.single g 1) ∈
      piece k (deg (k := 8) (Finsupp.single g 1)) := by
  let f := (Bundle.packF (R k)).symm (Pi.single g 1)
  let w := deg (k := 8) (Finsupp.single g 1)
  have ht (l i j : Fin 3) : Bundle.tensor b.q b.r f l i j ∈ piece k w := by
    change (Pi.single g 1 : G → R k) (.inr (Bundle.ix (l,i))) * b.r j -
      b.q i * (Pi.single g 1 : G → R k) (.inl (Bundle.ix (l,j))) ∈ _
    apply Submodule.sub_mem
    · rw [Pi.single_apply]
      split
      next e => subst g; rw [one_mul]; simpa [w,Columns.deg_single_right] using b.rdeg j
      next => simp
    · rw [Pi.single_apply]
      split
      next e => subst g; rw [mul_one]; simpa [w,Columns.deg_single_left] using b.qdeg i
      next => simp
  let v := Bundle.evaluate (tracks (k := k) x a.1) (tracks y a.1) (Bundle.tensor b.q b.r f)
  have hv (l) : v l ∈ piece k w := by
    change (∑ i, C (x a.1 i) * (Bundle.tensor b.q b.r f l i ⬝ᵥ tracks y a.1)) ∈ _
    refine Submodule.sum_mem _ fun i _ => const_mul ?_ _
    unfold dotProduct
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_comm]
    exact const_mul (ht l i j) _
  exact Submodule.sub_mem _ (hv _) (const_mul (hv _) _)

def system (h : J₀.card ≤ 2) : System k (14 + 2 * (2-J₀.card)) where
  cols := b.cols
  L i := b.row J₀ (tracks x) (tracks y) (tracks z) p (numbering J₀ h i)
  zero _ := b.row_zero _ _ _ _ _ _
  degree _ := b.row_degree _ _ _ _ _ _

theorem large (m : ℕ) (h : ∀ a : V k → ℂ, (∃ i, a (.inl i) ≠ 0) →
    (∃ j, a (.inr j) ≠ 0) → ∃ i j, aeval a (b.q i) ≠ 0 ∧ aeval a (b.r j) ≠ 0) :
    Large (b.cols.seq m).ExactIn := by
  apply Columns.large_of_points (Y := Fin 15)
  intro a hq hr
  obtain ⟨i,j,hi,hj⟩ := h a hq hr
  exact b.frame _ (i := i) (j := j)
    (IsLocalization.map_units _ ⟨_,(mem_atPoint _ _).mpr hi⟩)
    (IsLocalization.map_units _ ⟨_,(mem_atPoint _ _).mpr hj⟩)

end Base

namespace Restricted
variable {J₀ : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}

abbrev Param (k : ℕ) (J₀ : Finset (Fin 9)) (x : Bundle.Tracks ℂ) :=
  (I k → ℂ) ≃ₗ[ℂ] Bundle.baseRows J₀ x

def param (h : J₀.card ≤ 2) (hx : LinearIndependent ℂ (fun i : ↥J₀ => x i)) :
    Param (2-J₀.card) J₀ x :=
  (Module.finBasisOfFinrankEq ℂ (Bundle.baseRows J₀ x)
    (n := 2-J₀.card+1) (by rw [Bundle.rankBase J₀ x hx]; omega)).equivFun.symm

def universal (e : Param k J₀ x) (f : I k → V k) : Bundle.Row (R k) :=
  fun l => ∑ i, Bundle.rowOf (e (Pi.single i 1)).val l • X (f i)

theorem specialize (e : Param k J₀ x) (f : I k → V k) (a : V k → ℂ) (l : Fin 3) :
    aeval a (universal e f l) = Bundle.rowOf (e (a ∘ f)).val l := by
  let g : (I k → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (Pi.single l 1)).comp ((Bundle.baseRows J₀ x).subtype.comp e.toLinearMap)
  have eq : ∑ i, a (f i) • (Pi.single i 1 : I k → ℂ) = a ∘ f := by
    funext j
    simp [Pi.single_apply]
  change _ = g (a ∘ f)
  rw [← eq,map_sum]
  simp only [universal,map_sum,map_smul,aeval_X,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  rfl

def base (e : Param k J₀ x) (f : Param k J₀ y) : Base k where
  q := universal e Sum.inl
  r := universal f Sum.inr
  qdeg l := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h := monomial_mem (k := k) (Finsupp.single (.inl i) 1) 1
    rw [show deg (k := k) (Finsupp.single (.inl i) 1) = (1,0) by
      simp [deg_eq,Finsupp.single_apply]] at h
    exact h
  rdeg l := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h := monomial_mem (k := k) (Finsupp.single (.inr i) 1) 1
    rw [show deg (k := k) (Finsupp.single (.inr i) 1) = (0,1) by
      simp [deg_eq,Finsupp.single_apply]] at h
    exact h

theorem first_large (e : Param k J₀ x) (f : Param k J₀ y) (m : ℕ) :
    Large ((base e f).cols.seq m).ExactIn := by
  apply Base.large
  rintro a ⟨l,hl⟩ ⟨n,hn⟩
  have he : e (a ∘ Sum.inl) ≠ 0 := fun h => hl (congrFun (e.map_eq_zero_iff.mp h) l)
  have hf : f (a ∘ Sum.inr) ≠ 0 := fun h => hn (congrFun (f.map_eq_zero_iff.mp h) n)
  obtain ⟨i,j,hi,hj⟩ := Bundle.restricted_frame _ _ _ _ _ he hf
  exact ⟨i,j,by rw [base,specialize]; exact hi.ne_zero,
    by rw [base,specialize]; exact hj.ne_zero⟩

end Restricted

def rep (z : Point k) : V k → ℂ := Sum.elim z.q z.r

private theorem one_piece {w : D} (v : T) (hv : v ∈ piece 0 w)
    (h1 : aeval (fun _ : V 0 => (1 : ℂ)) v = 1)
    (hd : Module.finrank ℂ (piece 0 w) = 1) (z : Point k) {p : R k} (hp : p ∈ piece k w) :
    Bigraded.eval z p = aeval (rep z) p • v := by
  let f : T →ₐ[ℂ] ℂ := aeval (fun _ : V 0 => (1 : ℂ))
  have e : f.comp (Bigraded.eval z) = aeval (rep z) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i) <;> simp [f,Bigraded.eval,rep,s,t]
  have nz : (⟨v,hv⟩ : piece 0 w) ≠ 0 := by
    intro h
    have h0 : v = 0 := congrArg Subtype.val h
    simp [h0] at h1
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hd nz
    (⟨_,eval_piece z hp⟩ : piece 0 w)
  have eq : a • v = Bigraded.eval z p := congrArg Subtype.val ha
  have h := congrArg f eq
  rw [map_smul,show f v = 1 from h1,smul_eq_mul,mul_one,← AlgHom.comp_apply,e] at h
  exact eq.symm.trans (by rw [h])

theorem eval_left (z : Point k) {p : R k} (hp : p ∈ piece k (1,0)) :
    Bigraded.eval z p = aeval (rep z) p • s := by
  apply one_piece s _ _ _ z hp
  · have h := monomial_mem (k := 0) (Finsupp.single (.inl 0) 1) 1
    simpa [deg_eq,Finsupp.single_apply,s,X] using h
  · simp [s]
  · simpa [H] using dim_piece 0 1 0

theorem eval_right (z : Point k) {p : R k} (hp : p ∈ piece k (0,1)) :
    Bigraded.eval z p = aeval (rep z) p • t := by
  apply one_piece t _ _ _ z hp
  · have h := monomial_mem (k := 0) (Finsupp.single (.inr 0) 1) 1
    simpa [deg_eq,Finsupp.single_apply,t,X] using h
  · simp [t]
  · simpa [H] using dim_piece 0 0 1

namespace System
variable {d : ℕ} (S : System k d)

def fiber (z : Point k) : (G → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi fun i => ∑ g, aeval (rep z) (S.L i (Pi.single g 1)) • LinearMap.proj g

theorem value_form (z : Point k) (u : G → ℂ) (i : Fin d) :
    value z u (form (S.L i)) = (S.fiber z u i) • (s*t) := by
  simp only [form,smul_eq_C_mul,map_sum,map_mul,value_C,value_X,fiber,
    LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,map_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  have e := S.degree i g
  rcases g with l|l
  · rw [Columns.deg_single_left] at e
    rw [eval_left z e]
    simp [cleared,smul_eq_C_mul]
    ring
  · rw [Columns.deg_single_right] at e
    rw [eval_right z e]
    simp [cleared,smul_eq_C_mul]
    ring

theorem kills (z : Point k) (u : G → ℂ) (h : S.fiber z u = 0) (i : Fin d) :
    value z u (form (S.L i)) = 0 := by
  rw [value_form,h,Pi.zero_apply,zero_smul]

end System

/-- A separating linear form on either factor annihilates the entire shifted point module. -/
theorem separator (a : V k → ℂ) (z : Point k)
    (h : ¬ ∃ c d : ℂ, (∀ i, a (.inl i) = c * z.q i) ∧ (∀ i, a (.inr i) = d * z.r i)) :
    ∃ f : R k, f ∈ atPoint a ∧ Bigraded.eval z f = 0 := by
  obtain ⟨i,hi⟩ := z.hq
  obtain ⟨j,hj⟩ := z.hr
  by_contra! hn
  apply h
  refine ⟨a (.inl i) / z.q i,a (.inr j) / z.r j,fun l => ?_,fun l => ?_⟩
  · have e : aeval a (C (z.q i) * X (.inl l) - C (z.q l) * X (.inl i)) = 0 := by
      by_contra he
      apply hn _ ((mem_atPoint _ _).mpr he)
      simp [Bigraded.eval,smul_eq_C_mul]
      ring
    simp at e
    field_simp
    linear_combination e
  · have e : aeval a (C (z.r j) * X (.inr l) - C (z.r l) * X (.inr j)) = 0 := by
      by_contra he
      apply hn _ ((mem_atPoint _ _).mpr he)
      simp [Bigraded.eval,smul_eq_C_mul]
      ring
    simp at e
    field_simp
    linear_combination e

theorem localized_zero {Z : Type} [Finite Z] (z : Z → Point k) (d : ℕ)
    (a : V k → ℂ) (j : Z) (h : ¬ ∃ c e : ℂ, (∀ i, a (.inl i) = c * (z j).q i) ∧
      (∀ i, a (.inr i) = e * (z j).r i))
    (x : GMod.points z d) (hx : ∀ l, l ≠ j → x l = 0) :
    LocalizedModule.mkLinearMap (atPoint a) (GMod.points z d) x = 0 := by
  obtain ⟨f,hf,he⟩ := separator a (z j) h
  rw [IsLocalizedModule.eq_zero_iff (atPoint a)]
  refine ⟨⟨f,hf⟩,?_⟩
  funext l
  change Bigraded.eval (z l) f * x l = 0
  by_cases e : l = j
  · rw [e,he,zero_mul]
  rw [hx l e,mul_zero]

section Lifts

private def path (z : Point k) (u : G → ℂ) (v : G → R k) :
    MvPolynomial G (R k) →+* Polynomial T :=
  eval₂Hom (Polynomial.C.comp (Bigraded.eval z).toRingHom)
    (fun g => Polynomial.C (cleared u g) + Polynomial.X * Polynomial.C (Bigraded.eval z (v g)))

private theorem along (z : Point k) (u : G → ℂ) (v : G → R k) (p : MvPolynomial G (R k)) :
    Polynomial.derivative (path z u v p) = path z u v (dir v p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show dir v (C a) = 0 from derivation_C _ _,map_zero]
    simp [path]
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i ih =>
    have e : Polynomial.derivative (path z u v (X i)) = path z u v (dir v (X i)) := by
      simp [path,dir_X]
    rw [map_mul,Polynomial.derivative_mul,ih,e,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]
    ring

theorem lift_invariant (z : Point k) (u w : G → ℂ) (v : G → R k)
    (hw : ∀ g, cleared w g = cleared u g + Bigraded.eval z (v g))
    (p : MvPolynomial G (R k)) (hp : dir v p = 0) : value z w p = value z u p := by
  have h0 : (Polynomial.evalRingHom 0).comp (path z u v) = value z u := by
    ext a <;> simp [path,value]
  have h1 : (Polynomial.evalRingHom 1).comp (path z u v) = value z w := by
    ext a <;> simp [path,value,hw]
  have e := Polynomial.eq_C_of_derivative_eq_zero (p := path z u v p)
    (by rw [along,hp,map_zero])
  rw [← h0,← h1,RingHom.comp_apply,RingHom.comp_apply,e]
  simp

theorem change_lift (b : Base k) (z : Point k) (u w : G → ℂ) (a : Fin 3 → ℂ)
    (hw : ∀ g, w g = u g + ∑ i, a i * aeval (rep z) (b.cols.c i g))
    (x : K b.cols.c m) : value z w (read b.cols.c m x) = value z u (read b.cols.c m x) := by
  let v := fun g => ∑ i, (C (a i) : R k) * b.cols.c i g
  apply lift_invariant z u w v
  · intro g
    simp only [v,map_sum,map_mul]
    rcases g with j|j
    · change w (.inl j) • t = u (.inl j) • t + _
      rw [hw,add_smul,Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_right z (b.cols.left i j),mul_smul]
      simp [smul_eq_C_mul,Bigraded.eval]
    · change w (.inr j) • s = u (.inr j) • s + _
      rw [hw,add_smul,Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_left z (b.cols.right i j),mul_smul]
      simp [smul_eq_C_mul,Bigraded.eval]
  · have h : dir v (read b.cols.c m x) =
        ∑ i, (C (a i) : R k) • dir (b.cols.c i) (read b.cols.c m x) := by
      simp only [dir_apply,v,Finset.sum_smul,Finset.smul_sum,mul_smul]
      rw [Finset.sum_comm]
    rw [h]
    simp [read_dir]

def scales (a b : ℂ) : T →ₐ[ℂ] T :=
  aeval (Sum.elim (fun _ => a • s) (fun _ => b • t))

theorem scales_comp (a b : ℂˣ) :
    (scales (↑a⁻¹) (↑b⁻¹)).comp (scales a b) = AlgHom.id ℂ T := by
  apply MvPolynomial.algHom_ext
  rintro (i|i) <;> rw [show i = 0 by exact Fin.eq_zero i] <;>
    simp [scales,s,t,smul_smul]

/-- If Q,R scale by a,b, the lift scales by (c b,c a), i.e. by the
inverse frame factors times the common scalar c a b. -/
theorem representative (z z' : Point k) (u w : G → ℂ) (a b c : ℂˣ)
    (hq : ∀ i, z'.q i = a.val * z.q i) (hr : ∀ i, z'.r i = b.val * z.r i)
    (hu : ∀ i, w (.inl i) = c.val*b.val*u (.inl i))
    (hv : ∀ i, w (.inr i) = c.val*a.val*u (.inr i))
    {p : MvPolynomial G (R k)} (hp : p.IsHomogeneous m) :
    value z' w p = (c.val ^ m) • scales a b (value z u p) := by
  have base : (scales a b).comp (Bigraded.eval z) = Bigraded.eval z' := by
    apply MvPolynomial.algHom_ext
    rintro (i|i) <;> simp [Bigraded.eval,scales,s,t,hq,hr,smul_smul,mul_comm]
  have e : (scales a b).toRingHom.comp (value z u) =
      eval₂Hom (Bigraded.eval z').toRingHom (fun g => scales a b (cleared u g)) := by
    apply MvPolynomial.ringHom_ext
    · intro i; simpa [value] using DFunLike.congr_fun base i
    · intro i; simp [value]
  have f : cleared w = (Bigraded.eval z').toRingHom (C c.val) •
      (fun g => scales a b (cleared u g)) := by
    funext g
    rcases g with i|i <;>
      simp [cleared,hu,hv,s,t,scales,smul_eq_C_mul,Bigraded.eval] <;> ring
  change _ = _ • ((scales a b).toRingHom.comp (value z u)) p
  rw [e,value,f,coe_eval₂Hom, hp.eval₂_smul]
  simp [smul_eq_C_mul,Bigraded.eval]

end Lifts

namespace Restricted
variable {J₀ : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J₀ x) (f : Param k J₀ y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3)

def qrow (a : Point k) := Bundle.rowOf (e a.q).val
def rrow (a : Point k) := Bundle.rowOf (f a.r).val

theorem qrep (a : Point k) (i : Fin 3) :
    aeval (rep a) ((base e f).q i) = qrow e a i := specialize e _ _ _

theorem rrep (a : Point k) (i : Fin 3) :
    aeval (rep a) ((base e f).r i) = rrow f a i := specialize f _ _ _

theorem row_eval (a : Point k) (i : Index J₀) (g : G) :
    aeval (rep a) ((base e f).row J₀ (Base.tracks x) (Base.tracks y) (Base.tracks z)
      p i (Pi.single g 1)) =
    Bundle.linearResidual J₀ (qrow e a) (rrow f a) x y z p (Pi.single g 1) i.1 i.2 := by
  simp only [Base.row,Bundle.linearResidual,LinearMap.comp_apply,LinearMap.proj_apply,
    Bundle.restricted,LinearMap.pi_apply,Bundle.equations,Bundle.project,Bundle.evaluate,
    Bundle.tensor,Bundle.present,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_coe,
    Bundle.packF,Base.tracks,dotProduct]
  simp only [map_sum,map_sub,map_mul,qrep,rrep,aeval_C]
  have h (j : Bundle.G) : MvPolynomial.eval (rep a) ((Pi.single g 1 : Bundle.G → R k) j) =
      (Pi.single g 1 : Bundle.G → ℂ) j := by
    by_cases e : j = g <;> simp [e]
  simp [h]

theorem fiber_eq (h : J₀.card ≤ 2) (a : Point k) (u : G → ℂ) (i) :
    ((base e f).system J₀ x y z p h).fiber a u i =
      Bundle.linearResidual J₀ (qrow e a) (rrow f a) x y z p u
        (numbering J₀ h i).1 (numbering J₀ h i).2 := by
  let L : Dual ℂ := (LinearMap.proj (numbering J₀ h i).2).comp
    ((LinearMap.proj (numbering J₀ h i).1).comp
      (Bundle.linearResidual J₀ (qrow e a) (rrow f a) x y z p))
  change _ = L u
  rw [← expand L]
  simp only [System.fiber,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact congrArg (· * u g) (row_eval e f z p a (numbering J₀ h i) g)

theorem fiber_zero (h : J₀.card ≤ 2) (a : Point k) (u : G → ℂ) :
    ((base e f).system J₀ x y z p h).fiber a u = 0 ↔
    ∀ i, Bundle.equations (qrow e a) (rrow f a) (x i) (y i) (z i) (p i)
      ((Bundle.packF ℂ).symm u) = 0 := by
  unfold qrow rrow
  rw [← Bundle.restricted_iff J₀ ((Bundle.baseRows_iff _ _ _).mp (e a.q).property)
    ((Bundle.baseRows_iff _ _ _).mp (f a.r).property) z p]
  constructor
  · intro H
    funext i j
    obtain ⟨l,hl⟩ := (numbering J₀ h).surjective (i,j)
    have eq := congrFun H l
    rw [fiber_eq,hl] at eq
    exact eq
  · intro H
    funext i
    rw [fiber_eq]
    exact congrFun (congrFun H _) _

theorem column_eval (a : Point k) (j : Fin 3) (g : G) :
    aeval (rep a) ((base e f).cols.c j g) =
      Bundle.direction (qrow e a) (rrow f a) j g := by
  change aeval _ (Bundle.direction _ _ _ _) = _
  rcases g with l|l <;> obtain ⟨⟨i,n⟩,rfl⟩ := Bundle.ix.surjective l
  · rw [Bundle.direction_left,Bundle.direction_left]
    by_cases h : i = j <;> simp [h,rrep]
  · rw [Bundle.direction_right,Bundle.direction_right]
    by_cases h : i = j <;> simp [h,qrep]

end Restricted

namespace Restricted
variable {J₀ : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J₀ x) (f : Param k J₀ y)

theorem pivots (a : Point k) : ∃ i j, qrow e a i ≠ 0 ∧ rrow f a j ≠ 0 := by
  obtain ⟨i,hi⟩ := a.hq
  obtain ⟨j,hj⟩ := a.hr
  obtain ⟨l,n,hq,hr⟩ := Bundle.restricted_frame J₀ x y (e a.q) (f a.r)
    (fun h => hi (congrFun (e.map_eq_zero_iff.mp h) i))
    (fun h => hj (congrFun (f.map_eq_zero_iff.mp h) j))
  exact ⟨l,n,hq.ne_zero,hr.ne_zero⟩

private theorem tensor_kernel {q r : Bundle.Row ℂ} {i j : Fin 3}
    (hi : q i ≠ 0) (hj : r j ≠ 0) (u : Bundle.Eighteen ℂ)
    (h : Bundle.tensor q r u = 0) : ∃ a, u = Bundle.columns q r a := by
  have eq (l b c : Fin 3) : (u l).1 b * r c = q b * (u l).2 c :=
    sub_eq_zero.mp (congrFun (congrFun (congrFun h l) b) c)
  refine ⟨fun l => (u l).2 j / r j,?_⟩
  funext l
  have left (b) : (u l).1 b = (u l).2 j / r j * q b := by
    field_simp
    linear_combination eq l b j
  refine Prod.ext (funext left) ?_
  funext c
  change (u l).2 c = (u l).2 j / r j * r c
  apply mul_left_cancel₀ hi
  rw [← eq,left]
  ring

theorem same_tensor (a : Point k) (v w : Bundle.Eighteen ℂ)
    (h : Bundle.tensor (qrow e a) (rrow f a) w = Bundle.tensor (qrow e a) (rrow f a) v)
    (g : K (base e f).cols.c m) :
    value a (Bundle.packF ℂ w) (read _ m g) = value a (Bundle.packF ℂ v) (read _ m g) := by
  obtain ⟨i,j,hi,hj⟩ := pivots e f a
  obtain ⟨c,hc⟩ := tensor_kernel hi hj (w-v) (by rw [map_sub,h,sub_self])
  apply change_lift _ _ _ _ c
  intro l
  have hc' : w = v + Bundle.columns (qrow e a) (rrow f a) c :=
    (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)
  rw [hc',map_add,Pi.add_apply]
  congr 1
  simp_rw [column_eval]
  let L : Module.Dual ℂ (Fin 3 → ℂ) := (LinearMap.proj l).comp
    ((Bundle.packF ℂ).toLinearMap.comp (Bundle.columns (qrow e a) (rrow f a)))
  have he : ∑ i, c i • (Pi.single i 1 : Fin 3 → ℂ) = c := by
    funext i
    simp [Pi.single_apply]
  have hL := congrArg L he
  rw [map_sum] at hL
  simp only [map_smul,smul_eq_mul] at hL
  exact hL.symm

/-- The kernel here lives in E, not in the 18-dimensional presentation. -/
def solution (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (a : Point k) :=
  LinearMap.ker (LinearMap.pi fun i => Bundle.sectionMap (qrow e a) (rrow f a)
    (x i) (y i) (z i) (p i))

theorem lift_solution (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (a : Point k)
    (h : J₀.card ≤ 2) (g : solution e f z p a) :
    ∃ v : Bundle.Eighteen ℂ, Bundle.tensor (qrow e a) (rrow f a) v =
        Bundle.includeE _ _ g.val ∧
      ((base e f).system J₀ x y z p h).fiber a (Bundle.packF ℂ v) = 0 := by
  let q := qrow e a
  let r := rrow f a
  choose v hv using fun l => (show ∃ v, Bundle.present q r v = (g.val l).val from
    (g.val l).property)
  refine ⟨v,funext hv,?_⟩
  rw [fiber_zero,LinearEquiv.symm_apply_apply]
  intro i
  have he : (fun l => (⟨Bundle.present q r (v l),v l,rfl⟩ : Bundle.W q r)) = g.val :=
    funext fun l => Subtype.ext (hv l)
  rw [← Bundle.sectionMap_lift]
  exact (congrArg (Bundle.sectionMap q r (x i) (y i) (z i) (p i)) he).trans
    (congrFun g.property i)

end Restricted

namespace System
open KoszulHead KoszulSlice
variable {d : ℕ} (S : System k d)

abbrev Poly (k : ℕ) := MvPolynomial G (R k)

def koszulRow : Module.Dual (Poly k) (Fin d → Poly k) :=
  (Pi.basisFun (Poly k) (Fin d)).constr (Poly k) fun i => form (S.L i)

def exterior (m : ℕ) (x : S.term m) : E (Poly k) d :=
  (coords (Poly k) d).equivFun.symm fun r =>
    if h : r.card + m = d then S.decode m (x ⟨r,h⟩) else 0

theorem exterior_coord (x : S.term m) (r : Finset (Fin d)) :
    (coords (Poly k) d).repr (S.exterior m x) r =
      if h : r.card + m = d then S.decode m (x ⟨r,h⟩) else 0 :=
  congrFun ((coords _ _).equivFun.apply_symm_apply _) r

theorem exterior_injective (m : ℕ) : Function.Injective (S.exterior m) := by
  intro x y h
  funext r
  have e := congrArg (fun v => (coords (Poly k) d).repr v r.val) h
  simp only [exterior_coord,dite_eq_left r.property] at e
  exact read_inj S.cols.c e

theorem exterior_step (x : S.term m) :
    S.exterior (m+1) (S.step m x) = boundary S.koszulRow (S.exterior m x) := by
  apply (coords _ _).ext_elem
  intro r
  rw [exterior_coord]
  have eq : (coords (Poly k) d).repr (boundary S.koszulRow (S.exterior m x)) r =
      ∑ i ∈ rᶜ, (-1 : Poly k)^position r i * form (S.L i) *
        (coords (Poly k) d).repr (S.exterior m x) (insert i r) := by
    unfold coords
    rw [boundary_repr]
    simp only [koszulRow,Module.Basis.constr_basis]
  rw [eq]
  split
  next hr =>
    let a : Faces d (m+1) := ⟨r,hr⟩
    rw [S.step_apply (m := m) x a,map_sum]
    refine (Finset.sum_subset (Finset.subset_univ rᶜ) ?_).symm.trans ?_
    · intro i _ hi
      rw [dite_eq_right (show ¬i ∉ a.val from fun h => hi (Finset.mem_compl.mpr h)),map_zero]
    · apply Finset.sum_congr rfl
      intro i hi
      have hn := Finset.mem_compl.mp hi
      rw [dite_eq_left hn,map_smul,decode_mul,exterior_coord,
        dite_eq_left (show (insert i r).card + m = d by rw [Finset.card_insert_of_notMem hn]; omega)]
      rw [smul_eq_C_mul,map_pow,map_neg,map_one,mul_assoc]
      rfl
  next hr =>
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hn := Finset.mem_compl.mp hi
    rw [exterior_coord,dite_eq_right (by rw [Finset.card_insert_of_notMem hn]; omega),mul_zero]

theorem step_square (x : S.term m) : S.step (m+1) (S.step m x) = 0 := by
  apply S.exterior_injective
  rw [exterior_step,exterior_step,KoszulSlice.square]
  apply (coords _ _).ext_elem
  intro r
  rw [exterior_coord,map_zero,Finsupp.zero_apply]
  split
  · exact (map_zero (S.decode _)).symm
  · rfl

end System

namespace Restricted

abbrev ProductBase (k : ℕ) := ℙ ℂ (I k → ℂ) × ℙ ℂ (I k → ℂ)

def point (a : ProductBase k) : Point k where
  q := a.1.rep
  r := a.2.rep
  hq := Function.ne_iff.mp a.1.rep_ne_zero
  hr := Function.ne_iff.mp a.2.rep_ne_zero

variable {J₀ : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J₀ x) (f : Param k J₀ y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3)

abbrev Space (a : ProductBase k) := ↥(solution e f z p (point a))
abbrev ZeroSet := Σ a : ProductBase k, ℙ ℂ (Space e f z p a)

theorem finite [Finite (ZeroSet e f z p)] :
    (∀ a, Module.finrank ℂ (Space e f z p a) ≤ 1) ∧
    Function.Injective (Sigma.fst : ZeroSet e f z p → ProductBase k) :=
  finite_projection (Space e f z p)

variable (h : J₀.card ≤ 2)

/-- The presentation lift belongs to the specialized kernel, and represents the
chosen nonzero solution in the quotient bundle. -/
def lift (w : ZeroSet e f z p) (h : J₀.card ≤ 2) :=
  (lift_solution e f z p (point w.1) h w.2.rep).choose

theorem lift_spec (w : ZeroSet e f z p) :
    Bundle.tensor (qrow e (point w.1)) (rrow f (point w.1)) (lift e f z p w h) =
      Bundle.includeE _ _ w.2.rep.val ∧
    ((base e f).system J₀ x y z p h).fiber (point w.1)
      (Bundle.packF ℂ (lift e f z p w h)) = 0 :=
  (lift_solution e f z p (point w.1) h w.2.rep).choose_spec

theorem lift_nonzero (w : ZeroSet e f z p) :
    Bundle.tensor (qrow e (point w.1)) (rrow f (point w.1)) (lift e f z p w h) ≠ 0 := by
  rw [(lift_spec e f z p h w).1]
  intro hn
  apply w.2.rep_ne_zero
  apply Subtype.ext
  exact Bundle.includeE_injective _ _ (hn.trans (map_zero _).symm)

def basePoint (w : ZeroSet e f z p) := point w.1

def vector (h : J₀.card ≤ 2) (w : ZeroSet e f z p) := Bundle.packF ℂ (lift e f z p w h)

theorem eval_zero (w : ZeroSet e f z p) (i) :
    value (basePoint e f z p w) (vector e f z p h w)
      (form (((base e f).system J₀ x y z p h).L i)) = 0 :=
  System.kills _ _ _ (lift_spec e f z p h w).2 i

variable [Finite (ZeroSet e f z p)]

def second (h : J₀.card ≤ 2) : Seq k (14+2*(2-J₀.card)) :=
  ((base e f).system J₀ x y z p h).seq (basePoint e f z p) (vector e f z p h)

theorem separated (w v : ZeroSet e f z p) (hne : w ≠ v) :
    ¬ ∃ a b : ℂ, (∀ i, rep (point w.1) (.inl i) = a * (point v.1).q i) ∧
      (∀ i, rep (point w.1) (.inr i) = b * (point v.1).r i) := by
  rintro ⟨a,b,ha,hb⟩
  apply hne
  apply (finite e f z p).2
  apply Prod.ext
  · rw [← w.1.1.mk_rep,← v.1.1.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a,funext fun i => (ha i).symm⟩
  · rw [← w.1.2.mk_rep,← v.1.2.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨b,funext fun i => (hb i).symm⟩

theorem other_zero (w v : ZeroSet e f z p) (hne : w ≠ v) (d : ℕ)
    (y₀ : GMod.points (basePoint e f z p) d) (hy : ∀ l, l ≠ v → y₀ l = 0) :
    LocalizedModule.mkLinearMap (atPoint (rep (point w.1)))
      (GMod.points (basePoint e f z p) d) y₀ = 0 :=
  localized_zero (basePoint e f z p) d _ v (separated e f z p w v hne) y₀ hy

/-- Separation also holds at arbitrary nonzero multiples of both representatives. -/
theorem other_zero_scaled (w v : ZeroSet e f z p) (hne : w ≠ v) (d : ℕ)
    (a : V k → ℂ) (b c : ℂˣ)
    (hq : ∀ i, a (.inl i) = b.val * (point w.1).q i)
    (hr : ∀ i, a (.inr i) = c.val * (point w.1).r i)
    (y₀ : GMod.points (basePoint e f z p) d) (hy : ∀ l, l ≠ v → y₀ l = 0) :
    LocalizedModule.mkLinearMap (atPoint a) (GMod.points (basePoint e f z p) d) y₀ = 0 := by
  apply localized_zero (basePoint e f z p) d a v _ y₀ hy
  rintro ⟨l,n,hl,hn⟩
  apply separated e f z p w v hne
  refine ⟨b.val⁻¹*l,c.val⁻¹*n,fun i => ?_,fun i => ?_⟩
  · rw [mul_assoc,← show a (.inl i) = l * (point v.1).q i from hl i,hq,
      inv_mul_cancel_left₀ b.ne_zero]
    rfl
  · rw [mul_assoc,← show a (.inr i) = n * (point v.1).r i from hn i,hr,
      inv_mul_cancel_left₀ c.ne_zero]
    rfl

end Restricted
end Unlabeled.ResidualSystem
