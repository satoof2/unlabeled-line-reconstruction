module

public import Unlabeled.Boundary
public import Unlabeled.RelativeBound
public import Unlabeled.RelativeFiber
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.BoundaryDimension
open Bundle Boundary Module Matrix MvPolynomial Zariski
open scoped Classical

variable {F : Type*} [Field F]

abbrev Plane (q : Row F) := LinearMap.ker (dotProductBilin F F q)

theorem plane_dim {q : Row F} (hq : q ≠ 0) : finrank F (Plane q) = 2 := by
  let φ : Row F →ₗ[F] F := dotProductBilin F F q
  have hφ : φ ≠ 0 := fun h => hq (funext fun i => by
    simpa [φ] using LinearMap.congr_fun h (Pi.single i 1))
  have hd := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ),finrank_top,Module.finrank_self,
    show finrank F (Row F) = 3 from finrank_fin_fun F] at hd
  change finrank F (LinearMap.ker φ) = 2
  omega

def left (f : Eighteen F) : Row F →ₗ[F] Row F :=
  LinearMap.pi fun l => dotProductBilin F F (f l).1

def right (f : Eighteen F) : Row F →ₗ[F] Row F :=
  LinearMap.pi fun l => dotProductBilin F F (f l).2

def diff (q r : Row F) (f : Eighteen F) :
    (↥(Plane q) × ↥(Plane r)) →ₗ[F] Row F :=
  ((left f).domRestrict (Plane q)).coprod (-((right f).domRestrict (Plane r)))

theorem eval_eq (q r x y : Row F) (f : Eighteen F) :
    evaluate x y (tensor q r f) = (r ⬝ᵥ y) • left f x - (q ⬝ᵥ x) • right f y :=
  funext fun l => eval_tensor q r x y f l

def WideValues (q r : Row F) (f : Eighteen F) : Prop :=
  ∀ v : Row F, v ≠ 0 → ¬∀ x y, ∃ t : F, evaluate x y (tensor q r f) = t • v

variable {q r u v : Row F} {f : Eighteen F}

theorem translated (hu : q ⬝ᵥ u = 1) (hv : r ⬝ᵥ v = 1)
    (he : left f u = right f v) (x y : Row F) :
    evaluate x y (tensor q r f) ∈ LinearMap.range (diff q r f) := by
  have hx : x - (q ⬝ᵥ x) • u ∈ Plane q := by
    change q ⬝ᵥ _ = 0
    rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]
  have hy : y - (r ⬝ᵥ y) • v ∈ Plane r := by
    change r ⬝ᵥ _ = 0
    rw [dotProduct_sub,dotProduct_smul,hv,smul_eq_mul,mul_one,sub_self]
  refine ⟨((r ⬝ᵥ y) • (⟨_,hx⟩ : ↥(Plane q)),(q ⬝ᵥ x) • (⟨_,hy⟩ : ↥(Plane r))),?_⟩
  change left f ((r ⬝ᵥ y) • (x - (q ⬝ᵥ x) • u)) +
    -right f ((q ⬝ᵥ x) • (y - (r ⬝ᵥ y) • v)) = _
  simp only [eval_eq,map_smul,map_sub,he,smul_sub,smul_smul,mul_comm (r ⬝ᵥ y) (q ⬝ᵥ x)]
  abel

theorem zero_pair_dim (hu : q ⬝ᵥ u = 1) (hv : r ⬝ᵥ v = 1)
    (he : left f u = right f v) (hw : WideValues q r f) :
    finrank F (LinearMap.ker (diff q r f)) ≤ 2 := by
  have hq : q ≠ 0 := fun e => by simp [e] at hu
  have hr : r ≠ 0 := fun e => by simp [e] at hv
  have hd := (diff q r f).finrank_range_add_finrank_ker
  rw [Module.finrank_prod,plane_dim hq,plane_dim hr] at hd
  by_contra! h
  have hle : finrank F (LinearMap.range (diff q r f)) ≤ 1 := by omega
  obtain ⟨w,hw'⟩ := finrank_le_one_iff.mp hle
  by_cases hz : w.val = 0
  · apply hw (Pi.single 0 1) (by simp)
    intro x y
    obtain ⟨a,ha⟩ := hw' ⟨_,translated hu hv he x y⟩
    exact ⟨0,by simpa [hz] using (congrArg Subtype.val ha).symm⟩
  · apply hw w.val hz
    intro x y
    obtain ⟨a,ha⟩ := hw' ⟨_,translated hu hv he x y⟩
    exact ⟨a,(congrArg Subtype.val ha).symm⟩

theorem good_pair_dim (hq : q ≠ 0) (hr : r ≠ 0) (hs : Function.Surjective (diff q r f)) :
    finrank F (LinearMap.ker (diff q r f)) = 1 := by
  have hd := (diff q r f).finrank_range_add_finrank_ker
  rw [Module.finrank_prod,plane_dim hq,plane_dim hr,LinearMap.range_eq_top.mpr hs,
    finrank_top,show finrank F (Row F) = 3 from finrank_fin_fun F] at hd
  omega


section Bounds
variable {σ τ ι : Type*} [Finite σ] [Finite τ] [IsAlgClosed F]
  {S : Set (σ → F)}

theorem fiber_bound (hc : IsPolyConstructible S) (e : τ → σ) {a b : ℕ}
    (ha : zdim ((fun x : σ → F => x ∘ e) '' S) ≤ a)
    (hb : ∀ y : τ → F, zdim {x ∈ S | x ∘ e = y} ≤ b) : zdim S ≤ a+b := by
  have he : ratMap (fun j => (X (e j) : MvPolynomial σ F)) (fun _ => 1) =
      fun x => x ∘ e := by ext; simp [ratMap]
  refine le_trans (zdim_le_image_add_of_fiber_le (num := fun j => X (e j))
    (den := fun _ => 1) hc (by simp) (a := b) ?_) ?_
  · rw [he]; exact fun y _ => hb y
  · rw [he]; exact Nat.add_le_add_right ha _

omit [Finite σ] [IsAlgClosed F] in
theorem fix_constructible (e : τ → σ) (y : τ → F) :
    IsPolyConstructible {x : σ → F | x ∘ e = y} := by
  convert IsPolyConstructible.iInter
    (fun j => IsPolyConstructible.setOf_eq_zero (X (e j) - C (y j))) using 1
  ext x
  simp [funext_iff,sub_eq_zero]

/-- Separate blocks need not be independent. The induction fixes earlier
blocks, so every application of the fiber theorem has constructible source. -/
theorem blocks (J : Finset ι) (e : ι → τ → σ) (d : ι → ℕ)
    (hc : IsPolyConstructible S)
    (hd : ∀ i ∈ J, zdim ((fun x : σ → F => x ∘ e i) '' S) ≤ d i)
    (hi : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J, x ∘ e i = y ∘ e i) → x = y) :
    zdim S ≤ ∑ i ∈ J, d i := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    have hs : S.Subsingleton := fun x hx y hy => hi x hx y hy (by simp)
    rw [zdim_of_finite hs.finite]; exact Nat.zero_le _
  | @insert i J hij ih =>
    rw [Finset.sum_insert hij]
    refine fiber_bound hc (e i) (hd i (by simp)) fun z => ih
      (hc.inter (fix_constructible (e i) z)) ?_ ?_
    · intro j hj
      apply le_trans _ (hd j (Finset.mem_insert_of_mem hj))
      exact zdim_mono (Set.image_mono (fun _ hx => hx.1))
    · intro x hx y hy h
      apply hi x hx.1 y hy.1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hx.2.trans hy.2.symm
      · exact h j hj

end Bounds

abbrev PairVar := Bool × Fin 2

def pairRow (p : Bool → Fin 3) (t : PairVar → F) (b : Bool) : Row F :=
  homog (p b) (fun j => t (b,j))

/-- Simultaneous rational projection from an affine family of pairs.
Each of the two projective pivots has its own denominator. -/
theorem pair_bound {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (p : Bool → Fin 3) (a : Bool → Row F) (L : Bool → V →ₗ[F] Row F)
    {S : Set (PairVar → F)}
    (h : ∀ t ∈ S, ∃ w : V, ∀ b, ∃ c : F, c ≠ 0 ∧
      a b + L b w = c • pairRow p t b) :
    zdim S ≤ finrank F V := by
  let B := Module.finBasis F V
  let P (b : Bool) (i : Fin 3) : MvPolynomial (Fin (finrank F V)) F :=
    C (a b i) + ∑ j, X j * C (L b (B j) i)
  have ev (b i) (w : V) : eval (B.repr w) (P b i) = (a b + L b w) i := by
    have e := congrArg (fun v => L b v i) (B.sum_repr w)
    simp only [P,map_add,eval_C,map_sum,map_mul,eval_X,Pi.add_apply]
    congr 1
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  let num (j : PairVar) := P j.1 ((p j.1).succAbove j.2)
  let den (j : PairVar) := P j.1 (p j.1)
  let U := {x | ∀ j, eval x (den j) ≠ 0}
  refine (zdim_le_of_subset_image (num := num) (den := den) (S := U)
    (fun _ hx => hx) ?_).trans ((zdim_le_card _).trans (by simp))
  intro t ht
  obtain ⟨w,hw⟩ := h t ht
  refine ⟨B.repr w,?_,?_⟩
  · intro j
    obtain ⟨c,hc,he⟩ := hw j.1
    unfold den; rw [ev ,he]; simp [pairRow,hc]
  · ext j
    obtain ⟨c,hc,he⟩ := hw j.1
    unfold ratMap num den; rw [ev,ev ,he]; simp [pairRow,hc]


def norm (q x : Row F) := (q ⬝ᵥ x)⁻¹ • x

theorem norm_one {x : Row F} (h : q ⬝ᵥ x ≠ 0) : q ⬝ᵥ norm q x = 1 := by
  rw [norm,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ h]

theorem norm_eq {x y : Row F} (hx : q ⬝ᵥ x ≠ 0) (hy : r ⬝ᵥ y ≠ 0)
    (he : evaluate x y (tensor q r f) = 0) :
    left f (norm q x) = right f (norm r y) := by
  rw [eval_eq,sub_eq_zero] at he
  rw [norm,norm,map_smul,map_smul]
  calc
    _ = (q ⬝ᵥ x)⁻¹ • ((r ⬝ᵥ y)⁻¹ • ((r ⬝ᵥ y) • left f x)) := by rw [inv_smul_smul₀ hy]
    _ = _ := by rw [he,smul_comm (r ⬝ᵥ y)⁻¹,inv_smul_smul₀ hx]

variable (p : Bool → Fin 3)

def Interior (q r : Row F) (f : Eighteen F) (t : PairVar → F) : Prop :=
  q ⬝ᵥ pairRow p t false ≠ 0 ∧ r ⬝ᵥ pairRow p t true ≠ 0 ∧
    evaluate (pairRow p t false) (pairRow p t true) (tensor q r f) = 0

theorem interior_bound {S : Set (PairVar → F)} (h : ∀ t ∈ S, Interior p q r f t) :
    zdim S ≤ finrank F (LinearMap.ker (diff q r f)) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp [zdim_empty]
  obtain ⟨hx,hy,he⟩ := h t ht
  let a := norm q (pairRow p t false)
  let b := norm r (pairRow p t true)
  let K := LinearMap.ker (diff q r f)
  let L : ↥K →ₗ[F] Row F := (Plane q).subtype.comp ((LinearMap.fst F _ _).comp K.subtype)
  let R : ↥K →ₗ[F] Row F := (Plane r).subtype.comp ((LinearMap.snd F _ _).comp K.subtype)
  refine pair_bound (V := ↥K) p (fun j => if j then b else a) (fun j => if j then R else L) ?_
  intro s hs
  obtain ⟨hx',hy',he'⟩ := h s hs
  let x := norm q (pairRow p s false)
  let y := norm r (pairRow p s true)
  have hu : x - a ∈ Plane q := by
    change q ⬝ᵥ (x-a) = 0
    rw [dotProduct_sub,norm_one hx',norm_one hx,sub_self]
  have hv : y - b ∈ Plane r := by
    change r ⬝ᵥ (y-b) = 0
    rw [dotProduct_sub,norm_one hy',norm_one hy,sub_self]
  have hz : ((⟨_,hu⟩ : ↥(Plane q)),(⟨_,hv⟩ : ↥(Plane r))) ∈ K := by
    change left f (x-a) + -right f (y-b) = 0
    rw [map_sub,map_sub,norm_eq hx hy he,norm_eq hx' hy' he',add_neg_cancel]
  refine ⟨⟨_,hz⟩,?_⟩
  rintro (_|_)
  · exact ⟨_,inv_ne_zero hx',show a + (x-a) = x from add_sub_cancel _ _⟩
  · exact ⟨_,inv_ne_zero hy',show b + (y-b) = y from add_sub_cancel _ _⟩

theorem interior_le_two (hw : WideValues q r f) :
    zdim {t | Interior p q r f t} ≤ 2 := by
  rcases Set.eq_empty_or_nonempty {t | Interior p q r f t} with e|⟨t,hx,hy,he⟩
  · simp [e,zdim_empty]
  exact (interior_bound p (fun _ h => h)).trans
    (zero_pair_dim (norm_one hx) (norm_one hy) (norm_eq hx hy he) hw)

private theorem hgen {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hle : finrank F V ≤ 1) : ∃ v : V, ∀ w : V, ∃ c : F, c • v = w := finrank_le_one_iff.mp hle

theorem kernel_unique (hq : q ≠ 0) (A : Row F →ₗ[F] Row F)
    (ha : ∃ u, q ⬝ᵥ u = 0 ∧ A u ≠ 0)
    {x y : Row F} {i : Fin 3} (hx : q ⬝ᵥ x = 0) (hy : q ⬝ᵥ y = 0)
    (ax : A x = 0) (ay : A y = 0) (ix : x i = 1) (iy : y i = 1) : x = y := by
  let B := A.domRestrict (Plane q)
  obtain ⟨u,hu,ha⟩ := ha
  have hn : (LinearMap.range B) ≠ ⊥ := by
    intro e
    have hm : A u ∈ LinearMap.range B := ⟨⟨u,hu⟩,rfl⟩
    exact ha (by simpa [e] using hm)
  have hd := B.finrank_range_add_finrank_ker
  rw [plane_dim hq] at hd
  have hp := Submodule.one_le_finrank_iff.mpr hn
  have hle : finrank F (LinearMap.ker B) ≤ 1 := by omega
  obtain ⟨w,hw⟩ := hgen (V := ↥(LinearMap.ker B)) hle
  obtain ⟨a,ea⟩ := hw ⟨⟨x,hx⟩,ax⟩
  obtain ⟨b,eb⟩ := hw ⟨⟨y,hy⟩,ay⟩
  have ex : a • w.val.val = x := congrArg (fun t => t.val.val) ea
  have ey : b • w.val.val = y := congrArg (fun t => t.val.val) eb
  rw [← ex] at ix
  rw [← ey] at iy
  have hn : w.val.val i ≠ 0 := fun e => by simp [e] at ix
  have eq : a = b := mul_right_cancel₀ hn (ix.trans iy.symm)
  rw [← ex,← ey,eq]


variable [IsAlgClosed F]

theorem two_blocks {σ α β : Type*} [Finite σ] [Finite α] [Finite β]
    (i : α → σ) (j : β → σ) (cover : ∀ s, (∃ a, i a = s) ∨ ∃ b, j b = s)
    {S : Set (σ → F)} {a b : ℕ}
    (ha : zdim ((fun x : σ → F => x ∘ i) '' S) ≤ a)
    (hb : zdim ((fun x : σ → F => x ∘ j) '' S) ≤ b) : zdim S ≤ a+b := by
  let A := (fun x : σ → F => x ∘ i) '' S
  let B := (fun x : σ → F => x ∘ j) '' S
  have hc := ((IsPolyConstructible.of_zClosure A).preimage_comp i).inter
    ((IsPolyConstructible.of_zClosure B).preimage_comp j)
  have hsub : S ⊆ {x | x ∘ i ∈ zClosure A} ∩ {x | x ∘ j ∈ zClosure B} := by
    intro x hx
    exact ⟨subset_zClosure A ⟨x,hx,rfl⟩,subset_zClosure B ⟨x,hx,rfl⟩⟩
  refine (zdim_mono hsub).trans (fiber_bound hc i ?_ ?_)
  · apply le_trans _ ((zdim_zClosure A).le.trans ha)
    exact zdim_mono (by rintro _ ⟨x,hx,rfl⟩; exact hx.1)
  intro y
  refine (fiber_bound (hc.inter (fix_constructible i y)) j (a := b) (b := 0) ?_ ?_).trans
    (by simp)
  · apply le_trans _ ((zdim_zClosure B).le.trans hb)
    exact zdim_mono (by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2)
  intro z
  apply le_of_eq
  apply zdim_of_finite
  apply Set.Subsingleton.finite
  intro x hx w hw
  ext s
  rcases cover s with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrFun (hx.1.2.trans hw.1.2.symm) k
  · exact congrFun (hx.2.trans hw.2.symm) k

omit [IsAlgClosed F] in
theorem linear_bound [Infinite F] (i : Fin 3) (hq : q ≠ 0)
    {S : Set (Fin 2 → F)} (h : ∀ t ∈ S, q ⬝ᵥ homog i t = 0) : zdim S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [zdim_empty]
  let P : MvPolynomial (Fin 2) F := (C ∘ q) ⬝ᵥ homog i X
  have ev (t : Fin 2 → F) : eval t P = q ⬝ᵥ homog i t := by
    have e : eval t ∘ homog i X = homog i t := by
      rw [map_homog]; simp [Function.comp_def]
    have e' (j) := congrFun e j
    simp only [Function.comp_apply] at e'
    simp [P,dotProduct,e']
  have hp : P ∉ vanishingIdeal F (Set.univ : Set (Fin 2 → F)) := by
    intro hz
    have hz' (t : Fin 2 → F) : q ⬝ᵥ homog i t = 0 :=
      (ev t).symm.trans (mem_vanishingIdeal.mp hz t trivial)
    have base : homog i (0 : Fin 2 → F) = Pi.single i 1 := by
      apply funext; refine (Fin.forall_iff_succAbove i).mpr ?_
      simp
    have hi : q i = 0 := by simpa [base] using hz' 0
    apply hq
    apply funext; refine (Fin.forall_iff_succAbove i).mpr ⟨hi,?_⟩
    intro l
    have e : homog i (Pi.single l (1 : F)) = Pi.single i 1 + Pi.single (i.succAbove l) 1 := by
      apply funext; refine (Fin.forall_iff_succAbove i).mpr ?_
      simp [Pi.single_apply]
    simpa [e,dotProduct_add,hi] using hz' (Pi.single l 1)
  have hd := zdim_lt_of_relation isIrred_univ hne
    (Set.Subset.trans (Set.subset_univ _) (subset_zClosure _))
    (mem_vanishingIdeal.mpr fun t ht => (ev t).trans (h t ht)) hp
  simpa [zdim_univ] using hd


omit [IsAlgClosed F] in
theorem split_bound {σ : Type*} [Finite σ] {S : Set (σ → F)} (P : (σ → F) → Prop)
    {d : ℕ} (a : zdim {x ∈ S | P x} ≤ d) (b : zdim {x ∈ S | ¬P x} ≤ d) :
    zdim S ≤ d := by
  have e : S = {x ∈ S | P x} ∪ {x ∈ S | ¬P x} := by ext; simp; tauto
  rw [e,zdim_union]
  exact max_le a b

structure Nonexceptional (q r : Row F) (f : Eighteen F) : Prop where
  hq : q ≠ 0
  hr : r ≠ 0
  wide : WideValues q r f
  a : ∃ x, q ⬝ᵥ x = 0 ∧ left f x ≠ 0
  b : ∃ y, r ⬝ᵥ y = 0 ∧ right f y ≠ 0

omit [IsAlgClosed F] in
theorem of_regular {h : Input F} (hh : RegularInput h) (hq : q ≠ 0) (hr : r ≠ 0)
    (ht : tensor q r f ≠ 0) (hs : Satisfies h (tensor q r f)) : Nonexceptional q r f := by
  obtain ⟨hw,⟨x,hx,i,hi⟩,⟨y,hy,j,hj⟩⟩ := hh.nonexceptional hq hr ht hs
  exact ⟨hq,hr,hw,⟨x,hx,fun e => hi (congrFun e i)⟩,⟨y,hy,fun e => hj (congrFun e j)⟩⟩

def side (b : Bool) (i : Fin 2) : PairVar := (b,i)

omit [IsAlgClosed F] in
theorem side_bound {S : Set (PairVar → F)} (b : Bool)
    (h : ∀ t ∈ S, ∀ s ∈ S, pairRow p t b = pairRow p s b) :
    zdim ((fun t : PairVar → F => t ∘ side b) '' S) ≤ 0 := by
  apply le_of_eq
  apply zdim_of_finite
  apply Set.Subsingleton.finite
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
  ext i
  simpa [pairRow,side] using congrFun (h t ht s hs) ((p b).succAbove i)

theorem pair_split {S : Set (PairVar → F)} {a b : ℕ}
    (ha : zdim ((fun t : PairVar → F => t ∘ side false) '' S) ≤ a)
    (hb : zdim ((fun t : PairVar → F => t ∘ side true) '' S) ≤ b) : zdim S ≤ a+b :=
  two_blocks _ _ (by rintro ⟨(_|_),i⟩; exact Or.inl ⟨i,rfl⟩; exact Or.inr ⟨i,rfl⟩) ha hb

omit [IsAlgClosed F] in
theorem free_side (S : Set (Fin 2 → F)) : zdim S ≤ 2 :=
  (zdim_le_card _).trans (by simp)

theorem zero_pairs [Infinite F] (hn : Nonexceptional q r f)
    {S : Set (PairVar → F)}
    (hz : ∀ t ∈ S, evaluate (pairRow p t false) (pairRow p t true) (tensor q r f) = 0) :
    zdim S ≤ 2 := by
  refine split_bound (fun t => q ⬝ᵥ pairRow p t false = 0) ?_ ?_ <;>
    refine split_bound (fun t => r ⬝ᵥ pairRow p t true = 0) ?_ ?_
  · refine pair_split (a := 1) (b := 1) (linear_bound (p false) hn.hq ?_)
      (linear_bound (p true) hn.hr ?_)
    · rintro _ ⟨t,ht,rfl⟩; exact ht.1.2
    · rintro _ ⟨t,ht,rfl⟩; exact ht.2
  · refine pair_split (a := 0) (b := 2) (side_bound p false ?_) (free_side _)
    have h (t) (ht : t ∈ S) (hx : q ⬝ᵥ pairRow p t false = 0)
        (hy : r ⬝ᵥ pairRow p t true ≠ 0) : left f (pairRow p t false) = 0 := by
      simpa [eval_eq,hx,hy] using hz t ht
    intro t ht s hs
    exact kernel_unique hn.hq _ hn.a ht.1.2 hs.1.2 (h t ht.1.1 ht.1.2 ht.2)
      (h s hs.1.1 hs.1.2 hs.2) (homog_same (p false) _) (homog_same _ _)
  · refine pair_split (a := 2) (b := 0) (free_side _) (side_bound p true ?_)
    have h (t) (ht : t ∈ S) (hx : q ⬝ᵥ pairRow p t false ≠ 0)
        (hy : r ⬝ᵥ pairRow p t true = 0) : right f (pairRow p t true) = 0 := by
      simpa [eval_eq,hx,hy] using hz t ht
    intro t ht s hs
    exact kernel_unique hn.hr _ hn.b ht.2 hs.2 (h t ht.1.1 ht.1.2 ht.2)
      (h s hs.1.1 hs.1.2 hs.2) (homog_same (p true) _) (homog_same _ _)
  · apply le_trans _ (interior_le_two p hn.wide)
    exact zdim_mono (fun t ht => ⟨ht.1.2,ht.2,hz t ht.1.1⟩)


abbrev TrackVar := PairVar ⊕ Fin 2

def pair (t : TrackVar → F) := t ∘ Sum.inl
def third (k : Fin 3) (t : TrackVar → F) := homog k (t ∘ Sum.inr)
def valAt (T : Ambient F) (t : PairVar → F) :=
  evaluate (pairRow p t false) (pairRow p t true) T

def Inc (k : Fin 3) (T : Ambient F) (t : TrackVar → F) : Prop :=
  ∃ a : F, valAt p T (pair t) = a • third k t

omit [IsAlgClosed F] in
theorem graph_bound (k : Fin 3) (T : Ambient F) {S : Set (TrackVar → F)}
    (h : ∀ t ∈ S, Inc p k T t) (hn : ∀ t ∈ S, valAt p T (pair t) ≠ 0) :
    zdim S ≤ zdim (pair '' S) := by
  let Q (b : Bool) := homog (p b) (fun j => (X (b,j) : MvPolynomial PairVar F))
  let P := evaluate (Q false) (Q true) (fun l i j => C (T l i j))
  have ev (x : PairVar → F) (l) : eval x (P l) = valAt p T x l := by
    have e (b) : eval x ∘ Q b = pairRow p x b := by
      unfold Q pairRow
      rw [map_homog]
      simp [Function.comp_def]
    have e' (b i) : eval x (Q b i) = pairRow p x b i := congrFun (e b) i
    simp [P,valAt,evaluate,dotProduct,e']
  have nz (t) (ht : t ∈ S) : valAt p T (pair t) k ≠ 0 := by
    obtain ⟨a,ha⟩ := h t ht
    have hx := hn t ht
    rw [ha] at hx ⊢
    simpa [third] using (show a ≠ 0 by rintro rfl; simp at hx)
  let num : TrackVar → MvPolynomial PairVar F := Sum.elim X (fun i => P (k.succAbove i))
  let den : TrackVar → MvPolynomial PairVar F := Sum.elim (fun _ => 1) (fun _ => P k)
  refine zdim_le_of_subset_image (num := num) (den := den) ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩ (i|i)
    · simp [den]
    · simpa [den,ev] using nz t ht
  · intro t ht
    refine ⟨pair t,⟨t,ht,rfl⟩,?_⟩
    ext (i|i)
    · simp [ratMap,num,den,pair]
    · obtain ⟨a,ha⟩ := h t ht
      have hne := nz t ht
      simp [ha,third] at hne
      simp [ratMap,num,den,ev,ha,third,hne]

theorem track_bound [Infinite F] (k : Fin 3) (hn : Nonexceptional q r f)
    {S : Set (TrackVar → F)} (h : ∀ t ∈ S, Inc p k (tensor q r f) t) : zdim S ≤ 4 := by
  refine split_bound (fun t => valAt p (tensor q r f) (pair t) = 0) ?_ ?_
  · refine two_blocks Sum.inl Sum.inr (by rintro (i|i) <;> simp) (a := 2) (b := 2)
      (zero_pairs p hn ?_) (free_side _)
    rintro _ ⟨t,ht,rfl⟩
    exact ht.2
  · exact (graph_bound p k _ (S := {t ∈ S | ¬ valAt p (tensor q r f) (pair t) = 0}) (fun t ht => h t ht.1) (fun _ ht => ht.2)).trans
      ((zdim_le_card _).trans (by simp [PairVar]))


/-- A normal of each image plane and the corresponding offset. -/
structure Good (q r : Row F) (f : Eighteen F) (n m : Row F) (a b : F) : Prop where
  injA : ∀ x, q ⬝ᵥ x = 0 → left f x = 0 → x = 0
  injD : ∀ y, r ⬝ᵥ y = 0 → right f y = 0 → y = 0
  span : Function.Surjective (diff q r f)
  first : ∀ x, n ⬝ᵥ left f x = a * (q ⬝ᵥ x)
  second : ∀ y, m ⬝ᵥ right f y = b * (r ⬝ᵥ y)
  offA : ∃ x, q ⬝ᵥ x = 0 ∧ m ⬝ᵥ left f x ≠ 0
  offD : ∃ y, r ⬝ᵥ y = 0 ∧ n ⬝ᵥ right f y ≠ 0

variable {n m : Row F} {a b : F}

def avoidForm (A : Row F →ₗ[F] Row F) (n q : Row F) (a : F) : Row F →ₗ[F] F :=
  (dotProductBilin F F n).comp A - a • dotProductBilin F F q

def RegularRow (q r : Row F) (f : Eighteen F) (n m : Row F) (a b : F)
    (x y z : Row F) : Prop :=
  (q ⬝ᵥ x ≠ 0 ∧ r ⬝ᵥ y ≠ 0 ∧ evaluate x y (tensor q r f) ≠ 0 ∧
    avoidForm (left f) m q b x ≠ 0 ∧ avoidForm (right f) n r a y ≠ 0) ∨
  (q ⬝ᵥ x = 0 ∧ r ⬝ᵥ y = 0 ∧ det3 (left f x) (right f y) z ≠ 0)

omit [IsAlgClosed F] in
theorem RegularRow.transverse {x y z : Row F} (h : RegularRow q r f n m a b x y z) :
    Transverse q r x y z f := h.imp (fun t => t.2.2.1) id

omit [IsAlgClosed F] in
theorem RegularRow.avoid {x y z : Row F} (hg : Good q r f n m a b)
    (h : RegularRow q r f n m a b x y z) (hx : q ⬝ᵥ x ≠ 0) :
    (¬ ∃ v, right f v = left f x ∧ r ⬝ᵥ v = q ⬝ᵥ x) ∧
    (¬ ∃ u, left f u = right f y ∧ q ⬝ᵥ u = r ⬝ᵥ y) := by
  rcases h with h|h
  · constructor
    · rintro ⟨v,hv,he⟩
      apply h.2.2.2.1
      change m ⬝ᵥ left f x - b * (q ⬝ᵥ x) = 0
      rw [← hv,hg.second,he,sub_self]
    · rintro ⟨u,hu,he⟩
      apply h.2.2.2.2
      change n ⬝ᵥ right f y - a * (r ⬝ᵥ y) = 0
      rw [← hu,hg.first,he,sub_self]
  · exact (hx h.1).elim

omit [IsAlgClosed F] in
theorem cross_ne {x y : Row F} (hx : x ≠ 0) (hu : n ⬝ᵥ x = 0) (hv : n ⬝ᵥ y ≠ 0) :
    x ⨯₃ y ≠ 0 := by
  intro e
  apply hx
  funext i
  have he := cross_dot_cross (Pi.single i 1) n x y
  simpa [e,hu,hv,eq_comm] using he

omit [IsAlgClosed F] in
theorem graph_bad_form (hg : Good q r f n m a b) :
    rowOf (avoidForm (left f) m q b) ≠ 0 ∧ rowOf (avoidForm (right f) n r a) ≠ 0 := by
  constructor
  · obtain ⟨w,hw,he⟩ := hg.offA
    intro e
    have h := row_apply (avoidForm (left f) m q b) w
    rw [e,zero_dotProduct] at h
    change 0 = m ⬝ᵥ left f w - b * (q ⬝ᵥ w) at h
    exact he (by simpa [hw] using h.symm)
  · obtain ⟨w,hw,he⟩ := hg.offD
    intro e
    have h := row_apply (avoidForm (right f) n r a) w
    rw [e,zero_dotProduct] at h
    change 0 = n ⬝ᵥ right f w - a * (r ⬝ᵥ w) at h
    exact he (by simpa [hw] using h.symm)

theorem graph_bad_pairs [Infinite F] (hn : Nonexceptional q r f) (hg : Good q r f n m a b)
    {S : Set (PairVar → F)}
    (h : ∀ t ∈ S, ¬ (q ⬝ᵥ pairRow p t false ≠ 0 ∧ r ⬝ᵥ pairRow p t true ≠ 0 ∧
      avoidForm (left f) m q b (pairRow p t false) ≠ 0 ∧
      avoidForm (right f) n r a (pairRow p t true) ≠ 0)) : zdim S ≤ 3 := by
  have hu := graph_bad_form hg
  refine split_bound (fun t => q ⬝ᵥ pairRow p t false = 0) ?_ ?_
  · refine pair_split (linear_bound (p false) hn.hq ?_) (free_side _)
    rintro _ ⟨_,ht,rfl⟩; exact ht.2
  refine split_bound (fun t => r ⬝ᵥ pairRow p t true = 0) ?_ ?_
  · refine pair_split (free_side _) (linear_bound (p true) hn.hr ?_)
    rintro _ ⟨_,ht,rfl⟩; exact ht.2
  refine split_bound (fun t => avoidForm (left f) m q b (pairRow p t false) = 0) ?_ ?_
  · refine pair_split (linear_bound (p false) hu.1 ?_) (free_side _)
    rintro _ ⟨t,ht,rfl⟩
    rw [Bundle.row_apply]; exact ht.2
  · refine pair_split (free_side _) (linear_bound (p true) hu.2 ?_)
    rintro _ ⟨t,ht,rfl⟩
    rw [Bundle.row_apply]
    by_contra he
    exact h t ht.1.1.1 ⟨ht.1.1.2,ht.1.2,ht.2,he⟩


def cr (f : Eighteen F) (t : PairVar → F) :=
  left f (pairRow p t false) ⨯₃ right f (pairRow p t true)

omit [IsAlgClosed F] in
theorem cr_det (f : Eighteen F) (t : PairVar → F) (z : Row F) :
    cr p f t ⬝ᵥ z = det3 (left f (pairRow p t false)) (right f (pairRow p t true)) z := by
  rw [cr,dotProduct_comm,triple_product_permutation,triple_product_eq_det]
  rfl

omit [IsAlgClosed F] in
theorem cr_poly (f : Eighteen F) :
    ∃ P : Fin 3 → MvPolynomial TrackVar F, ∀ t i, eval t (P i) = cr p f (pair t) i := by
  let Q (b : Bool) := homog (p b) (fun j => (X (.inl (b,j)) : MvPolynomial TrackVar F))
  let A (l : Fin 3) := (C ∘ (f l).1) ⬝ᵥ Q false
  let D (l : Fin 3) := (C ∘ (f l).2) ⬝ᵥ Q true
  refine ⟨A ⨯₃ D,?_⟩
  intro t i
  have e (b) : eval t ∘ Q b = pairRow p (pair t) b := by
    unfold Q pairRow
    rw [map_homog]
    simp [Function.comp_def,pair]
  have e' (b j) : eval t (Q b j) = pairRow p (pair t) b j := congrFun (e b) j
  have ea (j) : eval t (A j) = left f (pairRow p (pair t) false) j := by
    change _ = (f j).1 ⬝ᵥ _
    simp [A,dotProduct,e']
  have ed (j) : eval t (D j) = right f (pairRow p (pair t) true) j := by
    change _ = (f j).2 ⬝ᵥ _
    simp [D,dotProduct,e']
  fin_cases i <;> simp [cr,cross_apply,ea,ed]

theorem independent_bound [Infinite F] (k : Fin 3) (f : Eighteen F)
    {S : Set (TrackVar → F)} (hd : zdim (pair '' S) ≤ 2)
    (h : ∀ t ∈ S, cr p f (pair t) ≠ 0 ∧ cr p f (pair t) ⬝ᵥ third k t = 0) :
    zdim S ≤ 3 := by
  obtain ⟨P,hP⟩ := cr_poly p f
  let Z := homog k (fun i => (X (.inr i) : MvPolynomial TrackVar F))
  have ev (t : TrackVar → F) : eval t (P ⬝ᵥ Z) = cr p f (pair t) ⬝ᵥ third k t := by
    have e : eval t ∘ Z = third k t := by
      unfold Z third
      rw [map_homog]
      simp [Function.comp_def]
    have e' (i) : eval t (Z i) = third k t i := congrFun e i
    simp [dotProduct,hP,e']
  have hc : IsPolyConstructible {t | cr p f (pair t) ≠ 0} := by
    convert (IsPolyConstructible.iInter (fun i =>
      IsPolyConstructible.setOf_eq_zero (P i))).compl using 1
    ext t; simp [hP,funext_iff]
  have he : IsPolyConstructible {t | cr p f (pair t) ⬝ᵥ third k t = 0} := by
    simpa only [ev] using IsPolyConstructible.setOf_eq_zero (P ⬝ᵥ Z)
  have ht := ((IsPolyConstructible.of_zClosure (pair '' S)).preimage_comp
    (Sum.inl : PairVar → TrackVar)).inter (hc.inter he)
  refine le_trans (zdim_mono ?_) (fiber_bound ht Sum.inl (a := 2) (b := 1) ?_ ?_)
  · exact fun t h' => ⟨subset_zClosure _ ⟨t,h',rfl⟩,h t h'⟩
  · apply le_trans _ ((zdim_zClosure _).le.trans hd)
    exact zdim_mono (by rintro _ ⟨t,h',rfl⟩; exact h'.1)
  intro y
  by_cases hy : cr p f y = 0
  · apply le_trans (b := 0) _ (by decide)
    apply le_of_eq
    apply zdim_of_finite
    apply Set.finite_empty.subset
    intro t ht
    exact (ht.1.2.1 (by rw [show pair t = y from ht.2,hy])).elim
  refine two_blocks Sum.inl Sum.inr (by rintro (i|i) <;> simp) (a := 0) (b := 1)
    ?_ (linear_bound k hy ?_)
  · apply le_of_eq
    apply zdim_of_finite
    apply (Set.finite_singleton y).subset
    rintro _ ⟨t,ht,rfl⟩
    exact ht.2
  · rintro _ ⟨t,ht,rfl⟩
    rw [← ht.2]
    exact ht.1.2.2


omit [IsAlgClosed F] in
theorem pairRow_ne (t : PairVar → F) (j : Bool) : pairRow p t j ≠ 0 :=
  fun e => one_ne_zero ((homog_same (p j) _).symm.trans (congrFun e (p j)))

theorem base_bad [Infinite F] (k : Fin 3) (hn : Nonexceptional q r f)
    (hg : Good q r f n m a b) {S : Set (TrackVar → F)}
    (h : ∀ t ∈ S, q ⬝ᵥ pairRow p (pair t) false = 0 ∧
      r ⬝ᵥ pairRow p (pair t) true = 0 ∧ cr p f (pair t) ⬝ᵥ third k t = 0) :
    zdim S ≤ 3 := by
  refine split_bound (fun t => n ⬝ᵥ right f (pairRow p (pair t) true) = 0) ?_ ?_
  · refine two_blocks Sum.inl Sum.inr (by rintro (i|i) <;> simp) (a := 1) (b := 2)
      (pair_split (a := 1) (b := 0) (linear_bound (p false) hn.hq ?_) (side_bound p true ?_))
      (free_side _)
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact (h t ht.1).1
    · rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
      let A := (LinearMap.single F (fun _ : Fin 3 => F) 0).comp
        ((dotProductBilin F F n).comp (right f))
      have ha : ∃ y, r ⬝ᵥ y = 0 ∧ A y ≠ 0 := by
        obtain ⟨y,hy,hne⟩ := hg.offD
        exact ⟨y,hy,fun e => hne (by simpa [A] using congrFun e 0)⟩
      refine kernel_unique hn.hr A ha (h t ht.1).2.1 (h s hs.1).2.1 ?_ ?_
        (homog_same (p true) _) (homog_same _ _)
      · change (Pi.single (0 : Fin 3) (n ⬝ᵥ right f (pairRow p (pair t) true)) : Row F) = 0
        rw [ht.2]; simp
      · change (Pi.single (0 : Fin 3) (n ⬝ᵥ right f (pairRow p (pair s) true)) : Row F) = 0
        rw [hs.2]; simp
  · refine independent_bound p k f (pair_split (a := 1) (b := 1)
      (linear_bound (p false) hn.hq ?_) (linear_bound (p true) hn.hr ?_)) ?_
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩; exact (h t ht.1).1
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩; exact (h t ht.1).2.1
    · intro t ht
      have hx := (h t ht.1).1
      exact ⟨cross_ne (fun e => pairRow_ne p _ _ (hg.injA _ hx e))
        ((hg.first _).trans (by rw [hx,mul_zero])) ht.2,(h t ht.1).2.2⟩

theorem bad_track_bound [Infinite F] (k : Fin 3) (hn : Nonexceptional q r f)
    (hg : Good q r f n m a b) {S : Set (TrackVar → F)}
    (h : ∀ t ∈ S, Inc p k (tensor q r f) t)
    (bad : ∀ t ∈ S, ¬ RegularRow q r f n m a b
      (pairRow p (pair t) false) (pairRow p (pair t) true) (third k t)) :
    zdim S ≤ 3 := by
  refine split_bound (fun t => valAt p (tensor q r f) (pair t) = 0) ?_ ?_
  · refine split_bound (fun t => q ⬝ᵥ pairRow p (pair t) false = 0) ?_ ?_
    · apply base_bad p k hn hg
      intro t ht
      have hx := ht.2
      have he := ht.1.2
      rw [valAt,eval_eq,hx,zero_smul,sub_zero] at he
      have hy := (smul_eq_zero.mp he).resolve_right
        (fun e => pairRow_ne p _ _ (hg.injA _ hx e))
      refine ⟨hx,hy,?_⟩
      rw [cr_det]
      exact by_contra fun e => bad t ht.1.1 (Or.inr ⟨hx,hy,e⟩)
    · refine two_blocks Sum.inl Sum.inr (by rintro (i|i) <;> simp) (a := 1) (b := 2)
        ((interior_bound p (q := q) (r := r) (f := f) ?_).trans
          (good_pair_dim hn.hq hn.hr hg.span).le) (free_side _)
      rintro _ ⟨t,ht,rfl⟩
      refine ⟨ht.2,?_,ht.1.2⟩
      intro hy
      change r ⬝ᵥ pairRow p (pair t) true = 0 at hy
      have he := ht.1.2
      rw [valAt,eval_eq,hy,zero_smul,zero_sub,neg_eq_zero] at he
      exact pairRow_ne p _ _ (hg.injD _ hy ((smul_eq_zero.mp he).resolve_left ht.2))
  · apply le_trans (graph_bound p k (tensor q r f) (S := {t ∈ S | ¬ valAt p (tensor q r f) (pair t) = 0}) (fun t ht => h t ht.1) (fun _ ht => ht.2))
    apply graph_bad_pairs p hn hg
    rintro _ ⟨t,ht,rfl⟩ ⟨hx,hy,ha,hb⟩
    exact bad t ht.1 (Or.inl ⟨hx,hy,ht.2,ha,hb⟩)


abbrev Joint := ChartVars ⊕ NineVars
def slot (i : Fin 9) : TrackVar → NineVars
  | .inl (false,j) => (0,i,j)
  | .inl (true,j) => (1,i,j)
  | .inr j => (2,i,j)
def block (i : Fin 9) (t : TrackVar) : Joint := .inr (slot i t)
def par (x : Joint → F) := x ∘ Sum.inl
def data (x : Joint → F) := x ∘ Sum.inr

theorem image_bound {S : Set (Joint → F)} (hc : IsPolyConstructible S)
    {d : ℕ} (hd : zdim (par '' S) ≤ d) (w : Fin 9 → ℕ)
    (hw : ∀ y ∈ par '' S, ∀ i, zdim ((fun x : Joint → F => x ∘ block i) ''
      {x ∈ S | par x = y}) ≤ w i) : zdim (data '' S) ≤ d + ∑ i, w i := by
  have he : data (F := F) = polyMap (fun j => X (Sum.inr j)) := by
    ext; simp [polyMap,data]
  rw [he]
  apply le_trans (zdim_image_polyMap_le _ _)
  refine fiber_bound hc Sum.inl hd fun y => ?_
  by_cases hy : y ∈ par '' S
  · refine blocks Finset.univ block w (hc.inter (fix_constructible Sum.inl y))
      (fun i _ => hw y hy i) ?_
    intro x hx z hz eq
    funext j
    rcases j with j|⟨j,i,k⟩
    · exact congrFun (hx.2.trans hz.2.symm) j
    · have h := eq i (Finset.mem_univ _)
      fin_cases j
      · exact congrFun h (.inl (false,k))
      · exact congrFun h (.inl (true,k))
      · exact congrFun h (.inr k)
  · have he' : {x ∈ S | x ∘ Sum.inl = y} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx⟩
    simp [he',zdim_empty]

def sectionF {R : Type*} [CommRing R] (c : Pivot) (x : ChartVars → R) : Eighteen R :=
  fun l => liftFive c.2.1 (flat R (fiberRow c x) l)

variable (c : Pivot)

def Allowed (x : Joint → F) : Prop :=
  Nonexceptional (leftRow c (par x)) (rightRow c (par x)) (sectionF c (par x)) ∧
    ∀ i, Inc (fun _ => 0) 0 (raw c (par x)) (x ∘ block i)

def AllGood (y : ChartVars → F) (n m : Row F) (a b : F) :=
  Good (leftRow c y) (rightRow c y) (sectionF c y) n m a b

def Nice (y : ChartVars → F) (n m : Row F) (a b : F) (t : TrackVar → F) :=
  RegularRow (leftRow c y) (rightRow c y) (sectionF c y) n m a b
    (pairRow (fun _ => 0) (pair t) false) (pairRow (fun _ => 0) (pair t) true) (third 0 t)

theorem dim53 [Infinite F] {S : Set (Joint → F)} (hc : IsPolyConstructible S)
    (h : ∀ x ∈ S, Allowed c x)
    (alt : zdim (par '' S) ≤ 17 ∨ ∃ j, ∀ y ∈ par '' S, ∃ n m a b, AllGood c y n m a b ∧
      ∀ x ∈ S, par x = y → ¬ Nice c y n m a b (x ∘ block j)) :
    zdim (data '' S) ≤ 53 := by
  have localBound (y) (hy : y ∈ par '' S) (i) :
      Nonexceptional (leftRow c y) (rightRow c y) (sectionF c y) ∧
      ∀ t ∈ (fun x : Joint → F => x ∘ block i) '' {x ∈ S | par x = y},
        Inc (fun _ => 0) 0 (tensor (leftRow c y) (rightRow c y) (sectionF c y)) t := by
    constructor
    · obtain ⟨x,hx,rfl⟩ := hy; exact (h x hx).1
    · rintro _ ⟨x,⟨hx,rfl⟩,rfl⟩; exact (h x hx).2 i
  rcases alt with hd|⟨j,hh⟩
  · refine le_trans (image_bound hc hd (fun _ => 4) ?_) (by simp)
    intro y hy i
    exact track_bound _ _ (localBound y hy i).1 (localBound y hy i).2
  · have hd : zdim (par '' S) ≤ 18 := (zdim_le_card _).trans (by simp [ChartVars])
    let w (i : Fin 9) := if i = j then 3 else 4
    have ew : ∑ i, w i = 35 := by
      have e : ∑ i, (w i + if i = j then 1 else 0) = ∑ _i : Fin 9, (4 : ℕ) :=
        Finset.sum_congr rfl fun i _ => by unfold w; split <;> rfl
      simp [Finset.sum_add_distrib] at e
      omega
    refine le_trans (image_bound hc hd w ?_) (by rw [ew])
    intro y hy i
    obtain ⟨hn,ht⟩ := localBound y hy i
    unfold w
    split
    · subst i
      obtain ⟨n,m,a,b,hg,hb⟩ := hh y hy
      refine bad_track_bound _ _ hn hg ht ?_
      rintro _ ⟨x,⟨hx,he⟩,rfl⟩
      exact hb x hx he
    · exact track_bound _ _ hn ht


section Normals
omit [IsAlgClosed F]
variable {R : Type*} [CommRing R]

def unit (R : Type*) [CommRing R] (i : Fin 3) : Row R := Pi.single i 1

def dir (q : Row R) (i : Fin 3) (j : Fin 2) : Row R :=
  unit R (i.succAbove j) - q (i.succAbove j) • unit R i

theorem dir_mem {i : Fin 3} (hi : q i = 1) (j) : dir q i j ∈ Plane q := by
  change q ⬝ᵥ dir q i j = 0
  simp [dir,unit,dotProduct_sub,dotProduct_smul,hi]

def normal (q : Row R) (i : Fin 3) (A : Row R →ₗ[R] Row R) :=
  A (dir q i 0) ⨯₃ A (dir q i 1)

theorem range_dim {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : V →ₗ[F] Row F) {x y : V} (hne : A x ⨯₃ A y ≠ 0) :
    2 ≤ finrank F (LinearMap.range A) := by
  by_contra! h
  obtain ⟨w,hw⟩ := hgen (F := F) (V := ↥(LinearMap.range A)) (by omega)
  obtain ⟨a,ha⟩ := hw ⟨A x,x,rfl⟩
  obtain ⟨b,hb⟩ := hw ⟨A y,y,rfl⟩
  have ex : a • w.val = A x := congrArg Subtype.val ha
  have ey : b • w.val = A y := congrArg Subtype.val hb
  apply hne
  rw [← ex,← ey]
  simp

theorem normal_spec {i : Fin 3} (hi : q i = 1) (A : Row F →ₗ[F] Row F)
    (hn : normal q i A ≠ 0) :
    (∀ x, q ⬝ᵥ x = 0 → A x = 0 → x = 0) ∧
    (∀ x, normal q i A ⬝ᵥ A x = (normal q i A ⬝ᵥ A (unit F i)) * (q ⬝ᵥ x)) ∧
    LinearMap.range (A.domRestrict (Plane q)) = Plane (normal q i A) := by
  have hq : q ≠ 0 := fun h => by simp [h] at hi
  let B := A.domRestrict (Plane q)
  have hd := B.finrank_range_add_finrank_ker
  rw [plane_dim hq] at hd
  have hl := range_dim B (x := ⟨_,dir_mem hi 0⟩) (y := ⟨_,dir_mem hi 1⟩) hn
  have e (x) : normal q i A ⬝ᵥ A x = (normal q i A ⬝ᵥ A (unit F i)) * (q ⬝ᵥ x) := by
    let L := avoidForm A (normal q i A) q (normal q i A ⬝ᵥ A (unit F i))
    have hz : rowOf L = 0 := by
      apply funext
      refine (Fin.forall_iff_succAbove i).mpr ⟨?_,?_⟩
      · change normal q i A ⬝ᵥ A (unit F i) - _ * (q ⬝ᵥ unit F i) = 0
        simp [unit,hi]
      intro j
      have hj : normal q i A ⬝ᵥ A (dir q i j) = 0 := by
        rw [dotProduct_comm]
        fin_cases j
        · exact dot_self_cross _ _
        · exact dot_cross_self _ _
      change normal q i A ⬝ᵥ A (unit F (i.succAbove j)) -
        (normal q i A ⬝ᵥ A (unit F i)) * (q ⬝ᵥ unit F (i.succAbove j)) = 0
      simpa [dir,unit,dotProduct_sub,dotProduct_smul,mul_comm] using hj
    apply sub_eq_zero.mp
    change L x = 0
    rw [← Bundle.row_apply,hz,zero_dotProduct]
  refine ⟨?_,e,?_⟩
  · intro x hx ha
    have hk : LinearMap.ker B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hm : (⟨x,hx⟩ : ↥(Plane q)) ∈ LinearMap.ker B := ha
    rw [hk,Submodule.mem_bot] at hm
    exact congrArg Subtype.val hm
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      change normal q i A ⬝ᵥ A x.val = 0
      rw [e,show q ⬝ᵥ x.val = 0 from x.property,mul_zero]
    · rw [plane_dim hn]
      change finrank F (LinearMap.range B) = 2
      omega

theorem good_of_normals {i j : Fin 3} (hi : q i = 1) (hj : r j = 1)
    (ha : normal q i (left f) ⬝ᵥ right f (dir r j 0) ≠ 0)
    (hb : normal r j (right f) ⬝ᵥ left f (dir q i 1) ≠ 0) :
    Good q r f (normal q i (left f)) (normal r j (right f))
      (normal q i (left f) ⬝ᵥ left f (unit F i))
      (normal r j (right f) ⬝ᵥ right f (unit F j)) := by
  obtain ⟨hx,he,hr⟩ := normal_spec hi (left f) (fun e => by rw [e,zero_dotProduct] at ha; contradiction)
  obtain ⟨hy,hg,_⟩ := normal_spec hj (right f) (fun e => by rw [e,zero_dotProduct] at hb; contradiction)
  refine ⟨hx,hy,?_,he,hg,⟨_,dir_mem hi 1,hb⟩,⟨_,dir_mem hj 0,ha⟩⟩
  intro z
  let t := (normal q i (left f) ⬝ᵥ z) / (normal q i (left f) ⬝ᵥ right f (dir r j 0))
  have hz : z - t • right f (dir r j 0) ∈ LinearMap.range ((left f).domRestrict (Plane q)) := by
    rw [hr]
    change normal q i (left f) ⬝ᵥ _ = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show t * _ = _ from div_mul_cancel₀ _ ha,sub_self]
  obtain ⟨x,hx⟩ := hz
  refine ⟨(x,(-t) • (⟨_,dir_mem hj 0⟩ : ↥(Plane r))),?_⟩
  change (left f).domRestrict (Plane q) x + -right f ((-t) • dir r j 0) = z
  rw [hx,map_smul,neg_smul,neg_neg,sub_add_cancel]

end Normals

section Polynomials
omit [IsAlgClosed F]
variable {σ : Type*}

def Pol (g : (σ → F) → F) := ∃ P : MvPolynomial σ F, ∀ x, eval x P = g x

namespace Pol
variable {g h : (σ → F) → F}

theorem var (i : σ) : Pol (fun x : σ → F => x i) := ⟨X i,by simp⟩
theorem const (a : F) : Pol (fun _ : σ → F => a) := ⟨C a,by simp⟩
theorem sub (u : Pol g) (v : Pol h) : Pol (fun x => g x - h x) := by
  obtain ⟨P,hP⟩ := u; obtain ⟨Q,hQ⟩ := v
  exact ⟨P-Q,by simp [hP,hQ]⟩
theorem mul (u : Pol g) (v : Pol h) : Pol (fun x => g x * h x) := by
  obtain ⟨P,hP⟩ := u; obtain ⟨Q,hQ⟩ := v
  exact ⟨P*Q,by simp [hP,hQ]⟩
theorem dot {A B : (σ → F) → Row F} (u : ∀ i, Pol (fun x => A x i))
    (v : ∀ i, Pol (fun x => B x i)) : Pol (fun x => A x ⬝ᵥ B x) := by
  choose P hP using u
  choose Q hQ using v
  exact ⟨P ⬝ᵥ Q,by simp [dotProduct,hP,hQ]⟩

theorem cross {A B : (σ → F) → Row F} (u : ∀ i, Pol (fun x => A x i))
    (v : ∀ i, Pol (fun x => B x i)) (j) : Pol (fun x => (A x ⨯₃ B x) j) := by
  choose P hP using u
  choose Q hQ using v
  exact ⟨(P ⨯₃ Q) j,by fin_cases j <;> simp [cross_apply,hP,hQ]⟩

theorem hom {d : ℕ} (i : Fin (d+1)) (e : Fin d → σ) (j) :
    Pol (fun x : σ → F => homog i (x ∘ e) j) := by
  refine ⟨homog i (X ∘ e) j,fun x => ?_⟩
  simpa [Function.comp_def] using congrFun (map_homog (eval x) i (X ∘ e)) j

theorem zero (u : Pol g) : IsPolyConstructible {x | g x = 0} := by
  obtain ⟨P,hP⟩ := u
  simpa only [hP] using IsPolyConstructible.setOf_eq_zero P

theorem nz (u : Pol g) : IsPolyConstructible {x | g x ≠ 0} := u.zero.compl

theorem vec {A : (σ → F) → Row F} (u : ∀ i, Pol (fun x => A x i)) :
    IsPolyConstructible {x | A x = 0} := by
  convert IsPolyConstructible.iInter (fun i => (u i).zero) using 1
  ext; simp [funext_iff]

end Pol

def firstN (y : ChartVars → F) := normal (leftRow c y) c.1 (left (sectionF c y))
def secondN (y : ChartVars → F) := normal (rightRow c y) c.2.1 (right (sectionF c y))
def firstA (y : ChartVars → F) := firstN c y ⬝ᵥ left (sectionF c y) (unit F c.1)
def secondA (y : ChartVars → F) := secondN c y ⬝ᵥ right (sectionF c y) (unit F c.2.1)
def test (y : ChartVars → F) :=
  (firstN c y ⬝ᵥ right (sectionF c y) (dir (rightRow c y) c.2.1 0)) *
  (secondN c y ⬝ᵥ left (sectionF c y) (dir (leftRow c y) c.1 1))

theorem good_test (y : ChartVars → F) (ht : test c y ≠ 0) :
    AllGood c y (firstN c y) (secondN c y) (firstA c y) (secondA c y) :=
  good_of_normals (homog_same c.1 _) (homog_same c.2.1 _)
    (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht)

variable (e : ChartVars → σ)

theorem polQ (j) : Pol (fun x : σ → F => leftRow c (x ∘ e) j) :=
  Pol.hom c.1 (e ∘ Sum.inl) j
theorem polR (j) : Pol (fun x : σ → F => rightRow c (x ∘ e) j) :=
  Pol.hom c.2.1 (fun i => e (.inr (.inl i))) j
theorem polF (j) : Pol (fun x : σ → F => fiberRow c (x ∘ e) j) :=
  Pol.hom c.2.2 (fun i => e (.inr (.inr i))) j

theorem polL {X : (σ → F) → Row F} (u : ∀ i, Pol (fun x => X x i)) (j) :
    Pol (fun x => left (sectionF c (x ∘ e)) (X x) j) :=
  Pol.dot (A := fun x => (sectionF c (x ∘ e) j).1) (B := X)
    (fun i => polF c e (pos (j,.inl i))) u

theorem polD {X : (σ → F) → Row F} (u : ∀ i, Pol (fun x => X x i)) (j) :
    Pol (fun x => right (sectionF c (x ∘ e)) (X x) j) := by
  refine Pol.dot (A := fun x => (sectionF c (x ∘ e) j).2) (B := X) ?_ u
  refine (Fin.forall_iff_succAbove c.2.1).mpr ⟨?_,?_⟩
  · simpa [sectionF,liftFive] using (Pol.const (σ := σ) (0 : F))
  · intro i
    simpa [sectionF,liftFive,flat] using (polF (F := F) c e (pos (j,.inr i)))

theorem polDir {Q : (σ → F) → Row F} (u : ∀ i, Pol (fun x => Q x i)) (i j l) :
    Pol (fun x => dir (Q x) i j l) :=
  (Pol.const _).sub ((u _).mul (Pol.const _))

theorem polN (j) : Pol (fun x : σ → F => firstN c (x ∘ e) j) :=
  Pol.cross (polL c e (polDir (polQ c e) _ _)) (polL c e (polDir (polQ c e) _ _)) j

theorem polM (j) : Pol (fun x : σ → F => secondN c (x ∘ e) j) :=
  Pol.cross (polD c e (polDir (polR c e) _ _)) (polD c e (polDir (polR c e) _ _)) j

theorem polTest : Pol (fun x : σ → F => test c (x ∘ e)) :=
  (Pol.dot (polN c e) (polD c e (polDir (polR c e) c.2.1 0))).mul
    (Pol.dot (polM c e) (polL c e (polDir (polQ c e) c.1 1)))

end Polynomials

section Witness
omit [IsAlgClosed F]
variable [CharZero F]

theorem test_nonzero : ∃ y : ChartVars → F, test c y ≠ 0 := by
  let A : Row F := ![1,1,1]
  let B : Row F := ![1,-1,1]
  let D : Row F := ![1,1,-1]
  let g : Fifteen F := fun l =>
    ((fun i => if i = c.1.succAbove 1 then B l else A l),![D l,A l])
  let t := (flat F).symm g
  have hn (i : Fin 15) : t i ≠ 0 := by
    obtain ⟨⟨l,j|j⟩,rfl⟩ := pos.surjective i
    · simp [t,flat,g]; split <;> fin_cases l <;> simp [B,A]
    · fin_cases l <;> fin_cases j <;> simp [t,flat,g,D,A]
  let d := (t c.2.2)⁻¹
  have hd : d ≠ 0 := inv_ne_zero (hn _)
  let y : ChartVars → F := Sum.elim 0 (Sum.elim 0 (fun j => d * t (c.2.2.succAbove j)))
  have ey : fiberRow c y = d • t := by
    apply funext
    refine (Fin.forall_iff_succAbove c.2.2).mpr ⟨?_,?_⟩
    · simp [fiberRow,d,hn]
    · intro i; simp [fiberRow,y]
  have eg : flat F (fiberRow c y) = d • g := by rw [ey,map_smul]; exact congrArg (d • ·) ((flat F).apply_symm_apply g)
  have hx (i : Fin 2) : dir (leftRow c y) c.1 i = unit F (c.1.succAbove i) := by
    simp [dir,leftRow,y]
  have hy (i : Fin 2) : dir (rightRow c y) c.2.1 i = unit F (c.2.1.succAbove i) := by
    simp [dir,rightRow,y]
  have el (i : Fin 2) (l) : left (sectionF c y) (dir (leftRow c y) c.1 i) l =
      d * (if i = 1 then B l else A l) := by
    rw [hx]
    change (sectionF c y l).1 ⬝ᵥ unit F _ = _
    fin_cases i <;> simp [sectionF,eg,liftFive,g,unit]
  have er (i : Fin 2) (l) : right (sectionF c y) (dir (rightRow c y) c.2.1 i) l =
      d * (![D l,A l] i) := by
    rw [hy]
    change (sectionF c y l).2 ⬝ᵥ unit F _ = _
    fin_cases i <;> simp [sectionF,eg,liftFive,g,unit]
  refine ⟨y,?_⟩
  have he : test c y = 16 * d ^ 6 := by
    simp [test,firstN,secondN,normal,cross_apply,dotProduct,Fin.sum_univ_three,el,er,A,B,D]
    ring
  rw [he]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hd)

theorem bad_parameter_bound [Infinite F] {S : Set (ChartVars → F)}
    (h : ∀ y ∈ S, test c y = 0) : zdim S ≤ 17 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [zdim_empty]
  obtain ⟨P,hP⟩ := polTest (F := F) c id
  obtain ⟨w,hw⟩ := test_nonzero (F := F) c
  have hd := zdim_lt_of_relation (isIrred_univ (K := F) (σ := ChartVars)) hne
    (Set.Subset.trans (Set.subset_univ _) (subset_zClosure _))
    (g := P) (mem_vanishingIdeal.mpr fun t ht => (hP t).trans (h t ht))
    (notMem_vanishingIdeal.mpr ⟨w,trivial,(hP w).trans_ne hw⟩)
  simp [zdim_univ,ChartVars] at hd; omega

end Witness

section Conditions
omit [IsAlgClosed F]

def img (i : Fin 9) (j : Bool) (w : Joint → F) :=
  pairRow (fun _ => 0) (pair (w ∘ block i)) j
def tgt (i : Fin 9) (w : Joint → F) := third 0 (w ∘ block i)
def value (i : Fin 9) (w : Joint → F) :=
  valAt (fun _ => 0) (raw c (par w)) (pair (w ∘ block i))
def rows (w : Joint → F) :=
  ∀ i, Inc (fun _ => 0) 0 (raw c (par w)) (w ∘ block i)
def ok (i : Fin 9) (w : Joint → F) := Nice c (par w)
  (firstN c (par w)) (secondN c (par w)) (firstA c (par w)) (secondA c (par w)) (w ∘ block i)

variable (i : Fin 9)

theorem polImg (b : Bool) (j) : Pol (fun w : Joint → F => img i b w j) :=
  Pol.hom 0 (fun l => block i (.inl (b,l))) j
theorem polTgt (j) : Pol (fun w : Joint → F => tgt i w j) :=
  Pol.hom 0 (fun l => block i (.inr l)) j

theorem polValue (j) : Pol (fun w : Joint → F => value c i w j) := by
  have he (w : Joint → F) : value c i w j =
      (rightRow c (par w) ⬝ᵥ img i true w) * left (sectionF c (par w)) (img i false w) j -
      (leftRow c (par w) ⬝ᵥ img i false w) * right (sectionF c (par w)) (img i true w) j :=
    eval_tensor _ _ _ _ (sectionF c (par w)) j
  simp_rw [he]
  exact ((Pol.dot (polR c Sum.inl) (polImg i true)).mul (polL c Sum.inl (polImg i false) j)).sub
    ((Pol.dot (polQ c Sum.inl) (polImg i false)).mul (polD c Sum.inl (polImg i true) j))

theorem rows_constructible : IsPolyConstructible {w : Joint → F | rows c w} := by
  have h (i : Fin 9) (j : Fin 3) :=
    ((polValue (F := F) c i j).sub ((polValue c i 0).mul (polTgt i j))).zero
  convert IsPolyConstructible.iInter (fun i => IsPolyConstructible.iInter (h i)) using 1
  ext w
  simp only [Set.mem_ofPred_eq,Set.mem_iInter,sub_eq_zero]
  constructor
  · intro hw l j
    obtain ⟨a,ha⟩ := hw l
    change value c l w = a • tgt l w at ha
    rw [ha]
    simp [tgt,third]
  · intro hw l
    exact ⟨value c l w 0,funext (hw l)⟩

theorem ok_constructible : IsPolyConstructible {w : Joint → F | ok c i w} := by
  have u := Pol.dot (polQ (F := F) c (Sum.inl : ChartVars → Joint)) (polImg i false)
  have v := Pol.dot (polR (F := F) c (Sum.inl : ChartVars → Joint)) (polImg i true)
  have l := polL (F := F) c (Sum.inl : ChartVars → Joint) (polImg i false)
  have r := polD (F := F) c (Sum.inl : ChartVars → Joint) (polImg i true)
  have A : Pol (fun w : Joint → F => firstA c (par w)) :=
    Pol.dot (polN c Sum.inl) (polL c Sum.inl (X := fun _ => unit F c.1) (fun _ => Pol.const _))
  have B : Pol (fun w : Joint → F => secondA c (par w)) :=
    Pol.dot (polM c Sum.inl) (polD c Sum.inl (X := fun _ => unit F c.2.1) (fun _ => Pol.const _))
  have e := ((Pol.dot (polM c Sum.inl) l).sub (B.mul u)).nz
  have g := ((Pol.dot (polN c Sum.inl) r).sub (A.mul v)).nz
  have hd : Pol (fun w : Joint → F =>
      det3 (left (sectionF c (par w)) (img i false w))
        (right (sectionF c (par w)) (img i true w)) (tgt i w)) := by
    have ht := Pol.dot (Pol.cross l r) (polTgt i)
    convert ht using 1
    funext w
    exact (cr_det (fun _ => 0) (sectionF c (par w)) (pair (w ∘ block i)) (tgt i w)).symm
  exact (u.nz.inter (v.nz.inter ((Pol.vec (polValue c i)).compl.inter (e.inter g)))).union
    (u.zero.inter (v.zero.inter hd.nz))


end Conditions
section Descent
omit [IsAlgClosed F]

def chartInput (w : Joint → F) : Input F :=
  (imageAtlas F 9 (Fin 3)).chart (fun _ _ => 0) (data w)

theorem scales (w : Joint → F) (i : Fin 9) :
    ∃ u v t : Fˣ, u.val • img i false w = (chartInput w 0 i).rep ∧
      v.val • img i true w = (chartInput w 1 i).rep ∧ t.val • tgt i w = (chartInput w 2 i).rep := by
  have hx : img i false w ≠ 0 := pairRow_ne _ _ _
  have hy : img i true w ≠ 0 := pairRow_ne _ _ _
  have hz : tgt i w ≠ 0 := fun e => one_ne_zero
    ((homog_same (0 : Fin 3) (w ∘ block i ∘ Sum.inr)).symm.trans (congrFun e 0))
  obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep _ hx (K := F)
  obtain ⟨v,hv⟩ := Projectivization.exists_smul_eq_mk_rep _ hy (K := F)
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep _ hz (K := F)
  exact ⟨u,v,t,hu,hv,ht⟩

theorem eval_scale (x y : Row F) (T : Ambient F) (u v : F) :
    evaluate (u • x) (v • y) T = (u*v) • evaluate x y T := by
  ext l
  simp [evaluate,dotProduct,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem rows_iff (w : Joint → F) :
    rows c w ↔ Satisfies (chartInput w) (raw c (par w)) := by
  unfold rows Satisfies
  refine forall_congr' fun i => ?_
  obtain ⟨u,v,t,hu,hv,ht⟩ := scales w i
  rw [← hu,← hv,← ht,eval_scale]
  change (∃ a : F, value c i w = a • tgt i w) ↔ ∃ a : F,
    (u.val * v.val) • value c i w = a • (t.val • tgt i w)
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨u.val*v.val*a/t.val,by rw [ha,smul_smul,smul_smul,div_mul_cancel₀ _ t.ne_zero]⟩
  · rintro ⟨a,ha⟩
    refine ⟨(u.val*v.val)⁻¹*(a*t.val),?_⟩
    rw [mul_smul,mul_smul,← ha,inv_smul_smul₀ (mul_ne_zero u.ne_zero v.ne_zero)]

theorem allowed_of_regular (w : Joint → F) (hh : RegularInput (chartInput w)) (hw : rows c w) :
    Allowed c w := by
  have hq : leftRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hr : rightRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  exact ⟨of_regular hh hq hr (raw_ne c (par w)) ((rows_iff c w).mp hw),hw⟩

theorem RegularRow.scale {x y z : Row F} (h : RegularRow q r f n m a b x y z)
    (u v t : Fˣ) : RegularRow q r f n m a b (u.val • x) (v.val • y) (t.val • z) := by
  have hd (X Y Z : Row F) : det3 X Y Z = (X ⨯₃ Y) ⬝ᵥ Z := by
    rw [dotProduct_comm,triple_product_permutation,triple_product_eq_det]; rfl
  rcases h with ⟨hx,hy,he,ha,hb⟩|⟨hx,hy,hz⟩
  · left
    simp [dotProduct_smul,eval_scale,map_smul,u.ne_zero,v.ne_zero,hx,hy,he,ha,hb]
  · right
    rw [hd] at hz
    simp [dotProduct_smul,hx,hy,hd,map_smul,smul_dotProduct,u.ne_zero,v.ne_zero,t.ne_zero,hz]

def Classified (h : Input F) :=
  ∀ y, Satisfies h (raw c y) →
    ∃ n m a b, AllGood c y n m a b ∧ ∀ i,
      RegularRow (leftRow c y) (rightRow c y) (sectionF c y) n m a b
        (h 0 i).rep (h 1 i).rep (h 2 i).rep

theorem classify (w : Joint → F) (ht : test c (par w) ≠ 0) (ho : ∀ i, ok c i w) :
    ∃ n m a b, AllGood c (par w) n m a b ∧ ∀ i,
      RegularRow (leftRow c (par w)) (rightRow c (par w)) (sectionF c (par w)) n m a b
        (chartInput w 0 i).rep (chartInput w 1 i).rep (chartInput w 2 i).rep := by
  refine ⟨_,_,_,_,good_test c _ ht,fun i => ?_⟩
  obtain ⟨u,v,t,hu,hv,hz⟩ := scales w i
  rw [← hu,← hv,← hz]
  exact RegularRow.scale (ho i) u v t

end Descent

variable [Infinite F] [CharZero F]

theorem generic_classified :
    GenericOn (imageAtlas F 9 (Fin 3)).topology {h | Classified c h} Set.univ := by
  let A := imageAtlas F 9 (Fin 3)
  let p : Piv := fun _ _ => 0
  have gr : GenericIn (A.chart p ⁻¹' {h | RegularInput h}) Set.univ :=
    A.genericIn_preimage_chart p (isIrreducible_orderedData 9 (Fin 3))
      ⟨0,Set.mem_univ _⟩ generic_regularInput
  obtain ⟨P,hP,hr⟩ := gr
  let S := {w : Joint → F | eval (data w) P ≠ 0} ∩ {w | rows c w}
  have hc : IsPolyConstructible S := ((IsPolyConstructible.setOf_ne_zero P).preimage_comp
    (Sum.inr : NineVars → Joint)).inter (rows_constructible c)
  have ha (w) (hw : w ∈ S) : Allowed c w :=
    allowed_of_regular c w (hr _ trivial hw.1) hw.2
  let B := S ∩ {w | test c (par w) = 0}
  let D (i) := (S ∩ {w | test c (par w) ≠ 0}) ∩ {w | ok c i w}ᶜ
  have hp : Pol (fun w : Joint → F => test c (par w)) := polTest c Sum.inl
  have dim : 53 < zdim (Set.univ : Set (NineVars → F)) := by
    simp [zdim_univ,NineVars,ImageVar]
  have gb : GenericIn (data '' B)ᶜ Set.univ := by
    apply genericIn_compl_of_zdim_lt
    refine lt_of_le_of_lt (dim53 c (hc.inter hp.zero) (fun w hw => ha w hw.1)
      (Or.inl (bad_parameter_bound c ?_))) dim
    rintro _ ⟨w,hw,rfl⟩; exact hw.2
  have gd (i) : GenericIn (data '' D i)ᶜ Set.univ := by
    apply genericIn_compl_of_zdim_lt
    refine lt_of_le_of_lt (dim53 c ((hc.inter hp.nz).inter (ok_constructible c i).compl)
      (fun w hw => ha w hw.1.1) (Or.inr ⟨i,?_⟩)) dim
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨_,_,_,_,good_test c _ hw.1.2,?_⟩
    intro z hz he
    rw [← he]
    exact hz.2
  apply A.genericOn_of_chart_genericIn p
  apply (GenericIn.inter isIrred_univ (GenericIn.of_notMem hP)
    (GenericIn.inter isIrred_univ gb (GenericIn.iInter isIrred_univ gd))).mono
  rintro x ⟨⟨hx,hb,hd⟩,_⟩ y hy
  let w : Joint → F := Sum.elim y x
  have hw : w ∈ S := ⟨hx,(rows_iff c w).mpr hy⟩
  exact classify c w (fun h => hb ⟨w,⟨hw,h⟩,rfl⟩)
    (fun i => by_contra fun h => Set.mem_iInter.mp hd i
      ⟨w,⟨⟨hw,fun e => hb ⟨w,⟨hw,e⟩,rfl⟩⟩,h⟩,rfl⟩)


section Cameras
omit [IsAlgClosed F] [Infinite F] [CharZero F]
open Transfer

theorem camera_of_injection (e : V4 F ≃ₗ[F] V3 F × F)
    (L : V3 F →ₗ[F] V3 F × F) (h : Function.Injective L) :
    ∃ (p : Camera F) (u : Fˣ), ∀ x, e (dualCam p x) = u.val • L x := by
  let B := e.symm.toLinearMap.comp L
  let C := (LinearMap.toMatrix' B)ᵀ
  have he : Cᵀ.mulVecLin = B := by
    ext x j
    simp [C]
  have hr : C.rank = 3 := by
    rw [← Matrix.rank_transpose]
    change finrank F (LinearMap.range Cᵀ.mulVecLin) = 3
    rw [he,LinearMap.finrank_range_of_inj (show Function.Injective B from
      e.symm.injective.comp h)]
    exact finrank_fin_fun F
  obtain ⟨a,ha,hm⟩ := Camera.exists_smul_eq_matrix hr
  refine ⟨Camera.mk' _ hr,Units.mk0 a ha,fun x => ?_⟩
  change e ((Camera.mk' _ hr).matrixᵀ *ᵥ x) = a • L x
  rw [← hm,transpose_smul,smul_mulVec,map_smul,← mulVecLin_apply,he]
  exact congrArg (a • ·) (e.apply_symm_apply (L x))

def Realizes {P B C : Camera F} (N : Normal P B C) (q r : Row F) (f : Eighteen F) :=
  ∃ u v : Fˣ, N.A = u.val • left f ∧ N.D = v.val • right f ∧
    N.q = u.val • dotProductBilin F F q ∧ N.r = v.val • dotProductBilin F F r

theorem Good.realize (hg : Good q r f n m a b) :
    ∃ (P B C : Camera F) (N : Normal P B C), Realizes N q r f := by
  let C := stdCam1 F
  obtain ⟨e,he⟩ := extendThird C
  obtain ⟨P,u,hu⟩ := camera_of_injection e ((left f).prod (dotProductBilin F F q))
    (by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      exact hg.injA x (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
        (congrArg Prod.fst (LinearMap.mem_ker.mp hx)))
  obtain ⟨B,v,hv⟩ := camera_of_injection e ((right f).prod (dotProductBilin F F r))
    (by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      exact hg.injD x (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
        (congrArg Prod.fst (LinearMap.mem_ker.mp hx)))
  exact ⟨P,B,C,⟨e,u.val • left f,v.val • right f,u.val • dotProductBilin F F q,
    v.val • dotProductBilin F F r,hu,hv,he⟩,u,v,rfl,rfl,rfl,rfl⟩

theorem clear_of_outside {P B : Camera F} {x : ImageLine F}
    (hne : ¬ ∃ y, dualCam B y = dualCam P x.rep) : Clear P B x := by
  intro v hv hv'
  by_contra hn
  let L := dotProductBilin F F v
  have hl : L ≠ 0 := fun e => hn (funext fun i => by
    simpa [L] using LinearMap.congr_fun e (Pi.single i 1))
  have hd := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hl),finrank_top,
    Module.finrank_self,finrank_fin_fun] at hd
  have eq : rowSpace B.matrix = LinearMap.ker L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_rowSpace B.rank_matrix).trans (by omega))
    intro w hw
    change v ⬝ᵥ w = 0
    rw [dotProduct_comm]
    exact (mem_ker_iff_forall_dot_rowSpace B.matrix v).mp hv w hw
  apply hne
  change dualCam P x.rep ∈ rowSpace B.matrix
  rw [eq]
  change v ⬝ᵥ dualCam P x.rep = 0
  rw [dotProduct_comm]
  exact hv'

variable {P B C : Camera F} {N : Normal P B C}

theorem Realizes.clear (hr : Realizes N q r f) (hg : Good q r f n m a b)
    {x y z : ImageLine F} (h : RegularRow q r f n m a b x.rep y.rep z.rep)
    (hx : q ⬝ᵥ x.rep ≠ 0) :
    Clear P B x ∧ Clear B P y ∧ Clear P C x ∧ Clear B C y := by
  obtain ⟨u,v,hA,hD,hq,hr⟩ := hr
  have hy : r ⬝ᵥ y.rep ≠ 0 := h.elim (fun t => t.2.1) (fun t => (hx t.1).elim)
  obtain ⟨hn,hm⟩ := h.avoid hg hx
  have e₁ (s) : N.e (dualCam P s) = u.val • (left f s,q ⬝ᵥ s) := by
    rw [N.first,hA,hq]; rfl
  have e₂ (s) : N.e (dualCam B s) = v.val • (right f s,r ⬝ᵥ s) := by
    rw [N.second,hD,hr]; rfl
  refine ⟨clear_of_outside ?_,clear_of_outside ?_,clear_of_outside ?_,clear_of_outside ?_⟩
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [e₂,e₁] at e
    have he := congrArg (u.val⁻¹ • ·) e
    rw [inv_smul_smul₀ u.ne_zero,smul_smul] at he
    apply hn
    refine ⟨(u.val⁻¹*v.val) • s,?_,?_⟩
    · rw [map_smul]; exact congrArg Prod.fst he
    · rw [dotProduct_smul]; exact congrArg Prod.snd he
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [e₁,e₂] at e
    have he := congrArg (v.val⁻¹ • ·) e
    rw [inv_smul_smul₀ v.ne_zero,smul_smul] at he
    apply hm
    refine ⟨(v.val⁻¹*u.val) • s,?_,?_⟩
    · rw [map_smul]; exact congrArg Prod.fst he
    · rw [dotProduct_smul]; exact congrArg Prod.snd he
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [N.third,e₁] at e
    exact mul_ne_zero u.ne_zero hx (congrArg Prod.snd e.symm)
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [N.third,e₂] at e
    exact mul_ne_zero v.ne_zero hy (congrArg Prod.snd e.symm)

theorem Realizes.base (hr : Realizes N q r f) {h : Transfer.Data F 3}
    (hx : q ⬝ᵥ (h 0 0).rep = 0) (hy : r ⬝ᵥ (h 1 0).rep = 0)
    (hd : det3 (left f (h 0 0).rep) (right f (h 1 0).rep) (h 2 0).rep ≠ 0) :
    h ∉ actual P B C := by
  obtain ⟨u,v,hA,hD,hq,hr⟩ := hr
  apply base_not_actual N
  · rw [hq]; exact (show u.val * (q ⬝ᵥ (h 0 0).rep) = 0 by rw [hx,mul_zero])
  · rw [hr]; exact (show v.val * (r ⬝ᵥ (h 1 0).rep) = 0 by rw [hy,mul_zero])
  · have e (X Y Z : Row F) : det3 X Y Z = (X ⨯₃ Y) ⬝ᵥ Z := by
      rw [dotProduct_comm,triple_product_permutation,triple_product_eq_det]; rfl
    rw [e] at hd
    simp [hA,hD,e,map_smul,smul_dotProduct,u.ne_zero,v.ne_zero,hd]

end Cameras

section Transport
omit [IsAlgClosed F] [CharZero F] [Infinite F]

theorem transverse_change {x y z q' r' : Row F} {g : Eighteen F}
    (h : Transverse q r x y z f) (hq : q ≠ 0) (hr : r ≠ 0)
    (u v t : Fˣ) (eq : q' = u.val • q) (er : r' = v.val • r)
    (et : tensor q' r' g = t.val • tensor q r f) :
    Transverse q' r' x y z g := by
  subst q' r'
  rcases h with h|⟨hx,hy,hd⟩
  · left
    rw [et,map_smul]
    exact smul_ne_zero t.ne_zero h
  right
  refine ⟨by rw [smul_dotProduct,hx,smul_zero],by rw [smul_dotProduct,hy,smul_zero],?_⟩
  have nq : ∃ i, q i ≠ 0 := by by_contra! h; exact hq (funext h)
  have nr : ∃ j, r j ≠ 0 := by by_contra! h; exact hr (funext h)
  obtain ⟨i,hi⟩ := nq
  obtain ⟨j,hj⟩ := nr
  have ex := congrArg (evaluate x (unit F j)) et
  have ey := congrArg (evaluate (unit F i) y) et
  simp only [map_smul,eval_eq,smul_dotProduct,smul_eq_mul,hx,hy,mul_zero,zero_smul,
    sub_zero,zero_sub,smul_neg,neg_inj] at ex ey
  simp only [unit,dotProduct_single,mul_one] at ex ey
  have dl (X Y Z : Row F) : det3 X Y Z = (X ⨯₃ Y) ⬝ᵥ Z := by
    rw [dotProduct_comm,triple_product_permutation,triple_product_eq_det]; rfl
  change det3 (left f x) (right f y) z ≠ 0 at hd
  change det3 (left g x) (right g y) z ≠ 0
  rw [dl] at hd ⊢
  intro hz
  have h' := congrArg₂ (fun X Y : Row F => (X ⨯₃ Y) ⬝ᵥ z) ex ey
  simp [map_smul,smul_dotProduct,hz,t.ne_zero,hi,hj,hd] at h'

def lineData (h : Input F) (i : Fin 9) : Transfer.Data F 3 := fun j _ => h j i

def RowConclusion (h : Input F) (p : Triple F) (P B C : Camera F) (i : Fin 9) :=
  (p.1.rep ⬝ᵥ (h 0 i).rep ≠ 0 ∧ p.2.1.rep ⬝ᵥ (h 1 i).rep ≠ 0 ∧
    evaluate (h 0 i).rep (h 1 i).rep p.2.2.rep ≠ 0 ∧
    Clear P B (h 0 i) ∧ Clear B P (h 1 i) ∧ Clear P C (h 0 i) ∧ Clear B C (h 1 i)) ∨
  (base h i p ∧ lineData h i ∉ Transfer.actual P B C)

def AtZero (h : Input F) (p : Triple F) : Prop :=
  ∃ (c : Pivot) (y : ChartVars → F), mChart c y = p ∧
    ∃ (n m : Row F) (a b : F), AllGood c y n m a b ∧
    ∃ (P B C : Camera F) (N : Transfer.Normal P B C),
      Realizes N (leftRow c y) (rightRow c y) (sectionF c y) ∧
      ∀ i, RowConclusion h p P B C i ∧
        RegularRow (leftRow c y) (rightRow c y) (sectionF c y) n m a b
          (h 0 i).rep (h 1 i).rep (h 2 i).rep

theorem chart_scales (y : ChartVars → F) :
    ∃ u v t : Fˣ, (mChart c y).1.rep = u.val • leftRow c y ∧
      (mChart c y).2.1.rep = v.val • rightRow c y ∧
      (mChart c y).2.2.rep = t.val • raw c y := by
  have hq : leftRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hr : rightRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep _ hq (K := F)
  obtain ⟨v,hv⟩ := Projectivization.exists_smul_eq_mk_rep _ hr (K := F)
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep _ (raw_ne c y) (K := F)
  exact ⟨u,v,t,hu.symm,hv.symm,ht.symm⟩

theorem classified_zero {h : Input F} (hh : ∀ c, Classified c h)
    {p : Triple F} (hp : p ∈ zeros h) : AtZero h p := by
  obtain ⟨c,y,rfl⟩ := mChart_cover p hp.1
  obtain ⟨u,v,t,hu,hv,ht⟩ := chart_scales c y
  have hs : Satisfies h (raw c y) := by
    intro i
    obtain ⟨a,ha⟩ := hp.2 i
    rw [ht,map_smul] at ha
    exact ⟨t.val⁻¹*a,by rw [mul_smul,← ha,inv_smul_smul₀ t.ne_zero]⟩
  obtain ⟨n,m,a,b,hg,hr⟩ := hh c y hs
  obtain ⟨P,B,C,N,hn⟩ := Good.realize hg
  refine ⟨c,y,rfl,n,m,a,b,hg,P,B,C,N,hn,fun i => ⟨?_,hr i⟩⟩
  rcases hr i with ⟨hx,hy,he,_⟩|⟨hx,hy,hd⟩
  · left
    rw [hu,hv,ht,smul_dotProduct,smul_dotProduct,map_smul]
    exact ⟨mul_ne_zero u.ne_zero hx,mul_ne_zero v.ne_zero hy,smul_ne_zero t.ne_zero he,
      hn.clear hg (hr i) hx⟩
  · right
    refine ⟨?_,hn.base (h := lineData h i) hx hy hd⟩
    unfold base
    rw [hu,hv,smul_dotProduct,smul_dotProduct,hx,hy,smul_zero,smul_zero]
    exact ⟨rfl,rfl⟩

theorem AtZero.transverse {h : Input F} {p : Triple F} (hp : AtZero h p)
    (hf : tensor p.1.rep p.2.1.rep f = p.2.2.rep) (i : Fin 9) :
    Transverse p.1.rep p.2.1.rep (h 0 i).rep (h 1 i).rep (h 2 i).rep f := by
  obtain ⟨c,y,rfl,n,m,a,b,_,P,B,C,N,_,hr⟩ := hp
  obtain ⟨u,v,t,hu,hv,ht⟩ := chart_scales c y
  exact transverse_change (hr i).2.transverse
    (fun e => one_ne_zero ((homog_same c.1 _).symm.trans (congrFun e c.1)))
    (fun e => one_ne_zero ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1)))
    u v t hu hv (hf.trans ht)

theorem AtZero.base_independent {h : Input F} {p : Triple F} (hp : AtZero h p)
    (hf : tensor p.1.rep p.2.1.rep f = p.2.2.rep) {i : Fin 9} (hi : base h i p) :
    det3 (left f (h 0 i).rep) (right f (h 1 i).rep) (h 2 i).rep ≠ 0 := by
  rcases hp.transverse hf i with he|he
  · exact (he (by rw [eval_eq,hi.1,hi.2,zero_smul,zero_smul,sub_zero])).elim
  · exact he.2.2

end Transport

theorem generic_boundary :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | RegularInput h ∧ ∀ p ∈ zeros h, AtZero h p} Set.univ := by
  have hi := isIrreducible_orderedData (F := F) 9 (Fin 3)
  apply (GenericOn.inter hi generic_regularInput
    (GenericOn.iInter hi (fun c => generic_classified (F := F) c))).mono
  exact fun _ hh => ⟨hh.2.1,fun _ hp => classified_zero (Set.mem_iInter.mp hh.2.2) hp⟩


section Interface
omit [IsAlgClosed F] [Infinite F] [CharZero F]

def Restrictions (q r : Row F) (f : Eighteen F) : Prop :=
  Function.Injective ((left f).domRestrict (Plane q)) ∧
  Function.Injective ((right f).domRestrict (Plane r)) ∧
  LinearMap.range ((left f).domRestrict (Plane q)) ≠
    LinearMap.range ((right f).domRestrict (Plane r))

theorem Good.restrictions (hg : Good q r f n m a b) : Restrictions q r f := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact hg.injA _ ((Plane q).sub_mem x.property y.property)
      ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
  · intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact hg.injD _ ((Plane r).sub_mem x.property y.property)
      ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
  · intro eq
    obtain ⟨y,hy,hn⟩ := hg.offD
    have hm : right f y ∈ LinearMap.range ((left f).domRestrict (Plane q)) := by
      rw [eq]; exact ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨x,hx⟩ := hm
    apply hn
    change left f x.val = right f y at hx
    rw [← hx,hg.first,show q ⬝ᵥ x.val = 0 from x.property,mul_zero]

/-- A single proper closed set on each of the 135 charts suffices.
It may also contain points with injective restrictions and different images. -/
theorem proper_closed [CharZero F] [Infinite F] :
    ∃ Z : Set (ChartVars → F), @IsClosed _ (Zariski.zariskiTopology ChartVars F) Z ∧
      Z ≠ Set.univ ∧ zdim Z ≤ 17 ∧
      ∀ y ∉ Z, Restrictions (leftRow c y) (rightRow c y) (sectionF c y) := by
  let := Zariski.zariskiTopology ChartVars F
  obtain ⟨P,hP⟩ := polTest (F := F) c id
  have e (x) : eval x P = test c x := hP x
  obtain ⟨w,hw⟩ := test_nonzero (F := F) c
  refine ⟨{x | eval x P ≠ 0}ᶜ,(isOpen_setOf_ne_zero P).isClosed_compl,?_,
    bad_parameter_bound c ?_,?_⟩
  · intro he
    have hm : w ∈ {x | eval x P ≠ 0}ᶜ := he.symm ▸ Set.mem_univ _
    exact hm ((e w).trans_ne hw)
  · intro y hy
    exact (e y).symm.trans (not_not.mp hy)
  · intro y hy
    exact Good.restrictions (good_test c y ((e y).symm.trans_ne (not_not.mp hy)))

open Projectivization in
theorem AtZero.transverse_mk {h : Input F} (hq : q ≠ 0) (hr : r ≠ 0)
    (ht : tensor q r f ≠ 0) (hp : AtZero h (mk F q hq,mk F r hr,mk F _ ht))
    (i : Fin 9) {x y z : Row F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ex : mk F x hx = h 0 i) (ey : mk F y hy = h 1 i) (ez : mk F z hz = h 2 i) :
    Transverse q r x y z f := by
  obtain ⟨c,w,he,n,m,a,b,_,P,B,C,N,_,hs⟩ := hp
  obtain ⟨u,hu⟩ := (mk_eq_mk_iff F _ _ hx (h 0 i).rep_ne_zero).mp
    (ex.trans (h 0 i).mk_rep.symm)
  obtain ⟨v,hv⟩ := (mk_eq_mk_iff F _ _ hy (h 1 i).rep_ne_zero).mp
    (ey.trans (h 1 i).mk_rep.symm)
  obtain ⟨t,ht'⟩ := (mk_eq_mk_iff F _ _ hz (h 2 i).rep_ne_zero).mp
    (ez.trans (h 2 i).mk_rep.symm)
  have hw := ((hs i).2.scale u v t).transverse
  rw [← Units.smul_def,← Units.smul_def,← Units.smul_def,hu,hv,ht'] at hw
  have hl : leftRow c w ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hd : rightRow c w ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  obtain ⟨s,es⟩ := (mk_eq_mk_iff F _ _ hq hl).mp (congrArg Prod.fst he.symm)
  obtain ⟨l,el⟩ := (mk_eq_mk_iff F _ _ hr hd).mp (congrArg (fun p => p.2.1) he.symm)
  obtain ⟨d,ed⟩ := (mk_eq_mk_iff F _ _ ht (raw_ne c w)).mp (congrArg (fun p => p.2.2) he.symm)
  exact transverse_change hw hl hd s l d es.symm el.symm ed.symm

end Interface

section ExactLocus
omit [IsAlgClosed F] [Infinite F] [CharZero F]

theorem normal_ne_of_inj {i : Fin 3} (hi : q i = 1) (A : Row F →ₗ[F] Row F)
    (h : Function.Injective (A.domRestrict (Plane q))) : normal q i A ≠ 0 := by
  have hv : A (dir q i 0) ≠ 0 := by
    intro he
    have e : (⟨_,dir_mem hi 0⟩ : ↥(Plane q)) = 0 := h (he.trans (map_zero _).symm)
    have hz : dir q i 0 = 0 := congrArg Subtype.val e
    simpa [dir,unit,Pi.single_apply] using congrFun hz (i.succAbove 0)
  unfold normal
  rw [crossProduct_ne_zero_iff_linearIndependent,LinearIndependent.pair_iff' hv]
  intro d he
  have e : (⟨_,dir_mem hi 1⟩ : ↥(Plane q)) = d • (⟨_,dir_mem hi 0⟩ : ↥(Plane q)) :=
    h (he.symm.trans (map_smul A d (dir q i 0)).symm)
  have hz : dir q i 1 = d • dir q i 0 := congrArg Subtype.val e
  simpa [dir,unit,Pi.single_apply] using congrFun hz (i.succAbove 1)

theorem restrictions_iff (y : ChartVars → F) :
    Restrictions (leftRow c y) (rightRow c y) (sectionF c y) ↔
      firstN c y ⨯₃ secondN c y ≠ 0 := by
  have hi : leftRow c y c.1 = 1 := homog_same _ _
  have hj : rightRow c y c.2.1 = 1 := homog_same _ _
  constructor
  · rintro ⟨ha,hb,he⟩
    have hu := normal_ne_of_inj hi _ ha
    have hv := normal_ne_of_inj hj _ hb
    rw [(normal_spec hi _ hu).2.2,(normal_spec hj _ hv).2.2] at he
    unfold firstN secondN
    rw [crossProduct_ne_zero_iff_linearIndependent,LinearIndependent.pair_iff' hu]
    intro d hd
    have hn : d ≠ 0 := by rintro rfl; rw [zero_smul] at hd; exact hv hd.symm
    apply he
    rw [← hd]
    ext z
    change _ ⬝ᵥ z = 0 ↔ (d • _) ⬝ᵥ z = 0
    simp [smul_dotProduct,hn]
  · intro h
    have hn : firstN c y ≠ 0 := fun e => h (by rw [e]; simp)
    have hm : secondN c y ≠ 0 := fun e => h (by rw [e]; simp)
    obtain ⟨ha,_,hu⟩ := normal_spec hi _ hn
    obtain ⟨hb,_,hv⟩ := normal_spec hj _ hm
    refine ⟨?_,?_,?_⟩
    · intro x z he
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact ha _ ((Plane (leftRow c y)).sub_mem x.property z.property) ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
    · intro x z he
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hb _ ((Plane (rightRow c y)).sub_mem x.property z.property) ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
    · rw [hu,hv]
      intro he
      apply h
      funext l
      have hz : secondN c y ⨯₃ unit F l ∈ Plane (firstN c y) := by
        unfold firstN
        rw [he]
        exact dot_self_cross _ _
      change firstN c y ⬝ᵥ secondN c y ⨯₃ unit F l = 0 at hz
      rw [triple_product_permutation,triple_product_permutation] at hz
      simpa [unit] using hz

theorem bad_closed :
    @IsClosed _ (Zariski.zariskiTopology ChartVars F)
      {y : ChartVars → F | ¬ Restrictions (leftRow c y) (rightRow c y) (sectionF c y)} := by
  let := Zariski.zariskiTopology ChartVars F
  have h (l) : IsOpen {y : ChartVars → F | (firstN c y ⨯₃ secondN c y) l ≠ 0} := by
    obtain ⟨P,hP⟩ := Pol.cross (polN (F := F) c id) (polM c id) l
    convert Zariski.isOpen_setOf_ne_zero P using 1
    ext y
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,hP]
    rfl
  convert (isOpen_iUnion h).isClosed_compl using 1
  ext y
  simp [restrictions_iff,funext_iff]

end ExactLocus

section Planes
omit [IsAlgClosed F] [CharZero F] [Infinite F]
open Transfer
variable {P B C : Camera F} {N : Normal P B C} {x y z : ImageLine F}

/-- Even before checking visibility, the three planes meet only in the
third camera center. Their common vector kernel has dimension one. -/
theorem Realizes.base_kernel (hn : Realizes N q r f)
    (hx : q ⬝ᵥ x.rep = 0) (hy : r ⬝ᵥ y.rep = 0)
    (hd : det3 (left f x.rep) (right f y.rep) z.rep ≠ 0) :
    backproj P x ⊓ backproj B y ⊓ backproj C z = C.center := by
  obtain ⟨u,v,hA,hD,hq,hr⟩ := hn
  have e₁ : dualCam P x.rep = u.val • dualCam C (left f x.rep) := by
    apply N.e.injective
    rw [N.first,map_smul,N.third,hA,hq]
    change (_,u.val * (q ⬝ᵥ x.rep)) = (_,u.val * 0)
    rw [hx]; rfl
  have e₂ : dualCam B y.rep = v.val • dualCam C (right f y.rep) := by
    apply N.e.injective
    rw [N.second,map_smul,N.third,hD,hr]
    change (_,v.val * (r ⬝ᵥ y.rep)) = (_,v.val * 0)
    rw [hy]; rfl
  ext w
  have ev (t : Row F) : dualCam C t ⬝ᵥ w = t ⬝ᵥ (C.matrix *ᵥ w) := by
    change (C.matrixᵀ *ᵥ t) ⬝ᵥ w = _
    rw [mulVec_transpose,dotProduct_mulVec]
  change ((dualCam P x.rep ⬝ᵥ w = 0 ∧ dualCam B y.rep ⬝ᵥ w = 0) ∧
    dualCam C z.rep ⬝ᵥ w = 0) ↔ C.matrix *ᵥ w = 0
  rw [e₁,e₂,smul_dotProduct,smul_dotProduct,ev,ev,ev]
  simp only [smul_eq_mul,mul_eq_zero,u.ne_zero,v.ne_zero,false_or]
  exact ⟨fun h => annihilator_zero hd h.1.1 h.1.2 h.2,fun h => by simp [h]⟩

theorem Realizes.no_base_line (hn : Realizes N q r f)
    (hx : q ⬝ᵥ x.rep = 0) (hy : r ⬝ᵥ y.rep = 0)
    (hd : det3 (left f x.rep) (right f y.rep) z.rep ≠ 0) (L : Line F) :
    ¬ L.space ≤ backproj P x ⊓ backproj B y ⊓ backproj C z := by
  rw [hn.base_kernel hx hy hd]
  intro h
  have he := Submodule.finrank_mono h
  rw [L.finrank_eq,C.finrank_center] at he
  contradiction

end Planes
end Unlabeled.BoundaryDimension
