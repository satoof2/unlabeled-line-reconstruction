module

public import Unlabeled.Bundle
import Mathlib.Tactic.Ring

/-! # Base tracks in the nine-track incidence (Proposition 11) -/
@[expose] public noncomputable section
namespace Unlabeled.Boundary
open Matrix Bundle Transfer
open scoped Classical

variable {F : Type*} [Field F]

abbrev Input (F : Type*) [Field F] := OrderedData F 9 (Fin 3)

def General (h : Input F) : Prop :=
  ∀ a, Function.Injective (h a) ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    det3 (h a i).rep (h a j).rep (h a k).rep ≠ 0

theorem generic_general [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology {h | General h} Set.univ := by
  let T := (imageAtlas F 9 (Fin 3)).topology
  let := T
  let := (imageAtlas F 9 (Fin 2)).topology
  let U : Fin 3 → Set (Input F) := fun a =>
    projTwoViews (a+1) a 1 ⁻¹' GeneralTwoViewData (by decide)
  have g (a : Fin 3) : GenericOn T (U a) Set.univ := by
    apply GenericOn.of_isOpen ((isOpen_generalTwoViewData (by decide)).preimage
      (continuous_projTwoViews (a+1) a 1))
    obtain ⟨x,hx⟩ := generalTwoViewData_nonempty (F := F) (n := 9) (by decide)
    let y : Input F := fun b => if b = a then x 1 else x 0
    refine ⟨y,Set.mem_univ _,?_⟩
    have e : projTwoViews (a+1) a 1 y = x := by
      funext i j
      fin_cases i <;> simp [projTwoViews,y]
    exact show projTwoViews (a+1) a 1 y ∈ _ from e.symm ▸ hx
  apply (GenericOn.iInter (isIrreducible_orderedData 9 (Fin 3)) g).mono
  rintro h ⟨_,hh⟩ a
  have ha := Set.mem_iInter.mp hh a
  exact ⟨ha.2.1,ha.2.2.1⟩

theorem annihilator_zero {x y z v : Row F} (h : det3 x y z ≠ 0)
    (hx : x ⬝ᵥ v = 0) (hy : y ⬝ᵥ v = 0) (hz : z ⬝ᵥ v = 0) : v = 0 := by
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of ![x,y,z]
  have e : M *ᵥ v = 0 := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact by_contra fun hv => h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,e⟩)

theorem General.no_three {h : Input F} (hg : General h) (a : Fin 3)
    {q : Row F} (hq : q ≠ 0) (i j k : Fin 9) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬(q ⬝ᵥ (h a i).rep = 0 ∧ q ⬝ᵥ (h a j).rep = 0 ∧ q ⬝ᵥ (h a k).rep = 0) := by
  rintro ⟨hi,hj,hk⟩
  rw [dotProduct_comm] at hi hj hk
  exact hq (annihilator_zero ((hg a).2 i j k hij hik hjk) hi hj hk)

theorem General.base_bound {h : Input F} (hg : General h) (a b : Fin 3) {q : Row F} (hq : q ≠ 0)
    (r : Row F) :
    (Finset.univ.filter fun i => q ⬝ᵥ (h a i).rep = 0 ∧ r ⬝ᵥ (h b i).rep = 0).card ≤ 2 := by
  by_contra! ht
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp ht
  exact hg.no_three a hq i j k hij hik hjk
    ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hj).2.1,(Finset.mem_filter.mp hk).2.1⟩

/-- In the normalized dual coordinates all three planes at a transverse base
track lie in the third camera's row space and span it. -/
theorem base_not_actual {p b c : Camera F} (N : Normal p b c) {h : Data F 3}
    (hx : N.q (h 0 0).rep = 0) (hy : N.r (h 1 0).rep = 0)
    (hi : det3 (N.A (h 0 0).rep) (N.D (h 1 0).rep) (h 2 0).rep ≠ 0) :
    h ∉ actual p b c := by
  rintro ⟨L,hl⟩
  obtain ⟨hp,ep⟩ := hl 0
  obtain ⟨hb,eb⟩ := hl 1
  obtain ⟨hc,ec⟩ := hl 2
  have e1 : dualCam c (N.A (h 0 0).rep) = dualCam p (h 0 0).rep := by
    apply N.e.injective
    rw [N.third,N.first,hx]
  have e2 : dualCam c (N.D (h 1 0).rep) = dualCam b (h 1 0).rep := by
    apply N.e.injective
    rw [N.third,N.second,hy]
  have hz : c.image L.space = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    have he (u : Row F) : u ⬝ᵥ (c.matrix.mulVecLin v) = dualCam c u ⬝ᵥ v := by
      change u ⬝ᵥ (c.matrix *ᵥ v) = (c.matrixᵀ *ᵥ u) ⬝ᵥ v
      rw [mulVec_transpose,dotProduct_mulVec]
    apply annihilator_zero hi
    · rw [he,e1]
      exact (imageLine_eq_iff_le_backproj hp _).mp ep hv
    · rw [he,e2]
      exact (imageLine_eq_iff_le_backproj hb _).mp eb hv
    · rw [he]
      exact (imageLine_eq_iff_le_backproj hc _).mp ec hv
  have hr : Module.finrank F (c.image L.space) = 2 := hc
  rw [hz] at hr
  simp at hr

/-- First order part at a base track, in coordinates (δ(qx), δ(ry)). -/
def basePart (a d z : Row F) (p : Fin 3) (u : Fin 2 → F) :=
  project z p (u 1 • a - u 0 • d)

theorem basePart_zero {a d z : Row F} {p : Fin 3} (hp : z p = 1)
    (hi : det3 a d z ≠ 0) (u : Fin 2 → F) :
    basePart a d z p u = 0 ↔ u = 0 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (project_zero hp _).mp h
    let M : Matrix (Fin 3) (Fin 3) F := Matrix.of ![a,d,z]
    have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hi)
    have he : (![u 1,-u 0,-c] : Row F) ᵥ* M = 0 := by
      funext i
      have e := congrFun hc i
      simp [M,vecMul,dotProduct,Fin.sum_univ_three] at e ⊢
      linear_combination e
    have hh := Matrix.vecMul_injective_iff_isUnit.mpr hm (he.trans (zero_vecMul M).symm)
    funext i
    fin_cases i
    · simpa using congrFun hh 1
    · exact congrFun hh 0
  · rintro rfl
    simp [basePart]

theorem basePart_surjective {a d z : Row F} {p : Fin 3} (hp : z p = 1)
    (hi : det3 a d z ≠ 0) : Function.Surjective (basePart a d z p) := by
  intro v
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of ![a,d,z]
  have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨u,hu⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hm (p.insertNth 0 v)
  refine ⟨![-u 1,u 0],?_⟩
  have he : u 0 • a - (-u 1) • d + u 2 • z = p.insertNth 0 v := by
    rw [← hu]
    funext i
    simp [M,vecMul,dotProduct,Fin.sum_univ_three]
  have hz := (project_zero hp _).mpr (show ∃ t : F, u 2 • z = t • z from ⟨_,rfl⟩)
  apply_fun project z p at he
  rw [map_add,hz,add_zero] at he
  refine he.trans ?_
  ext k
  simp [project]

/-- The actual fixed-input polynomial along a line through a base solution.
The derivative of the presentation contributes only to the quadratic term. -/
theorem base_expansion {q r x y : Row F} (hx : q ⬝ᵥ x = 0) (hy : r ⬝ᵥ y = 0)
    (z dq dr : Row F) (p : Fin 3) (f df : Eighteen F) (t : F) :
    equations (q + t • dq) (r + t • dr) x y z p (f + t • df) =
      t • basePart (fun l => (f l).1 ⬝ᵥ x) (fun l => (f l).2 ⬝ᵥ y) z p
        ![dq ⬝ᵥ x,dr ⬝ᵥ y] + t^2 • equations dq dr x y z p df := by
  unfold equations basePart
  simp only [LinearMap.comp_apply,← map_smul,← map_add]
  apply congrArg (project z p)
  ext l
  simp [eval_tensor,add_dotProduct,smul_dotProduct,hx,hy]
  ring

/-- Deleting only the prescribed rows after restricting to their common
tangent kernel. Other base rows are retained. -/
theorem restricted_bijective {V : Type*} (J : Finset (Fin 9))
    (D B : V → Fin 9 → Fin 2 → F) (hd : Function.Bijective D)
    (he : ∀ v i, i ∈ J → (D v i = 0 ↔ B v i = 0)) :
    Function.Bijective (fun v : {v // ∀ i ∈ J, B v i = 0} =>
      fun i : {i // i ∉ J} => D v.val i.val) := by
  constructor
  · intro v w eq
    apply Subtype.ext
    apply hd.1
    funext i
    by_cases hi : i ∈ J
    · exact ((he _ _ hi).mpr (v.property i hi)).trans ((he _ _ hi).mpr (w.property i hi)).symm
    exact congrFun eq ⟨i,hi⟩
  · intro y
    obtain ⟨v,hv⟩ := hd.2 (fun i => if h : i ∈ J then 0 else y ⟨i,h⟩)
    refine ⟨⟨v,fun i hi => (he _ _ hi).mp (by simp [hv,hi])⟩,?_⟩
    funext i
    simp [hv,i.property]

/-! ### One-sided tensors

Six correspondences suffice even for a singular map and even if some outputs
vanish. At the witness, each coordinate point occurs twice with different targets.
-/
abbrev Six := Fin 3 × Fin 2
abbrev NineVars := ImageVar 9 (Fin 3)
abbrev Piv := Fin 3 → Fin 9 → Fin 3

private def slot (k : Fin 3) : Fin 2 := if k = 0 then 1 else 0
private def piv (a : Fin 3) (e : Six ↪ Fin 9) : Piv :=
  fun b => Function.extend e (fun s => if b = a then s.1 else s.2.castSucc) (fun _ => 0)

private def coord {R : Type*} [CommRing R] (q : Piv) (u : NineVars → R)
    (b : Fin 3) (i : Fin 9) := homog (d := 2) (q b i) (fun k => u (b,i,k))

private def test {R : Type*} [CommRing R] (a : Fin 3) (e : Six ↪ Fin 9)
    (u : NineVars → R) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R :=
  Matrix.of fun s t =>
    let i := e (s.1,slot s.2)
    let p := piv a e 2 i
    coord (piv a e) u a i t.1 *
      ((if s.2 = t.2 then 1 else 0) -
        coord (piv a e) u 2 i s.2 * (if p = t.2 then 1 else 0))

private theorem test_zero {a : Fin 3} (ha : a ≠ 2) (e : Six ↪ Fin 9) :
    test a e (0 : NineVars → F) = 1 := by
  have hc (q : Piv) (b i j) : coord q (0 : NineVars → F) b i j =
      if q b i = j then 1 else 0 := by
    obtain rfl | ⟨k,rfl⟩ := Fin.eq_self_or_eq_succAbove (q b i) j
    · simp [coord]
    · simp [coord,Ne.symm (Fin.succAbove_ne _ _)]
  ext ⟨i,k⟩ ⟨j,l⟩
  have h : (slot k).castSucc ≠ k := by fin_cases k <;> decide
  simp only [test,of_apply,hc,piv,e.injective.extend_apply,ite_true,
    ite_eq_right (Ne.symm ha),ite_eq_right h,zero_mul,sub_zero,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

open MvPolynomial in
private theorem eval_test (a : Fin 3) (e : Six ↪ Fin 9) (u : NineVars → F) :
    eval u (test a e X).det = (test a e u).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  have h (b i j) : eval u (coord (piv a e) X b i j) = coord (piv a e) u b i j := by
    have he := congrFun (map_homog (eval u) (d := 2) (piv a e b i)
      (fun k => X (b,i,k))) j
    simpa [coord,Function.comp_def] using he
  simp [test,h,apply_ite (eval u)]

private theorem coord_scale (q : Piv) (u : NineVars → F) (b i) :
    ∃ c : Fˣ, c.val • ((imageAtlas F 9 (Fin 3)).chart q u b i).rep = coord q u b i := by
  have hmk : Projectivization.mk F (coord q u b i) (by
      intro h; have := congrFun h (q b i); simp [coord] at this) =
      (imageAtlas F 9 (Fin 3)).chart q u b i := rfl
  exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mp
    (hmk.trans ((imageAtlas F 9 (Fin 3)).chart q u b i).mk_rep.symm)

def NoMap (a : Fin 3) (e : Six ↪ Fin 9) (h : Input F) :=
  ∀ D : Matrix (Fin 3) (Fin 3) F,
    (∀ s, ∃ c : F, D *ᵥ (h a (e s)).rep = c • (h 2 (e s)).rep) → D = 0

private theorem noMap_chart (a : Fin 3) (e : Six ↪ Fin 9) (u : NineVars → F)
    (hn : (test a e u).det ≠ 0) :
    NoMap a e ((imageAtlas F 9 (Fin 3)).chart (piv a e) u) := by
  intro D hd
  let v : Fin 3 × Fin 3 → F := fun t => D t.2 t.1
  have hz : test a e u *ᵥ v = 0 := by
    ext ⟨i,k⟩
    let s := (i,slot k)
    let q := piv a e
    let p := q 2 (e s)
    let x := coord q u a (e s)
    let z := coord q u 2 (e s)
    obtain ⟨b,hb⟩ := coord_scale q u a (e s)
    obtain ⟨d,hd'⟩ := coord_scale q u 2 (e s)
    obtain ⟨c,hc⟩ := hd s
    have h : D *ᵥ x = (b.val*c/d.val) • z := by
      unfold x z
      rw [← hb,← hd',mulVec_smul,hc,smul_smul,smul_smul,div_mul_cancel₀ _ d.ne_zero]
    have hp : z p = 1 := homog_same _ _
    have he : (D *ᵥ x) k - z k * (D *ᵥ x) p = 0 := by
      rw [h,Pi.smul_apply,Pi.smul_apply,hp,smul_eq_mul,smul_eq_mul]; ring
    change (∑ t : Fin 3 × Fin 3, x t.1 * ((if k = t.2 then 1 else 0) -
      z k * (if p = t.2 then 1 else 0)) * D t.2 t.1) = 0
    refine Eq.trans ?_ he
    rw [Fintype.sum_prod_type]
    simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,ite_mul]
    ring
  have hv : v = 0 := by_contra fun h => hn (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,h,hz⟩)
  exact Matrix.ext fun i j => congrFun hv (j,i)

theorem generic_noMap [Infinite F] {a : Fin 3} (ha : a ≠ 2) :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ e : Six ↪ Fin 9, NoMap a e h} Set.univ := by
  have g (e : Six ↪ Fin 9) : GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | NoMap a e h} Set.univ := by
    apply (imageAtlas F 9 (Fin 3)).genericOn_of_chart_genericIn (piv a e)
    refine ⟨(test a e MvPolynomial.X).det,Zariski.notMem_vanishingIdeal.mpr
      ⟨0,Set.mem_univ _,?_⟩,fun u _ hu => noMap_chart a e u ?_⟩
    · rw [eval_test,test_zero ha,det_one]; exact one_ne_zero
    · rwa [eval_test] at hu
  exact (GenericOn.iInter (isIrreducible_orderedData 9 (Fin 3)) g).mono
    fun _ hh e => Set.mem_iInter.mp hh.2 e

theorem one_sided_zero {h : Input F} (hg : General h) (a b : Fin 3)
    (hm : ∀ e, NoMap a e h) {q : Row F} (hq : q ≠ 0) (D : Matrix (Fin 3) (Fin 3) F)
    (hs : ∀ i, ∃ t : F, (q ⬝ᵥ (h b i).rep) • (D *ᵥ (h a i).rep) = t • (h 2 i).rep) :
    D = 0 := by
  let S := Finset.univ.filter fun i => q ⬝ᵥ (h b i).rep = 0
  have hc : S.card ≤ 2 := by
    simpa [S] using hg.base_bound b b hq 0
  have hl : Fintype.card Six ≤ Sᶜ.card := by
    rw [Finset.card_compl]
    simp only [Six,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hl
  apply hm e D
  intro s
  have hn : q ⬝ᵥ (h b (e s)).rep ≠ 0 := by
    have hp : e s ∈ Sᶜ := he ⟨s,rfl⟩
    simpa [S] using hp
  obtain ⟨t,ht⟩ := hs (e s)
  refine ⟨(q ⬝ᵥ (h b (e s)).rep)⁻¹ * t,?_⟩
  rw [← smul_smul,← ht,inv_smul_smul₀ hn]

/-! ### Eight bilinear evaluations

The ninth row reads the (2,2) entry. The corresponding adjugate column
is a polynomial representative for the one-dimensional kernel of the other rows. -/
abbrev Grid := Fin 3 × Fin 3
def last : Grid := (2,2)
private def chart8 (e : Grid ≃ Fin 9) : Piv :=
  fun a i => if a = 0 then (e.symm i).1 else (e.symm i).2

private def eight {R : Type*} [CommRing R] (e : Grid ≃ Fin 9) (u : NineVars → R) :
    Matrix Grid Grid R :=
  Matrix.of fun s t => if s = last then (if t = last then 1 else 0) else
    coord (chart8 e) u 0 (e s) t.1 * coord (chart8 e) u 1 (e s) t.2

private def reshape {R : Type*} (v : Grid → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => v (i,j)

private def cert {R : Type*} [CommRing R] (M : Matrix Grid Grid R) :=
  M.det * (reshape (M.adjugate *ᵥ Pi.single last 1)).det

private theorem solve {M : Matrix Grid Grid F} {v : Grid → F}
    (h : ∀ s, s ≠ last → (M *ᵥ v) s = 0) :
    M.det • v = (M *ᵥ v) last • (M.adjugate *ᵥ Pi.single last 1) := by
  have he : M *ᵥ v = (M *ᵥ v) last • Pi.single last 1 := by
    ext i
    by_cases hi : i = last
    · simp [hi]
    simp [hi,h i hi]
  have hx := congrArg (M.adjugate *ᵥ ·) he
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at hx
  exact hx

private theorem cert_sound {M : Matrix Grid Grid F} (hc : cert M ≠ 0)
    (v : Grid → F) (h : ∀ s, s ≠ last → (M *ᵥ v) s = 0)
    (hd : (reshape v).det = 0) : v = 0 := by
  obtain ⟨hm,ha⟩ := mul_ne_zero_iff.mp hc
  have eq := solve h
  have he := congrArg (fun u => (reshape u).det) eq
  have scale (c : F) (u : Grid → F) : reshape (c • u) = c • reshape u := rfl
  rw [scale,scale,det_smul,det_smul,hd,mul_zero] at he
  have hz : (M *ᵥ v) last = 0 := by
    by_contra hn
    exact (mul_ne_zero (pow_ne_zero _ hn) ha) he.symm
  rw [hz,zero_smul] at eq
  exact (smul_eq_zero.mp eq).resolve_left hm

private def sample {R : Type*} [CommRing R] (a : Fin 3) (s : Grid) (k : Fin 3) : R :=
  (if s.1 = s.2 ∧ k = 2 ∧ s.1 ≠ 2 then (if a = 0 then 1 else -1) else 0) +
  (if k = (if a = 0 then s.1 else s.2) then 1 else 0)

private def witness (e : Grid ≃ Fin 9) : NineVars → F := fun t =>
  sample t.1 (e.symm t.2.1) ((chart8 e t.1 t.2.1).succAbove t.2.2)

private theorem at_witness (e : Grid ≃ Fin 9) (a : Fin 3) (s : Grid) :
    coord (chart8 e) (witness e : NineVars → F) a (e s) = sample a s := by
  funext j
  obtain rfl | ⟨k,rfl⟩ := Fin.eq_self_or_eq_succAbove (chart8 e a (e s)) j
  · rw [coord,homog_same]
    simp [sample,chart8]
    split_ifs <;> simp_all
  · simp [coord,witness]

private theorem sample_mul (e : Grid ≃ Fin 9) (v : Grid → F) (i j : Fin 3) :
    (eight e (witness e) *ᵥ v) (i,j) =
    if i = j ∧ i ≠ 2 then v (i,i) - v (i,2) + v (2,i) - v last else v (i,j) := by
  by_cases hs : (i,j) = last
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,j) = (2,2) from hs)
    simp only [mulVec,dotProduct,eight,of_apply,last,ite_true]
    rw [Finset.sum_eq_single (2,2)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [mulVec,dotProduct,eight,of_apply,ite_eq_right hs,at_witness]
  fin_cases i <;> fin_cases j <;>
    simp [sample,Fintype.sum_prod_type,Fin.sum_univ_three,last] <;> ring

private theorem cert_witness (e : Grid ≃ Fin 9) :
    cert (eight e (witness e : NineVars → F)) ≠ 0 := by
  let M := eight e (witness e : NineVars → F)
  have hm : M.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hh (i j : Fin 3) := (sample_mul e v i j).symm.trans (congrFun h (i,j))
    have off (i j : Fin 3) (hne : i ≠ j) : v (i,j) = 0 := by simpa [hne] using hh i j
    have hl : v last = 0 := by simpa [last] using hh 2 2
    apply hv
    ext ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 2
      · subst i; exact hl
      simpa [hi,off i 2 hi,off 2 i (Ne.symm hi),hl] using hh i i
    exact off i j hij
  let v : Grid → F := fun t => if t.1 = t.2 then 1 else 0
  have hv : M *ᵥ v = Pi.single last 1 := by
    ext ⟨i,j⟩
    rw [show M = eight e (witness e) from rfl,sample_mul]
    fin_cases i <;> fin_cases j <;> simp [v,last]
  have he := congrArg (M.adjugate *ᵥ ·) hv
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  refine mul_ne_zero hm ?_
  change (reshape (M.adjugate *ᵥ Pi.single last 1)).det ≠ 0
  rw [← he,show reshape (M.det • v) = M.det • (1 : Matrix (Fin 3) (Fin 3) F) by
    ext i j; simp [reshape,v,Matrix.one_apply],det_smul,det_one,mul_one]
  exact pow_ne_zero _ hm

open MvPolynomial in
private theorem eval_cert (e : Grid ≃ Fin 9) (u : NineVars → F) :
    eval u (cert (eight e X)) = cert (eight e u) := by
  let f := eval u
  have h (a i j) : f (coord (chart8 e) X a i j) = coord (chart8 e) u a i j := by
    have he := congrFun (map_homog (eval u) (d := 2) (chart8 e a i)
      (fun k => X (a,i,k))) j
    simpa [coord,Function.comp_def,f] using he
  have he : (eight e X).map f = eight e u := by
    ext s t
    simp [eight,apply_ite f,h]
  change f _ = _
  rw [cert,cert,map_mul,RingHom.map_det,RingHom.map_det]
  simp only [RingHom.mapMatrix_apply,he]
  congr 2
  ext i j
  change f (((eight e X).adjugate *ᵥ Pi.single last 1) (i,j)) = _
  have had : (eight e X).adjugate.map f = ((eight e X).map f).adjugate :=
    f.map_adjugate _
  have hs : f ∘ (Pi.single last 1 : Grid → MvPolynomial NineVars F) = Pi.single last 1 := by
    ext k
    by_cases hk : k = last <;> simp [hk]
  rw [RingHom.map_mulVec,had,he,hs]
  rfl

def EightTest (e : Grid ≃ Fin 9) (h : Input F) :=
  ∀ g : Coeff F, (Matrix.of g).det = 0 →
    (∀ s, s ≠ last → ∑ i, (h 0 (e s)).rep i * (g i ⬝ᵥ (h 1 (e s)).rep) = 0) → g = 0

private theorem eight_chart (e : Grid ≃ Fin 9) (u : NineVars → F)
    (hn : cert (eight e u) ≠ 0) :
    EightTest e ((imageAtlas F 9 (Fin 3)).chart (chart8 e) u) := by
  intro g hd hh
  suffices (fun t : Grid => g t.1 t.2) = 0 from funext fun i => funext fun j =>
    congrFun this (i,j)
  refine cert_sound hn _ ?_ hd
  intro s hs
  obtain ⟨a,ha⟩ := coord_scale (chart8 e) u 0 (e s)
  obtain ⟨b,hb⟩ := coord_scale (chart8 e) u 1 (e s)
  simp only [mulVec,dotProduct,eight,of_apply,ite_eq_right hs,Fintype.sum_prod_type,
    ← ha,← hb,Pi.smul_apply,smul_eq_mul]
  have h := congrArg (fun v => a.val * (b.val * v)) (hh s hs)
  simp only [dotProduct,Finset.mul_sum,mul_zero] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem generic_eight [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ e : Grid ≃ Fin 9, EightTest e h} Set.univ := by
  have g (e : Grid ≃ Fin 9) : GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | EightTest e h} Set.univ := by
    apply (imageAtlas F 9 (Fin 3)).genericOn_of_chart_genericIn (chart8 e)
    refine ⟨cert (eight e MvPolynomial.X),Zariski.notMem_vanishingIdeal.mpr
      ⟨witness e,Set.mem_univ _,?_⟩,fun u _ hu => eight_chart e u ?_⟩
    · rw [eval_cert]; exact cert_witness e
    · rwa [eval_cert] at hu
  exact (GenericOn.iInter (isIrreducible_orderedData 9 (Fin 3)) g).mono
    fun _ hh e => Set.mem_iInter.mp hh.2 e

theorem det_W_zero {q r : Row F} {g : Coeff F} (hg : g ∈ W q r) :
    (Matrix.of g).det = 0 := by
  obtain ⟨f,rfl⟩ := hg
  simp [det_fin_three,present]
  ring

def Satisfies (h : Input F) (T : Ambient F) :=
  ∀ i, ∃ t : F, evaluate (h 0 i).rep (h 1 i).rep T = t • (h 2 i).rep

theorem value_span_not_line {h : Input F} (hg : General h)
    (he : ∀ e, EightTest e h) {q r : Row F} {T : Ambient F}
    (hw : ∀ l, T l ∈ W q r) (ht : T ≠ 0) (hs : Satisfies h T)
    (v : Row F) (hv : v ≠ 0) :
    ¬∀ x y, ∃ t : F, evaluate x y T = t • v := by
  intro hl
  let z := Projectivization.mk F v hv
  obtain ⟨j,hj⟩ : ∃ j : Fin 9, ∀ i, h 2 i = z → i = j := by
    by_cases he' : ∃ i, h 2 i = z
    · obtain ⟨j,hj⟩ := he'
      exact ⟨j,fun i hi => (hg 2).1 (hi.trans hj.symm)⟩
    exact ⟨0,fun i hi => False.elim (he' ⟨i,hi⟩)⟩
  let b : Grid ≃ Fin 9 := finProdFinEquiv
  let e := b.trans (Equiv.swap (b last) j)
  have ej : e last = j := by simp [e]
  apply ht
  funext l
  apply he e _ (det_W_zero (hw l))
  intro s hne
  have hz : evaluate (h 0 (e s)).rep (h 1 (e s)).rep T = 0 := by
    obtain ⟨a,ha⟩ := hs (e s)
    obtain ⟨c,hc⟩ := hl (h 0 (e s)).rep (h 1 (e s)).rep
    by_contra h0
    have hn : a ≠ 0 := by rintro rfl; simp [ha] at h0
    apply hne
    apply e.injective
    rw [ej]
    apply hj
    refine (h 2 (e s)).mk_rep.symm.trans ?_
    apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
    exact ⟨a⁻¹*c,by rw [← smul_smul,← hc,ha,inv_smul_smul₀ hn]⟩
  exact congrFun hz l

/-- A family of rows annihilating the kernel of q is a column times q. -/
private theorem factors {q : Row F} (hq : q ≠ 0) (A : Fin 3 → Row F)
    (h : ∀ x, q ⬝ᵥ x = 0 → ∀ l, A l ⬝ᵥ x = 0) :
    ∃ w : Row F, ∀ l, A l = w l • q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  change q i ≠ 0 at hi
  refine ⟨fun l => A l i / q i,fun l => ?_⟩
  funext j
  have e := h (q i • Pi.single j 1 - q j • Pi.single i 1)
    (by simp [dotProduct_sub,dotProduct_smul,mul_comm]) l
  simp [dotProduct_sub,dotProduct_smul] at e
  simp only [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  apply (eq_div_iff hi).mpr
  rw [mul_comm,sub_eq_zero.mp e,mul_comm]

private theorem tensor_zero {q r : Row F} {f : Eighteen F}
    (he : ∀ x y, evaluate x y (tensor q r f) = 0) : tensor q r f = 0 := by
  funext l i j
  have h := congrFun (he (Pi.single i 1) (Pi.single j 1)) l
  simpa [evaluate,Pi.single_apply] using h

def RegularInput (h : Input F) : Prop :=
  General h ∧ (∀ e, EightTest e h) ∧ (∀ e, NoMap 0 e h) ∧ (∀ e, NoMap 1 e h)

theorem generic_regularInput [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology {h | RegularInput h} Set.univ := by
  have hi := isIrreducible_orderedData (F := F) 9 (Fin 3)
  exact GenericOn.inter hi generic_general (GenericOn.inter hi generic_eight
    (GenericOn.inter hi (generic_noMap (a := 0) (by decide)) (generic_noMap (a := 1) (by decide))))

theorem RegularInput.nonexceptional {h : Input F} (hg : RegularInput h)
    {q r : Row F} (hq : q ≠ 0) (hr : r ≠ 0) {f : Eighteen F}
    (ht : tensor q r f ≠ 0) (hs : Satisfies h (tensor q r f)) :
    (∀ v : Row F, v ≠ 0 → ¬∀ x y, ∃ t : F, evaluate x y (tensor q r f) = t • v) ∧
    (∃ x, q ⬝ᵥ x = 0 ∧ ∃ l, (f l).1 ⬝ᵥ x ≠ 0) ∧
    (∃ y, r ⬝ᵥ y = 0 ∧ ∃ l, (f l).2 ⬝ᵥ y ≠ 0) := by
  refine ⟨value_span_not_line hg.1 hg.2.1 (q := q) (r := r) (fun l => ⟨f l,rfl⟩) ht hs,?_,?_⟩
  · by_contra! hh
    obtain ⟨w,hw⟩ := factors hq (fun l => (f l).1) hh
    let D := Matrix.of fun l => w l • r - (f l).2
    have he (x y : Row F) : evaluate x y (tensor q r f) = (q ⬝ᵥ x) • (D *ᵥ y) := by
      funext l
      rw [eval_tensor,hw l]
      simp only [Pi.smul_apply,smul_eq_mul,mulVec]
      rw [show D l = w l • r - (f l).2 from rfl, sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
      ring
    have hd := one_sided_zero hg.1 1 0 hg.2.2.2 hq D (fun i => by rw [← he]; exact hs i)
    exact ht (tensor_zero fun x y => by rw [he,hd,zero_mulVec,smul_zero])
  · by_contra! hh
    obtain ⟨w,hw⟩ := factors hr (fun l => (f l).2) hh
    let A := Matrix.of fun l => (f l).1 - w l • q
    have he (x y : Row F) : evaluate x y (tensor q r f) = (r ⬝ᵥ y) • (A *ᵥ x) := by
      funext l
      rw [eval_tensor,hw l]
      simp only [Pi.smul_apply,smul_eq_mul,mulVec]
      rw [show A l = (f l).1 - w l • q from rfl, sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
      ring
    have ha := one_sided_zero hg.1 0 1 hg.2.2.1 hr A (fun i => by rw [← he]; exact hs i)
    exact ht (tensor_zero fun x y => by rw [he,ha,zero_mulVec,smul_zero])

/-! ### Independent input directions, with pivots held fixed -/

private theorem hit {q x : Row F} {i : Fin 3} (hx : x i = 1) (hq : q ≠ 0)
    (h : q ⬝ᵥ x = 0) (a : F) : ∃ v : Row F, v i = 0 ∧ q ⬝ᵥ v = a := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hq
  change q k ≠ 0 at hk
  let u : Row F := (a / q k) • Pi.single k 1
  refine ⟨u - u i • x,by simp [hx],?_⟩
  simp only [dotProduct_sub,dotProduct_smul,h,smul_zero,sub_zero]
  simp [u,div_mul_cancel₀ _ hk]

private theorem base_input {q r x y : Row F} (hx : q ⬝ᵥ x = 0) (hy : r ⬝ᵥ y = 0)
    (z dx dy : Row F) (p : Fin 3) (f : Eighteen F) (t : F) :
    equations q r (x + t • dx) (y + t • dy) z p f =
      t • basePart (fun l => (f l).1 ⬝ᵥ x) (fun l => (f l).2 ⬝ᵥ y) z p
        ![q ⬝ᵥ dx,r ⬝ᵥ dy] + t^2 • equations q r dx dy z p f := by
  unfold equations basePart
  simp only [LinearMap.comp_apply,← map_smul,← map_add]
  apply congrArg (project z p)
  ext l
  simp [eval_tensor,dotProduct_add,dotProduct_smul,hx,hy]
  ring

def Transverse (q r x y z : Row F) (f : Eighteen F) :=
  evaluate x y (tensor q r f) ≠ 0 ∨
    (q ⬝ᵥ x = 0 ∧ r ⬝ᵥ y = 0 ∧
      det3 (fun l => (f l).1 ⬝ᵥ x) (fun l => (f l).2 ⬝ᵥ y) z ≠ 0)

/-- An exact polynomial expansion at a zero, valid even over finite fields. -/
theorem input_direction {q r x y z : Row F} {f : Eighteen F} {i j p : Fin 3}
    (hq : q ≠ 0) (hr : r ≠ 0) (xi : x i = 1) (yj : y j = 1) (zp : z p = 1)
    (hs : equations q r x y z p f = 0) (ht : Transverse q r x y z f) (v : Fin 2 → F) :
    ∃ dx dy dz : Row F, dx i = 0 ∧ dy j = 0 ∧ dz p = 0 ∧
      ∃ w : Fin 2 → F, ∀ t : F,
        equations q r (x + t • dx) (y + t • dy) (z + t • dz) p f =
          t • v + t^2 • w := by
  rcases ht with hn | ⟨hx,hy,hi⟩
  · obtain ⟨a,ha⟩ := (project_zero zp (evaluate x y (tensor q r f))).mp hs
    have h0 : a ≠ 0 := by rintro rfl; simp [ha] at hn
    refine ⟨0,0,p.insertNth 0 (fun k => -(v k / a)),rfl,rfl,by simp,0,?_⟩
    intro t
    ext k
    simp [equations,ha,project,zp]
    field_simp
    ring
  · obtain ⟨u,hu⟩ := basePart_surjective zp hi v
    obtain ⟨dx,hx0,hdx⟩ := hit xi hq hx (u 0)
    obtain ⟨dy,hy0,hdy⟩ := hit yj hr hy (u 1)
    refine ⟨dx,dy,0,hx0,hy0,rfl,equations q r dx dy z p f,?_⟩
    intro t
    rw [smul_zero,add_zero,base_input hx hy,hdx,hdy,
      show ![u 0,u 1] = u by ext k; fin_cases k <;> rfl,hu]

/-- For a fixed input, use the base block formula only on J. All rows outside
J remain in the codomain, including those at other base tracks. -/
theorem restricted_simple {V : Type*} (J : Finset (Fin 9))
    (D B : V → Fin 9 → Fin 2 → F) (hd : Function.Bijective D)
    (a d z : Tracks F) (p : Fin 9 → Fin 3)
    (hz : ∀ i ∈ J, z i (p i) = 1) (hi : ∀ i ∈ J, det3 (a i) (d i) (z i) ≠ 0)
    (he : ∀ v i, i ∈ J → D v i = basePart (a i) (d i) (z i) (p i) (B v i)) :
    Function.Bijective (fun v : {v // ∀ i ∈ J, B v i = 0} =>
      fun i : {i // i ∉ J} => D v.val i.val) := by
  apply restricted_bijective J D B hd
  intro v i h
  rw [he v i h,basePart_zero (hz i h) (hi i h)]

/-! ### Projective solutions, including the base rows -/

/-- Unlike Bundle.Solves, no nonvanishing requirement on the track values. -/
def zeros (h : Input F) : Set (Triple F) := {p | p ∈ M F ∧ Satisfies h p.2.2.rep}

def base (h : Input F) (i : Fin 9) (p : Triple F) : Prop :=
  p.1.rep ⬝ᵥ (h 0 i).rep = 0 ∧ p.2.1.rep ⬝ᵥ (h 1 i).rep = 0

def stratum (h : Input F) (J : Finset (Fin 9)) : Set (Triple F) :=
  {p ∈ zeros h | ∀ i ∈ J, base h i p}

theorem ordinary_mem {h : Input F} {p : Triple F} (hp : Solves h p) :
    p ∈ zeros h ∧ ∀ i, ¬ base h i p := by
  refine ⟨⟨hp.1,fun i => ?_⟩,fun i hi => (hp.2 i).1 hi.1⟩
  obtain ⟨a,ha⟩ := (hp.2 i).2.2
  exact ⟨a.val,ha⟩

theorem RegularInput.triple {h : Input F} (hg : RegularInput h)
    (p : Triple F) (i j k : Fin 9) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬(base h i p ∧ base h j p ∧ base h k p) :=
  fun e => hg.1.no_three 0 p.1.rep_ne_zero i j k hij hik hjk ⟨e.1.1,e.2.1.1,e.2.2.1⟩

theorem RegularInput.empty_of_three {h : Input F} (hg : RegularInput h)
    {J : Finset (Fin 9)} (hj : 2 < J.card) : stratum h J = ∅ := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hj
  exact Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
    hg.triple p i j k hij hik hjk ⟨hp.2 i hi,hp.2 j hj,hp.2 k hk⟩

/-- Every zero has a presentation. The restriction assertions hold for
every such presentation, without choosing a gauge. -/
theorem RegularInput.at_zero {h : Input F} (hg : RegularInput h)
    {p : Triple F} (hp : p ∈ zeros h) :
    (∃ f, tensor p.1.rep p.2.1.rep f = p.2.2.rep) ∧
    (∀ v : Row F, v ≠ 0 → ¬∀ x y, ∃ t : F, evaluate x y p.2.2.rep = t • v) ∧
    ∀ f, tensor p.1.rep p.2.1.rep f = p.2.2.rep →
      (∃ x, p.1.rep ⬝ᵥ x = 0 ∧ ∃ l, (f l).1 ⬝ᵥ x ≠ 0) ∧
      (∃ y, p.2.1.rep ⬝ᵥ y = 0 ∧ ∃ l, (f l).2 ⬝ᵥ y ≠ 0) := by
  refine ⟨?_,value_span_not_line hg.1 hg.2.1 (q := p.1.rep) (r := p.2.1.rep)
    hp.1 p.2.2.rep_ne_zero hp.2,?_⟩
  · have hh : ∀ l, ∃ a, present p.1.rep p.2.1.rep a = p.2.2.rep l := hp.1
    choose f hf using hh
    exact ⟨f,funext hf⟩
  · intro f he
    exact (hg.nonexceptional p.1.rep_ne_zero p.2.1.rep_ne_zero (f := f)
      (he.symm ▸ p.2.2.rep_ne_zero) (he.symm ▸ hp.2)).2

/-- The eighteen input residuals can be prescribed simultaneously at a
transverse solution. This assertion concerns motion of the input only. -/
theorem all_input_directions {q r : Row F} {x y z : Tracks F} {f : Eighteen F}
    {i j p : Fin 9 → Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (xi : ∀ s, x s (i s) = 1) (yj : ∀ s, y s (j s) = 1) (zp : ∀ s, z s (p s) = 1)
    (hs : ∀ s, equations q r (x s) (y s) (z s) (p s) f = 0)
    (ht : ∀ s, Transverse q r (x s) (y s) (z s) f) (v : Fin 9 → Fin 2 → F) :
    ∃ dx dy dz : Tracks F, ∃ w : Fin 9 → Fin 2 → F, ∀ s,
      dx s (i s) = 0 ∧ dy s (j s) = 0 ∧ dz s (p s) = 0 ∧ ∀ t : F,
      equations q r (x s + t • dx s) (y s + t • dy s) (z s + t • dz s) (p s) f =
        t • v s + t^2 • w s := by
  choose dx dy dz hd using fun s =>
    input_direction hq hr (xi s) (yj s) (zp s) (hs s) (ht s) (v s)
  choose w hw using fun s => (hd s).2.2.2
  exact ⟨dx,dy,dz,w,fun s => ⟨(hd s).1,(hd s).2.1,(hd s).2.2.1,hw s⟩⟩

end Unlabeled.Boundary
