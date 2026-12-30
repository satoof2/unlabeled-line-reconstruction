module

public import Unlabeled.TransferWorld
public import Unlabeled.Lifts
public import Unlabeled.Perm
public import Unlabeled.RelativeFiber
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Projectivization.Independence

@[expose] public noncomputable section
namespace Unlabeled.TenIncidence
open Matrix MvPolynomial Zariski
open Topology
open scoped MatrixGroups Classical
open Transfer (Data Pivot Idx chart variety actual hvect hvect_rep)

abbrev J := Fin 3
abbrev P := Equiv.Perm (Fin 4)
abbrev E := Fin 2 × Fin 2
abbrev Triple (K : Type) [Field K] := J → Camera K
abbrev V (n : ℕ) := SourceVar n J
abbrev Q (n : ℕ) := SourcePivot n J
variable {K : Type} [Field K]

def normal (c : Camera K) (a : Pivot 3) (j : J) (i : Fin 4) : MvPolynomial (Idx 3) K :=
  ∑ k, C (c.matrix k i) * hvect a j k

theorem normal_spec (c : Camera K) (a : Pivot 3) (j : J) (x : Idx 3 → K) :
    let n := eval x ∘ normal c a j
    n ≠ 0 ∧ LinearMap.ker (dotProductBilin K K n) = backproj c (chart a x j 0) := by
  intro n
  have he : n = c.matrixᵀ *ᵥ (eval x ∘ hvect a j) := by
    ext i; simp [n,normal,mulVec,dotProduct]
  obtain ⟨u,hu⟩ := hvect_rep a x j
  have hn : eval x ∘ hvect a j ≠ 0 := by
    rw [← hu]; exact smul_ne_zero u.ne_zero (chart a x j 0).rep_ne_zero
  rw [he]
  refine ⟨transpose_mulVec_ne_zero c.rank_matrix hn,?_⟩
  rw [← backproj_mk c.rank_matrix hn,c.mk'_matrix]
  congr 1
  exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨u,hu⟩).trans
    (chart a x j 0).mk_rep

def meetNum {R : Type} [CommRing R] (p : P) (a b : Fin 4 → R) (k : E) : R :=
  let i := p k.2.castSucc.castSucc
  if k.1 = 0 then a (p 3)*b i - a i*b (p 3) else a i*b (p 2) - a (p 2)*b i

def meetDen {R : Type} [CommRing R] (p : P) (a b : Fin 4 → R) :=
  a (p 2)*b (p 3) - a (p 3)*b (p 2)

def Regular (d : Triple K) (h : Data K 3) :=
  backproj (d 0) (h 0 0) ≠ backproj (d 1) (h 1 0)

def Lift (d : Triple K) (p : P) (w : E → K) (h : Data K 3) :=
  ∀ j, ∃ hv : Visible (d j) (lineChart p w), imageLine _ _ hv = h j 0

theorem Lift.actual_mem {d : Triple K} {p : P} {w : E → K} {h : Data K 3}
    (hl : Lift d p w h) : h ∈ variety d := by
  let := (Transfer.atlas K 3).topology
  apply subset_closure (s := actual (d 0) (d 1) (d 2))
  refine ⟨lineChart p w,?_⟩
  have e : Transfer.cams (d 0) (d 1) (d 2) = d := by funext i; fin_cases i <;> rfl
  rw [e]; exact hl

theorem recover (d : Triple K) (p : P) (a : Pivot 3) (x : Idx 3 → K) (w : E → K)
    (hl : Lift d p w (chart a x)) (hr : Regular d (chart a x)) :
    let A := normal (d 0) a 0
    let B := normal (d 1) a 1
    eval x (meetDen p A B) ≠ 0 ∧
      ratMap (meetNum p A B) (fun _ => meetDen p A B) x = w := by
  have H (j : J) : lineInPlane (eval x ∘ normal (d j) a j) p w := by
    obtain ⟨hv,he⟩ := hl j
    rw [← lineChart_le_ker_iff,(normal_spec _ _ _ _).2]
    exact (imageLine_eq_iff_le_backproj hv _).mp he
  obtain ⟨h0,h1,h2,h3,h4⟩ := lineInPlane_cramer (normal_spec (d 0) a 0 x).1
    (normal_spec (d 1) a 1 x).1
    (by rw [(normal_spec _ _ _ _).2,(normal_spec _ _ _ _).2]; exact hr) (H 0) (H 1)
  refine ⟨by simpa [meetDen] using h0,?_⟩
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [ratMap,meetNum,meetDen] <;>
    first | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm

theorem regular_dim [Infinite K] (d e : Triple K) (p : P)
    (hd : Function.Injective fun j => (d j).center)
    (he : Function.Injective fun j => (e j).center)
    (hne : ¬ ∃ g : PGL(4,K), g • d = e) :
    zdim {w | ∃ h ∈ variety e, Lift d p w h ∧ Regular d h} ≤ 3 := by
  let T := fun a : Pivot 3 => {w | ∃ x : Idx 3 → K, chart a x ∈ variety e ∧
    Lift d p w (chart a x) ∧ Regular d (chart a x)}
  refine zdim_le_of_subset_iUnion (T := T) ?_ ?_
  · rintro w ⟨h,hm,hl,hr⟩
    obtain ⟨a,x,rfl⟩ := (Transfer.atlas K 3).cover h
    exact Set.mem_iUnion.mpr ⟨a,x,hm,hl,hr⟩
  intro a
  let A := normal (d 0) a 0
  let B := normal (d 1) a 1
  let S := {x : Idx 3 → K | chart a x ∈ variety d ∩ variety e ∧ eval x (meetDen p A B) ≠ 0}
  refine (zdim_le_of_subset_image (num := meetNum p A B) (den := fun _ => meetDen p A B)
    (S := S) (fun _ hx _ => hx.2) ?_).trans
    ((zdim_mono (S := S) (T := chart a ⁻¹' (variety d ∩ variety e)) (fun _ hx => hx.1)).trans (Transfer.zdim_variety_inter_le_three hd he hne a))
  rintro w ⟨x,hx,hl,hr⟩
  obtain ⟨hn,hw⟩ := recover d p a x w hl hr
  exact ⟨x,⟨⟨hl.actual_mem,hx⟩,hn⟩,hw⟩


abbrev Frame := Fin 2 × Fin 4

def test {σ : Type} (c : Camera K) (v : Fin 4 → K)
    (u w : Fin 4 → MvPolynomial σ K) :=
  let M := c.matrix.map (C : K →+* MvPolynomial σ K)
  ((M *ᵥ u) ⨯₃ (M *ᵥ w)) ⬝ᵥ (C ∘ (c.matrix *ᵥ v))

theorem eval_test {σ : Type} (c : Camera K) (v : Fin 4 → K)
    (u w : Fin 4 → MvPolynomial σ K) (x : σ → K) :
    eval x (test c v u w) =
      imageVec c.matrix (eval x ∘ u) (eval x ∘ w) ⬝ᵥ (c.matrix *ᵥ v) := by
  let M := c.matrix.map (C : K →+* MvPolynomial σ K)
  have e (b : Fin 4 → MvPolynomial σ K) :
      eval x ∘ (M *ᵥ b) = c.matrix *ᵥ (eval x ∘ b) := by
    ext i; simp [M,mulVec,dotProduct]
  have h := map_cross (eval x) (M *ᵥ u) (M *ᵥ w)
  rw [e,e] at h
  unfold test
  simp only [dotProduct,map_sum,map_mul,Function.comp_apply,eval_C]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * (c.matrix *ᵥ v) i) (congrFun h i)

theorem plane_test (c : Camera K) {L : Line K} {u w : Fin 4 → K} (hb : L.IsBasis u w)
    (hv : Visible c L) (v : Fin 4 → K) :
    v ∈ backproj c (imageLine c L hv) ↔ imageVec c.matrix u w ⬝ᵥ (c.matrix *ᵥ v) = 0 := by
  have he : ∃ h, imageLine c L hv = Projectivization.mk K (imageVec c.matrix u w) h := by
    have h : Visible (Camera.mk' c.matrix c.rank_matrix) L := by rwa [c.mk'_matrix]
    have e := imageLine_mk c.rank_matrix hb h
    exact ⟨_,by simpa only [c.mk'_matrix] using e⟩
  obtain ⟨h,e⟩ := he
  rw [e]
  have eq := backproj_mk c.rank_matrix h
  rw [c.mk'_matrix] at eq
  rw [eq]
  change (c.matrixᵀ *ᵥ imageVec c.matrix u w) ⬝ᵥ v = 0 ↔ _
  suffices (c.matrixᵀ *ᵥ imageVec c.matrix u w) ⬝ᵥ v =
      imageVec c.matrix u w ⬝ᵥ (c.matrix *ᵥ v) by rw [this]
  simp only [mulVec,dotProduct,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem avoid_center [Infinite K] (c b : Camera K) (hd : c.center ≠ b.center) (p : P) :
    ∃ v ∈ b.center, test c v (lineU p X) (lineV p X) ≠ 0 := by
  obtain ⟨y,hy⟩ := Transfer.good_nonempty hd hd
  obtain ⟨L,⟨hv,_,he,_⟩,_⟩ := existsUnique_line_of_distinct_centers
    (hy.1.2.2.1 0) (hy.1.2.2.2 0)
  obtain ⟨v,hb,hn⟩ : ∃ v ∈ b.center, v ∉ backproj c (y 0 0) := by
    by_contra! h
    exact hy.1.2.2.1 0 (fun _ hv => h _ hv)
  rw [← he] at hn
  obtain ⟨u,w,hw⟩ := L.exists_isBasis
  have H := mt (plane_test c hw hv v).mpr hn
  let U : Fin 4 → MvPolynomial Frame K := fun i => X (0,i)
  let W : Fin 4 → MvPolynomial Frame K := fun i => X (1,i)
  have ev (x : Frame → K) : eval x ∘ U = fun i => x (0,i) := by ext; simp [U]
  have ew (x : Frame → K) : eval x ∘ W = fun i => x (1,i) := by ext; simp [W]
  have ht : test c v U W ≠ 0 := by
    intro h
    have e := eval_test c v U W (fun ij => ![u,w] ij.1 ij.2)
    rw [h,map_zero,ev,ew] at e
    exact H e.symm
  have hm : minor U W (p 0) (p 1) ≠ 0 := by
    intro h
    have e := map_minor (eval (fun ij : Frame => ![lineU p (0 : E → K),lineV p 0] ij.1 ij.2))
      U W (p 0) (p 1)
    rw [h,map_zero,ev,ew] at e
    simp [minor,lineU,lineV] at e
  obtain ⟨x,hx⟩ : ∃ x, eval x (test c v U W * minor U W (p 0) (p 1)) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero ht hm (MvPolynomial.funext fun x => by rw [h x,map_zero])
  rw [map_mul,eval_test,map_minor] at hx
  have hi := linearIndependent_iff_exists_minor.mpr ⟨p,right_ne_zero_of_mul hx⟩
  let M := Line.ofBasis _ _ hi
  have hM := Line.ofBasis_isBasis _ _ hi
  obtain ⟨s,hs⟩ := (mem_range_lineChart_iff hM p).mpr (right_ne_zero_of_mul hx)
  have hs' : M.IsBasis (lineU p s) (lineV p s) := by unfold M; rw [← hs]; exact lineChart_isBasis p s
  have hg := left_ne_zero_of_mul hx
  have hnz : imageVec c.matrix (eval x ∘ U) (eval x ∘ W) ≠ 0 := by
    intro h; exact hg (by rw [h,zero_dotProduct])
  have hvis : Visible c M := by
    have h := (visible_mk'_iff c.rank_matrix hM).mpr hnz
    rwa [c.mk'_matrix] at h
  refine ⟨v,hb,fun hz => hg ?_⟩
  apply (plane_test c hM hvis v).mp
  apply (plane_test c hs' hvis v).mpr
  have e := eval_test c v (lineU p X) (lineV p X) s
  rw [hz,map_zero,map_lineU,map_lineV,eval_comp_X] at e
  exact e.symm

theorem exceptional_dim [Infinite K] (d : Triple K) (p : P)
    (hd : (d 0).center ≠ (d 1).center) :
    zdim {w | ∃ h, Lift d p w h ∧ ¬ Regular d h} ≤ 3 := by
  obtain ⟨v,hv,hp⟩ := avoid_center _ _ hd p
  let S := {w | ∃ h, Lift d p w h ∧ ¬ Regular d h}
  rcases S.eq_empty_or_nonempty with he|hs
  · change zdim S ≤ 3; simp [he]
  have hz : test (d 0) v (lineU p X) (lineV p X) ∈ vanishingIdeal K S := by
    apply mem_vanishingIdeal.mpr
    rintro w ⟨h,hl,hr⟩
    obtain ⟨hw,he⟩ := hl 0
    rw [eval_test,map_lineU,map_lineV,eval_comp_X,← plane_test _ (lineChart_isBasis p w) hw,
      he,not_not.mp hr]
    exact center_le_backproj _ _ hv
  have h := zdim_lt_of_relation isIrred_univ hs
    (fun w _ => subset_zClosure _ (Set.mem_univ w)) hz (by rw [vanishingIdeal_univ]; exact hp)
  rw [zdim_univ,show Nat.card E = 4 by simp [E,Nat.card_eq_fintype_card]] at h
  exact Nat.le_of_lt_succ h


abbrev Nine (K : Type) [Field K] := Scene K 9 J
abbrev Ten (K : Type) [Field K] := Scene K 10 J
abbrev Align := J → LinePerm 9
def first : Fin 9 ↪ Fin 10 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
def prefix9 (s : Ten K) := s.select first
def track (s : Ten K) : Data K 3 := fun j _ => s.ordered j (Fin.last 9)
def cls (d : Triple K) : CameraClass K J := Quotient.mk _ d
def Centers (d : Triple K) := Function.Injective fun j => (d j).center
def Candidate (s t : Nine K) := ∃ τ : Align, t.ordered = relabel τ s.ordered

structure Good (s : Nine K) : Prop where
  centers : Centers s.camera
  allCenters : ∀ t, Candidate s t → Centers t.camera
  finite : {q | ∃ t, Candidate s t ∧ cls t.camera = q}.Finite

def Matches (τ : Align) (s t : Ten K) :=
  (prefix9 t).ordered = relabel τ (prefix9 s).ordered ∧ track s = track t

def Bad (s : Ten K) := ∃ (τ : Align) (t : Ten K), Matches τ s t ∧ cls t.camera ≠ cls s.camera

theorem cls_eq {d e : Triple K} : cls e = cls d ↔ ∃ g : PGL(4,K), g • d = e :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

theorem track_mem (s : Ten K) : track s ∈ variety s.camera := by
  let := (Transfer.atlas K 3).topology
  apply subset_closure (s := actual (s.camera 0) (s.camera 1) (s.camera 2))
  refine ⟨s.world (Fin.last 9),?_⟩
  have e : Transfer.cams (s.camera 0) (s.camera 1) (s.camera 2) = s.camera := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact fun j => ⟨(s.valid j).visible _,rfl⟩

def badLines (s : Nine K) (p : P) : Set (E → K) :=
  {w | ∃ t : Ten K, prefix9 t = s ∧ t.world (Fin.last 9) = lineChart p w ∧ Bad t}

theorem badLines_dim [Infinite K] (s : Nine K) (hs : Good s) (p : P) :
    zdim (badLines s p) ≤ 3 := by
  let B := {q | ∃ t, Candidate s t ∧ cls t.camera = q ∧ q ≠ cls s.camera}
  have hf : B.Finite := hs.finite.subset (by rintro q ⟨t,ht,hq,_⟩; exact ⟨t,ht,hq⟩)
  let := hf.to_subtype
  choose t ht he hn using fun q : B => q.property
  let R := fun q : B => {w | ∃ h ∈ variety (t q).camera, Lift s.camera p w h ∧ Regular s.camera h}
  let Z := {w | ∃ h, Lift s.camera p w h ∧ ¬ Regular s.camera h}
  have hz : zdim Z ≤ 3 := exceptional_dim _ p (hs.centers.ne (by decide))
  have hr : zdim (⋃ q, R q) ≤ 3 := zdim_le_of_subset_iUnion (Set.Subset.refl _) fun q =>
    regular_dim _ _ _ hs.centers (hs.allCenters _ (ht q)) (fun h => hn q ((he q).symm.trans (cls_eq.mpr h)))
  suffices badLines s p ⊆ Z ∪ ⋃ q, R q by
    apply (zdim_mono this).trans
    rw [zdim_union]; exact max_le hz hr
  rintro w ⟨u,hu,hw,τ,v,⟨hm,hv⟩,hne⟩
  subst s
  have hl : Lift (prefix9 u).camera p w (track u) := by
    intro j
    rw [← hw]
    exact ⟨(u.valid j).visible _,rfl⟩
  by_cases h : Regular u.camera (track u)
  · let q : B := ⟨cls v.camera,prefix9 v,⟨τ,hm⟩,rfl,hne⟩
    obtain ⟨g,hg⟩ := cls_eq.mp (show cls (t q).camera = cls v.camera from he q)
    apply Or.inr
    refine Set.mem_iUnion.mpr ⟨q,track u,?_,hl,h⟩
    rw [hv,← hg,Transfer.variety_smul]
    exact track_mem v
  · exact Or.inl ⟨_,hl,h⟩


abbrev Joint := V 10 ⊕ V 10
abbrev Aux := (Fin 4 × Fin 4) ⊕ J

def matrixOf {R : Type} (z : Aux → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => z (.inl (i,j))

def EqualCams (a b : Q 10) (x y : V 10 → K) : Prop :=
  ∃ z : Aux → K, (matrixOf z).det ≠ 0 ∧
    ∀ j, z (.inr j) • chartMat b y j = chartMat a x j * matrixOf z

theorem camera_chart {a : Q 10} {x : V 10 → K} {s : Ten K}
    (hs : s.toSource = (sourceAtlas K 10 J).chart a x) (j : J) :
    ∃ h, s.camera j = Camera.mk' (chartMat a x j) h := by
  refine ⟨((chart_mem_validSet_iff a x).mp ⟨s,hs⟩ j).1,Camera.ext ?_⟩
  exact congrFun (congrArg Prod.snd hs) j

theorem equal_iff {a b : Q 10} {x y : V 10 → K} {s t : Ten K}
    (hs : s.toSource = (sourceAtlas K 10 J).chart a x)
    (ht : t.toSource = (sourceAtlas K 10 J).chart b y) :
    EqualCams a b x y ↔ cls t.camera = cls s.camera := by
  rw [cls_eq]
  have H (G : GL (Fin 4) K) (j : J) :
      Matrix.ProjGenLinGroup.mk G • s.camera j = t.camera j ↔
      ∃ u : Kˣ, u.val • chartMat b y j = chartMat a x j * (G⁻¹).val := by
    obtain ⟨h₁,e₁⟩ := camera_chart hs j
    obtain ⟨h₂,e₂⟩ := camera_chart ht j
    rw [e₁,e₂,mk_smul_camera,Camera.smul_mk',Camera.mk'_eq_iff]
    rfl
  constructor
  · rintro ⟨z,hz,h⟩
    let G := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)).unit
    refine ⟨Matrix.ProjGenLinGroup.mk G⁻¹,funext fun j => (H G⁻¹ j).mpr ?_⟩
    rw [inv_inv]
    have hn : z (.inr j) ≠ 0 := by
      intro he
      have e := h j
      rw [he,zero_smul] at e
      have eq := congrArg (· * (G⁻¹).val) (show 0 = chartMat a x j * G.val from e)
      exact chartMat_ne_zero a x j (by simpa [Matrix.mul_assoc] using eq.symm)
    exact ⟨Units.mk0 _ hn,h j⟩
  · rintro ⟨g,hg⟩
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk G =>
      choose u hu using fun j => (H G j).mp (congrFun hg j)
      refine ⟨Sum.elim (fun ij => (G⁻¹).val ij.1 ij.2) (fun j => (u j).val),?_,hu⟩
      exact isUnit_iff_ne_zero.mp (Matrix.isUnits_det_units G⁻¹)

private theorem all_c {σ ι : Type} [Finite ι] {p : (σ → K) → ι → Prop}
    (h : ∀ i, IsPolyConstructible {x | p x i}) :
    IsPolyConstructible {x | ∀ i, p x i} := by
  simpa only [Set.ofPred_forall] using IsPolyConstructible.iInter
    (S := fun i => {x | p x i}) h

variable [IsAlgClosed K]

theorem equal_constructible (a b : Q 10) :
    IsPolyConstructible {w : Joint → K | EqualCams a b (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
  let L : V 10 → MvPolynomial (Joint ⊕ Aux) K := fun i => X (.inl (.inl i))
  let R : V 10 → MvPolynomial (Joint ⊕ Aux) K := fun i => X (.inl (.inr i))
  let Z : Aux → MvPolynomial (Joint ⊕ Aux) K := fun i => X (.inr i)
  let f (j : J) := Z (.inr j) • chartMat b R j - chartMat a L j * matrixOf Z
  have hc := (IsPolyConstructible.setOf_ne_zero (matrixOf Z).det).inter
    (all_c (p := fun w j => ∀ i k, eval w (f j i k) = 0) fun j =>
      all_c fun i => all_c fun k => IsPolyConstructible.setOf_eq_zero _)
  convert hc.setOf_exists using 1
  ext w
  apply exists_congr
  intro z
  let e := eval (Sum.elim w z)
  have em : (matrixOf Z).map e = matrixOf z := by ext; simp [matrixOf,Z,e]
  have el : e ∘ L = w ∘ Sum.inl := by ext; simp [e,L]
  have er : e ∘ R = w ∘ Sum.inr := by ext; simp [e,R]
  have ef (j : J) : (f j).map e =
      z (.inr j) • chartMat b (w ∘ Sum.inr) j -
      chartMat a (w ∘ Sum.inl) j * matrixOf z := by
    unfold f
    rw [Matrix.map_sub,Matrix.map_mul,em,map_chartMat,el]
    congr 1
    rw [← er,← map_chartMat]
    · ext i k; simp [Z,e]
    · exact map_sub e
  change _ ↔ e (matrixOf Z).det ≠ 0 ∧ ∀ j i k, e (f j i k) = 0
  rw [RingHom.map_det, show e.mapMatrix (matrixOf Z) = matrixOf z from em]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [← sub_eq_zero,← ef]
  exact Matrix.ext_iff.symm

omit [IsAlgClosed K] in
theorem ordered_eq {a b : Q 10} {x y : V 10 → K} {s t : Ten K}
    (hs : s.toSource = (sourceAtlas K 10 J).chart a x)
    (ht : t.toSource = (sourceAtlas K 10 J).chart b y) (j : J) (i k : Fin 10) :
    s.ordered j i = t.ordered j k ↔ chartImage a x j i ⨯₃ chartImage b y j k = 0 := by
  obtain ⟨_,e⟩ := ordered_chart hs j i
  obtain ⟨_,g⟩ := ordered_chart ht j k
  apply not_iff_not.mp
  rw [e,g,← ne_eq,← ne_eq,crossProduct_ne_zero_iff_linearIndependent,
    ← Projectivization.independent_pair_iff_ne,Projectivization.independent_mk_iff_LinearIndependent]

omit [IsAlgClosed K] in
theorem match_iff (τ : Align) {a b : Q 10} {x y : V 10 → K} {s t : Ten K}
    (hs : s.toSource = (sourceAtlas K 10 J).chart a x)
    (ht : t.toSource = (sourceAtlas K 10 J).chart b y) :
    Matches τ s t ↔
      (∀ j i, chartImage a x j (first (τ j i)) ⨯₃ chartImage b y j (first i) = 0) ∧
      (∀ j, chartImage a x j (Fin.last 9) ⨯₃ chartImage b y j (Fin.last 9) = 0) := by
  simp only [← ordered_eq hs ht]
  exact ⟨fun h => ⟨fun j i => (congrFun (congrFun h.1 j) i).symm,
    fun j => congrFun (congrFun h.2 j) 0⟩,fun h =>
    ⟨funext fun j => funext fun i => (h.1 j i).symm,funext fun j => funext fun _ => h.2 j⟩⟩


omit [IsAlgClosed K] in
private theorem cross_c (a b : Q 10) (j : J) (i k : Fin 10) :
    IsPolyConstructible {w : Joint → K |
      chartImage a (w ∘ Sum.inl) j i ⨯₃ chartImage b (w ∘ Sum.inr) j k = 0} := by
  let f : Fin 3 → MvPolynomial Joint K :=
    chartImage a (X ∘ Sum.inl) j i ⨯₃ chartImage b (X ∘ Sum.inr) j k
  have hc := all_c (p := fun w l => eval w (f l) = 0)
    (fun l => IsPolyConstructible.setOf_eq_zero _)
  convert hc using 1
  ext w
  change _ ↔ ∀ l, eval w (f l) = 0
  have h : eval w ∘ f = chartImage a (w ∘ Sum.inl) j i ⨯₃ chartImage b (w ∘ Sum.inr) j k := by
    unfold f
    rw [map_cross,map_chartImage,map_chartImage,← Function.comp_assoc,eval_comp_X,
      ← Function.comp_assoc,eval_comp_X]
  simp only [Set.mem_ofPred_eq,← h]
  exact funext_iff

def branch (a b : Q 10) (τ : Align) : Set (V 10 → K) :=
  {x | ∃ s t : Ten K, s.toSource = (sourceAtlas K 10 J).chart a x ∧
    t.toSource ∈ Set.range ((sourceAtlas K 10 J).chart b) ∧ Matches τ s t ∧
    cls t.camera ≠ cls s.camera}

theorem branch_c (a b : Q 10) (τ : Align) :
    IsPolyConstructible (branch (K := K) a b τ) := by
  have valid (c : Q 10) := (sourceAtlas K 10 J).isPolyConstructible_preimage_of_isOpen c
    isOpen_validSet
  have h1 : IsPolyConstructible {w : Joint → K | ∀ j i,
      chartImage a (w ∘ Sum.inl) j (first (τ j i)) ⨯₃
      chartImage b (w ∘ Sum.inr) j (first i) = 0} :=
    all_c fun j => all_c fun i => cross_c _ _ _ _ _
  have h2 : IsPolyConstructible {w : Joint → K | ∀ j,
      chartImage a (w ∘ Sum.inl) j (Fin.last 9) ⨯₃
      chartImage b (w ∘ Sum.inr) j (Fin.last 9) = 0} :=
    all_c fun j => cross_c _ _ _ _ _
  have hc := ((valid a).preimage_comp (Sum.inl : V 10 → Joint)).inter
    (((valid b).preimage_comp Sum.inr).inter ((h1.inter h2).diff (equal_constructible a b)))
  convert hc.setOf_exists using 1
  ext x
  constructor
  · rintro ⟨s,t,hs,⟨y,hy⟩,hm,hn⟩
    exact ⟨y,⟨s,hs⟩,⟨t,hy.symm⟩,(match_iff τ hs hy.symm).mp hm,
      mt (equal_iff hs hy.symm).mp hn⟩
  · rintro ⟨y,⟨s,hs⟩,⟨t,ht⟩,hm,hn⟩
    exact ⟨s,t,hs,⟨y,ht.symm⟩,(match_iff τ hs ht).mpr hm,mt (equal_iff hs ht).mpr hn⟩

def incidence (a : Q 10) : Set (V 10 → K) :=
  {x | ∃ s : Ten K, s.toSource = (sourceAtlas K 10 J).chart a x ∧ Bad s}

theorem incidence_c (a : Q 10) : IsPolyConstructible (incidence (K := K) a) := by
  have e : incidence (K := K) a = ⋃ b, ⋃ τ, branch a b τ := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s,hs,τ,t,hm,hn⟩
      obtain ⟨b,y,hy⟩ := (sourceAtlas K 10 J).cover t.toSource
      exact ⟨b,τ,s,t,hs,⟨y,hy⟩,hm,hn⟩
    · rintro ⟨b,τ,s,t,hs,_,hm,hn⟩
      exact ⟨s,hs,τ,t,hm,hn⟩
  rw [e]
  exact IsPolyConstructible.iUnion fun b => IsPolyConstructible.iUnion fun τ => branch_c a b τ


def keep : V 9 → V 10
  | .inl (i,k) => .inl (first i,k)
  | .inr j => .inr j

def ninePivot (a : Q 10) : Q 9 := (a.1 ∘ first,a.2)

def join {R : Type} (x : V 9 → R) (w : E → R) : V 10 → R
  | .inl (i,k) => Fin.snoc (α := fun _ => R) (fun j => x (.inl (j,k))) (w k) i
  | .inr j => x (.inr j)

theorem join_keep {R : Type} (x : V 9 → R) (w : E → R) : join x w ∘ keep = x := by
  funext i
  rcases i with ⟨i,k⟩|j
  · simp [join,keep,first]
  · rfl

omit [IsAlgClosed K] in
theorem restore (z : V 10 → K) :
    polyMap (join (C ∘ (z ∘ keep)) X) (fun k => z (.inl (Fin.last 9,k))) = z := by
  funext i
  rcases i with ⟨i,k⟩|j
  · refine Fin.lastCases ?_ (fun r => ?_) i <;> simp only [polyMap,join,Fin.snoc_castSucc,Fin.snoc_last,eval_C,eval_X,Function.comp_apply,keep]
    rfl
  · simp [polyMap,join,keep]

omit [IsAlgClosed K] in
theorem prefix_chart {s : Ten K} {a : Q 10} {z : V 10 → K}
    (h : s.toSource = (sourceAtlas K 10 J).chart a z) :
    (prefix9 s).toSource = (sourceAtlas K 9 J).chart (ninePivot a) (z ∘ keep) := by
  exact congrArg (fun u : Source K 10 J => (u.1 ∘ first,u.2)) h

def restricted (a : Q 10) (O : Set (Source K 9 J)) : Set (V 10 → K) :=
  incidence a ∩ {z | (sourceAtlas K 9 J).chart (ninePivot a) (z ∘ keep) ∈ O}

theorem restricted_c (a : Q 10) {O : Set (Source K 9 J)}
    (ho : IsOpen[(sourceAtlas K 9 J).topology] O) :
    IsPolyConstructible (restricted a O) :=
  (incidence_c a).inter (((sourceAtlas K 9 J).isPolyConstructible_preimage_of_isOpen
    (ninePivot a) ho).preimage_comp keep)

theorem fiber_dim (a : Q 10) {O : Set (Source K 9 J)}
    (good : ∀ s : Nine K, s.toSource ∈ O → Good s) (x : V 9 → K) :
    zdim {z ∈ restricted a O | z ∘ keep = x} ≤ 3 := by
  let T := {z ∈ restricted a O | z ∘ keep = x}
  rcases T.eq_empty_or_nonempty with h|⟨z,⟨⟨s,hs,_⟩,hz⟩,he⟩
  · change zdim T ≤ 3; simp [h]
  have hg := good (prefix9 s) (by rw [prefix_chart hs]; exact hz)
  let p := a.1 (Fin.last 9)
  refine (zdim_mono ?_).trans ((zdim_image_polyMap_le (join (C ∘ x) X)
    (badLines (prefix9 s) p)).trans (badLines_dim _ hg p))
  rintro w ⟨⟨⟨t,ht,hbad⟩,_⟩,hw⟩
  refine ⟨fun k => w (.inl (Fin.last 9,k)),⟨t,?_,?_,hbad⟩,?_⟩
  · apply Scene.toSource_injective
    rw [prefix_chart ht,prefix_chart hs,hw,he]
  · exact congrFun (congrArg Prod.fst ht) (Fin.last 9)
  · rw [← hw]; exact restore w

theorem incidence_dim (a : Q 10) {O : Set (Source K 9 J)}
    (ho : IsOpen[(sourceAtlas K 9 J).topology] O)
    (good : ∀ s : Nine K, s.toSource ∈ O → Good s) :
    zdim (restricted a O) ≤ 69 + 3 := by
  have e : ratMap (fun i => X (keep i) : V 9 → MvPolynomial (V 10) K) (fun _ => 1) =
      fun z => z ∘ keep := by ext; simp [ratMap]
  have H := zdim_le_image_add_of_fiber_le (restricted_c a ho)
    (num := fun i => X (keep i)) (den := fun _ => 1) (a := 3) (by simp)
    (by rw [e]; exact fun x _ => fiber_dim a good x)
  apply H.trans
  apply Nat.add_le_add_right
  apply (zdim_mono (Set.subset_univ _)).trans
  rw [zdim_univ,Nat.card_eq_fintype_card,card_sourceVar]
  decide

theorem avoid_closure (a : Q 10) {O : Set (Source K 9 J)}
    (ho : IsOpen[(sourceAtlas K 9 J).topology] O)
    (good : ∀ s : Nine K, s.toSource ∈ O → Good s) :
    GenericIn (zClosure (restricted a O))ᶜ Set.univ := by
  apply genericIn_compl_of_zdim_lt
  rw [zdim_zClosure,zdim_univ,Nat.card_eq_fintype_card,card_sourceVar]
  exact lt_of_le_of_lt (incidence_dim a ho good) (by decide)


def Safe (s : Ten K) := ∀ (τ : Align) (t : Ten K), Matches τ s t → cls t.camera = cls s.camera

/-- A single nonempty nine-source open controls all last-line competitors.
The chart on the ten-source side is chosen before any exceptional set is removed. -/
theorem generic_safe {O : Set (Source K 9 J)}
    (ho : IsOpen[(sourceAtlas K 9 J).topology] O) (hn : O.Nonempty)
    (good : ∀ s : Nine K, s.toSource ∈ O → Good s) :
    GenericOn (sourceAtlas K 10 J).topology
      {u | ∀ s : Ten K, s.toSource = u → (prefix9 s).toSource ∈ O ∧ Safe s}
      (validSet K 10 J) := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨c,x,hx⟩ := (sourceAtlas K 9 J).cover u
  let a : Q 10 := (Fin.snoc (α := fun _ => P) c.1 (Equiv.refl _),c.2)
  have ha : ninePivot a = c := by
    refine Prod.ext ?_ rfl
    funext i
    simp [ninePivot,a,first]
  have hO := (sourceAtlas K 9 J).isOpen_iff.mp ho c
  obtain ⟨p,hp,sub⟩ := exists_ne_zero_of_isOpen hO (show (sourceAtlas K 9 J).chart c x ∈ O by rwa [hx])
  have hg : GenericIn {z : V 10 → K | (sourceAtlas K 9 J).chart (ninePivot a) (z ∘ keep) ∈ O}
      Set.univ := by
    refine ⟨rename keep p,?_,?_⟩
    · apply notMem_vanishingIdeal.mpr
      exact ⟨join x 0,Set.mem_univ _,by rw [eval_rename,join_keep]; exact hp⟩
    · intro z _ hz
      rw [eval_rename] at hz
      rw [ha]
      exact sub _ hz
  obtain ⟨W,hw,⟨z,_,hz⟩,hs⟩ := genericIn_iff.mp
    (GenericIn.inter isIrred_univ hg (avoid_closure a ho good))
  let := (sourceAtlas K 10 J).topology
  have H := (sourceAtlas K 10 J).isOpen_chart_image a hw
  obtain ⟨v,hv,hval⟩ := dense_iff_inter_open.mp (dense_validSet (F := K) (n := 10) (ι := J))
    _ H ⟨_,z,hz,rfl⟩
  refine ⟨_,H,⟨v,hval,hv⟩,?_⟩
  rintro y ⟨_,w,hw',rfl⟩ s he
  obtain ⟨h₁,h₂⟩ := hs (show w ∈ Set.univ ∩ W from ⟨Set.mem_univ _,hw'⟩)
  refine ⟨by rw [prefix_chart he]; exact h₁,?_⟩
  intro τ t hm
  by_contra hne
  exact h₂ (subset_zClosure _ ⟨⟨s,he,τ,t,hm,hne⟩,h₁⟩)

theorem exclude_other_classes
    (h : GenericOn (sourceAtlas K 9 J).topology
      {u | ∀ s : Nine K, s.toSource = u → Good s} (validSet K 9 J)) :
    GenericOn (sourceAtlas K 10 J).topology
      {u | ∀ s : Ten K, s.toSource = u → Safe s} (validSet K 10 J) := by
  obtain ⟨O,ho,⟨u,_,hu⟩,sub⟩ := h
  apply (generic_safe ho ⟨u,hu⟩ (fun s hs => sub ⟨⟨s,rfl⟩,hs⟩ s rfl)).mono
  exact fun _ hx s he => (hx.2 s he).2

end Unlabeled.TenIncidence

