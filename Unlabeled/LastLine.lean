module
public import Unlabeled.AlignLines
public import Unlabeled.CappedWeight
public import Unlabeled.Complete
import Unlabeled.Extra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.LastLine
open Finset CappedErrors CappedWeight Zariski
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization
variable {n m b c d : ℕ}

section Six
open World GramChart MvPolynomial Extra
-- Retain the two sextuples in the elimination used for CameraDistance.
-- The competing camera need only be valid on the six fixed lines.
section Elimination
variable {A B : Type} [Finite A] [Finite B]
private abbrev PC (P : (A → ℂ) → Prop) := IsPolyConstructible {x | P x}

omit [Finite A] in
private theorem pc_fin {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∃ i, P x i := by
  unfold PC
  rw [show {x | ∃ i, P x i} = ⋃ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iUnion h

omit [Finite A] in
private theorem pc_all {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∀ i, P x i := by
  unfold PC
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iInter h

private theorem pc_ex {P : (A → ℂ) → (B → ℂ) → Prop}
    (h : PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    PC fun x => ∃ y, P x y := h.setOf_exists

private theorem pc_chart {Y I : Type} [Finite I] (T : Atlas ℂ Y I B)
    {P : (A → ℂ) → Y → Prop}
    (h : ∀ i, PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (T.chart i (z ∘ Sum.inr))) :
    PC fun x => ∃ y, P x y := by
  have e : (fun x => ∃ y, P x y) = (fun x => ∃ i y, P x (T.chart i y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨i,z,rfl⟩ := T.cover y
      exact ⟨i,z,hy⟩
    · rintro ⟨i,y,hy⟩
      exact ⟨_,hy⟩
  rw [e]
  exact pc_fin fun i => pc_ex (h i)
omit [Finite A] in
private theorem pc_eq (r s : Fin 12) (f g : Fin 11 → A) :
    PC fun z => (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) := by
  let H := homog (d := 11) r (X (R := ℂ) ∘ f)
  have he (z : A → ℂ) : eval z ∘ H = homog r (z ∘ f) := by
    rw [show H = _ from rfl, map_homog]
    simp [Function.comp_def]
  have e (z : A → ℂ) : (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) ↔
      eval z (H s) ≠ 0 ∧ ∀ i, eval z (X (g i) * H s - H (s.succAbove i)) = 0 := by
    have h (i) := congrFun (he z) i
    simp only [Function.comp_apply] at h
    simp only [map_sub,map_mul,eval_X,sub_eq_zero,h]
    exact mk_eq_projChart_iff (matEquiv ℂ) (v := homog r (z ∘ f))
      (fun h0 => by have hh := congrFun ((matEquiv ℂ).map_eq_zero_iff.mp h0) r; simp at hh) s _
  simp only [e]
  exact (IsPolyConstructible.setOf_ne_zero _).inter
    (pc_all fun _ => IsPolyConstructible.setOf_eq_zero _)

end Elimination

private def bad (j : Fin m) (e f : Fin 6 ↪ Fin n) (z : Source ℂ n (Fin m)) :=
  ∃ d, Match (one (z.1 ∘ e) (z.2 j)) (one (z.1 ∘ f) d) ∧ z.2 j ≠ d

private theorem pc_bad (j : Fin m) (e f : Fin 6 ↪ Fin n) (a : SourcePivot n (Fin m)) :
    IsPolyConstructible ((SA n (Fin m)).chart a ⁻¹' {z | bad j e f z}) := by
  change PC fun x => bad j e f ((SA n (Fin m)).chart a x)
  unfold bad
  refine pc_chart (matAtlas ℂ) fun r => ?_
  let ix : Fin 11 → SourceVar n (Fin m) ⊕ Fin 11 := fun i => Sum.inl (.inr (j,i))
  let v (q : Fin 6 ↪ Fin n) (g : Fin 11 → SourceVar n (Fin m) ⊕ Fin 11) :
      SourceVar 6 Unit → SourceVar n (Fin m) ⊕ Fin 11 :=
    Sum.elim (fun i => Sum.inl (.inl (q i.1,i.2))) (fun i => g i.2)
  exact (pc_match (n := 6) (J := Unit) (a.1 ∘ e,fun _ => a.2 j)
    (a.1 ∘ f,fun _ => r) (v e ix) (v f Sum.inr)).inter (pc_eq (a.2 j) r ix Sum.inr).compl

private theorem avoid (hn : 9 ≤ n) (j : Fin m) (e f : Fin 6 ↪ Fin n) :
    GenericOn (SA n (Fin m)).topology {z | bad j e f z}ᶜ (validSet ℂ n (Fin m)) := by
  refine generic_vary j _ (pc_bad j e f) (PartialFiber.generic_worlds n m) ?_
  intro s hs
  refine (SixAgreement.generic_identifies (by omega : 6 ≤ n) hs.1.1).mono ?_
  rintro _ ⟨⟨c,rfl,u⟩,hc⟩ ⟨d,hm,hd⟩
  have eq : (vary s.toSource j c.point).2 j = c.point := by simp [vary]
  rw [eq] at hm hd
  obtain ⟨D,v,rfl,ho⟩ := (one_match (u.select e)).mp hm
  obtain ⟨σ,hσ,_⟩ := ((u.select e).observation_eq_iff v).mp ho
  exact hd (congrArg Camera.point
    (hc c u rfl (σ.toEmbedding.trans e) f D v (funext hσ)).2.symm)

def Six (s : Scene ℂ n (Fin m)) :=
  ∀ j (e f : Fin 6 ↪ Fin n) (D : Camera ℂ) (v : Valid D (s.world ∘ f)),
    v.ordered = s.ordered j ∘ e → s.camera j = D

theorem generic_six (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (SA n (Fin m)).topology {z | ∀ s : Scene ℂ n (Fin m), s.toSource = z → Six s}
      (validSet ℂ n (Fin m)) := by
  have ir := isIrreducible_validSet (F := ℂ) (n := n) (ι := Fin m)
  apply (GenericOn.iInter ir fun j => GenericOn.iInter ir fun e =>
    GenericOn.iInter ir (avoid hn j e)).mono
  rintro _ ⟨_,ha⟩ s rfl j e f D v he
  by_contra hd
  have ho : v.observation = ((s.valid j).select e).observation := by
    ext y
    rw [Valid.mem_observation,Valid.mem_observation,he]
    rfl
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ha j) e) f
    ⟨D.point,(one_match ((s.valid j).select e)).mpr ⟨D,v,rfl,ho⟩,fun eq => hd (Camera.ext eq)⟩
end Six

section Centers
open Matrix MvPolynomial Module
private abbrev J := Fin 4
private abbrev I := J × J
private abbrev SV (n : ℕ) := SourceVar n J
private def piv : SourcePivot n J := (fun _ => 1,fun _ => 0)

-- Twelve camera equations and the four coordinates of the sum.
private def system {R : Type} [CommRing R] (D : J → Matrix (Fin 3) J R) : Matrix I I R :=
  Matrix.of fun a b => if h : a.2.val < 3 then
    if b.1 = a.1 then D a.1 ⟨a.2.val,h⟩ b.2 else 0
    else if b.2 = a.1 then 1 else 0

private theorem kernel (D : J → Matrix (Fin 3) J ℂ) (x : I → ℂ) :
    system D *ᵥ x = 0 ↔ (∀ j, D j *ᵥ (fun k => x (j,k)) = 0) ∧
      ∀ k, ∑ j, x (j,k) = 0 := by
  have e (j : J) (i : Fin 3) :
      (system D *ᵥ x) (j,i.castSucc) = (D j *ᵥ (fun k => x (j,k))) i := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,system,i.isLt,ite_mul]
  have f (k : J) : (system D *ᵥ x) (k,3) = ∑ j, x (j,k) := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,system,ite_mul]
  constructor
  · intro h
    exact ⟨fun j => funext fun i => by rw [← e,h]; rfl,fun k => by rw [← f,h]; rfl⟩
  · rintro ⟨h,g⟩
    funext ⟨j,i⟩
    cases i using Fin.lastCases with
    | last => exact (f j).trans (g j)
    | cast i => exact (e j i).trans (congrFun (h j) i)

private def sample (j : J) : Matrix (Fin 3) J ℂ :=
  Matrix.of fun i k => if k = i.castSucc then 1 else if k = 3 ∧ j = i.castSucc then -1 else 0

private theorem witness : (system sample).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  suffices ∀ x, system sample *ᵥ x = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (this _ (by rw [mulVec_sub,h,sub_self]))
  intro x hx
  obtain ⟨h,g⟩ := (kernel _ _).mp hx
  have a (j : J) (i : Fin 3) : x (j,i.castSucc) = if j = i.castSucc then x (j,3) else 0 := by
    have t := congrFun (h j) i
    fin_cases i <;> fin_cases j <;>
      simp [sample,mulVec,dotProduct,Fin.sum_univ_four] at t ⊢ <;> linear_combination t
  have z (i : Fin 3) : x (i.castSucc,3) = 0 := by simpa [a] using g i.castSucc
  have t : x (3,3) = 0 := by simpa [Fin.sum_univ_castSucc,z] using g 3
  have w (j : J) : x (j,3) = 0 := by cases j using Fin.lastCases <;> [exact t; apply z]
  funext ⟨j,k⟩
  cases k using Fin.lastCases with
  | last => exact w j
  | cast i => simp [a,w]
private def test {R : Type} [CommRing R] (x : SV n → R) := system (chartMat piv x)

private theorem evaluate (x : SV n → ℂ) :
    eval x (test X).det = (test x).det := by
  rw [RingHom.map_det]
  congr 1
  have e (j : J) : (chartMat piv X j).map (eval x) = chartMat piv x j := by
    rw [map_chartMat,eval_comp_X]
  ext a b
  change eval x (test X a b) = test x a b
  simp only [test,system,of_apply]
  split
  · split
    · exact congrArg (fun D : Matrix (Fin 3) J ℂ => D ⟨a.2.val,by assumption⟩ b.2) (e a.1)
    · exact map_zero _
  · split <;> simp

private theorem nonzero (n : ℕ) : ∃ x : SV n → ℂ, (test x).det ≠ 0 := by
  let f (j : J) := (matEquiv ℂ).symm (sample j)
  let x : SV n → ℂ := Sum.elim (fun _ => 0) (fun u => f u.1 u.2.succ)
  have hf (j : J) : f j 0 = 1 := by rfl
  have hm : chartMat piv x = sample := by
    funext j
    have hh : homog (d := 11) 0 (fun k => f j k.succ) = f j := by
      ext l
      cases l using Fin.cases
      · simp [hf]
      · next k => simpa only [Fin.succAbove_zero] using homog_succAbove (d := 11) 0 (fun k => f j k.succ) k
    change matEquiv ℂ (homog (d := 11) 0 (fun k => f j k.succ)) = sample j
    rw [hh]
    exact (matEquiv ℂ).apply_symm_apply _
  exact ⟨x,by unfold test; rw [hm]; exact witness⟩

def Independent (s : Scene ℂ n (Fin 4)) :=
  ∀ P : Submodule ℂ (Fin 4 → ℂ), finrank ℂ P = 3 → ¬ ∀ j, (s.camera j).center ≤ P

private theorem independent_of_test {x : SV n → ℂ} {s : Scene ℂ n J}
    (h : s.toSource = (sourceAtlas ℂ n J).chart piv x) (hn : (test x).det ≠ 0) :
    Independent s := by
  have hr := (chart_mem_validSet_iff piv x).mp ⟨s,h⟩
  have hc (j : J) : s.camera j = Camera.mk' (chartMat piv x j) (hr j).1 := by
    rw [sourceAtlas_chart] at h
    exact Camera.ext (congrFun (congrArg Prod.snd h) j)
  intro P hp ha
  have ex (j : J) : ∃ v ∈ (s.camera j).center, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot (p := (s.camera j).center) ?_
    intro he
    have h1 := (s.camera j).finrank_center
    rw [he] at h1
    simp at h1
  choose v hv nz using ex
  let w : J → P := fun j => ⟨v j,ha j (hv j)⟩
  have li : LinearIndependent ℂ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a eq j
    let y : I → ℂ := fun p => a p.1 * v p.1 p.2
    have hy : test x *ᵥ y = 0 := by
      apply (kernel _ _).mpr
      constructor
      · intro i
        have hi := hv i
        rw [hc,Camera.center_mk',LinearMap.mem_ker,Matrix.mulVecLin_apply] at hi
        change chartMat piv x i *ᵥ (a i • v i) = 0
        rw [mulVec_smul,hi,smul_zero]
      · intro k
        have he := congrArg (fun z : P => z.val k) eq
        simpa [Submodule.coe_sum,Finset.sum_apply,w,y] using he
    have he : a j • v j = 0 := funext fun k =>
      congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn hy) (j,k)
    exact (smul_eq_zero.mp he).resolve_right (nz j)
  have hh := li.fintype_card_le_finrank
  simp [J,hp] at hh

private theorem generic_independent (n : ℕ) :
    GenericOn (sourceAtlas ℂ n J).topology
      {z | ∀ s : Scene ℂ n J, s.toSource = z → Independent s} (validSet ℂ n J) := by
  let S := sourceAtlas ℂ n J
  let U : Set (Source ℂ n J) := {z | ∀ s : Scene ℂ n J, s.toSource = z → Independent s}
  have g : GenericOn S.topology U Set.univ := by
    apply S.genericOn_of_chart_genericIn piv
    obtain ⟨x,hx⟩ := nonzero n
    refine ⟨(test X).det,Zariski.notMem_vanishingIdeal.mpr
      ⟨x,Set.mem_univ _,by rwa [evaluate]⟩,?_⟩
    intro y _ hy s hs
    rw [evaluate] at hy
    exact independent_of_test hs hy
  obtain ⟨O,ho,⟨u,_,hu⟩,sub⟩ := g
  let := S.topology
  obtain ⟨v,hv,hv'⟩ := dense_validSet.inter_open_nonempty O ho ⟨u,hu⟩
  exact ⟨O,ho,⟨v,hv',hv⟩,fun _ h => sub ⟨trivial,h.2⟩⟩

def Four (s : Scene ℂ n (Fin m)) := ∀ e : Fin 4 ↪ Fin m, Independent (OneCharge.restrict s e)

theorem generic_four (n m : ℕ) :
    GenericOn (sourceAtlas ℂ n (Fin m)).topology
      {z | ∀ s : Scene ℂ n (Fin m), s.toSource = z → Four s} (validSet ℂ n (Fin m)) := by
  apply (GenericOn.iInter isIrreducible_validSet fun e : Fin 4 ↪ Fin m =>
    PartialFiber.generic_cut e 0 (generic_independent n)).mono
  rintro _ ⟨_,h⟩ s rfl e
  exact Set.mem_iInter.mp h e (OneCharge.restrict s e) rfl
end Centers

section Planes
open DecoderRestriction
variable {F : Type} [Field F]
def Planes (s : Scene F n (Fin m)) : Prop :=
  ∀ j l, j ≠ l → ∀ i, backproj (s.camera j) (s.ordered j i) ≠
    backproj (s.camera l) (s.ordered l i)

theorem generic_planes [Infinite F] (hn : 9 ≤ n) (hm : 3 ≤ m) :
    Prefix.Prescribed {p : Src F n m | ∀ s : Scene F n (Fin m), s.toSource = p → Planes s} := by
  have h := GenericOn.iInter isIrreducible_validSet fun d : Three m =>
    GenericOn.iInter isIrreducible_validSet fun e : Fin 9 ↪ Fin n =>
      generic_project e d (generic_regular (F := F))
  refine h.mono ?_
  rintro _ ⟨_,ha⟩ s rfl j l hj i
  let a := Fin.castLEEmb hm
  let q := Equiv.swap (a 0) j
  let d := (a.trans q.toEmbedding).trans (Equiv.swap (q (a 1)) l).toEmbedding
  have ne : j ≠ q (a 1) := by
    have h0 : q (a 0) = j := by simp [q]
    exact h0 ▸ q.injective.ne (a.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have d0 : d 0 = j := by
    change Equiv.swap (q (a 1)) l (q (a 0)) = j
    rw [show q (a 0) = j by simp [q],Equiv.swap_apply_of_ne_of_ne ne hj]
  have d1 : d 1 = l := by simp [d]
  have hr (e : Fin 9 ↪ Fin n) : Regular ((s.restrict d).select e) :=
    Set.mem_iInter.mp (Set.mem_iInter.mp ha d) e _ rfl
  rw [← d0,← d1]
  exact (extra_line hn hr i).1.2
end Planes

variable {F : Type} [Field F]
private theorem in_plane (s : Scene F n (Fin m)) (j : Fin m) (i : Fin n) :
    (s.world i).space ≤ backproj (s.camera j) (s.ordered j i) :=
  (imageLine_eq_iff_le_backproj ((s.valid j).visible i) _).mp rfl

private theorem two {p q : Camera F} {x y : ImageLine F}
    (hne : backproj p x ≠ backproj q y) {L M : Line F}
    (h : L.space ≤ backproj p x) (k : L.space ≤ backproj q y)
    (h' : M.space ≤ backproj p x) (k' : M.space ≤ backproj q y) : L = M := by
  have key (N : Line F) (a : N.space ≤ backproj p x) (b : N.space ≤ backproj q y) :
      N = backprojLine hne :=
    Line.ext (Submodule.eq_of_le_of_finrank_eq (le_inf a b)
      (N.finrank_eq.trans (backprojLine hne).finrank_eq.symm))
  exact (key L h k).trans (key M h' k').symm

structure Ready (s : Scene ℂ n (Fin m)) (b : ℕ) : Prop where
  agreement : AlignLines.Agreement b s.toSource
  five : FiveRigid.Good s.world
  good : CameraDistance.Good s
  six : Six s
  planes : Planes s
  four : Four s

theorem generic_ready (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m) :
    Prefix.Prescribed {z | ∀ s : Scene ℂ n (Fin m), s.toSource = z → Ready s b} := by
  have h3 : 3 ≤ m := by unfold m0 at hm; nlinarith
  have ir := isIrreducible_validSet (F := ℂ) (n := n) (ι := Fin m)
  apply ((AlignLines.generic_agreement hn hb hm).inter ir
    ((PartialFiber.generic_worlds n m).inter ir ((CameraDistance.generic_complex hn m).inter ir
    ((generic_six hn m).inter ir ((generic_planes hn h3).inter ir (generic_four n m)))))).mono
  rintro _ ⟨_,a,w,g,h,p,f⟩ s rfl
  exact ⟨a,w.2,g s rfl,h s rfl,p s rfl,f s rfl⟩

section Geometry
variable {s t u : Scene ℂ n (Fin m)} {i k : Fin n} {R : OrderedData ℂ n (Fin m)}

theorem geometry (H : Ready s b) (fix : ∀ l, l ≠ i → t.world l = s.world l)
    (diff : t.world i ≠ s.world i) : LocalGeometry s t i := by
  refine ⟨fun l hl => (fix l hl).symm,?_,?_⟩
  · intro j e f hf he
    have eq : s.world ∘ f = t.world ∘ f := funext fun l => (fix _ (hf l)).symm
    have ex : ∃ v : Valid (t.camera j) (s.world ∘ f), v.ordered = s.ordered j ∘ e := by
      rw [eq]
      exact ⟨(t.valid j).select f,funext fun l => (he l).symm⟩
    obtain ⟨v,hv⟩ := ex
    exact H.six j e f _ v hv
  · have h (j) (a : s.camera j = t.camera j ∧ s.ordered j i = t.ordered j i) :
        (t.world i).space ≤ backproj (s.camera j) (s.ordered j i) := by
      rw [a.1,a.2]
      exact in_plane _ _ _
    apply card_le_one_iff.mpr
    intro j l hj hl
    by_contra ne
    exact diff (two (H.planes j l ne i) (h j (mem_filter.mp hj).2)
      (h l (mem_filter.mp hl).2) (in_plane s j i) (in_plane s l i))

theorem different_planes (H : Four s) (J : Finset (Fin m)) (hj : 4 ≤ J.card)
    (x : Fin m → ImageLine ℂ) :
    ∃ j ∈ J, ∃ l ∈ J, backproj (s.camera j) (x j) ≠ backproj (s.camera l) (x l) := by
  let a := (Fin.castLEEmb hj).trans J.equivFin.symm.toEmbedding
  let e := a.trans (Function.Embedding.subtype _)
  by_contra! eq
  apply H e _ (finrank_backproj (s.camera (e 0)) (x (e 0)))
  intro j
  rw [eq (e 0) (a 0).property (e j) (a j).property]
  exact center_le_backproj _ _

theorem replacement (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m = m0 n b) (hf : Four s)
    (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b d)
    {e : ℕ} (C : SceneCappedExplanation u R b e)
    (H : Boundary A B i) (G : Boundary A C k)
    (ht : ∀ l, l ≠ i → t.world l = s.world l) (hw : ∀ l, l ≠ k → u.world l = s.world l) : i = k ∧ t = u := by
  obtain ⟨hc,hv⟩ := changed_count A B H hm
  have hu := (changed_count A C G hm).2
  let J := changed R s.ordered
  have eq (j) (hj : j ∈ J) : t.ordered j i = u.ordered j k :=
    Set.singleton_eq_singleton_iff.mp ((hv j hj).symm.trans (hu j hj))
  obtain ⟨j,hj,l,hl,ne⟩ := different_planes hf J (le_trans (by nlinarith : 4 ≤ n*b) hc.ge)
    (fun j => t.ordered j i)
  have a (j) : (t.world i).space ≤ backproj (s.camera j) (t.ordered j i) := by
    rw [H.cameras]; exact in_plane _ _ _
  have z (j) (hj : j ∈ J) : (u.world k).space ≤ backproj (s.camera j) (t.ordered j i) := by
    rw [G.cameras,eq j hj]; exact in_plane _ _ _
  have he := two ne (a j) (a l) (z j hj) (z l hl)
  have cam := H.cameras.symm.trans G.cameras
  have hk : i = k := by
    obtain ⟨r,hr⟩ := card_eq_one.mp H.one
    have h : s.ordered r i = t.ordered r i := (mem_filter.mp
      (hr.symm ▸ mem_singleton_self r : r ∈ univ.filter fun j => s.ordered j i = t.ordered j i)).2
    by_contra hik
    have h' : t.ordered r i = u.ordered r k := by
      unfold Scene.ordered Valid.ordered
      have ec := congrFun cam r
      congr 1
    exact hik ((u.valid r).ordered_injective ((G.fixed r i hik).symm.trans (h.trans h')))
  subst k
  refine ⟨rfl,Scene.ext (funext fun a => ?_) cam⟩
  by_cases ha : a = i
  · exact ha.symm ▸ he
  · exact (ht a ha).trans (hw a ha).symm

end Geometry
abbrev ViewScene (F : Type) [Field F] (n m : ℕ) := Scene F n (Fin m)

def Pair (s t : ViewScene F n m) (i : Fin n) :=
  t.camera = s.camera ∧ (∀ l, l ≠ i → t.world l = s.world l) ∧ t.world i ≠ s.world i

def Classification (s : ViewScene F n m) (b : ℕ) :=
  ∀ (R : OrderedData F n (Fin m)) (c d : ℕ), SceneCappedExplanation s R b c →
    ∀ t : ViewScene F n m, SceneCappedExplanation t R b d →
    t.world.toClass ≠ s.world.toClass →
    m = m0 n b ∧ ∃ (g : PGL(4,F)) (σ : LinePerm n) (i : Fin n),
      Pair s (g • t.rename σ) i ∧
      ∀ (u : ViewScene F n m) (e : ℕ), SceneCappedExplanation u R b e →
        u.toClass = s.toClass ∨ u.toClass = t.toClass

theorem unique {s : ViewScene F n m} (H : Classification s b) (hm : m0 n b < m)
    {R : OrderedData F n (Fin m)} (A : SceneCappedExplanation s R b c)
    {t : ViewScene F n m} (B : SceneCappedExplanation t R b d) :
    t.world.toClass = s.world.toClass := by
  by_contra hn
  exact hm.ne (H R c d A t B hn).1.symm

private def move {s : ViewScene F n m} {R : OrderedData F n (Fin m)}
    (A : SceneCappedExplanation s R b c) (g : PGL(4,F)) (σ : LinePerm n) :
    SceneCappedExplanation (g • s.rename σ) R b c := by
  unfold SceneCappedExplanation
  rw [Scene.ordered_smul,Scene.ordered_rename]
  exact A.renameLabels σ

theorem classify {s : ViewScene ℂ n m} (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m)
    (H : Ready s b) : Classification s b := by
  intro R c d A t B hd
  obtain ⟨g,σ,i,fix,diff⟩ := AlignLines.rename_except (by omega)
    (H.agreement s rfl t R c d A B)
  have G := geometry (t := g • t.rename σ) H fix (diff hd)
  have h := bounds A (move B g σ) hn G
  have eq : m = m0 n b := by unfold m0 at *; omega
  have L := boundary A (move B g σ) hn G eq
  refine ⟨eq,g,σ,i,⟨L.cameras.symm,fix,diff hd⟩,?_⟩
  intro u e C
  by_cases hu : u.world.toClass = s.world.toClass
  · obtain ⟨a,⟨hw,hc⟩,_⟩ := third_at_boundary A (move B g σ) C hn H.good G eq hu
    exact Or.inl (Scene.toClass_eq_iff.mpr ⟨a.1,a.2,Scene.ext hw hc.symm⟩)
  obtain ⟨r,τ,k,fu,du⟩ := AlignLines.rename_except (by omega)
    (H.agreement s rfl u R c e A C)
  have U := geometry (t := r • u.rename τ) H fu (du hu)
  have M := boundary A (move C r τ) hn U eq
  have he := (replacement hn hb eq H.four A (move B g σ) (move C r τ) L M fix fu).2
  exact Or.inr ((Scene.toClass_eq_iff.mpr ⟨r,τ,he⟩).trans
    (Scene.toClass_eq_iff.mpr ⟨g,σ,rfl⟩).symm)

theorem complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m) :
    Prefix.Prescribed {z | ∀ s : ViewScene ℂ n m, s.toSource = z → Classification s b} :=
  (generic_ready hn hb hm).mono fun _ h s hs => classify hn hb hm (h.2 s hs)
section Real
open Matrix Matrix.ProjGenLinGroup Complete DecoderRestriction
open DegreeReal (inc)
open RealLocus (cc)

private theorem conj_span {x y u v : Fin 4 → ℂ}
    (h : Submodule.span ℂ {x,y} ≤ Submodule.span ℂ {u,v}) :
    Submodule.span ℂ {cc ∘ x,cc ∘ y} ≤ Submodule.span ℂ {cc ∘ u,cc ∘ v} := by
  have aux (z : Fin 4 → ℂ) (hz : z ∈ ({x,y} : Set _)) :
      cc ∘ z ∈ Submodule.span ℂ {cc ∘ u,cc ∘ v} := by
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp (h (Submodule.subset_span hz))
    exact Submodule.mem_span_pair.mpr ⟨cc a,cc b,by rw [← he]; ext; simp⟩
  rw [Submodule.span_le]
  rintro _ (rfl|h')
  · exact aux x (by simp)
  · rw [Set.mem_singleton_iff] at h'
    rw [h']
    exact aux y (by simp)

theorem conjugate_line {L M : Line ℝ} {L' M' : Line ℂ}
    (hl : LineLift L L') (hm : LineLift M M') (G : GL (Fin 4) ℂ) (he : mk G • L' = M') :
    mk (GeneralLinearGroup.map cc G) • L' = M' := by
  obtain ⟨x,y,_,h⟩ := hl
  obtain ⟨u,v,_,k⟩ := hm
  have hb := h.smul G
  rw [mk_smul_line] at he
  rw [he] at hb
  have eq := hb.trans k.symm
  have fix (z : Fin 4 → ℝ) : cc ∘ (inc ∘ z) = inc ∘ z := by ext; simp [cc,inc]
  have ev (z : Fin 4 → ℝ) : (GeneralLinearGroup.map cc G).val *ᵥ (inc ∘ z) =
      cc ∘ (G.val *ᵥ (inc ∘ z)) := by
    have a := cc.map_mulVec G.val (inc ∘ z)
    rw [fix] at a
    exact funext fun i => (a i).symm
  have e := le_antisymm (conj_span eq.le) (conj_span eq.ge)
  rw [fix,fix] at e
  rw [mk_smul_line]
  apply Line.ext
  rw [← h.smul (GeneralLinearGroup.map cc G),← k,ev,ev]
  exact e

def Frame (w : World ℂ n) (e : Fin 5 ↪ Fin n) :=
  ∀ g : PGL(4,ℂ), (∀ j, g • w (e j) = w (e j)) → g = 1

variable {s t : ViewScene ℝ n m} {S T : ViewScene ℂ n m}

theorem descend_five (hs : Complexifies s.toSource S.toSource)
    (ht : Complexifies t.toSource T.toSource)
    {e : Fin 5 ↪ Fin n} (hf : Frame S.world e)
    (g : PGL(4,ℂ)) (σ : LinePerm n)
    (he : ∀ j, g • T.world (σ (e j)) = S.world (e j)) :
    ∃ G : GL (Fin 4) ℝ, mk (GeneralLinearGroup.map inc G) = g := by
  induction g using ProjGenLinGroup.induction_on with
  | mk G =>
    apply RealLocus.realRepresentative
    have h := hf (mk (GeneralLinearGroup.map cc G) * (mk G)⁻¹) fun j => by
      rw [mul_smul,← he j,inv_smul_smul]
      exact (conjugate_line (lift_line ht _) (lift_line hs _) G (he j)).trans (he j).symm
    exact (mul_inv_eq_one.mp h).symm

private theorem reflect_scene (hs : Complexifies s.toSource S.toSource)
    (ht : Complexifies t.toSource T.toSource)
    {e : Fin 5 ↪ Fin n} (hf : Frame S.world e) (he : T.toClass = S.toClass) :
    t.toClass = s.toClass := by
  obtain ⟨g,σ,h⟩ := Scene.toClass_eq_iff.mp he
  obtain ⟨G,rfl⟩ := descend_five hs ht hf g σ fun j =>
    congrFun (congrArg Scene.world h.symm) (e j)
  exact Scene.toClass_eq_iff.mpr ⟨mk G,σ,(Scene.ext
    (funext fun k => (lift_line ht (σ k)).reflect (lift_line hs k) G
      (congrFun (congrArg Scene.world h.symm) k))
    (funext fun k => (lift_camera ht k).reflect (lift_camera hs k) G
      (congrFun (congrArg Scene.camera h.symm) k))).symm⟩

def liftWord (R : OrderedData ℝ n (Fin m)) : OrderedData ℂ n (Fin m) :=
  fun j i => DegreeReal.line inc (R j i)

def liftErrors (hs : Complexifies s.toSource S.toSource)
    {R : OrderedData ℝ n (Fin m)} (A : SceneCappedExplanation s R b c) :
    SceneCappedExplanation S (liftWord R) b c := by
  have sub (j) : Occurrences.errors (liftWord R) S.ordered A.assign j ⊆
      Occurrences.errors R s.ordered A.assign j := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 ?_⟩
    unfold liftWord
    rw [h,lift_image hs]
  exact ofScene S _ A.assign (fun j => (card_le_card (sub j)).trans (A.view j))
    fun i => by
      refine le_trans (card_le_card ?_) (A.budget i)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,sub j (mem_filter.mp hj).2⟩

theorem classify_real (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m)
    (hs : Complexifies s.toSource S.toSource) (H : Ready S b) : Classification s b := by
  intro R c d A t B hd
  obtain ⟨T,ht⟩ := lift_scene t
  have frame (e : Fin 5 ↪ Fin n) : Frame S.world e :=
    fun g h => (FiveRigid.five H.five (e := e) (f := e) g h).2
  have ne : T.world.toClass ≠ S.world.toClass := by
    intro eq
    obtain ⟨g,σ,h⟩ := World.toClass_eq_iff.mp eq
    let e : Fin 5 ↪ Fin n := Fin.castLEEmb (by omega)
    obtain ⟨G,rfl⟩ := descend_five hs ht (frame e) g σ fun j => congrFun h.symm (e j)
    exact hd (World.toClass_eq_iff.mpr ⟨mk G,σ,funext fun j =>
      ((lift_line ht (σ j)).reflect (lift_line hs j) G (congrFun h.symm j)).symm⟩)
  obtain ⟨eq,g,σ,i,⟨cam,fix,_⟩,all⟩ :=
    classify hn hb hm H _ c d (liftErrors hs A) T (liftErrors ht B) ne
  let J := univ.erase i
  have hJ : 5 ≤ J.card := by simp [J,card_erase_of_mem]; omega
  let a := (Fin.castLEEmb hJ).trans J.equivFin.symm.toEmbedding
  let e := a.trans (Function.Embedding.subtype _)
  have he (j) : g • T.world (σ (e j)) = S.world (e j) :=
    fix _ (mem_erase.mp (a j).property).1
  have ft : Frame T.world (e.trans σ.toEmbedding) := by
    intro r hr
    have h := frame e (g * r * g⁻¹) fun j => by
      have hh : r • T.world (σ (e j)) = T.world (σ (e j)) := hr j
      rw [← he j,mul_smul,inv_smul_smul,mul_smul,hh]
    exact mul_left_cancel (a := g) (by rw [mul_one]; exact mul_inv_eq_one.mp h)
  obtain ⟨G,rfl⟩ := descend_five hs ht (frame e) g σ he
  have fixed (j) (hj : j ≠ i) : mk G • t.world (σ j) = s.world j :=
    (lift_line ht (σ j)).reflect (lift_line hs j) G (fix j hj)
  refine ⟨eq,mk G,σ,i,⟨funext fun j =>
    (lift_camera ht j).reflect (lift_camera hs j) G (congrFun cam j),fixed,?_⟩,?_⟩
  · intro h
    apply hd
    refine World.toClass_eq_iff.mpr ⟨mk G,σ,funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j; exact h.symm
    · exact (fixed j hj).symm
  · intro u k C
    obtain ⟨U,hu⟩ := lift_scene u
    exact (all U k (liftErrors hu C)).imp (reflect_scene hs hu (frame e)) (reflect_scene ht hu ft)

theorem real (hn : 9 ≤ n) (hb : 1 ≤ b) (hm : m0 n b ≤ m) :
    Prefix.Prescribed {z | ∀ s : ViewScene ℝ n m, s.toSource = z → Classification s b} := by
  apply (real_pullback (generic_ready hn hb hm)).mono
  rintro _ ⟨_,_,hs,⟨S,rfl⟩,h⟩ s rfl
  exact classify_real hn hb hm hs (h S rfl)

end Real
/-- The second candidate can be the true class when there is no rival.
The camera conclusion is deliberately confined to Classification's two-world case. -/
theorem at_most_two {s : ViewScene F n m} (H : Classification s b)
    {R : OrderedData F n (Fin m)} (A : SceneCappedExplanation s R b c) :
    ∃ W : WorldClass F n, ∀ (u : ViewScene F n m) (e : ℕ),
      SceneCappedExplanation u R b e →
      u.world.toClass = s.world.toClass ∨ u.world.toClass = W := by
  by_cases h : ∃ (t : ViewScene F n m) (d : ℕ), Nonempty (SceneCappedExplanation t R b d) ∧
      t.world.toClass ≠ s.world.toClass
  · obtain ⟨t,d,⟨B⟩,ne⟩ := h
    obtain ⟨_,_,_,_,_,all⟩ := H R c d A t B ne
    exact ⟨t.world.toClass,fun u e C =>
      (all u e C).imp (congrArg SceneClass.world) (congrArg SceneClass.world)⟩
  · exact ⟨s.world.toClass,fun u e C => Or.inl (Classical.byContradiction fun ne => h ⟨u,e,⟨C⟩,ne⟩)⟩

end Unlabeled.LastLine
