module

public import Unlabeled.Det
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Unlabeled.Det
open Zariski MvPolynomial
open scoped Classical LinearAlgebra.Projectivization

variable {K : Type*} [Field K]
abbrev ViewCoords (K : Type*) := Fin 6 × Fin 2 → K

def normal (q : Fin 6 → Fin 3) (y : ViewCoords K) (i : Fin 6) :=
  homog (q i) (fun k => y (i,k))

/-- A tuple of polynomial representatives, normalized independently in each target chart. -/
def represented {σ : Type*} (q : Fin 6 → Fin 3)
    (P : Fin 6 → Fin 3 → MvPolynomial σ K) : Set (ViewCoords K) :=
  {y | ∃ x : σ → K, ∀ i, eval x (P i (q i)) ≠ 0 ∧
    ∀ k, y (i,k) * eval x (P i (q i)) = eval x (P i ((q i).succAbove k))}

theorem zdim_represented {σ : Type*} [Finite σ] (q : Fin 6 → Fin 3)
    (P : Fin 6 → Fin 3 → MvPolynomial σ K) :
    zdim (represented q P) ≤ Nat.card σ := by
  let S := {x : σ → K | ∀ i, eval x (P i (q i)) ≠ 0}
  refine le_trans (zdim_le_of_subset_image (S := S)
    (num := fun t : Fin 6 × Fin 2 => P t.1 ((q t.1).succAbove t.2))
    (den := fun t => P t.1 (q t.1)) (fun _ hx t => hx t.1) ?_) (zdim_le_card S)
  rintro y ⟨x, hx⟩
  refine ⟨x, fun i => (hx i).1, ?_⟩
  ext ⟨i,k⟩
  exact (div_eq_iff (hx i).1).2 ((hx i).2 k).symm

/-- Entries with equal labels are the same projective line, possibly in different charts. -/
def repeated {α : Type*} (q : Fin 6 → Fin 3) (f : Fin 6 → α) : Set (ViewCoords K) :=
  {y | ∀ i j, f i = f j →
    (viewAtlas K 6).chart q y i = (viewAtlas K 6).chart q y j}

theorem zdim_repeated {α : Type*} [Fintype α] (q : Fin 6 → Fin 3) (f : Fin 6 → α) :
    zdim (repeated (K := K) q f) ≤ Fintype.card α * 2 := by
  let P (r : α → Fin 3) (i : Fin 6) : Fin 3 → MvPolynomial (α × Fin 2) K :=
    homog (r (f i)) fun k => X (f i,k)
  refine zdim_le_of_subset_iUnion (T := fun r => represented q (P r)) ?_ ?_
  · intro y hy
    let g (a : α) : Fin 6 := if h : ∃ i, f i = a then h.choose else 0
    have hg (i : Fin 6) : f (g (f i)) = f i := by
      have h : ∃ l, f l = f i := ⟨i,rfl⟩
      simp only [g, dite_eq_left h]
      exact h.choose_spec
    let r := q ∘ g
    let x : α × Fin 2 → K := fun t => y (g t.1,t.2)
    refine Set.mem_iUnion.2 ⟨r, x, fun i => ?_⟩
    have ep (l : Fin 3) : eval x (P r i l) = normal q y (g (f i)) l := by
      change ((eval x) ∘ homog (r (f i)) (fun k => X (f i,k))) l = _
      rw [map_homog]
      simp [Function.comp_def, normal, r, x]
    simp only [ep]
    let e := LinearEquiv.refl K (Fin 3 → K)
    have hn : e (normal q y (g (f i))) ≠ 0 := by
      intro h
      have := congrFun h (q (g (f i)))
      simp [e, normal] at this
    exact (mk_eq_projChart_iff (d := 2) e hn (q i) (fun k => y (i,k))).1
      (hy _ _ (hg i))
  · intro r
    simpa [Nat.card_eq_fintype_card] using zdim_represented q (P r)

/-- The indexing function varies with the kernel. -/
theorem zdim_few_lines (q : Fin 6 → Fin 3) (d : ℕ) :
    zdim (⋃ f : Fin 6 → Fin d, repeated (K := K) q f) ≤ d * 2 :=
  zdim_le_of_subset_iUnion (Set.Subset.refl _) fun f => by
    simpa using zdim_repeated (K := K) q f

/-- All but one of the assigned lines contain a common projective point. -/
def pencilLocus (q : Fin 6 → Fin 3) : Set (ViewCoords K) :=
  {y | ∃ e : Fin 6, ∃ p : Fin 3 → K, p ≠ 0 ∧
    ∀ i, i ≠ e → normal q y i ⬝ᵥ p = 0}

private abbrev PencilVars := Fin 2 ⊕ Fin 6 ⊕ Unit
private abbrev PencilChoice := Fin 6 × Fin 3 × (Fin 6 → Fin 2)

def other (a : Fin 2) : Fin 2 := a.succAbove 0

private theorem pencil_eq {q : Fin 6 → Fin 3} {y : ViewCoords K} {i : Fin 6}
    {p : Fin 3 → K} (hp : normal q y i ⬝ᵥ p = 0) (a : Fin 2) :
    p (q i) + (y (i,a) * p ((q i).succAbove a) +
      y (i,other a) * p ((q i).succAbove (other a))) = 0 := by
  rw [dotProduct, Fin.sum_univ_succAbove _ (q i), Fin.sum_univ_succAbove _ a] at hp
  simpa [normal, other] using hp

theorem zdim_pencilLocus (q : Fin 6 → Fin 3) :
    zdim (pencilLocus (K := K) q) ≤ 9 := by
  let P (c : PencilChoice) : Fin 3 → MvPolynomial PencilVars K :=
    homog c.2.1 fun k => X (.inl k)
  let Z (i : Fin 6) : MvPolynomial PencilVars K := X (.inr (.inl i))
  let w : MvPolynomial PencilVars K := X (.inr (.inr ()))
  let N (c : PencilChoice) (t : Fin 6 × Fin 2) :=
    if t.2 = c.2.2 t.1 then
      if t.1 = c.1 then w else
      -(P c (q t.1) + Z t.1 * P c ((q t.1).succAbove (other t.2)))
    else Z t.1
  let D (c : PencilChoice) (t : Fin 6 × Fin 2) :=
    if t.2 = c.2.2 t.1 ∧ t.1 ≠ c.1 then P c ((q t.1).succAbove t.2) else 1
  let S (c : PencilChoice) := {x : PencilVars → K | ∀ t, eval x (D c t) ≠ 0}
  refine zdim_le_of_subset_iUnion (T := fun c => ratMap (N c) (D c) '' S c) ?_ ?_
  · rintro y ⟨e, p, hp, h⟩
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hp
    change p r ≠ 0 at hr
    have piv (i : Fin 6) : ∃ a : Fin 2, i ≠ e → p ((q i).succAbove a) ≠ 0 := by
      by_cases he : i = e
      · exact ⟨0, fun hn => (hn he).elim⟩
      by_contra! hn
      apply hp
      ext l
      revert l
      refine (Fin.forall_iff_succAbove (q i)).2 ⟨?_, fun k => (hn k).2⟩
      simpa [(hn 0).2, (hn (other 0)).2] using pencil_eq (h i he) 0
    choose a ha using piv
    let c : PencilChoice := (e,r,a)
    let x : PencilVars → K := Sum.elim (fun k => p (r.succAbove k) / p r)
      (Sum.elim (fun i => y (i,other (a i))) (fun _ => y (e,a e)))
    have ep (l : Fin 3) : eval x (P c l) = p l / p r := by
      revert l
      refine (Fin.forall_iff_succAbove r).2 ⟨?_, ?_⟩
      · simp [P,c,hr]
      · intro k; simp [P,c,x]
    have ez (i : Fin 6) : eval x (Z i) = y (i,other (a i)) := by simp [Z,x]
    have ew : eval x w = y (e,a e) := by simp [w,x]
    refine Set.mem_iUnion.2 ⟨c, x, ?_, ?_⟩
    · rintro ⟨i,k⟩
      unfold D
      split
      next t =>
        change k = a i ∧ i ≠ e at t
        rw [ep]
        exact div_ne_zero (by simpa [t.1] using ha i t.2) hr
      · simp
    · ext ⟨i,k⟩
      by_cases hk : k = a i
      · subst k
        by_cases he : i = e
        · subst i
          simp [ratMap,N,D,show c.2.2 = a from rfl,show c.1 = e from rfl,ew]
        simp [ratMap,N,D,show c.2.2 = a from rfl,show c.1 = e from rfl,
          he, ep, ez]
        apply (div_eq_iff (div_ne_zero (ha i he) hr)).2
        field_simp
        linear_combination -(pencil_eq (h i he) (a i))
      · have ho : other (a i) = k := (show ∀ u v : Fin 2, v ≠ u → other u = v by decide) _ _ hk
        simp [ratMap,N,D,show c.2.2 = a from rfl,hk,ez,ho]
  · intro c
    exact (zdim_image_le (num := N c) (den := D c) (S := S c) (fun _ hx => hx)).trans
      ((zdim_le_card _).trans (by simp [PencilVars, Nat.card_eq_fintype_card]))

open Matrix Module
abbrev Frames (K : Type*) := Fin 6 → Fin 2 → Fin 4 → K

def PairwiseSkew (x : Frames K) := ∀ i j, i ≠ j → edge x i j ≠ 0

abbrev FrameIndex := Fin 6 × Fin 2 × Fin 4
def unpack (u : FrameIndex → K) : Frames K := fun i s l => u (i,s,l)

theorem genericSkew [Infinite K] :
    GenericIn {u : FrameIndex → K | PairwiseSkew (unpack u)} Set.univ := by
  let T := {t : Fin 6 × Fin 6 // t.1 ≠ t.2}
  have key (t : T) : GenericIn {u : FrameIndex → K | edge (unpack u) t.val.1 t.val.2 ≠ 0}
      Set.univ := by
    obtain ⟨⟨i,j⟩, hij⟩ := t
    change i ≠ j at hij
    let p := edge (K := MvPolynomial FrameIndex K) (fun i s l => X (i,s,l)) i j
    have ep (u : FrameIndex → K) : eval u p = edge (unpack u) i j := by
      unfold p edge
      rw [RingHom.map_det]
      congr 1
      ext r c
      simp [unpack]
    refine ⟨p, notMem_vanishingIdeal.2 ?_, fun u _ hu => by simpa [ep] using hu⟩
    let u : FrameIndex → K := fun t =>
      (1 : Matrix (Fin 4) (Fin 4) K) (bases (if t.1 = i then 0 else 1,t.2.1)) t.2.2
    refine ⟨u, Set.mem_univ _, ?_⟩
    rw [ep, edge]
    have e : (Matrix.of fun r c : Fin 4 =>
        unpack u (if (bases.symm r).1 = 0 then i else j) (bases.symm r).2 c) = 1 := by
      ext r c
      obtain ⟨⟨a,b⟩, rfl⟩ := bases.surjective r
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      change (1 : Matrix (Fin 4) (Fin 4) K) (bases (if (if a = 0 then i else j) = i then 0 else 1,b)) c = _
      have he : (if (if a = 0 then i else j) = i then (0 : Fin 2) else 1) = a := by
        fin_cases a <;> simp [Ne.symm hij]
      rw [he]
    rw [e, det_one]
    exact one_ne_zero
  exact (GenericIn.iInter isIrred_univ key).mono fun _ h i j hij =>
    Set.mem_iInter.1 h.1 ⟨(i,j),hij⟩

variable {x : Frames K} {q : Fin 6 → Fin 3} {y : ViewCoords K}
  {M : Matrix (Fin 3) (Fin 4) K}

def Incides (x : Frames K) (q : Fin 6 → Fin 3) (y : ViewCoords K)
    (M : Matrix (Fin 3) (Fin 4) K) :=
  ∀ i s, normal q y i ⬝ᵥ (M *ᵥ x i s) = 0

theorem skew_annihilator (hs : PairwiseSkew x) {i j : Fin 6} (h : i ≠ j)
    {v : Fin 4 → K} (hi : ∀ s, v ⬝ᵥ x i s = 0) (hj : ∀ s, v ⬝ᵥ x j s = 0) :
    v = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (hs i j h)
  ext r
  rw [mulVec, Pi.zero_apply]
  change unpack (fun t : FrameIndex => x t.1 t.2.1 t.2.2)
    (if (bases.symm r).1 = 0 then i else j) (bases.symm r).2 ⬝ᵥ v = 0
  rw [dotProduct_comm]
  split
  · exact hi _
  · exact hj _

theorem one_zero_block (hs : PairwiseSkew x) (hm : M ≠ 0) :
    ∃ e : Fin 6, ∀ i, i ≠ e → ∃ s, M *ᵥ x i s ≠ 0 := by
  by_cases h : ∃ e, ∀ s, M *ᵥ x e s = 0
  · obtain ⟨e, he⟩ := h
    refine ⟨e, fun i hi => ?_⟩
    by_contra! hz
    apply hm
    ext r c
    exact congrFun (skew_annihilator hs hi (v := M r)
      (fun s => congrFun (hz s) r) (fun s => congrFun (he s) r)) c
  push Not at h
  exact ⟨0, fun i _ => h i⟩

theorem rankOne_pencil (hs : PairwiseSkew x) (hr : M.rank = 1)
    (h : Incides x q y M) : y ∈ pencilLocus q := by
  have hm : M ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨e, he⟩ := one_zero_block hs hm
  change finrank K (LinearMap.range M.mulVecLin) = 1 at hr
  obtain ⟨p, hp, gen⟩ := finrank_eq_one_iff'.1 hr
  refine ⟨e,p.val,fun h0 => hp (Subtype.ext h0),fun i hi => ?_⟩
  obtain ⟨s,hn⟩ := he i hi
  obtain ⟨a,ha⟩ := gen ⟨M *ᵥ x i s,x i s,rfl⟩
  have eq : a • p.val = M *ᵥ x i s := congrArg Subtype.val ha
  have nz : a ≠ 0 := by rintro rfl; simp at eq; exact hn eq.symm
  have hh := h i s
  rw [← eq,dotProduct_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left nz

theorem zdim_rankOne (hs : PairwiseSkew x) (q : Fin 6 → Fin 3) :
    zdim {y | ∃ M : Matrix (Fin 3) (Fin 4) K, M.rank = 1 ∧ Incides x q y M} ≤ 9 := by
  refine (zdim_mono ?_).trans (zdim_pencilLocus q)
  rintro y ⟨M,hr,h⟩
  exact rankOne_pencil hs hr h

/-- A nontrivial linear combination of the two frame vectors belongs to L.
The coefficient of one vector is normalized to one. -/
def Meets (x : Frames K) (L : Line K) (i : Fin 6) :=
  ∃ a : Fin 2, ∃ c : K, x i a - c • x i (other a) ∈ L.space

def fiveTransversal (K : Type*) [Field K] : Set (FrameIndex → K) :=
  {u | ∃ L : Line K, ∃ e, ∀ i, i ≠ e → Meets (unpack u) L i}

private abbrev TransVars := (Fin 2 × Fin 2) ⊕ (Fin 6 × Fin 4) ⊕ (Fin 6 × Fin 3) ⊕ Unit
private abbrev TransChoice := Equiv.Perm (Fin 4) × Fin 6 × (Fin 6 → Fin 2)

/-- Working with ordered frames retains four basis parameters per line.
The exceptional sixth frame is unrestricted. Thus 19 + 5*4 + 8 = 47. -/
theorem zdim_fiveTransversal : zdim (fiveTransversal K) ≤ 47 := by
  let A (k : Fin 2 × Fin 2) : MvPolynomial TransVars K := X (.inl k)
  let U (i : Fin 6) (l : Fin 4) : MvPolynomial TransVars K := X (.inr (.inl (i,l)))
  let B (i : Fin 6) (l : Fin 3) : MvPolynomial TransVars K := X (.inr (.inr (.inl (i,l))))
  let W : MvPolynomial TransVars K := X (.inr (.inr (.inr ())))
  let P (d : TransChoice) (t : FrameIndex) :=
    if t.2.1 = d.2.2 t.1 then
      if t.1 = d.2.1 then Fin.cases W (B t.1) t.2.2 else
      B t.1 0 * U t.1 t.2.2 + (B t.1 1 * lineU d.1 A t.2.2 + B t.1 2 * lineV d.1 A t.2.2)
    else U t.1 t.2.2
  refine zdim_le_of_subset_iUnion (T := fun d => polyMap (P d) '' Set.univ) ?_ ?_
  · rintro u ⟨L,e,h⟩
    obtain ⟨p,z,hz⟩ := (lineAtlas K).cover L
    change lineChart p z = L at hz
    subst L
    have rel (i : Fin 6) : ∃ a : Fin 2, ∃ c s t : K, i ≠ e →
        unpack u i a = c • unpack u i (other a) + (s • lineU p z + t • lineV p z) := by
      by_cases he : i = e
      · exact ⟨0,0,0,0,fun hn => (hn he).elim⟩
      obtain ⟨a,c,hc⟩ := h i he
      rw [← lineChart_isBasis] at hc
      obtain ⟨s,t,ht⟩ := Submodule.mem_span_pair.mp hc
      exact ⟨a,c,s,t,fun _ => by rw [ht,add_sub_cancel]⟩
    choose a c s t hrel using rel
    let b (i : Fin 6) (l : Fin 3) := if i = e then u (i,a i,l.succ) else ![c i,s i,t i] l
    let v : TransVars → K := Sum.elim z (Sum.elim (fun r => u (r.1,other (a r.1),r.2))
      (Sum.elim (fun r => b r.1 r.2) (fun _ => u (e,a e,0))))
    have hu (l : Fin 4) : eval v (lineU p A l) = lineU p z l := by
      have ev : eval v ∘ A = z := by ext; simp [A,v]
      exact congrFun ((map_lineU (eval v) p A).trans (by rw [ev])) l
    have hv (l : Fin 4) : eval v (lineV p A l) = lineV p z l := by
      have ev : eval v ∘ A = z := by ext; simp [A,v]
      exact congrFun ((map_lineV (eval v) p A).trans (by rw [ev])) l
    refine Set.mem_iUnion.2 ⟨(p,e,a),v,Set.mem_univ _,?_⟩
    ext ⟨i,k,l⟩
    by_cases hk : k = a i
    · subst k
      by_cases he : i = e
      · subst i
        cases l using Fin.cases <;> simp [polyMap,P,W,B,v,b]
      simpa [polyMap,P,he,hu,hv,B,U,v,b,unpack] using (congrFun (hrel i he) l).symm
    · have ho : other (a i) = k := (show ∀ r s : Fin 2, s ≠ r → other r = s by decide) _ _ hk
      simp [polyMap,P,hk,U,v,ho]
  · intro d
    exact (zdim_image_polyMap_le _ _).trans
      ((zdim_le_card _).trans (by simp [TransVars,Nat.card_eq_fintype_card]))

theorem genericSixPosition [Infinite K] :
    GenericIn {u : FrameIndex → K | PairwiseSkew (unpack u) ∧ u ∉ fiveTransversal K}
      Set.univ := by
  have lt : zdim (fiveTransversal K) < zdim (Set.univ : Set (FrameIndex → K)) := by
    rw [zdim_univ]
    exact lt_of_le_of_lt zdim_fiveTransversal (by simp [FrameIndex,Nat.card_eq_fintype_card])
  exact GenericIn.inter isIrred_univ genericSkew (genericIn_compl_of_zdim_lt lt)

theorem kerDim (hr : M.rank = 2) :
    finrank K (LinearMap.ker M.mulVecLin) = 2 := by
  have t := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,hr,finrank_pi,Fintype.card_fin] at t
  omega

theorem common_normal (hr : M.rank = 2) {i j : Fin 6}
    (hi : normal q y i ᵥ* M = 0) (hj : normal q y j ᵥ* M = 0) :
    (viewAtlas K 6).chart q y i = (viewAtlas K 6).chart q y j := by
  have dim : finrank K (LinearMap.ker Mᵀ.mulVecLin) = 1 := by
    have t := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank,rank_transpose,hr,finrank_pi,Fintype.card_fin] at t
    omega
  obtain ⟨p,_,gen⟩ := finrank_eq_one_iff'.1 dim
  have get (l : Fin 6) (hl : normal q y l ᵥ* M = 0) :
      ∃ a : K, a • p.val = normal q y l := by
    obtain ⟨a,ha⟩ := gen ⟨normal q y l,by
      rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,mulVec_transpose,hl]⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨a,ha⟩ := get i hi
  obtain ⟨b,hb⟩ := get j hj
  have nz : b ≠ 0 := by
    intro h
    have := congrFun hb (q j)
    simp [h,normal] at this
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨a/b,?_⟩
  change (a/b) • normal q y j = normal q y i
  rw [← hb,smul_smul,div_mul_cancel₀ _ nz,ha]

theorem annihilator_of_miss (hr : M.rank = 2) (h : Incides x q y M)
    {i : Fin 6} (miss : ¬ Meets x ⟨LinearMap.ker M.mulVecLin,kerDim hr⟩ i) :
    normal q y i ᵥ* M = 0 := by
  let u := M *ᵥ x i 0
  let v := M *ᵥ x i 1
  have li : LinearIndependent K ![u,v] := by
    rw [linearIndependent_fin2]
    change v ≠ 0 ∧ ∀ a : K, a • v ≠ u
    constructor
    · intro hv
      apply miss
      refine ⟨1,0,?_⟩
      change _ ∈ LinearMap.ker M.mulVecLin
      simpa [LinearMap.mem_ker] using (show M *ᵥ x i 1 = 0 from hv)
    · intro a ha
      apply miss
      refine ⟨0,a,?_⟩
      change x i 0 - a • x i 1 ∈ LinearMap.ker M.mulVecLin
      rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
      exact ha.symm
  have eq : Submodule.span K {u,v} = LinearMap.range M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
      (((finrank_span_pair_iff u v).2 li).trans hr.symm)
    rintro _ (rfl | h0)
    · exact ⟨x i 0,rfl⟩
    · rw [Set.mem_singleton_iff] at h0
      subst_vars
      exact ⟨x i 1,rfl⟩
  ext l
  let w : Fin 4 → K := Pi.single l 1
  have hw : M *ᵥ w ∈ Submodule.span K {u,v} := by rw [eq]; exact ⟨w,rfl⟩
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hw
  have hh : normal q y i ⬝ᵥ (M *ᵥ w) = 0 := by
    rw [← hab,dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp [u,v,h i 0,h i 1]
  rwa [dotProduct_mulVec,show w = Pi.single l 1 from rfl,dotProduct_single_one] at hh

private theorem duplicate {i j : Fin 6} (hne : i ≠ j)
    (h : (viewAtlas K 6).chart q y i = (viewAtlas K 6).chart q y j) :
    y ∈ ⋃ f : Fin 6 → Fin 5, repeated q f := by
  let g (l : Fin 6) := if l = i then j else l
  have ex (l : Fin 6) : ∃ k, i.succAbove k = g l :=
    Fin.exists_succAbove_eq (by unfold g; split <;> grind)
  choose f hf using ex
  have e (l : Fin 6) : (viewAtlas K 6).chart q y (g l) = (viewAtlas K 6).chart q y l := by
    unfold g
    split <;> grind
  refine Set.mem_iUnion.2 ⟨f,fun l m hl => ?_⟩
  rw [← e l,← e m,← hf l,← hf m,hl]

theorem zdim_rankTwo {u : FrameIndex → K} (ht : u ∉ fiveTransversal K)
    (q : Fin 6 → Fin 3) :
    zdim {y | ∃ M : Matrix (Fin 3) (Fin 4) K, M.rank = 2 ∧ Incides (unpack u) q y M} ≤ 10 := by
  refine (zdim_mono ?_).trans (zdim_few_lines q 5)
  rintro y ⟨M,hr,h⟩
  let L : Line K := ⟨LinearMap.ker M.mulVecLin,kerDim hr⟩
  have miss (e : Fin 6) : ∃ i, i ≠ e ∧ ¬ Meets (unpack u) L i := by
    by_contra! hm
    exact ht ⟨L,e,hm⟩
  obtain ⟨i,_,hi⟩ := miss 0
  obtain ⟨j,hji,hj⟩ := miss i
  exact duplicate hji (common_normal hr (annihilator_of_miss hr h hj)
    (annihilator_of_miss hr h hi))

theorem zdim_rankTwo_world (hs : PairwiseSkew x) (q : Fin 6 → Fin 3) :
    zdim {y | ∃ M : Matrix (Fin 3) (Fin 4) K, M.rank = 2 ∧ Incides x q y M ∧
      ∃ e, ∀ s, M *ᵥ x e s = 0} ≤ 4 := by
  refine (zdim_mono ?_).trans (zdim_few_lines q 2)
  rintro y ⟨M,hr,h,e,he⟩
  have ann (i : Fin 6) (hi : i ≠ e) : normal q y i ᵥ* M = 0 := by
    apply skew_annihilator hs hi
    · intro s; rw [← dotProduct_mulVec]; exact h i s
    · intro s; rw [← dotProduct_mulVec,he,dotProduct_zero]
  refine Set.mem_iUnion.2 ⟨fun i => if i = e then 0 else 1,fun i j hij => ?_⟩
  by_cases hi : i = e <;> by_cases hj : j = e
  · rw [hi,hj]
  · simp [hi,hj] at hij
  · simp [hi,hj] at hij
  · exact common_normal hr (ann i hi) (ann j hj)

variable {w : World K 6}

theorem no_common_plane (hs : PairwiseSkew x) (hr : M.rank = 3)
    {i j : Fin 6} (hij : i ≠ j) {v : Fin 3 → K}
    (hi : ∀ s, v ⬝ᵥ (M *ᵥ x i s) = 0) (hj : ∀ s, v ⬝ᵥ (M *ᵥ x j s) = 0) : v = 0 := by
  have hv : v ᵥ* M = 0 := skew_annihilator hs hij
    (fun s => by rw [← dotProduct_mulVec,hi]) (fun s => by rw [← dotProduct_mulVec,hj])
  ext k
  obtain ⟨u,hu⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (hr.trans (Fintype.card_fin 3).symm)) (Pi.single k 1)
  change v k = 0
  rw [← dotProduct_single_one v k,← hu,dotProduct_mulVec,hv,zero_dotProduct]

theorem valid_of_visible (hs : PairwiseSkew x) (hr : M.rank = 3)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hv : ∀ i, Visible (Camera.mk' M hr) (w i)) : Valid (Camera.mk' M hr) w := by
  refine ⟨hv,?_⟩
  intro i j he
  by_contra hij
  have eq := (imageLine_eq_iff (hv i) (hv j)).mp he
  apply (visible_mk'_iff hr (hb i)).mp (hv i)
  apply no_common_plane hs hr hij
  · intro s
    rw [← mem_image_iff hr (hb i) (hv i),Camera.image_mk', (hb i).map_eq]
    apply Submodule.subset_span
    fin_cases s <;> simp
  · intro s
    rw [← mem_image_iff hr (hb i) (hv i),eq,Camera.image_mk', (hb j).map_eq]
    apply Submodule.subset_span
    fin_cases s <;> simp

def Collapsed (x : Frames K) (M : Matrix (Fin 3) (Fin 4) K) (i : Fin 6) :=
  ∃ a : Fin 2, ∃ c : K, M *ᵥ x i a = c • (M *ᵥ x i (other a))

theorem collapsed_of_zero {i : Fin 6} (h : lineVec M (x i) = 0) : Collapsed x M i := by
  have hn : ¬ LinearIndependent K ![M *ᵥ x i 0,M *ᵥ x i 1] :=
    fun hl => (crossProduct_ne_zero_iff_linearIndependent.mpr hl) h
  rw [linearIndependent_fin2] at hn
  by_cases hv : M *ᵥ x i 1 = 0
  · exact ⟨1,0,by rw [hv,zero_smul]⟩
  have t : ¬ ∀ a : K, a • (M *ᵥ x i 1) ≠ M *ᵥ x i 0 := fun he => hn ⟨hv,he⟩
  push Not at t
  obtain ⟨a,ha⟩ := t
  exact ⟨0,a,ha.symm⟩

private theorem plane_two (u v : Fin 3 → K) : ∃ z : Fin 3 → K, z ≠ 0 ∧ z ⬝ᵥ u = 0 ∧ z ⬝ᵥ v = 0 := by
  let A : Matrix (Fin 2) (Fin 3) K := Matrix.of ![u,v]
  have hl := A.rank_le_card_height
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_fin] at he
  rw [Fintype.card_fin] at hl
  have hp : 0 < finrank K (LinearMap.ker A.mulVecLin) := by omega
  let := finrank_pos_iff.mp hp
  obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.ker A.mulVecLin)
  have ht : A *ᵥ z.val = 0 := z.property
  exact ⟨z.val,fun h => hz (Subtype.ext h), (dotProduct_comm _ _).trans (congrFun ht 0),
    (dotProduct_comm _ _).trans (congrFun ht 1)⟩

private theorem on_block {i : Fin 6} {a : Fin 2} {c : K}
    (hc : M *ᵥ x i a = c • (M *ᵥ x i (other a))) {v : Fin 3 → K}
    (hv : v ⬝ᵥ (M *ᵥ x i (other a)) = 0) : ∀ s, v ⬝ᵥ (M *ᵥ x i s) = 0 := by
  intro s
  by_cases h : s = a
  · rw [h,hc,dotProduct_smul,hv,smul_zero]
  rw [show s = other a from (show ∀ r t : Fin 2, t ≠ r → t = other r by decide) _ _ h,hv]

theorem unique_collapse (hs : PairwiseSkew x) (hr : M.rank = 3)
    {i j : Fin 6} (hi : Collapsed x M i) (hj : Collapsed x M j) : i = j := by
  obtain ⟨a,c,hc⟩ := hi
  obtain ⟨b,d,hd⟩ := hj
  obtain ⟨z,hz,hu,hv⟩ := plane_two (M *ᵥ x i (other a)) (M *ᵥ x j (other b))
  exact by_contra fun h => hz (no_common_plane hs hr h (on_block hc hu) (on_block hd hv))

private abbrev CamVars := Unit ⊕ Fin 8 ⊕ Unit
private abbrev CamChoice := Fin 6 × Fin 2 × Fin 4 × Fin 9 × Fin 2
private abbrev nine : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

/-- Solve the column at r from the center, multiplying through by its r coordinate. -/
private def restore {R : Type*} [CommRing R] (r : Fin 4) (u : Fin 4 → R)
    (f : Fin 9 → R) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun i => Fin.insertNth (α := fun _ => R) r
    (-(∑ k, f (nine (i,k)) * u (r.succAbove k))) (fun k => f (nine (i,k)) * u r)

private theorem restore_eq {r : Fin 4} {u : Fin 4 → K} (hr : u r ≠ 0)
    (hu : M *ᵥ u = 0) (hm : M ≠ 0) :
    ∃ l : Fin 9, ∃ z : Fin 8 → K, ∃ b : K, b ≠ 0 ∧
      restore r u (homog l z) = b • M := by
  let f (t : Fin 9) := M (nine.symm t).1 (r.succAbove (nine.symm t).2)
  have row (i : Fin 3) : M i r * u r + ∑ k, M i (r.succAbove k) * u (r.succAbove k) = 0 := by
    have h : M i ⬝ᵥ u = 0 := congrFun hu i
    rwa [dotProduct,Fin.sum_univ_succAbove _ r] at h
  have fn : ∃ l, f l ≠ 0 := by
    by_contra! h
    have hz (i k : Fin 3) : M i (r.succAbove k) = 0 := by simpa [f] using h (nine (i,k))
    apply hm
    ext i j
    revert j
    refine (Fin.forall_iff_succAbove r).2 ⟨?_,hz i⟩
    have he := row i
    simp [hz] at he
    exact he.resolve_right hr
  obtain ⟨l,hl⟩ := fn
  let z (k : Fin 8) := f (l.succAbove k) / f l
  have hh (t : Fin 9) : homog l z t = f t / f l := by
    revert t
    exact (Fin.forall_iff_succAbove l).2 ⟨by simp [hl],fun k => by simp [z]⟩
  refine ⟨l,z,u r / f l,div_ne_zero hr hl,?_⟩
  ext i j
  revert j
  refine (Fin.forall_iff_succAbove r).2 ⟨?_,?_⟩
  · simp only [restore,of_apply,Fin.insertNth_apply_same,hh,Matrix.smul_apply,smul_eq_mul]
    have hf (k : Fin 3) : f (nine (i,k)) = M i (r.succAbove k) := by simp [f]
    simp_rw [hf,div_mul_eq_mul_div]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← neg_eq_iff_add_eq_zero.mpr (row i)]
    ring
  · intro k
    simp only [restore,of_apply,Fin.insertNth_apply_succAbove,hh,Matrix.smul_apply,smul_eq_mul]
    rw [show f (nine (i,k)) = M i (r.succAbove k) by simp [f]]
    ring

private def pack (c : K) (z : Fin 8 → K) (t : K) : CamVars → K :=
  Sum.elim (fun _ => c) (Sum.elim z (fun _ => t))

private def camPoly (x : Frames K) (d : CamChoice) :
    Matrix (Fin 3) (Fin 4) (MvPolynomial CamVars K) :=
  restore d.2.2.1 (fun k => C (x d.1 d.2.1 k) - X (.inl ()) * C (x d.1 (other d.2.1) k))
    (homog d.2.2.2.1 (fun k => X (.inr (.inl k))))

private theorem eval_camPoly (x : Frames K) (d : CamChoice) (c : K) (z : Fin 8 → K) (t : K) :
    (camPoly x d).map (eval (pack c z t)) =
      restore d.2.2.1 (x d.1 d.2.1 - c • x d.1 (other d.2.1)) (homog d.2.2.2.1 z) := by
  let E := eval (pack c z t)
  have hh (k : Fin 9) :
      E (homog d.2.2.2.1 (fun l => X (.inr (.inl l))) k) = homog d.2.2.2.1 z k := by
    revert k
    refine (Fin.forall_iff_succAbove d.2.2.2.1).2 ⟨by simp,fun l => ?_⟩
    simp [E,pack]
  ext i j
  revert j
  refine (Fin.forall_iff_succAbove d.2.2.1).2 ⟨?_,?_⟩
  · simp only [camPoly,restore,map_apply,of_apply,Fin.insertNth_apply_same,map_neg,map_sum,
      map_mul,map_sub,show eval (pack c z t) = E from rfl,hh]
    simp [E,pack]
  · intro k
    simp only [camPoly,restore,map_apply,of_apply,Fin.insertNth_apply_succAbove,map_mul,map_sub,
      show eval (pack c z t) = E from rfl,hh]
    simp [E,pack]

private def pointPoly (x : Frames K) (d : CamChoice) (i : Fin 6) (s : Fin 2) :=
  camPoly x d *ᵥ (C ∘ x i s)

private def outputs (x : Frames K) (q : Fin 6 → Fin 3) (d : CamChoice) (i : Fin 6) :
    Fin 3 → MvPolynomial CamVars K :=
  if i = d.1 then
    let a := d.2.2.2.2
    let p := pointPoly x d i (other d.2.1)
    let t : MvPolynomial CamVars K := X (.inr (.inr ()))
    let v := p ((q i).succAbove a)
    Fin.insertNth (α := fun _ => MvPolynomial CamVars K) (q i) v fun k =>
      if k = a then -(p (q i) + t * p ((q i).succAbove (other a))) else t * v
  else (pointPoly x d i 0) ⨯₃ (pointPoly x d i 1)

private theorem normal_ne (q : Fin 6 → Fin 3) (y : ViewCoords K) (i : Fin 6) :
    normal q y i ≠ 0 := by
  intro h
  have := congrFun h (q i)
  simp [normal] at this

private theorem cross_chart {i : Fin 6} {u v : Fin 3 → K}
    (hn : u ⨯₃ v ≠ 0) (hu : normal q y i ⬝ᵥ u = 0) (hv : normal q y i ⬝ᵥ v = 0) :
    (u ⨯₃ v) (q i) ≠ 0 ∧ ∀ k, y (i,k) * (u ⨯₃ v) (q i) = (u ⨯₃ v) ((q i).succAbove k) := by
  apply (mk_eq_projChart_iff (d := 2) (LinearEquiv.refl K (Fin 3 → K)) hn
    (q i) (fun k => y (i,k))).mp
  change Projectivization.mk K (u ⨯₃ v) hn =
    Projectivization.mk K (normal q y i) (normal_ne q y i)
  by_contra he
  have hh := (Projectivization.independent_pair_iff_ne _ _).2 he
  rw [Projectivization.independent_mk_iff_LinearIndependent,
    ← crossProduct_ne_zero_iff_linearIndependent] at hh
  exact hh (by rw [cross_cross_eq_smul_sub_smul,dotProduct_comm _ (normal q y i),
    dotProduct_comm _ (normal q y i),hu,hv,zero_smul,zero_smul,sub_zero])

private theorem mem_outputs {e : Fin 6} {a : Fin 2} {c : K}
    (hs : PairwiseSkew x) (hr : M.rank = 3) (h : Incides x q y M)
    (hc : M *ᵥ x e a = c • (M *ᵥ x e (other a)))
    (hu : x e a - c • x e (other a) ≠ 0) :
    y ∈ ⋃ d, represented q (outputs x q d) := by
  let u := x e a - c • x e (other a)
  obtain ⟨r,hru⟩ := Function.ne_iff.mp hu
  have hk : M *ᵥ u = 0 := by unfold u; rw [mulVec_sub,mulVec_smul,hc,sub_self]
  obtain ⟨l,z,b,hb,hrst⟩ := restore_eq (u := u) (r := r) hru hk
    (by rintro rfl; simp at hr)
  let p := M *ᵥ x e (other a)
  have hp : p ≠ 0 := by
    intro hp0
    obtain ⟨j,hj⟩ := exists_ne e
    obtain ⟨v,hv,h0,h1⟩ := plane_two (M *ᵥ x j 0) (M *ᵥ x j 1)
    apply hv
    apply no_common_plane hs hr hj
    · intro s; fin_cases s
      · exact h0
      · exact h1
    exact on_block hc (by change v ⬝ᵥ p = 0; rw [hp0,dotProduct_zero])
  have he : normal q y e ⬝ᵥ p = 0 := h e _
  have ex : ∃ k, p ((q e).succAbove k) ≠ 0 := by
    by_contra! hz
    apply hp
    ext j
    revert j
    refine (Fin.forall_iff_succAbove (q e)).2 ⟨?_,hz⟩
    simpa [hz] using pencil_eq he 0
  obtain ⟨k,hk'⟩ := ex
  let d : CamChoice := (e,a,r,l,k)
  let t := y (e,other k)
  let E := eval (pack c z t)
  have ev (i : Fin 6) (s : Fin 2) :
      E ∘ pointPoly x d i s = b • (M *ᵥ x i s) := by
    have em : (camPoly x d).map E = b • M := (eval_camPoly x d c z t).trans hrst
    have ec : E ∘ (C ∘ x i s) = x i s := by ext; simp [E]
    unfold pointPoly
    rw [show E ∘ (camPoly x d *ᵥ (C ∘ x i s)) =
        (camPoly x d).map E *ᵥ (E ∘ (C ∘ x i s)) from funext (E.map_mulVec _ _),
      em,ec,Matrix.smul_mulVec]
  refine Set.mem_iUnion.2 ⟨d,pack c z t,fun i => ?_⟩
  by_cases hi : i = e
  · subst i
    have ep (j : Fin 3) : E (pointPoly x d e (other a) j) = b * p j :=
      congrFun (ev e (other a)) j
    have et : E (X (.inr (.inr ()))) = t := by simp [E,pack]
    simp only [outputs,show d.1 = e from rfl,show d.2.1 = a from rfl,
      show d.2.2.2.2 = k from rfl,ite_true,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,show eval (pack c z t) = E from rfl,ep]
    refine ⟨mul_ne_zero hb hk',fun j => ?_⟩
    split
    next hj =>
      subst j
      rw [map_neg,map_add,map_mul,et,ep,ep]
      unfold t
      linear_combination b * pencil_eq he k
    next hj =>
      rw [map_mul,et,ep]
      exact congrArg (fun s => y (e,s) * (b * p ((q e).succAbove k)))
        ((show ∀ r s : Fin 2, s ≠ r → s = other r by decide) _ _ hj)
  · have hn : lineVec M (x i) ≠ 0 :=
      fun hz => hi (unique_collapse hs hr (collapsed_of_zero hz) ⟨a,c,hc⟩)
    have hn' : (b • (M *ᵥ x i 0)) ⨯₃ (b • (M *ᵥ x i 1)) ≠ 0 := by
      rw [map_smul,map_smul,LinearMap.smul_apply]
      exact smul_ne_zero hb (smul_ne_zero hb hn)
    have eq : E ∘ outputs x q d i =
        (b • (M *ᵥ x i 0)) ⨯₃ (b • (M *ᵥ x i 1)) := by
      rw [outputs,ite_eq_right (show i ≠ d.1 from hi),map_cross,ev,ev]
    have eq' (j : Fin 3) := congrFun eq j
    simp only [Function.comp_apply] at eq'
    simp only [show eval (pack c z t) = E from rfl,eq']
    exact cross_chart hn' (by rw [dotProduct_smul,h i 0,smul_zero])
      (by rw [dotProduct_smul,h i 1,smul_zero])

theorem skew_independent (hs : PairwiseSkew x) (i : Fin 6) :
    LinearIndependent K ![x i 0,x i 1] := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hl := Matrix.linearIndependent_rows_of_det_ne_zero (hs i j (Ne.symm hj))
  have inj : Function.Injective (fun s : Fin 2 => bases (0,s)) :=
    fun _ _ h => congrArg Prod.snd (bases.injective h)
  have h := hl.comp _ inj
  convert h using 1
  ext s l
  rw [Function.comp_apply,Matrix.row,Matrix.of_apply,Equiv.symm_apply_apply]
  fin_cases s <;> rfl

theorem zdim_rankThree (hs : PairwiseSkew x)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (q : Fin 6 → Fin 3) :
    zdim {y | ∃ M : Matrix (Fin 3) (Fin 4) K, ∃ hr : M.rank = 3,
      Incides x q y M ∧ ¬ Valid (Camera.mk' M hr) w} ≤ 10 := by
  refine zdim_le_of_subset_iUnion (T := fun d => represented q (outputs x q d)) ?_ ?_
  · rintro y ⟨M,hr,h,hbad⟩
    have hh : ¬ ∀ i, Visible (Camera.mk' M hr) (w i) :=
      fun hv => hbad (valid_of_visible hs hr hb hv)
    push Not at hh
    obtain ⟨e,he⟩ := hh
    have hz : lineVec M (x e) = 0 := by
      by_contra hn
      exact he ((visible_mk'_iff hr (hb e)).mpr hn)
    obtain ⟨a,c,hc⟩ := collapsed_of_zero hz
    apply mem_outputs hs hr h hc
    intro eq
    have li := (hb e).linearIndependent
    rw [linearIndependent_fin2] at li
    change x e 1 ≠ 0 ∧ ∀ t : K, t • x e 1 ≠ x e 0 at li
    have ee := sub_eq_zero.mp eq
    fin_cases a
    · exact li.2 c ee.symm
    · change x e 1 = c • x e 0 at ee
      have hn : c ≠ 0 := by rintro rfl; rw [zero_smul] at ee; exact li.1 ee
      exact li.2 c⁻¹ (by rw [ee,inv_smul_smul₀ hn])
  · intro d
    exact (zdim_represented _ _).trans (by simp [CamVars,Nat.card_eq_fintype_card])

def invalidKernel (w : World K 6) (x : Frames K) (q : Fin 6 → Fin 3) : Set (ViewCoords K) :=
  {y | ∃ M : Matrix (Fin 3) (Fin 4) K, M ≠ 0 ∧ Incides x q y M ∧
    ∀ hr : M.rank = 3, ¬ Valid (Camera.mk' M hr) w}

theorem zdim_invalidKernel_le {u : FrameIndex → K} (hs : PairwiseSkew (unpack u))
    (ht : u ∉ fiveTransversal K) (hb : ∀ i, (w i).IsBasis (unpack u i 0) (unpack u i 1))
    (q : Fin 6 → Fin 3) : zdim (invalidKernel w (unpack u) q) ≤ 10 := by
  have join {S T : Set (ViewCoords K)} (hS : zdim S ≤ 10) (hT : zdim T ≤ 10) :
      zdim (S ∪ T) ≤ 10 := by rw [zdim_union]; exact max_le hS hT
  refine (zdim_mono ?_).trans (join (join ((zdim_rankOne hs q).trans (by decide))
    (zdim_rankTwo ht q)) (zdim_rankThree hs hb q))
  rintro y ⟨M,hm,h,hbad⟩
  have hz : M.rank ≠ 0 := by
    intro h0
    rw [Matrix.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at h0
    apply hm
    ext i j
    have h1 := LinearMap.congr_fun h0 (Pi.single j 1)
    simpa using congrFun h1 i
  have hl := M.rank_le_height
  by_cases h1 : M.rank = 1
  · exact Or.inl (Or.inl ⟨M,h1,h⟩)
  by_cases h2 : M.rank = 2
  · exact Or.inl (Or.inr ⟨M,h2,h⟩)
  have h3 : M.rank = 3 := by omega
  exact Or.inr ⟨M,h3,h,hbad h3⟩

theorem incides_iff : Incides x q y M ↔
    SixPerm.cameraMatrix (normal q y) x *ᵥ SixPerm.cameraVec M = 0 := by
  constructor
  · intro h
    ext k
    obtain ⟨⟨i,s⟩,rfl⟩ := rows.surjective k
    exact (SixPerm.cameraMatrix_mulVec _ _ _ i s).trans (h i s)
  · intro h i s
    exact (SixPerm.cameraMatrix_mulVec _ _ _ i s).symm.trans (congrFun h (rows (i,s)))

def SixPosition (w : World K 6) : Prop :=
  ∃ u : FrameIndex → K, PairwiseSkew (unpack u) ∧ u ∉ fiveTransversal K ∧
    ∀ i, (w i).IsBasis (unpack u i 0) (unpack u i 1)

/-- Specialize a principal open in frame space to a chart of the Grassmannian
product by keeping the change of basis at one witness constant. -/
theorem genericSixWorld [Infinite K] :
    GenericOn ((lineAtlas K).pi (Fin 6)).topology {w | SixPosition w} Set.univ := by
  obtain ⟨P,hP,good⟩ := genericSixPosition (K := K)
  obtain ⟨u,hu,hn⟩ := notMem_vanishingIdeal.mp hP
  have hs := (good u hu hn).1
  let W : World K 6 := fun i => Line.ofBasis _ _ (skew_independent hs i)
  let A := (lineAtlas K).pi (Fin 6)
  obtain ⟨p,z,hz⟩ := A.cover W
  let Z (i : Fin 6) (k : Fin 2 × Fin 2) := z (i,k)
  have mem (i : Fin 6) (s : Fin 2) : unpack u i s ∈ (lineChart (p i) (Z i)).space := by
    change unpack u i s ∈ (A.chart p z i).space
    rw [hz]
    change unpack u i s ∈ Submodule.span K {unpack u i 0,unpack u i 1}
    apply Submodule.subset_span
    fin_cases s <;> simp
  have rel (i : Fin 6) (s : Fin 2) : ∃ a b : K,
      a • lineU (p i) (Z i) + b • lineV (p i) (Z i) = unpack u i s := by
    have h := mem i s
    rw [← lineChart_isBasis] at h
    exact Submodule.mem_span_pair.mp h
  choose a b hab using rel
  let Y (i : Fin 6) (k : Fin 2 × Fin 2) : MvPolynomial (Fin 6 × Fin 2 × Fin 2) K := X (i,k)
  let F (t : FrameIndex) :=
    C (a t.1 t.2.1) * lineU (p t.1) (Y t.1) t.2.2 +
    C (b t.1 t.2.1) * lineV (p t.1) (Y t.1) t.2.2
  have val (v : Fin 6 × Fin 2 × Fin 2 → K) (i : Fin 6) (s : Fin 2) :
      unpack (polyMap F v) i s =
        a i s • lineU (p i) (fun k => v (i,k)) + b i s • lineV (p i) (fun k => v (i,k)) := by
    have he : eval v ∘ Y i = fun k => v (i,k) := by ext; simp [Y]
    have h1 := map_lineU (eval v) (p i) (Y i)
    have h2 := map_lineV (eval v) (p i) (Y i)
    rw [he] at h1 h2
    ext l
    simp [unpack,polyMap,F,← h1,← h2]
  have eq : polyMap F z = u := by
    ext ⟨i,s,l⟩
    exact congrFun ((val z i s).trans (hab i s)) l
  apply A.genericOn_of_chart_genericIn p
  refine ⟨aeval F P,notMem_vanishingIdeal.mpr ⟨z,Set.mem_univ _,?_⟩,?_⟩
  · rwa [← eval_polyMap,eq]
  intro v _ hv
  rw [← eval_polyMap] at hv
  obtain ⟨sk,nt⟩ := good _ (Set.mem_univ _) hv
  refine ⟨polyMap F v,sk,nt,fun i => ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    (((finrank_span_pair_iff _ _).mpr (skew_independent sk i)).trans
      (A.chart p v i).finrank_eq.symm)
  have incl (s : Fin 2) : unpack (polyMap F v) i s ∈ (A.chart p v i).space := by
    change _ ∈ (lineChart (p i) (fun k => v (i,k))).space
    rw [← lineChart_isBasis]
    exact Submodule.mem_span_pair.mpr ⟨_,_,(val v i s).symm⟩
  rintro _ (rfl | rfl)
  · exact incl 0
  · exact incl 1

theorem SixPosition.no_five (hw : SixPosition w) (L : Line K) (e : Fin 6) :
    ∃ i, i ≠ e ∧ Disjoint (w i).space L.space := by
  obtain ⟨u,_,ht,hb⟩ := hw
  by_contra! h
  apply ht
  refine ⟨L,e,fun i hi => ?_⟩
  have he := h i hi
  rw [Submodule.disjoint_def] at he
  push Not at he
  obtain ⟨v,hv,hl,hn⟩ := he
  rw [← hb i] at hv
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hv
  by_cases ha : a = 0
  · subst a
    rw [zero_smul,zero_add] at hl hn
    have nz : b ≠ 0 := by intro h0; simp [h0] at hn
    refine ⟨1,0,?_⟩
    simpa [inv_smul_smul₀ nz] using L.space.smul_mem b⁻¹ hl
  refine ⟨0,-(a⁻¹*b),?_⟩
  change unpack u i 0 - (-(a⁻¹*b)) • unpack u i 1 ∈ L.space
  rw [neg_smul,sub_neg_eq_add]
  simpa only [smul_add,inv_smul_smul₀ ha,smul_smul] using L.space.smul_mem a⁻¹ hl


private theorem change_annihilator {x' : Frames K} {i : Fin 6} {v : Fin 4 → K}
    (hb : (w i).IsBasis (x i 0) (x i 1)) (hb' : (w i).IsBasis (x' i 0) (x' i 1))
    (h : ∀ s, v ⬝ᵥ x i s = 0) (s : Fin 2) : v ⬝ᵥ x' i s = 0 := by
  have hm : x' i s ∈ (w i).space := by
    rw [← hb']
    apply Submodule.subset_span
    fin_cases s <;> simp
  rw [← hb] at hm
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hm
  rw [← he,dotProduct_add,dotProduct_smul,dotProduct_smul,h,h,smul_zero,smul_zero,add_zero]

theorem SixPosition.skew (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) : PairwiseSkew x := by
  obtain ⟨u,hs,_,hu⟩ := hw
  intro i j hij he
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hv
  apply skew_annihilator hs hij
  · apply change_annihilator (hb i) (hu i)
    intro s
    have ht := congrFun h (bases (0,s))
    rw [mulVec, dotProduct_comm]
      at ht
    simpa using ht
  · apply change_annihilator (hb j) (hu j)
    intro s
    have ht := congrFun h (bases (1,s))
    rw [mulVec, dotProduct_comm] at ht
    simpa using ht

theorem SixPosition.invalid_bound (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (q : Fin 6 → Fin 3) :
    zdim (invalidKernel w x q) ≤ 10 := by
  obtain ⟨u,hs,ht,hu⟩ := hw
  refine (zdim_mono ?_).trans (zdim_invalidKernel_le hs ht hu q)
  rintro y ⟨M,hm,h,hbad⟩
  refine ⟨M,hm,fun i s => ?_,hbad⟩
  rw [dotProduct_mulVec]
  exact change_annihilator (hb i) (hu i) (fun l => by rw [← dotProduct_mulVec]; exact h i l) s

end Unlabeled.Det
