module
public import Unlabeled.KoszulQuotient

@[expose] public section
noncomputable section
namespace Unlabeled.KoszulNormal
open KoszulHead KoszulSlice KoszulDegree KoszulQuotient MvPolynomial

universe u
variable {A B : Type u} [CommRing A] [CommRing B] {n v d t : ℕ}

def skip (F : Row A (v+1) (n+1)) : Row A v n :=
  reduceRow (eraseVar A v).toRingHom (tail F)

def Prefix : (p : ℕ) → Row A (v+p) (n+p) → Prop
  | 0, _ => True
  | p+1, F => LinearRow F ∧ F (unit _ 0) = X 0 ∧ Prefix p (skip F)

def residual : (p : ℕ) → Row A (v+p) (n+p) → Row A v n
  | 0, F => F
  | p+1, F => residual p (skip F)

def project : (p : ℕ) → Ext A (v+p) (n+p) → Ext A v n
  | 0, z => z
  | p+1, z => project p (dropHead (eraseVar A (v+p)).toRingHom z)

theorem eliminatePrefix {T : Type*} [Zero T] (p : ℕ) (F : Row A (v+p) (n+p))
    (ε : Ext A v n → T) (hp : Prefix p F) (he : FixedExact (residual p F) d ε) :
    FixedExact F d (ε ∘ project p) := by
  induction p with
  | zero => exact he
  | succ p ih =>
    rw [Prefix] at hp
    exact fixedExact_of_variable F d (ε ∘ project p) hp.1 hp.2.1 (ih (skip F) hp.2.2 he)

def aug (π : A →+* B) (z : E A n) := π ((coords A n).repr z ∅)

def Regular : {m : ℕ} → {A : Type u} → [CommRing A] → RowOver A m → (A →+* B) → Prop
  | 0, _, _, _, π => Function.Bijective π
  | _m+1, A, _, F, π => Function.Injective (fun a : A => F (unit A 0) * a) ∧
    ∃ (S : Type u) (_ : CommRing S) (q : A →+* S) (r : S →+* B),
      Function.Surjective q ∧ (∀ a, q a = 0 ↔ F (unit A 0) ∣ a) ∧
      π = r.comp q ∧ Regular (reduceRow q (tail F)) r

private theorem high {z : E A n} (hz : z ∈ part A n t) (ht : n < t) : z = 0 := by
  rwa [part_eq_bot ht, Submodule.mem_bot] at hz

theorem regularExact (F : RowOver A n) (π : A →+* B) (hr : Regular F π) :
    ExactAug F (aug π) := by
  induction n generalizing A with
  | zero =>
    rw [Regular] at hr
    constructor
    · intro y
      obtain ⟨a,ha⟩ := hr.2 y
      refine ⟨a • coords A 0 ∅, ⟨Submodule.smul_mem _ _ (coords_mem_part (S := A) (n := 0) ∅), fun _ => trivial⟩, ?_⟩
      unfold aug
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, ha]
    · intro z hz
      rw [high hz.1 (by decide), map_zero]
      simp [aug]
    · intro t z hz _ he
      refine ⟨0, ⟨Submodule.zero_mem _, fun _ => trivial⟩, ?_⟩
      rw [map_zero]
      by_cases ht : t = 0
      · apply (coords A 0).ext_elem
        intro s
        have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
        rw [hs, map_zero, Finsupp.zero_apply]
        exact hr.1 ((map_zero π).trans (he ht).symm)
      · exact (high hz.1 (by omega)).symm
  | succ n ih =>
    rw [Regular] at hr
    obtain ⟨reg,S,inst,q,r,surj,ker,rfl,h⟩ := hr
    have eq : (aug (r.comp q) : E A (n+1) → B) = aug r ∘ dropHead q := by
      funext z
      simp only [aug, Function.comp_apply, RingHom.comp_apply, dropHead, change_coord,
        ← repr_without]
      simp [without]
    rw [eq]
    exact exactAug_of_regularHead q F _ surj ker reg (ih _ _ h)

def powerIndex (m : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 m

private theorem mono {p : P A 1} {m : ℕ} (hp : p.IsHomogeneous m) :
    p = monomial (powerIndex m) (p.coeff (powerIndex m)) := by
  ext q
  rw [coeff_monomial]
  split
  next h => rw [h]
  next h =>
    by_contra hn
    apply h
    have e : q.degree = m := Classical.byContradiction fun he => hn (hp.coeff_eq_zero he)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at e
    apply Finsupp.ext
    intro i
    rw [Subsingleton.elim i 0]
    simp [powerIndex, e]

def atOne (A : Type u) [CommRing A] : P A 1 →+* A := eval (fun _ => 1)

theorem coefficient {p : P A 1} {m : ℕ} (hp : p.IsHomogeneous m) :
    atOne A p = p.coeff (powerIndex m) := by
  conv => lhs; rw [mono hp]
  simp [atOne, eval_monomial]

theorem inject {z w : Ext A 1 n} (hz : Term (grade A 1 d) t z)
    (hw : Term (grade A 1 d) t w) (h : change (atOne A) z = change (atOne A) w) :
    z = w := by
  by_cases ht : t ≤ d
  · apply (coords _ _).ext_elem
    intro s
    have a := hz.2 s
    have b := hw.2 s
    rw [grade, ite_eq_left ht] at a b
    change IsHomogeneous _ (d-t) at a b
    have e := congrArg (fun u => (coords A n).repr u s) h
    simp only [change_coord, coefficient a, coefficient b] at e
    exact (mono a).trans (by rw [e, ← mono b])
  · have a := term_fixed.mp hz
    have b := term_fixed.mp hw
    rw [fixedTerm_of_lt (by omega), Submodule.mem_bot] at a b
    exact a.trans b.symm

theorem liftOne (hd : n ≤ d) {z : E A n} (hz : z ∈ part A n t) :
    ∃ w, Term (grade A 1 d) t w ∧ change (atOne A) w = z := by
  by_cases ht : t ≤ d
  · let f := fun s => monomial (powerIndex (d-t)) ((coords A n).repr z s)
    let w := (coords (P A 1) n).equivFun.symm f
    have eq (s) : (coords (P A 1) n).repr w s = f s :=
      congrFun ((coords _ _).equivFun.apply_symm_apply _) s
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rw [eq]
      simp [f, hz s hs]
    · intro s
      rw [eq, grade, ite_eq_left ht]
      exact isHomogeneous_monomial _ (by simp [Finsupp.degree_eq_sum, powerIndex])
    · apply (coords _ _).ext_elem
      intro s
      rw [change_coord, eq]
      simp [f, atOne, eval_monomial]
  · refine ⟨0, term_fixed.mpr (Submodule.zero_mem _), ?_⟩
    rw [high hz (by omega)]
    apply (coords _ _).ext_elem
    intro s
    simp [change_coord]

def strandEquiv (hd : n ≤ d) (t : ℕ) :
    {z : Ext A 1 n // Term (grade A 1 d) t z} ≃ ↥(part A n t) := by
  let f : {z : Ext A 1 n // Term (grade A 1 d) t z} → ↥(part A n t) :=
    fun z => ⟨change (atOne A) z.val, by
      intro s hs
      rw [change_coord, z.property.1 s hs, map_zero]⟩
  refine Equiv.ofBijective f ⟨fun x y h => Subtype.ext (inject x.property y.property
    (congrArg (fun a : ↥(part A n t) => a.val) h)), ?_⟩
  intro y
  obtain ⟨w,hw,e⟩ := liftOne hd y.property
  exact ⟨⟨w,hw⟩,Subtype.ext e⟩

theorem strandExact (F : Row A 1 n) (hd : n ≤ d) (hl : LinearRow F)
    (π : A →+* B) (hr : Regular (reduceRow (atOne A) F) π) :
    FixedExact F d (aug π ∘ change (atOne A)) := by
  have he := regularExact _ _ hr
  have mem (t) (z : Ext A 1 n) (hz : Term (grade A 1 d) t z) :
      Term (fun _ => ⊤) t (change (atOne A) z) := by
    refine ⟨?_, fun _ => trivial⟩
    intro s hs
    rw [change_coord, hz.1 s hs, map_zero]
  constructor
  · intro y
    obtain ⟨z,hz,hy⟩ := he.onto y
    obtain ⟨w,hw,e⟩ := liftOne hd hz.1
    exact ⟨w,hw,by rw [Function.comp_apply,e,hy]⟩
  · intro z hz
    rw [Function.comp_apply, change_chain]
    exact he.kill _ (mem _ _ hz)
  · intro t z hz hc ha
    have h : boundary (reduceRow (atOne A) F) (change (atOne A) z) = 0 := by
      rw [← change_chain,hc]
      apply (coords _ _).ext_elem
      intro s
      simp [change_coord]
    obtain ⟨u,hu,eu⟩ := he.lift t _ (mem _ _ hz) h ha
    obtain ⟨w,hw,e⟩ := liftOne hd hu.1
    refine ⟨w,hw,inject (term_fixed.mpr (boundary_fixed hl (term_fixed.mp hw))) hz ?_⟩
    rw [change_chain,e,eu]

def lastAug (p : ℕ) (π : A →+* B) (z : Ext A (1+p) (n+p)) :=
  aug π (change (atOne A) (project p z : Ext A 1 n))

theorem lastAug_coeff (p : ℕ) (π : A →+* B) (z : Ext A (1+p) (n+p))
    (hz : Term (grade A 1 d) 0 (project p z : Ext A 1 n)) :
    lastAug p (n := n) π z =
      π (((coords (P A 1) n).repr (project p z) ∅).coeff (powerIndex d)) := by
  have h := hz.2 ∅
  rw [grade, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at h
  unfold lastAug aug
  rw [change_coord, coefficient (m := d) h]

theorem rank14Exact (k : ℕ) (F : Row A (1+14) (2*k+14)) (π : A →+* B)
    (hp : Prefix (v := 1) (n := 2*k) 14 F)
    (hl : LinearRow (residual (v := 1) (n := 2*k) 14 F))
    (hr : Regular (reduceRow (atOne A) (residual (v := 1) (n := 2*k) 14 F)) π) :
    FixedExact F (14+2*k) (lastAug (n := 2*k) 14 π) :=
  eliminatePrefix 14 F _ hp (strandExact _ (by omega) hl π hr)

theorem rank14Two (F : Row A 15 16) (π : A →+* B)
    (hp : Prefix (v := 1) (n := 2) 14 F)
    (hl : LinearRow (residual (v := 1) (n := 2) 14 F))
    (hr : Regular (reduceRow (atOne A) (residual (v := 1) (n := 2) 14 F)) π) :
    FixedExact F 16 (lastAug (n := 2) 14 π) :=
  rank14Exact 1 F π hp hl hr

private theorem vanish {z : Ext A 0 n} (hz : Term (grade A 0 (15+n)) t z) : z = 0 := by
  by_cases ht : n < t
  · exact high hz.1 ht
  have h := term_fixed.mp hz
  rw [fixedTerm_of_le (by omega), mem_pieceAt_iff_coeff] at h
  apply coord_ext
  intro s
  rw [map_zero]
  ext q
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hn
  have e := (h s q hn).2
  simp at e
  omega

theorem rank15Exact (F : Row A 15 (n+15)) (hp : Prefix (v := 0) (n := n) 15 F) :
    FixedExact F (15+n) (fun _ => (0 : Fin 1)) := by
  apply eliminatePrefix (v := 0) (n := n) 15 F (fun _ => (0 : Fin 1)) hp
  constructor
  · intro y
    exact ⟨0,term_fixed.mpr (Submodule.zero_mem _),Subsingleton.elim _ _⟩
  · intros; rfl
  · intro t z hz _ _
    exact ⟨0,term_fixed.mpr (Submodule.zero_mem _), (map_zero _).trans (vanish hz).symm⟩


theorem quotient_spec (F : RowOver A n) (π : A →+* B) (hr : Regular F π) :
    Function.Surjective π ∧ RingHom.ker π = Ideal.span (Set.range fun i => F (unit A i)) := by
  induction n generalizing A with
  | zero =>
    rw [Regular] at hr
    refine ⟨hr.2, le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
    · intro a ha
      have h : a = 0 := hr.1 ((RingHom.mem_ker.mp ha).trans (map_zero π).symm)
      rw [h]
      exact Ideal.zero_mem _
    · rintro _ ⟨i,rfl⟩
      exact Fin.elim0 i
  | succ n ih =>
    rw [Regular] at hr
    obtain ⟨_,S,inst,q,r,surj,ker,rfl,h⟩ := hr
    obtain ⟨hs,hk⟩ := ih _ _ h
    let I := Ideal.span (Set.range fun i => F (unit A i))
    have gen (i) : F (unit A i) ∈ I := Ideal.subset_span ⟨i,rfl⟩
    have row (i : Fin n) : reduceRow q (tail F) (unit S i) = q (F (unit A i.succ)) := by
      rw [← tail_unit]
      exact Module.Basis.constr_basis _ _ _ _
    refine ⟨hs.comp surj, le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
    · intro a ha
      have sub : RingHom.ker r ≤ Ideal.map q I := by
        rw [hk]
        apply Ideal.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change reduceRow q (tail F) (unit S i) ∈ Ideal.map q I
        rw [row]
        exact Ideal.mem_map_of_mem q (gen _)
      have hm : q a ∈ RingHom.ker r := RingHom.mem_ker.mpr (RingHom.mem_ker.mp ha)
      obtain ⟨b,hb,e⟩ := (Ideal.mem_map_iff_of_surjective q surj).mp (sub hm)
      obtain ⟨c,hc⟩ := (ker (a-b)).mp (by rw [map_sub,e,sub_self])
      have hm' : a-b ∈ I := by rw [hc]; exact I.mul_mem_right c (gen 0)
      simpa only [sub_add_cancel] using I.add_mem hm' hb
    · rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      rw [RingHom.comp_apply]
      cases i using Fin.cases with
      | zero => rw [(ker _).mpr dvd_rfl, map_zero]
      | succ i =>
        rw [← row, ← RingHom.mem_ker, hk]
        exact Ideal.subset_span ⟨i,rfl⟩

def specialize : (p : ℕ) → P A (v+p) → P A v
  | 0, f => f
  | p+1, f => specialize p (eraseVar A (v+p) f)

private theorem drop_empty (z : Ext A (v+1) (n+1)) :
    (coords (P A v) n).repr (dropHead (eraseVar A v).toRingHom z) ∅ =
      eraseVar A v ((coords (P A (v+1)) (n+1)).repr z ∅) := by
  rw [dropHead,change_coord,← repr_without]
  simp [without]

theorem project_empty (p : ℕ) (z : Ext A (v+p) (n+p)) :
    (coords (P A v) n).repr (project p z) ∅ =
      specialize p ((coords (P A (v+p)) (n+p)).repr z ∅) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h := drop_empty (A := A) (v := v+p) (n := n+p) z
    have e := (ih (dropHead (eraseVar A (v+p)).toRingHom z)).trans
      (congrArg (specialize (A := A) (v := v) p) h)
    rw [project, specialize]
    with_reducible_and_instances exact e

theorem specialize_degree (p : ℕ) (f : P A (v+p)) (hf : f.IsHomogeneous d) :
    (specialize (v := v) p f).IsHomogeneous d := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    have h : LinearSub (eraseVar A (v+p)) := by
      intro i
      cases i using Fin.cases with
      | zero => rw [erase_zero]; exact isHomogeneous_zero _ _ _
      | succ j => rw [erase_succ]; exact isHomogeneous_X _ _
    exact ih _ (h.apply hf)

theorem augmentation (p : ℕ) (π : A →+* B) (z : Ext A (1+p) (n+p))
    (hz : Term (grade A (1+p) d) 0 z) :
    lastAug (n := n) p π z =
      π ((specialize (v := 1) p ((coords (P A (1+p)) (n+p)).repr z ∅)).coeff (powerIndex d)) := by
  have h := hz.2 ∅
  rw [grade, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at h
  unfold lastAug aug
  rw [change_coord, project_empty, coefficient (specialize_degree (v := 1) (d := d) p _ h)]

end Unlabeled.KoszulNormal
