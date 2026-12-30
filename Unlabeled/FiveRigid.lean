module

public import Unlabeled.World
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Rigidity of five labels and gluing partial matches (Lemma 15) -/

@[expose] public noncomputable section
namespace Unlabeled.FiveRigid
open Matrix GramChart Det Zariski MvPolynomial World
open scoped MatrixGroups Classical

variable {n m : ℕ} {R : Type*} [CommRing R]

abbrev Four (n : ℕ) := Fin 4 ↪ Fin n

def pair (x : Family R n) (i j : Fin n) := (join (frame (x i)) (frame (x j))).det

theorem pair_edge (x : Frames R) (i j : Fin 6) : pair x i j = edge x i j :=
  (edge_join x i j).symm

def num (x : Family R n) (e : Four n) := pair x (e 0) (e 1) * pair x (e 2) (e 3)
def den (x : Family R n) (e : Four n) := pair x (e 0) (e 2) * pair x (e 1) (e 3)
def rho (x : Family ℂ n) (e : Four n) := num x e / den x e

def Bases (w : World ℂ n) (x : Family ℂ n) := ∀ i, (w i).IsBasis (x i 0) (x i 1)

theorem bases_exist (w : World ℂ n) : ∃ x, Bases w x := by
  choose u v h using fun i => (w i).exists_isBasis
  exact ⟨fun i => ![u i,v i],h⟩

private theorem relate {L : Line ℂ} {P Q : Col ℂ}
    (hp : L.IsBasis (P.col 0) (P.col 1)) (hq : L.IsBasis (Q.col 0) (Q.col 1)) :
    ∃ B : M ℂ, P * B = Q := by
  have h (s : Fin 2) : Q.col s ∈ Submodule.span ℂ {P.col 0,P.col 1} := by
    rw [hp,← hq]
    apply Submodule.subset_span
    fin_cases s <;> simp
  choose a b e using fun s => Submodule.mem_span_pair.mp (h s)
  refine ⟨Matrix.of ![a,b],?_⟩
  ext i s
  simpa [Matrix.col,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using congrFun (e s) i

private theorem scale {x : Family ℂ n} {y : Family ℂ m} {e : Four n} {f : Four m}
    {w : World ℂ n} {v : World ℂ m} (hx : Bases w x) (hy : Bases v y)
    (g : PGL(4,ℂ)) (h : ∀ i, g • w (e i) = v (f i)) :
    ∃ c : ℂ, num y f = c * num x e ∧ den y f = c * den x e := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    have hb (i : Fin 4) : (v (f i)).IsBasis ((G.val * frame (x (e i))).col 0)
        ((G.val * frame (x (e i))).col 1) := by
      rw [← h i]
      exact (hx _).smul G
    choose B hB using fun i => relate (Q := frame (y (f i))) (hb i) (hy (f i))
    have eq (i j : Fin 4) : pair y (f i) (f j) =
        G.val.det * pair x (e i) (e j) * ((B i).det * (B j).det) := by
      rw [pair,pair,← hB,← hB,← join_diag,← mul_join,det_mul,det_mul,det_diag]
    refine ⟨G.val.det^2 * (B 0).det * (B 1).det * (B 2).det * (B 3).det,?_,?_⟩
    · rw [num,num,eq,eq]; ring
    · rw [den,den,eq,eq]; ring

/-- Arbitrary bases on the two sides, with no condition on any other labels. -/
theorem rho_invariant {x : Family ℂ n} {y : Family ℂ m} {e : Four n} {f : Four m}
    {w : World ℂ n} {v : World ℂ m} (hx : Bases w x) (hy : Bases v y)
    (g : PGL(4,ℂ)) (h : ∀ i, g • w (e i) = v (f i)) :
    (den x e ≠ 0 ↔ den y f ≠ 0) ∧ rho x e = rho y f := by
  obtain ⟨c,hc,hd⟩ := scale hx hy g h
  obtain ⟨d,_,he⟩ := scale hy hx g⁻¹ (e := f) (f := e)
    (fun i => by rw [← h,inv_smul_smul])
  have iff : den x e ≠ 0 ↔ den y f ≠ 0 := by
    constructor
    · intro hn hz; exact hn (he.trans (by rw [hz,mul_zero]))
    · intro hn hz; exact hn (hd.trans (by rw [hz,mul_zero]))
  refine ⟨iff,?_⟩
  by_cases z : den x e = 0
  · simp [rho,hd,z]
  rw [rho,rho,div_eq_div_iff z (iff.mp z),hc,hd]
  ring

private theorem map_pair {S : Type*} [CommRing S] (f : R →+* S)
    (v : Vars n → R) (i j : Fin n) :
    f (pair (affine v) i j) = pair (affine (f ∘ v)) i j := by
  have ev (l : Fin n) (s : Fin 2) : f ∘ affine v l s = affine (f ∘ v) l s := by
    fin_cases s
    · exact map_lineU f 1 (fun k => v (l,k))
    · exact map_lineV f 1 (fun k => v (l,k))
  rw [pair,pair,RingHom.map_det]
  apply congrArg Matrix.det
  ext r k
  obtain ⟨k,rfl⟩ := split.surjective k
  cases k with
  | inl a => simpa [join,frame] using congrFun (ev i a) r
  | inr a => simpa [join,frame] using congrFun (ev j a) r

private def sample (z : Fin n → ℂ) (t : Vars n) := if t.2.1 = t.2.2 then z t.1 else 0

private theorem sample_pair (z : Fin n → ℂ) (i j : Fin n) :
    pair (affine (sample z)) i j = (z i - z j)^2 := by
  let A : GramEvaluation.Triple ℂ := ![z i • 1,z j • 1,0]
  have ei : affine (sample z) i = GramEvaluation.graphFrames A 3 := by
    ext s l
    fin_cases s <;> fin_cases l <;>
      simp [affine,sample,lineU,lineV,GramEvaluation.graphFrames,
        GramEvaluation.upper,GramEvaluation.lower,A,Matrix.one_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  have ej : affine (sample z) j = GramEvaluation.graphFrames A 4 := by
    ext s l
    fin_cases s <;> fin_cases l <;>
      simp [affine,sample,lineU,lineV,GramEvaluation.graphFrames,
        GramEvaluation.upper,GramEvaluation.lower,A,Matrix.one_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  rw [pair,ei,ej,← edge_join,GramEvaluation.edge_graph _ _ _ (by decide) (by decide)]
  simp [GramEvaluation.lower,A,det_fin_two,sq]

def diff (x : Family R n) (e f : Four n) :=
  num x e * den x f - den x e * num x f

def Exclusive (e f : Four n) := ∃ i, ∀ j, f j ≠ e i

private theorem nonzero {z : Fin n → ℂ} {i j : Fin n} (h : z i ≠ z j) :
    pair (affine (sample z)) i j ≠ 0 := by
  rw [sample_pair]
  exact pow_ne_zero _ (sub_ne_zero.mpr h)

/-- Move only the exclusive line to its partner in the numerator. -/
private theorem witness {e f : Four n} (ho : Exclusive e f) :
    ∃ v : Vars n → ℂ, diff (affine v) e f ≠ 0 := by
  obtain ⟨i,hi⟩ := ho
  let mate : Fin 4 → Fin 4 := ![1,0,3,2]
  let z (l : Fin n) : ℂ := if l = e i then (e (mate i)).val else l.val
  have right (j : Fin 4) : z (f j) = (f j).val := by simp [z,hi j]
  have rn (j k : Fin 4) (h : j ≠ k) : pair (affine (sample z)) (f j) (f k) ≠ 0 := by
    apply nonzero
    rw [right,right]
    exact fun he => h (f.injective (Fin.ext (Nat.cast_injective he)))
  have same : z (e i) = z (e (mate i)) := by
    simp [z]
  have inj (a b : Fin 4) (h : a ≠ b) : (e a).val ≠ (e b).val :=
    fun he => h (e.injective (Fin.ext he))
  have left : num (affine (sample z)) e = 0 := by
    rw [num,sample_pair,sample_pair]
    fin_cases i <;> simp [mate] at same <;> simp [same]
  have dn : den (affine (sample z)) e ≠ 0 := by
    apply mul_ne_zero <;> apply nonzero
    all_goals
      fin_cases i <;> simp [z,mate,e.injective.eq_iff] <;> apply inj <;> decide
  refine ⟨sample z,?_⟩
  rw [diff,left,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero dn (mul_ne_zero (rn 0 1 (by decide)) (rn 2 3 (by decide))))

def Defined (w : World ℂ n) := ∀ (x : Family ℂ n), Bases w x → ∀ e : Four n, den x e ≠ 0

def Distinct (w : World ℂ n) := ∀ e f : Four n, Exclusive e f →
  ∃ x : Family ℂ n, Bases w x ∧ diff x e f ≠ 0

theorem generic_defined (n : ℕ) :
    GenericOn (WA n).topology {w | Defined w} Set.univ := by
  have one (e : Four n) : GenericOn (WA n).topology
      {w | ∃ x, Bases w x ∧ den x e ≠ 0} Set.univ := by
    apply (WA n).genericOn_of_chart_genericIn (fun _ => 1)
    let p : MvPolynomial (Vars n) ℂ := den (affine X) e
    have ev (v : Vars n → ℂ) : eval v p = den (affine v) e := by
      simp only [p,den,map_mul,map_pair,eval_comp_X]
    let z := fun i : Fin n => (i.val : ℂ)
    have nz (a b : Fin 4) (h : a ≠ b) : z (e a) ≠ z (e b) :=
      fun he => h (e.injective (Fin.ext (Nat.cast_injective he)))
    refine ⟨p,notMem_vanishingIdeal.mpr ⟨sample z,Set.mem_univ _,?_⟩,?_⟩
    · rw [ev]
      exact mul_ne_zero (nonzero (nz 0 2 (by decide))) (nonzero (nz 1 3 (by decide)))
    · intro v _ hv
      exact ⟨affine v,fun i => lineChart_isBasis 1 (fun k => v (i,k)),by rwa [ev] at hv⟩
  apply (GenericOn.iInter irreducible_world one).mono
  intro w hw x hx e
  obtain ⟨y,hy,hne⟩ := Set.mem_iInter.mp hw.2 e
  exact (rho_invariant (e := e) (f := e) hy hx 1 (fun _ => one_smul _ _)).1.mp hne

theorem generic_distinct (n : ℕ) :
    GenericOn (WA n).topology {w | Distinct w} Set.univ := by
  have one (e f : Four n) (ho : Exclusive e f) : GenericOn (WA n).topology
      {w | ∃ x, Bases w x ∧ diff x e f ≠ 0} Set.univ := by
    apply (WA n).genericOn_of_chart_genericIn (fun _ => 1)
    let p : MvPolynomial (Vars n) ℂ := diff (affine X) e f
    have ev (v : Vars n → ℂ) : eval v p = diff (affine v) e f := by
      simp only [p,diff,num,den,map_sub,map_mul,map_pair,eval_comp_X]
    obtain ⟨v,hv⟩ := witness ho
    refine ⟨p,notMem_vanishingIdeal.mpr ⟨v,Set.mem_univ _,by rwa [ev]⟩,?_⟩
    intro u _ hu
    exact ⟨affine u,fun i => lineChart_isBasis 1 (fun k => u (i,k)),by rwa [ev] at hu⟩
  let I := {t : Four n × Four n // Exclusive t.1 t.2}
  have h := GenericOn.iInter irreducible_world fun i : I => one _ _ i.property
  exact h.mono fun _ hw e f he => Set.mem_iInter.mp hw.2 ⟨(e,f),he⟩

def Good (w : World ℂ n) := FiveGood w ∧ Defined w ∧ Distinct w

theorem generic_good (n : ℕ) : GenericOn (WA n).topology {w | Good w} Set.univ :=
  GenericOn.inter irreducible_world (generic_five n)
    (GenericOn.inter irreducible_world (generic_defined n) (generic_distinct n))

theorem rho_basis {w : World ℂ n} {x y : Family ℂ n} (hx : Bases w x) (hy : Bases w y)
    (e : Four n) : rho x e = rho y e :=
  (rho_invariant (e := e) (f := e) hx hy 1 (fun _ => one_smul _ _)).2

theorem Good.ratio_ne {w : World ℂ n} (hw : Good w) {x y : Family ℂ n}
    (hx : Bases w x) (hy : Bases w y) {e f : Four n} (ho : Exclusive e f) :
    rho x e ≠ rho y f := by
  obtain ⟨u,hu,hd⟩ := hw.2.2 e f ho
  rw [rho_basis hx hu e,rho_basis hy hu f,rho,rho]
  intro he
  apply hd
  exact sub_eq_zero.mpr (((div_eq_div_iff (hw.2.1 u hu e) (hw.2.1 u hu f)).mp he).trans
    (mul_comm _ _))

theorem Good.range_eq {w : World ℂ n} (hw : Good w) {x y : Family ℂ n}
    (hx : Bases w x) (hy : Bases w y) {e f : Four n} (h : rho x e = rho y f) :
    Set.range e = Set.range f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    by_contra hn
    exact hw.ratio_ne hx hy (e := e) (f := f) ⟨i,fun j he => hn ⟨j,he⟩⟩ h
  · rintro _ ⟨i,rfl⟩
    by_contra hn
    exact hw.ratio_ne hy hx (e := f) (f := e) ⟨i,fun j he => hn ⟨j,he⟩⟩ h.symm

theorem Good.ratio_ne_of_range_ne {w : World ℂ n} (hw : Good w) {x y : Family ℂ n}
    (hx : Bases w x) (hy : Bases w y) {e f : Four n} (hne : Set.range e ≠ Set.range f) :
    rho x e ≠ rho y f := fun he => hne (hw.range_eq hx hy he)

theorem recover_five {e f : Fin 5 ↪ Fin n}
    (h : ∀ a : Four 5, Set.range (a.trans e) = Set.range (a.trans f)) : e = f := by
  apply Function.Embedding.ext
  intro i
  have get (k : Fin 5) (hk : i ≠ k) : ∃ j, j ≠ k ∧ f j = e i := by
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hk
    have mem : e i ∈ Set.range (k.succAboveEmb.trans e) := ⟨l,congrArg e hl⟩
    rw [h] at mem
    obtain ⟨j,hj⟩ := mem
    exact ⟨k.succAbove j,Fin.succAbove_ne _ _,hj⟩
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨j,_,hj⟩ := get k hk.symm
  by_cases eij : i = j
  · exact hj.symm.trans (congrArg f eij.symm)
  obtain ⟨l,hl,he⟩ := get j eij
  exact (hl (f.injective (he.trans hj.symm))).elim

theorem five {w : World ℂ n} (hw : Good w) {e f : Fin 5 ↪ Fin n}
    (g : PGL(4,ℂ)) (h : ∀ i, g • w (e i) = w (f i)) : e = f ∧ g = 1 := by
  obtain ⟨x,hx⟩ := bases_exist w
  have ef := recover_five (e := e) (f := f) fun a =>
    hw.range_eq hx hx (rho_invariant (e := a.trans e) (f := a.trans f)
      hx hx g (fun i => h (a i))).2
  subst f
  exact ⟨rfl,five_stabilizer (hw.1 e) g h⟩

theorem Good.injective {w : World ℂ n} (hw : Good w) (hn : 5 ≤ n) :
    Function.Injective w := by
  intro i j h
  by_contra ne
  let a : Fin 5 ↪ Fin n := Fin.castLEEmb hn
  let e := a.trans (Equiv.swap (a 0) i).toEmbedding
  have e0 : e 0 = i := by simp [e]
  let f := e.trans (Equiv.swap i j).toEmbedding
  have eq : e = f := (five hw (e := e) (f := f) 1 (by
    intro l
    rw [one_smul]
    change w (e l) = w (Equiv.swap i j (e l))
    by_cases hi : e l = i
    · rw [hi,Equiv.swap_apply_left,h]
    by_cases hj : e l = j
    · rw [hj,Equiv.swap_apply_right,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj])).1
  have f0 : f 0 = j := by simp [f,e0]
  exact ne (e0.symm.trans (eq ▸ f0))

/-- On a six-line restriction the denominators also follow directly from DetExceptional. -/
theorem den_of_six {w : World ℂ 6} (hw : SixPosition w)
    {x : Family ℂ 6} (hx : Bases w x) (e : Four 6) : den x e ≠ 0 := by
  rw [den,pair_edge,pair_edge]
  exact mul_ne_zero (hw.skew hx _ _ (e.injective.ne (by decide)))
    (hw.skew hx _ _ (e.injective.ne (by decide)))

/-- A partial bijection is an embedding of a subset of competitor labels into
the true labels. No genericity is required on the competitor. -/
abbrev Matching (s : Finset (Fin m)) (n : ℕ) := ↥s ↪ Fin n

def Realizes (w : World ℂ n) (v : World ℂ m) {s : Finset (Fin m)}
    (p : Matching s n) (g : PGL(4,ℂ)) := ∀ i : ↥s, g • v i = w (p i)

variable {w : World ℂ n} {v : World ℂ m} {s t : Finset (Fin m)}
  {p : Matching s n} {q : Matching t n} {g h : PGL(4,ℂ)}

theorem overlap (hw : Good w) (hp : Realizes w v p g) (hq : Realizes w v q h)
    (hc : 5 ≤ (s ∩ t).card) :
    g = h ∧ ∀ i (hi : i ∈ s) (hj : i ∈ t), p ⟨i,hi⟩ = q ⟨i,hj⟩ := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 5) (β := ↥(s ∩ t : Finset (Fin m))) (by rw [Fintype.card_fin,Fintype.card_coe]; exact hc)
  let l : Fin 5 ↪ ↥s := ⟨fun i => ⟨(a i).val,(Finset.mem_inter.mp (a i).property).1⟩,
    fun i j e => a.injective (Subtype.ext (congrArg (fun x : ↥s => x.val) e))⟩
  let r : Fin 5 ↪ ↥t := ⟨fun i => ⟨(a i).val,(Finset.mem_inter.mp (a i).property).2⟩,
    fun i j e => a.injective (Subtype.ext (congrArg (fun x : ↥t => x.val) e))⟩
  have e := five hw (e := l.trans p) (f := r.trans q) (h * g⁻¹) (by
    intro i
    change (h * g⁻¹) • w (p (l i)) = w (q (r i))
    rw [← hp,mul_smul,inv_smul_smul]
    exact hq (r i))
  have eq := (mul_inv_eq_one.mp e.2).symm
  refine ⟨eq,?_⟩
  have hn : 5 ≤ n := by simpa using Fintype.card_le_of_embedding (l.trans p)
  intro i hi hj
  apply hw.injective hn
  rw [← hp,← hq,eq]

/-- Injectivity on the union only needs distinct competitor lines there.
In particular it holds for every competitor admitting a valid view. -/
theorem extend_union (hw : Good w)
    (hv : Function.Injective (fun i : ↥(s ∪ t : Finset (Fin m)) => v i.val))
    (hp : Realizes w v p g) (hq : Realizes w v q h) (hc : 5 ≤ (s ∩ t).card) :
    g = h ∧ ∃ u : Matching (s ∪ t) n, Realizes w v u g ∧
      (∀ i : ↥s, u ⟨i.val,Finset.mem_union_left _ i.property⟩ = p i) ∧
      (∀ i : ↥t, u ⟨i.val,Finset.mem_union_right _ i.property⟩ = q i) := by
  obtain ⟨rfl,eq⟩ := overlap hw hp hq hc
  let u (i : ↥(s ∪ t : Finset (Fin m))) := if hi : i.val ∈ s then p ⟨i,hi⟩
    else q ⟨i,(Finset.mem_union.mp i.property).resolve_left hi⟩
  have act (i) : g • v i.val = w (u i) := by
    unfold u
    split
    next hi => exact hp ⟨i.val,hi⟩
    next hi => exact hq ⟨i.val,(Finset.mem_union.mp i.property).resolve_left hi⟩
  have inj : Function.Injective u := by
    intro i j he
    have e : g • v i.val = g • v j.val := by rw [act,act,he]
    exact hv (MulAction.injective g e)
  refine ⟨rfl,⟨u,inj⟩,act,?_,?_⟩
  · intro i
    exact dite_eq_left i.property
  · intro i
    change u _ = _
    unfold u
    split
    next hi => exact eq i hi i.property
    next => rfl

theorem extend_valid (hw : Good w) {c : Camera ℂ} (hv : Valid c v)
    (hp : Realizes w v p g) (hq : Realizes w v q h) (hc : 5 ≤ (s ∩ t).card) :
    g = h ∧ ∃ u : Matching (s ∪ t) n, Realizes w v u g ∧
      (∀ i : ↥s, u ⟨i.val,Finset.mem_union_left _ i.property⟩ = p i) ∧
      (∀ i : ↥t, u ⟨i.val,Finset.mem_union_right _ i.property⟩ = q i) :=
  extend_union hw (fun _ _ he => Subtype.ext (hv.world_injective he)) hp hq hc

/-- The five-line and six-line conditions can be imposed before any matching
or competitor is chosen. -/
theorem generic_with_world (n : ℕ) :
    GenericOn (WA n).topology {w | Good w ∧ World.GoodWorld w} Set.univ :=
  GenericOn.inter irreducible_world (generic_good n) (World.generic_goodWorld n)

/-- One common transformation for an arbitrary domain of at least six labels. -/
theorem of_all_six (hw : Good w) (hs : 6 ≤ s.card) (p : Matching s n)
    (h6 : ∀ a : Fin 6 ↪ ↥s, ∃ g : PGL(4,ℂ), ∀ i, g • v (a i) = w (p (a i))) :
    ∃ g, Realizes w v p g := by
  let E := (Fintype.equivFinOfCardEq (α := ↥s) (n := s.card) (by simp)).symm
  let f := E.toEmbedding.trans p
  let W : World ℂ s.card := w ∘ f
  let V : World ℂ s.card := fun i => v (E i)
  have good : FiveGood W := fun a => hw.1 (a.trans f)
  have eq (a : Fin 6 ↪ Fin s.card) : ∃ g : PGL(4,ℂ), ∀ i, g • W (a i) = V (a i) := by
    obtain ⟨g,hg⟩ := h6 (a.trans E.toEmbedding)
    refine ⟨g⁻¹,fun i => ?_⟩
    rw [inv_smul_eq_iff]
    exact (hg i).symm
  obtain ⟨g,hg⟩ := World.glue (w' := V) hs good eq
  refine ⟨g⁻¹,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := E.surjective j
  rw [inv_smul_eq_iff]
  exact (hg i).symm

theorem six_obstruction (hw : Good w) (hs : 6 ≤ s.card)
    (hn : ¬ ∃ g, Realizes w v p g) :
    ∃ a : Fin 6 ↪ ↥s, ¬ ∃ g : PGL(4,ℂ), ∀ i, g • v (a i) = w (p (a i)) := by
  by_contra! h
  exact hn (of_all_six hw hs p h)

end Unlabeled.FiveRigid
