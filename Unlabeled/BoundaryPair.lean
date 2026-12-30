module

public import Unlabeled.Errors
public import Unlabeled.BoundaryWord
public import Unlabeled.CappedErrors
public import Unlabeled.SixAgreement
import Mathlib.Tactic.FinCases

/-! Theorem 14, §9.3. Two prescribed opens, with a common camera sequence. -/
@[expose] public noncomputable section
namespace Unlabeled.BoundaryPair
open DecoderRestriction CappedErrors MvPolynomial Zariski Filter
open scoped Classical MatrixGroups Matrix Topology

variable {F : Type} [Field F] {n m k b c : ℕ}

/-- Five fixed labels may be sent to *any* five labels of the true world. -/
def FixFive (w : World F n) : Prop :=
  ∀ (e f : Fin 5 ↪ Fin n) (g : PGL(4,F)), (∀ i, g • w (e i) = w (f i)) → g = 1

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

theorem generic_five_complex (n m : ℕ) :
    Prefix.Prescribed {p : Src ℂ n m | FiveRigid.Good p.1} := by
  let := (World.WA n).topology
  let := (atlas ℂ n m).topology
  have hc : Continuous (Prod.fst : Src ℂ n m → World ℂ n) := by
    refine continuous_def.mpr fun U hu => (atlas ℂ n m).isOpen_iff.mpr fun a => ?_
    let φ : GramChart.Vars n → MvPolynomial (SourceVar n (Fin m)) ℂ := fun i => X (.inl i)
    convert isOpen_ratPoint_preimage 1 φ ((World.WA n).isOpen_iff.mp hu a.1) using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
    have e : ratPoint 1 φ z = z ∘ Sum.inl := by funext i; simp [ratPoint,φ]
    rw [e]
    rfl
  obtain ⟨O,hO,⟨w,_,hw⟩,hs⟩ := FiveRigid.generic_good n
  obtain ⟨p,_⟩ := validSet_nonempty (F := ℂ) (n := n) (ι := Fin m)
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ (hO.preimage hc) ⟨(w,p.2),hw⟩
  exact ⟨_,hO.preimage hc,⟨y,hv,hy⟩,fun _ hx => hs ⟨trivial,hx.2⟩⟩

theorem five_complex (n m : ℕ) :
    Prefix.Prescribed {p : Src ℂ n m | FixFive p.1} :=
  (generic_five_complex n m).mono fun _ hp _ _ g h => (FiveRigid.five hp.2 g h).2

section Descent
open Matrix Matrix.ProjGenLinGroup DegreeReal Complete

private theorem span_lift {x y u v : Fin 4 → ℝ}
    (h : Submodule.span ℝ {x,y} ≤ Submodule.span ℝ {u,v}) :
    Submodule.span ℂ {inc ∘ x,inc ∘ y} ≤ Submodule.span ℂ {inc ∘ u,inc ∘ v} := by
  have aux (z : Fin 4 → ℝ) (hz : z ∈ ({x,y} : Set _)) :
      inc ∘ z ∈ Submodule.span ℂ {inc ∘ u,inc ∘ v} := by
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp (h (Submodule.subset_span hz))
    exact Submodule.mem_span_pair.mpr ⟨inc a,inc b,by rw [← he]; ext; simp⟩
  rw [Submodule.span_le]
  rintro _ (rfl|h')
  · exact aux x (by simp)
  · rw [Set.mem_singleton_iff] at h'
    rw [h']
    exact aux y (by simp)

private theorem lift_action {L M : Line ℝ} {L' M' : Line ℂ} (hl : LineLift L L')
    (hm : LineLift M M') (G : GL (Fin 4) ℝ) (he : G • L = M) :
    GeneralLinearGroup.map inc G • L' = M' := by
  obtain ⟨x,y,h,h'⟩ := hl
  obtain ⟨u,v,k,k'⟩ := hm
  have hb := h.smul G
  rw [he] at hb
  have hh := hb.trans k.symm
  have eq (z : Fin 4 → ℝ) : (GeneralLinearGroup.map inc G).val *ᵥ (inc ∘ z) =
      inc ∘ (G.val *ᵥ z) := funext fun i => (inc.map_mulVec G.val z i).symm
  apply Line.ext
  rw [← h'.smul (GeneralLinearGroup.map inc G),← k',eq,eq]
  exact le_antisymm (span_lift hh.le) (span_lift hh.ge)

theorem five_real (n m : ℕ) :
    Prefix.Prescribed {p : Src ℝ n m | FixFive p.1} := by
  refine (real_pullback (five_complex n m)).mono ?_
  rintro _ ⟨⟨s,rfl⟩,_,hc,⟨t,rfl⟩,ht⟩ e f g he
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    let L := GeneralLinearGroup.map inc (n := Fin 4)
    have hg := ht e f (mk (L G)) fun i =>
      lift_action (lift_line hc (e i)) (lift_line hc (f i)) G (he i)
    have hi : Function.Injective L := by
      intro A B eq
      exact Units.ext (Matrix.ext fun i j =>
        inc.injective (congrArg (fun Z : GL (Fin 4) ℂ => Z.val i j) eq))
    rw [mk_eq_one,Subgroup.mem_center_iff]
    intro A
    apply hi
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (mk_eq_one.mp hg) _

end Descent

theorem generic_start [Infinite F] (hn : 9 ≤ n) (hm : 3 ≤ m)
    (hf : Prefix.Prescribed {p : Src F n m | FixFive p.1}) :
    Prefix.Prescribed {p : Src F n m | FixFive p.1 ∧
      ∀ s : Scene F n (Fin m), s.toSource = p → Planes s} :=
  hf.inter isIrreducible_validSet (generic_planes hn hm)

/-- Permitting the changed line to be renamed does not identify the two worlds. -/
theorem inequivalent {w v : World F n} (hn : 9 ≤ n) (hf : FixFive w)
    (hv : Function.Injective v) (i : Fin n) (hfix : ∀ l, l ≠ i → v l = w l)
    (hd : v i ≠ w i) : w.toClass ≠ v.toClass := by
  intro he
  obtain ⟨g,σ,hg⟩ := World.toClass_eq_iff.mp he
  let A := Finset.univ.erase i
  have hA : 5 ≤ A.card := by simp [A,Finset.card_erase_of_mem]; omega
  let a := (Fin.castLEEmb hA).trans A.equivFin.symm.toEmbedding
  let e : Fin 5 ↪ Fin n := a.trans (Function.Embedding.subtype _)
  have hg1 : g = 1 := by
    apply hf (e.trans σ.toEmbedding) e
    intro l
    have hl : e l ≠ i := (Finset.mem_erase.mp (a l).property).1
    exact (congrFun hg (e l)).symm.trans (hfix _ hl)
  rw [hg1,one_smul] at hg
  have hi : σ i ≠ i := fun h => hd ((congrFun hg i).trans (congrArg w h))
  exact hi (hv ((hfix _ hi).trans (congrFun hg i).symm))

/-- Two different planes through a line have no other two-dimensional subspace in common. -/
theorem later_ne {A B : Camera F} {L M : Line F}
    (a : Visible A L) (a' : Visible A M) (b : Visible B L) (b' : Visible B M)
    (hp : backproj A (imageLine A L a) ≠ backproj B (imageLine B L b))
    (ha : imageLine A M a' = imageLine A L a) (hd : M ≠ L) :
    imageLine B M b' ≠ imageLine B L b := by
  intro hb
  have uniq (X : Line F) (u : Visible A X) (v : Visible B X)
      (h : imageLine A X u = imageLine A L a) (g : imageLine B X v = imageLine B L b) :
      X = backprojLine hp := by
    apply Line.ext
    apply Submodule.eq_of_le_of_finrank_eq _ (X.finrank_eq.trans (backprojLine hp).finrank_eq.symm)
    exact le_inf ((imageLine_eq_iff_le_backproj u _).mp h)
      ((imageLine_eq_iff_le_backproj v _).mp g)
  exact hd ((uniq M a' b' ha hb).trans (uniq L a b rfl rfl).symm)

theorem in_plane {A : Camera F} {L M : Line F} {u v z : Fin 4 → F} {r : F}
    (a : Visible A L) (a' : Visible A M) (h : L.IsBasis u v)
    (h' : M.IsBasis (u + r • z) v) (hz : z ∈ A.center) (hz0 : z ≠ 0) (hr : r ≠ 0) :
    imageLine A M a' = imageLine A L a ∧ M ≠ L := by
  have hu : u ∈ L.space := h ▸ Submodule.subset_span (by simp : u ∈ ({u,v} : Set _))
  have hv : v ∈ L.space := h ▸ Submodule.subset_span (by simp : v ∈ ({u,v} : Set _))
  constructor
  · have hl := (imageLine_eq_iff_le_backproj a _).mp rfl
    rw [imageLine_eq_iff_le_backproj a',← h',Submodule.span_le,Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨Submodule.add_mem _ (hl hu) (Submodule.smul_mem _ _ (center_le_backproj _ _ hz)),hl hv⟩
  · intro he
    subst M
    have hm : u + r • z ∈ L.space := by rw [← h']; exact Submodule.subset_span (by simp)
    have he := L.space.smul_mem r⁻¹ (L.space.sub_mem hm hu)
    rw [add_sub_cancel_left,inv_smul_smul₀ hr] at he
    exact not_visible_of_mem_center hz0 he hz a

section Motion
open PrefixPositive
variable {K : Type} [RCLike K]

/-- Only the first basis vector at label i moves. -/
def vary (x : Raw K n m) (i : Fin n) (z : Fin 4 → K) (r : K) : Raw K n m
  | .inl j => x (.inl j)
  | .inr (l,s,a) => x (.inr (l,s,a)) + if l = i ∧ s = 0 then r*z a else 0

@[simp] theorem vary_zero (x : Raw K n m) (i : Fin n) (z : Fin 4 → K) :
    vary x i z 0 = x := by
  funext a
  rcases a with j | ⟨l,s,a⟩ <;> simp [vary]

theorem vary_cont (x : Raw K n m) (i : Fin n) (z : Fin 4 → K) :
    Continuous (vary x i z) := by
  apply continuous_pi
  rintro (j | ⟨l,s,a⟩)
  · exact continuous_const
  · by_cases h : l = i ∧ s = 0 <;> simp [vary,h] <;> fun_prop

variable [NeZero m] {x : Raw K n m}

theorem vary_basis (i : Fin n) (z : Fin 4 → K) (r : K)
    (h : Admissible (vary x i z r)) :
    ((scene h).world i).IsBasis (linesOf x i 0 + r • z) (linesOf x i 1) := by
  have a : linesOf (vary x i z r) i 0 = linesOf x i 0 + r • z := by
    ext; simp [linesOf,vary]
  have b : linesOf (vary x i z r) i 1 = linesOf x i 1 := by
    ext; simp [linesOf,vary]
  rw [← a,← b]
  exact Line.ofBasis_isBasis _ _ (h.indep i)

theorem vary_fixed (hx : Admissible x) (i : Fin n) (z : Fin 4 → K) (r : K)
    (hy : Admissible (vary x i z r)) (l : Fin n) (hl : l ≠ i) :
    (scene hy).world l = (scene hx).world l := by
  have he (s) : linesOf (vary x i z r) l s = linesOf x l s := by
    ext; simp [linesOf,vary,hl]
  apply Line.ext
  change Submodule.span K {linesOf (vary x i z r) l 0,linesOf (vary x i z r) l 1} = _
  rw [he,he]
  rfl

omit [NeZero m] in
theorem stay (p : MvPolynomial (D n m) K) (hp : eval x p ≠ 0)
    (i : Fin n) (z : Fin 4 → K) :
    ∀ᶠ r in 𝓝 (0 : K), eval (vary x i z r) p ≠ 0 :=
  ((OpenBox.continuous_eval p).comp (vary_cont x i z)).continuousAt.eventually_ne
    (by simpa using hp)

end Motion

/-- Both origins have the same cameras. The distinguished line has the same
image in exactly the indicated view. -/
structure Pair (s t : Scene F n (Fin m)) (i : Fin n) (first : Fin m) : Prop where
  cameras : t.camera = s.camera
  fixed : ∀ l, l ≠ i → t.world l = s.world l
  different : t.world i ≠ s.world i
  inequivalent : s.world.toClass ≠ t.world.toClass
  common : s.ordered first i = t.ordered first i
  later : ∀ j, j ≠ first → s.ordered j i ≠ t.ordered j i

theorem Pair.fixed_image {s t : Scene F n (Fin m)} {i : Fin n} {first : Fin m}
    (h : Pair s t i first) (j l) (hl : l ≠ i) : s.ordered j l = t.ordered j l := by
  have aux {C D : Camera F} {L M : Line F} (u : Visible C L) (v : Visible D M)
      (e : D = C) (g : M = L) : imageLine C L u = imageLine D M v := by
    subst D M; rfl
  exact aux ((s.valid j).visible l) ((t.valid j).visible l)
    (congrFun h.cameras j) (h.fixed l hl)

section Geometry
open PrefixPositive
variable {K : Type} [RCLike K]

theorem perturb (hn : 9 ≤ n) (hm : 3 ≤ m)
    (hf : Prefix.Prescribed {p : Src K n m | FixFive p.1})
    {U V : Set (Src K n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V)
    (i : Fin n) (first : Fin m) :
    ∃ s t : Scene K n (Fin m), s.toSource ∈ U ∧ t.toSource ∈ V ∧ Pair s t i first := by
  let : NeZero m := ⟨by omega⟩
  have good := (hu.inter isIrreducible_validSet hv).inter isIrreducible_validSet
    (generic_start hn hm hf)
  obtain ⟨p,hp,sub⟩ := principal good
  obtain ⟨x,_,hx⟩ := notMem_vanishingIdeal.mp hp
  obtain ⟨a,⟨hs,_⟩,rigid,planes⟩ := sub x trivial hx
  let s := scene a
  have hne : (s.camera first).center ≠ ⊥ := by
    intro he
    have h := (s.camera first).finrank_center
    rw [he,finrank_bot] at h
    omega
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have near : ∀ᶠ r in 𝓝[≠] (0 : K), eval (vary x i z r) p ≠ 0 :=
    (stay p hx i z).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr0⟩ := (near.and self_mem_nhdsWithin).exists
  obtain ⟨a',⟨_,ht⟩,_⟩ := sub _ trivial hr
  let t := scene a'
  have hfix : ∀ l, l ≠ i → t.world l = s.world l := vary_fixed a i z r a'
  have h0 := in_plane ((s.valid first).visible i) ((t.valid first).visible i)
    (Line.ofBasis_isBasis _ _ (a.indep i)) (vary_basis i z r a') hz hz0 hr0
  refine ⟨s,t,hs,ht,rfl,hfix,h0.2,
    inequivalent hn rigid (t.valid first).world_injective i hfix h0.2,h0.1.symm,?_⟩
  intro j hj
  exact Ne.symm (later_ne ((s.valid first).visible i) ((t.valid first).visible i)
    ((s.valid j).visible i) ((t.valid j).visible i) (planes s rfl first j hj.symm i) h0.1 h0.2)

end Geometry

section Word
open BoundaryWord Occurrences

/-- Every label exhausts its budget, even though each view costs at most one. -/
def Exact {J X : Type*} [Fintype J] {R C : J → Fin n → X}
    (A : CappedExplanation R C b 1) :=
  ∀ l, (Finset.univ.filter fun j => l ∈ errors R C A.assign j).card = b

private theorem transport {J X : Type*} [Fintype J]
    (e : J ≃ Fin m) (R : J → Fin n → X) (C : Fin m → Fin n → X)
    (A : Explanation R (C ∘ e) b)
    (ha : ∀ l, (Finset.univ.filter fun j => l ∈ errors R (C ∘ e) A.assign j).card = b) :
    ∃ B : CappedExplanation (R ∘ e.symm) C b 1, Exact B := by
  have aux : ∃ B : CappedExplanation (R ∘ e.symm) (C ∘ e ∘ e.symm) b 1, Exact B := by
    refine ⟨ofExplanationOne (BoundaryWord.shorten A e.symm.toEmbedding),fun l => ?_⟩
    refine Eq.trans ?_ (ha l)
    change (Finset.univ.filter fun j => l ∈ errors R (C ∘ e) A.assign (e.symm j)).card = _
    apply Finset.card_bij (fun j _ => e.symm j)
    · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => e.symm.injective h
    · intro j hj
      exact ⟨e j,by simpa using hj,e.symm_apply_apply _⟩
  rw [show C ∘ e ∘ e.symm = C by funext j; simp] at aux
  exact aux

def order (n b : ℕ) : View n b ≃ Fin (m0 n b) :=
  let e := Fintype.equivFinOfCardEq (show Fintype.card (View n b) = m0 n b from size)
  e.trans (Equiv.swap (e none) ⟨0,by unfold m0; omega⟩)

theorem order_first (n b : ℕ) : (order n b none).val = 0 := by simp [order]

theorem realize {s t : Scene F n (Fin (m0 n b))} {i : Fin n}
    (h : Pair s t i (order n b none)) :
    ∃ (R : OrderedData F n (Fin (m0 n b))) (A : SceneCappedExplanation s R b 1)
      (B : SceneCappedExplanation t R b 1), Exact A ∧ Exact B := by
  let e := order n b
  let L := s.ordered ∘ e
  let D := t.ordered ∘ e
  have hl (j) : Function.Injective (L j) := (s.valid (e j)).ordered_injective
  have hd (j) : Function.Injective (D j) := (t.valid (e j)).ordered_injective
  have hf (j l) (h' : l ≠ i) : L j l = D j l := h.fixed_image _ _ h'
  have he : L none i = D none i := h.common
  have hn (j) (h' : j ≠ none) : L j i ≠ D j i := h.later _ (e.injective.ne h')
  let R := word i L D
  obtain ⟨A,hA⟩ := transport e R s.ordered (left i L D hl) (left_exact i L D hd hl hf hn)
  obtain ⟨B,hB⟩ := transport e R t.ordered (right i L D hd hf he)
    (right_exact i L D hl hd hf he hn)
  exact ⟨_,A,B,hA,hB⟩

end Word

/-- Interface for the world lower bound and for extending the pair in Corollary 18. -/
def Collisions (F : Type) [Field F] (n m b c : ℕ) :=
  ∀ {U V : Set (Src F n m)}, Prefix.Prescribed U → Prefix.Prescribed V →
    ∃ (s t : Scene F n (Fin m)) (R : OrderedData F n (Fin m)),
      s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.world.toClass ≠ t.world.toClass ∧
      Nonempty (SceneCappedExplanation s R b c) ∧ Nonempty (SceneCappedExplanation t R b c)

section Boundary
variable {K : Type} [RCLike K]

theorem boundary (hn : 9 ≤ n) (hb : 1 ≤ b)
    (hf : Prefix.Prescribed {p : Src K n (m0 n b) | FixFive p.1})
    {U V : Set (Src K n (m0 n b))} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V)
    (i : Fin n) :
    ∃ (s t : Scene K n (Fin (m0 n b))) (R : OrderedData K n (Fin (m0 n b)))
      (A : SceneCappedExplanation s R b 1) (B : SceneCappedExplanation t R b 1),
      s.toSource ∈ U ∧ t.toSource ∈ V ∧ Pair s t i (order n b none) ∧ Exact A ∧ Exact B := by
  have hm : 3 ≤ m0 n b := by
    have := Nat.mul_le_mul_left (n+1) hb
    unfold m0
    omega
  obtain ⟨s,t,hs,ht,h⟩ := perturb hn hm hf hu hv i (order n b none)
  obtain ⟨R,A,B,hA,hB⟩ := realize h
  exact ⟨s,t,R,A,B,hs,ht,h,hA,hB⟩

theorem boundary_pairs (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : Prefix.Prescribed {p : Src K n (m0 n b) | FixFive p.1}) :
    Collisions K n (m0 n b) b c := by
  intro U V hu hv
  obtain ⟨s,t,R,A,B,hs,ht,h,_⟩ := boundary hn hb hf hu hv ⟨0,by omega⟩
  exact ⟨s,t,R,hs,ht,h.inequivalent,⟨A.weakenCap hc⟩,⟨B.weakenCap hc⟩⟩

theorem boundary_complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Collisions ℂ n (m0 n b) b c :=
  boundary_pairs hn hb hc (five_complex n _)

theorem boundary_real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Collisions ℝ n (m0 n b) b c :=
  boundary_pairs hn hb hc (five_real n _)

end Boundary

/-- Pull back both opens before constructing the long pair. -/
theorem shorten [Infinite F] (hp : Collisions F n m b c)
    (d : Fin k ↪ Fin m) (j : Fin k) : Collisions F n k b c := by
  intro U V hu hv
  obtain ⟨s,t,R,hs,ht,he,⟨A⟩,⟨B⟩⟩ :=
    hp (Complete.generic_cut d j hu) (Complete.generic_cut d j hv)
  exact ⟨s.restrict d,t.restrict d,R ∘ d,hs,ht,he,
    ⟨A.restrict d d.injective⟩,⟨B.restrict d d.injective⟩⟩

theorem complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hle : k ≤ m0 n b) : Collisions ℂ n k b c :=
  shorten (boundary_complex hn hb hc) (Fin.castLEEmb hle) ⟨0,hk⟩

theorem real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hle : k ≤ m0 n b) : Collisions ℝ n k b c :=
  shorten (boundary_real hn hb hc) (Fin.castLEEmb hle) ⟨0,hk⟩

end Unlabeled.BoundaryPair
