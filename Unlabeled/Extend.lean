module

public import Unlabeled.DegreeComplete
public import Unlabeled.PairCompletion
public import Unlabeled.Prefix
public import Unlabeled.Separating
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.Extend
open MvPolynomial Zariski Filter Module Topology
open scoped Classical MatrixGroups

variable {K : Type} [RCLike K] {σ τ : Type} [Fintype σ] [Fintype τ]

section Differential
variable [DecidableEq σ]

theorem poly_strict (p : MvPolynomial σ K) (x : σ → K) :
    HasStrictFDerivAt (fun y : σ → K => eval y p)
      (∑ i : σ, eval x (pderiv i p) •
        ContinuousLinearMap.proj (R := K) (φ := fun _ : σ => K) i) x := by
  let pr (i : σ) : (σ → K) →L[K] K := ContinuousLinearMap.proj (R := K) (φ := fun _ : σ => K) i
  change HasStrictFDerivAt (fun y : σ → K => eval y p) (∑ i : σ, eval x (pderiv i p) • pr i) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : σ, eval x (pderiv i (C a)) • pr i) = 0 := by
      ext u; simp
    rw [h0]
    simpa using hasStrictFDerivAt_const a x
  | add p q hp hq =>
    have hadd : (∑ i : σ, eval x (pderiv i (p + q)) • pr i) =
        (∑ i : σ, eval x (pderiv i p) • pr i) + (∑ i : σ, eval x (pderiv i q) • pr i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext u; simp [add_mul]
    rw [hadd]
    simpa [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hmul : (∑ i : σ, eval x (pderiv i (p * X j)) • pr i) =
        eval x p • pr j + x j • (∑ i : σ, eval x (pderiv i p) • pr i) := by
      rw [Finset.smul_sum]
      have hterm : ∀ i : σ,
          eval x (pderiv i (p * X j)) • pr i =
            (if i = j then eval x p • pr i else 0) + x j • (eval x (pderiv i p) • pr i) := by
        intro i
        rw [pderiv_mul, pderiv_X]
        by_cases hij : i = j
        · subst hij
          ext u; simp only [add_apply, smul_apply, smul_eq_mul, add_mul, Pi.single_eq_same, mul_one, map_add, map_mul, eval_X, ite_true,
            smul_smul, mul_comm (eval x (pderiv i p))]
          rw [add_comm]
        · ext u; simp only [smul_apply, smul_eq_mul, add_zero, Pi.single_eq_of_ne (Ne.symm hij), mul_zero, zero_add, map_mul, eval_X,
            hij, ite_false, smul_smul, mul_comm (eval x (pderiv i p))]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hmul]
    have hXj : HasStrictFDerivAt (fun y : σ → K => y j) (pr j) x := (pr j).hasStrictFDerivAt
    simpa [map_mul, eval_X] using hp.fun_mul hXj

end Differential

def SmoothAt (f : (σ → K) → τ → K) (x : σ → K) :=
  HasStrictFDerivAt f (fderiv K f x) x ∧ Function.Surjective (fderiv K f x)

omit [Fintype τ] in
theorem strict_rat (n d : τ → MvPolynomial σ K) {x : σ → K}
    (hd : ∀ i, eval x (d i) ≠ 0) :
    HasStrictFDerivAt (ratMap n d) (fderiv K (ratMap n d) x) x := by
  have H (i : τ) : ∃ L : (σ → K) →L[K] K,
      HasStrictFDerivAt (fun y => ratMap n d y i) L x := by
    have h := (poly_strict (n i) x).fun_mul
      ((hasStrictDerivAt_inv (hd i)).hasStrictFDerivAt.comp x (poly_strict (d i) x))
    exact ⟨_,by simpa [ratMap,div_eq_mul_inv,Function.comp_def] using h⟩
  choose L hL using H
  have h : HasStrictFDerivAt (ratMap n d) (ContinuousLinearMap.pi L) x :=
    hasStrictFDerivAt_pi.mpr hL
  rwa [← h.hasFDerivAt.fderiv] at h

def graph (f : (σ → K) → τ → K) (x : σ → K) := Sum.elim (f x) x

theorem graph_inj {f : (σ → K) → τ → K} {x : σ → K}
    (hf : HasStrictFDerivAt f (fderiv K f x) x)
    (F : {i : τ ⊕ σ // i ∉ Set.range Sum.inl} → MvPolynomial (τ ⊕ σ) K)
    (hoff : ∀ i j : {i : τ ⊕ σ // i ∉ Set.range Sum.inl}, j ≠ i → pderiv j.val (F i) = 0)
    (hdiag : ∀ i, eval (graph f x) (pderiv i.val (F i)) ≠ 0)
    (hr : ∀ i, ∀ᶠ y in 𝓝 x, eval (graph f y) (F i) = 0) :
    Function.Injective (fderiv K f x) := by
  let A : (σ → K) →L[K] (τ ⊕ σ → K) := ContinuousLinearMap.pi
    (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp (fderiv K f x))
      (fun i => ContinuousLinearMap.proj i))
  have hg : HasFDerivAt (graph f) A x := by
    apply hasFDerivAt_pi.mpr
    rintro (i|i)
    · exact (ContinuousLinearMap.proj (R := K) (φ := fun _ : τ => K) i).hasFDerivAt.comp x hf.hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := K) (φ := fun _ : σ => K) i).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext k
  let i : {i : τ ⊕ σ // i ∉ Set.range Sum.inl} := ⟨.inr k,by simp⟩
  have h := (poly_strict (F i) (graph f x)).hasFDerivAt.comp x hg
  have h0 := h.unique ((hasFDerivAt_const (0 : K) x (𝕜 := K)).congr_of_eventuallyEq (hr i))
  have H := DFunLike.congr_fun h0 v
  simp only [ContinuousLinearMap.comp_apply,sum_apply,
    smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    zero_apply] at H
  rw [Finset.sum_eq_single (Sum.inr k)] at H
  · exact (mul_eq_zero.mp H).resolve_left (hdiag i)
  · rintro (j|j) _ hj
    · have e : A v (.inl j) = 0 := congrFun hv j
      rw [e,mul_zero]
    · rw [hoff i ⟨.inr j,by simp⟩ (fun e => hj (congrArg Subtype.val e)),map_zero,zero_mul]
  · simp

theorem generic_square (n d : τ → MvPolynomial σ K)
    (hc : Nat.card σ = Nat.card τ) :
    GenericIn {y | ∀ x, (∀ i, eval x (d i) ≠ 0) → ratMap n d x = y →
      SmoothAt (ratMap n d) x} Set.univ := by
  let S := {x | ∀ i, eval x (d i) ≠ 0}
  let f := ratMap n d
  let V := graph f '' S
  let π : τ → τ ⊕ σ := Sum.inl
  let r := polyMap (fun j => X (π j) : τ → MvPolynomial (τ ⊕ σ) K)
  have eq (x) : r (graph f x) = f x := by ext; simp [r,polyMap,π,graph]
  by_cases h : vanishingIdeal K (r '' V) = ⊥
  case neg =>
    obtain ⟨g,hg,hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr h)
    refine ⟨g,by rwa [vanishingIdeal_univ],?_⟩
    rintro _ _ he x hx rfl
    exact False.elim <| he (mem_vanishingIdeal.mp hg _ ⟨_,⟨x,hx,rfl⟩,eq x⟩)
  have sn : S.Nonempty := by
    by_contra! he
    simp [V,he] at h
    have : (1 : MvPolynomial τ K) ∈ vanishingIdeal K ∅ := mem_vanishingIdeal.mpr (by simp)
    simp [h] at this
  have si : IsIrred S := by
    obtain ⟨x,hx⟩ := sn
    have g : GenericIn S Set.univ := by
      refine ⟨∏ i, d i,notMem_vanishingIdeal.mpr ⟨x,trivial,?_⟩,?_⟩
      · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hx i
      · intro y _ hy i
        rw [map_prod] at hy
        exact Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)
    simpa using g.isIrred_inter isIrred_univ
  let N : τ ⊕ σ → MvPolynomial σ K := Sum.elim n X
  let D : τ ⊕ σ → MvPolynomial σ K := Sum.elim d (fun _ => 1)
  have hd : ∀ x ∈ S, ∀ i, eval x (D i) ≠ 0 := by
    rintro x hx (i|i)
    · exact hx i
    · simp [D]
  have ge : graph f = ratMap N D := by
    ext x i; cases i <;> simp [graph,N,D,f,ratMap]
  have vi : IsIrred V := by
    unfold V; rw [ge]; exact (pullsBackZeros_ratMap hd).isIrred_image si
  have vd : zdim V ≤ Nat.card τ := by
    unfold V; rw [ge,← hc,← zdim_univ (K := K)]
    exact (zdim_image_le hd).trans (zdim_mono (Set.subset_univ _))
  obtain ⟨F,_,hm,hoff,_,hg,_⟩ := Separating.exists_separating_system vi vd (π := π) h
  let U := {z | ∀ i, eval z (pderiv i.val (F i)) ≠ 0}
  have avoid : GenericIn (r '' (V \ U))ᶜ Set.univ := by
    rcases (V \ U).eq_empty_or_nonempty with he|hn
    · rw [he,Set.image_empty,Set.compl_empty]; exact GenericIn.self Set.univ_nonempty
    apply genericIn_compl_of_zdim_lt
    rw [zdim_univ]
    exact (zdim_image_polyMap_le _ _).trans_lt ((hg.zdim_diff_lt vi hn).trans_le vd)
  apply avoid.mono
  rintro _ ⟨hy,_⟩ x hx rfl
  have ho : IsOpen S := by
    simp only [S,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => OpenBox.isOpen_setOf_eval_ne_zero _
  have hu : graph f x ∈ U := by
    by_contra hn
    exact hy ⟨_,⟨⟨x,hx,rfl⟩,hn⟩,eq x⟩
  refine ⟨strict_rat n d hx,?_⟩
  have inj := graph_inj (strict_rat n d hx) F hoff hu (fun i =>
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ S from ho.mem_nhds hx) fun y hy => mem_vanishingIdeal.mp (hm i) _ ⟨y,hy,rfl⟩)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv K f x).toLinearMap) (by simpa [finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card] using hc)).mp inj


abbrev J := Fin 3
abbrev S (K : Type) [Field K] (n : ℕ) := Scene K n J
abbrev SP (n : ℕ) := SlicePivot n J 0 1
abbrev SV (n : ℕ) := SliceVar n J 0 1
abbrev IP (n : ℕ) := J → Fin n → Fin 3
abbrev IV (n : ℕ) := ImageVar n J
variable {n : ℕ}

def photo (p : SP n) (q : IP n) : (SV n → K) → IV n → K :=
  ratMap (sliceNum p q) (sliceDen p q)

def Nice (s : S K n) :=
  PairCompletion.Distinct s.camera ∧
  ∀ i, Bundle.Clear (s.camera 0) (s.camera 1) (s.ordered 0 i)

def Other (s : S K n) :=
  ∃ t : S K n, t.ordered = s.ordered ∧ PairCompletion.Distinct t.camera ∧
    ¬ ∃ g : PGL(4,K), g • s.camera = t.camera

def General (P : S K n → Prop) :=
  GenericOn (sourceAtlas K n J).topology {u | ∀ s, s.toSource = u → P s} (validSet K n J)

theorem nice_target :
    GenericOn (imageAtlas K 9 J).topology
      {y | ∀ s : S K 9, s.ordered = y → Nice s} Set.univ := by
  apply Bundle.generic_all_lifts.mono
  intro y hy s hs
  obtain ⟨hd,hc⟩ := hy.2 s hs
  exact ⟨fun {i j} he => by_contra fun hn => hd i j hn he,
    fun i => hc (⟨(0,1),by decide⟩,i)⟩

omit [Fintype σ] in
theorem euclidean_open {U : Set (σ → K)} (h : IsOpen[zariski K σ] U) : IsOpen U := by
  obtain ⟨T,rfl⟩ := isOpen_zariski_iff.mp h
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro i
  by_cases hi : i ∈ T
  · simpa [hi] using OpenBox.isOpen_setOf_eval_ne_zero i
  · simp [hi]

theorem regular_target (q : IP 9) :
    GenericIn {y : IV 9 → K | ∀ (p : SP 9) (x : SV 9 → K), x ∈ sliceDom p q → photo p q x = y →
      SmoothAt (photo p q) x} Set.univ := by
  apply (GenericIn.iInter isIrred_univ (fun p : SP 9 =>
    generic_square (K := K) (sliceNum p q) (sliceDen p q)
      (by rw [Nat.card_eq_fintype_card,card_sliceVar (by decide : (0:J) ≠ 1),
        Nat.card_eq_fintype_card]; simp [ImageVar,J]))).mono
  intro y hy p x hx he
  exact Set.mem_iInter.mp hy.1 p x (eval_sliceDen_ne_zero _ _ hx) he

theorem near_nice {p : SP 9} {q : IP 9} {x : SV 9 → K}
    (hx : x ∈ sliceDom p q) {O : Set (OrderedData K 9 J)}
    (ho : IsOpen[(imageAtlas K 9 J).topology] O)
    (hy : (imageAtlas K 9 J).chart q (photo p q x) ∈ O)
    (hn : ∀ y ∈ O, ∀ s : S K 9, s.ordered = y → Nice s) :
    ∀ᶠ z in 𝓝 x, ∃ s : S K 9, s.toSource = sliceSource p z ∧ Nice s := by
  have hv : IsOpen {z : SV 9 → K | sliceSource p z ∈ validSet K 9 J} := by
    apply euclidean_open
    exact (continuous_def.mp (continuous_sliceSource p)) _ isOpen_validSet
  have hd := eval_sliceDen_ne_zero p q hx
  have ht : ContinuousAt (photo p q) x := (strict_rat _ _ hd).continuousAt
  have H : ∀ᶠ z in 𝓝 x, ∀ i, eval z (sliceDen p q i) ≠ 0 :=
    eventually_all.mpr fun i => (OpenBox.isOpen_setOf_eval_ne_zero _).mem_nhds (hd i)
  filter_upwards [hv.mem_nhds hx.1,H,ht ( (euclidean_open
    ((imageAtlas K 9 J).isOpen_iff.mp ho q)).mem_nhds hy)] with z hz h h'
  obtain ⟨s,hs⟩ := hz
  refine ⟨s,hs,hn _ h' s ((ordered_eq_chart_iff_slice p q hs _).mpr ⟨⟨⟨s,hs⟩,?_⟩,rfl⟩)⟩
  intro j i
  exact (eval_sliceDen p q z (j,i,0)) ▸ h (j,i,0)


structure Chart (s : S K n) (p : SP n) (q : IP n) (x : SV n → K) : Prop where
  source : s.toSource = sliceSource p x
  dom : x ∈ sliceDom p q
  smooth : SmoothAt (photo p q) x
  near : ∀ᶠ z in 𝓝 x, ∃ t : S K n, t.toSource = sliceSource p z ∧ Nice t

def Normalized (s : S K n) :=
  Nice s ∧ ∃ g : PGL(4,K), ∃ p q x, Chart (g • s) p q x

theorem general_nine (hd : orderedVariety K 9 J = Set.univ) :
    General (Normalized (K := K) (n := 9)) := by
  let q : IP 9 := fun _ _ => 0
  let A := imageAtlas K 9 J
  obtain ⟨O,ho,hn,sub⟩ := nice_target (K := K)
  have gr : GenericOn A.topology
      {h | ∀ (s : S K 9), s.ordered = h → ∀ (p : SP 9) (x : SV 9 → K),
        s.toSource = sliceSource p x → ∃ y, A.chart q y = h ∧ SmoothAt (photo p q) x}
      Set.univ := by
    apply A.genericOn_of_chart_genericIn q
    rw [Set.preimage_univ]
    apply (regular_target q).mono
    rintro y ⟨hy,_⟩ s hs p x hx
    obtain ⟨h1,h2⟩ := (ordered_eq_chart_iff_slice p q hx y).mp hs
    exact ⟨y,rfl,hy p x h1 h2⟩
  have H := gr.inter (isIrreducible_orderedData 9 J) (GenericOn.of_isOpen ho hn)
  rw [← hd] at H
  apply H.preimage_ordered.mono
  rintro _ ⟨_,s,⟨hr,hs⟩,rfl⟩ t ht
  have et := Scene.toSource_injective ht
  subst t
  have hnice : Nice s := sub ⟨trivial,hs⟩ s rfl
  obtain ⟨p,x,g,hg⟩ := exists_sliceSource_of_distinct_centers (by decide : (0:J) ≠ 1)
    (s := s) (hnice.1.ne (by decide))
  obtain ⟨y,hy,hsm⟩ := hr _ (Scene.ordered_smul g s) p x hg
  obtain ⟨hx,he⟩ := (ordered_eq_chart_iff_slice p q hg y).mp
    ((Scene.ordered_smul g s).trans hy.symm)
  refine ⟨hnice,g,p,q,x,hg,hx,hsm,near_nice hx ho ?_ (fun _ h => sub ⟨trivial,h⟩)⟩
  change A.chart q (ratMap _ _ x) ∈ O
  rwa [he,hy]

def restrictP (p : SP 9) (e : Fin n ↪ Fin 9) : SP n :=
  (p.1,p.2.1 ∘ e,p.2.2)
def restrictQ (q : IP 9) (e : Fin n ↪ Fin 9) : IP n := fun j => q j ∘ e
def keep (e : Fin n ↪ Fin 9) : SV n → SV 9
  | .inl a => .inl a
  | .inr (.inl (i,k)) => .inr (.inl (e i,k))
  | .inr (.inr a) => .inr (.inr a)
def output (e : Fin n ↪ Fin 9) : IV n → IV 9 := fun (j,i,k) => (j,e i,k)

theorem restrict_source (p : SP 9) (e : Fin n ↪ Fin 9) (x : SV 9 → K)
    {s : S K 9} (hs : s.toSource = sliceSource p x) :
    (s.select e).toSource = sliceSource (restrictP p e) (x ∘ keep e) := by
  exact congrArg (fun w : Source K 9 J => (w.1 ∘ e,w.2)) hs

theorem commute (p : SP 9) (q : IP 9) (e : Fin n ↪ Fin 9) (x : SV 9 → K) :
    photo (restrictP p e) (restrictQ q e) (x ∘ keep e) = photo p q x ∘ output e := by
  funext i
  simp only [photo,ratMap,Function.comp_apply,eval_sliceNum,eval_sliceDen]
  rfl

theorem project_smooth {α β : Type} [Fintype α] [Fintype β]
    (i : α → σ) (j : β → τ) (hj : Function.Injective j)
    (f : (σ → K) → τ → K) (g : (α → K) → β → K)
    (h : ∀ x, g (x ∘ i) = f x ∘ j) (x : σ → K) (hf : SmoothAt f x)
    (hg : HasStrictFDerivAt g (fderiv K g (x ∘ i)) (x ∘ i)) : SmoothAt g (x ∘ i) := by
  let L : (σ → K) →L[K] (α → K) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (i k)
  let R : (τ → K) →L[K] (β → K) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (j k)
  have eq : g ∘ L = R ∘ f := funext h
  have H := hg.hasFDerivAt.comp x L.hasFDerivAt
  rw [eq] at H
  have E := H.unique (R.hasFDerivAt.comp x hf.1.hasFDerivAt)
  refine ⟨hg,fun y => ?_⟩
  obtain ⟨v,hv⟩ := hf.2 (Function.extend j y 0)
  refine ⟨L v,?_⟩
  exact (DFunLike.congr_fun E v).trans (by
    rw [ContinuousLinearMap.comp_apply,hv]
    exact funext fun k => hj.extend_apply _ _ _)

theorem near_project {α : Type} [Fintype α] (i : α → σ) (hi : Function.Injective i)
    (x : σ → K) {P : (α → K) → Prop} (h : ∀ᶠ z in 𝓝 x, P (z ∘ i)) :
    ∀ᶠ y in 𝓝 (x ∘ i), P y := by
  let L : (σ → K) →L[K] (α → K) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (i k)
  have hs : Function.Surjective L := fun y =>
    ⟨Function.extend i y 0,funext fun k => hi.extend_apply _ _ _⟩
  have ht := L.hasStrictFDerivAt (x := x)
  change ∀ᶠ y in 𝓝 (L x), P y
  rw [← ht.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
  exact eventually_map.mpr h

theorem select_normalized {s : S K 9} (hs : Normalized s) (e : Fin n ↪ Fin 9) :
    Normalized (s.select e) := by
  obtain ⟨hn,g,p,q,x,hx⟩ := hs
  have dom : x ∘ keep e ∈ sliceDom (restrictP p e) (restrictQ q e) :=
    ⟨⟨(g • s).select e,restrict_source p e x hx.source⟩,fun j i => hx.dom.2 j (e i)⟩
  refine ⟨⟨hn.1,fun i => hn.2 (e i)⟩,g,_,_,_,restrict_source p e x hx.source,dom,?_,?_⟩
  · have inj : Function.Injective (output e) := by
      rintro ⟨a,b,c⟩ ⟨i,j,k⟩ h
      simp [output] at h
      simp [h]
    exact project_smooth _ _ inj _ _ (commute p q e) x hx.smooth
      (strict_rat _ _ (eval_sliceDen_ne_zero _ _ dom))
  · apply near_project (keep e) _ x
    · filter_upwards [hx.near] with z hz
      obtain ⟨t,ht,hc⟩ := hz
      exact ⟨t.select e,restrict_source p e z ht,hc.1,fun i => hc.2 (e i)⟩
    · rintro (a|⟨i,k⟩|u) (b|⟨j,l⟩|v) h <;> simp_all only [keep,Sum.inr.injEq,
        Sum.inl.injEq,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,reduceCtorEq]


def idx (e : Fin n ↪ Fin 9) : SourceVar n J → SourceVar 9 J
  | .inl (i,k) => .inl (e i,k)
  | .inr j => .inr j

theorem project_general {P : S K 9 → Prop} {Q : S K n → Prop}
    (e : Fin n ↪ Fin 9) (h : General P) (sub : ∀ s, P s → Q (s.select e)) :
    General Q := by
  obtain ⟨O,ho,⟨u,hu,huo⟩,hs⟩ := h
  let A := sourceAtlas K 9 J
  let B := sourceAtlas K n J
  obtain ⟨a,x,rfl⟩ := A.cover u
  let b : SourcePivot n J := (a.1 ∘ e,a.2)
  let := A.topology
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_isOpen
    (A.isOpen_iff.mp (isOpen_validSet.inter ho) a)
    (show A.chart a x ∈ validSet K 9 J ∩ O from ⟨hu,huo⟩)
  have inj : Function.Injective (idx e) := by
    rintro (⟨i,k⟩|i) (⟨j,l⟩|j) h <;> simp_all [idx]
  let f : SourceVar 9 J → MvPolynomial (SourceVar n J) K :=
    Function.extend (idx e) X (C ∘ x)
  have left (z) : polyMap f z ∘ idx e = z := by
    ext i; simp [polyMap,f,inj.extend_apply]
  have right : polyMap f (x ∘ idx e) = x := by
    ext i
    by_cases hi : ∃ j, idx e j = i
    · obtain ⟨j,rfl⟩ := hi; exact congrFun (left _) j
    · simp [polyMap,f,hi]
  refine ⟨_,B.isOpen_chart_image b (isOpen_ne_zero (aeval f p)),?_,?_⟩
  · have hv : B.chart b (x ∘ idx e) ∈ validSet K n J := by
      obtain ⟨s,hx⟩ := hu
      exact ⟨s.select e,congrArg (fun w : Source K 9 J => (w.1 ∘ e,w.2)) hx⟩
    refine ⟨_,hv,_,?_,rfl⟩
    simp only [Set.mem_ofPred_eq,← eval_polyMap,right]; exact hp
  · rintro _ ⟨_,z,hz,rfl⟩ t ht
    have h' : eval (polyMap f z) p ≠ 0 := by rw [eval_polyMap]; exact hz
    obtain ⟨⟨s,hx⟩,hO⟩ := hp' _ h'
    have eq : (s.select e).toSource = B.chart b (polyMap f z ∘ idx e) :=
      congrArg (fun w : Source K 9 J => (w.1 ∘ e,w.2)) hx
    rw [left] at eq
    rw [Scene.toSource_injective (ht.trans eq.symm)]
    exact sub s (hs ⟨⟨s,hx⟩,hO⟩ s hx)

theorem general_normalized (hd : orderedVariety K 9 J = Set.univ) (hn : n ≤ 9) :
    General (Normalized (K := K) (n := n)) :=
  project_general (Fin.castLEEmb hn) (general_nine hd) fun _ h => select_normalized h _

theorem slice_cams {p : SP n} {x : SV n → K} {s : S K n}
    (hs : s.toSource = sliceSource p x) :
    s.camera 0 = sliceCam1 K ∧ ∃ h, s.camera 1 = sliceCam2 p.1 (x ∘ Sum.inl) h := by
  have hc (j : J) : (s.camera j).point =
      Projectivization.mk K (chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j)
        (chartMat_ne_zero _ _ _) := congrFun (congrArg Prod.snd hs) j
  have hr := ((chart_mem_validSet_iff (sourcePivotOfSlice p) (sliceEmbed p x)).mp
    ⟨s,hs⟩ 1).1
  rw [chartMat_sliceEmbed_snd (by decide : (0:J) ≠ 1)] at hr
  constructor
  · apply Camera.ext
    rw [hc,sliceCam1_eq]
    change _ = Projectivization.mk K (sliceMat1 K) _
    congr 1
    exact chartMat_sliceEmbed_fst p x
  · refine ⟨hr,Camera.ext ?_⟩
    rw [hc]
    change _ = Projectivization.mk K (sliceMat2 p.1 (x ∘ Sum.inl)) _
    congr 1
    exact chartMat_sliceEmbed_snd (by decide) p x


theorem same_scene {s t : S K n} (ht : Nice t)
    (hc : s.camera = t.camera) (he : s.ordered = t.ordered) : s = t := by
  apply Scene.toSource_injective
  refine Prod.ext (funext fun i => ?_) (funext fun j => congrArg Camera.point (congrFun hc j))
  let L := backprojLine (x₂ := t.ordered 1 i) (backproj_ne_of_not_center_le (ht.2 i).not_le)
  have H (u : S K n) (hu : u.camera = t.camera) (ho : u.ordered = t.ordered) :
      u.world i = L := by
    apply Line.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((u.world i).finrank_eq.trans L.finrank_eq.symm)
    have h (j : J) : (u.world i).space ≤ backproj (t.camera j) (t.ordered j i) := by
      rw [← hu,← ho]
      exact (imageLine_eq_iff_le_backproj ((u.valid j).visible i) _).mp rfl
    exact le_inf (h 0) (h 1)
  exact (H s hc he).trans (H t rfl rfl).symm

theorem slice_rigid {p : SP n} {x y : SV n → K} {s t : S K n}
    (hs : s.toSource = sliceSource p x) (ht : t.toSource = sliceSource p y)
    (hn : Nice t) (he : s.ordered = t.ordered) {a : PGL(4,K)}
    (ha : a • s.camera = t.camera) : x = y := by
  obtain ⟨h0,hx,h1⟩ := slice_cams hs
  obtain ⟨k0,hy,k1⟩ := slice_cams ht
  have hc (i : J) : a • s.camera i = t.camera i := congrFun ha i
  have ea := (twoSlice_rigid p.1 hx hy (g := a)
    (by rw [← h0,hc,k0,h0]) (by rw [← h1,← k1,hc])).1
  rw [ea,one_smul] at ha
  have eq := same_scene hn ha he
  exact sliceSource_injective (by decide : (0:J) ≠ 1) p
    (hs.symm.trans ((congrArg Scene.toSource eq).trans ht))

abbrev tangent (p : SP n) (q : IP n) (x : SV n → K) :=
  (fderiv K (photo p q) x).ker

theorem fiber_dim {p : SP n} {q : IP n} {x : SV n → K}
    (h : SmoothAt (photo p q) x) :
    finrank K (tangent p q x) + 6*n = 18 + 4*n := by
  have H := (fderiv K (photo p q) x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.2,finrank_top,finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card,card_sliceVar (by decide : (0:J) ≠ 1)] at H
  change finrank K (tangent p q x) + _ = _
  have he : Fintype.card (IV n) = 6*n := by simp [IV,ImageVar,J]; ring
  rw [he,show Fintype.card J = 3 by decide] at H
  exact (add_comm _ _).trans (H.trans (by omega))

/-- Coordinates on the normalized fiber, including the empty retained world. -/
theorem local_fiber {p : SP n} {q : IP n} {x : SV n → K}
    (h : SmoothAt (photo p q) x) :
    ∃ ψ : tangent p q x → SV n → K, ψ 0 = x ∧
      HasStrictFDerivAt ψ (tangent p q x).subtypeL 0 ∧
      (∀ᶠ v in 𝓝 0, photo p q (ψ v) = photo p q x) ∧
      ∃ φ : (SV n → K) → tangent p q x,
        ∀ᶠ y in 𝓝 x, photo p q y = photo p q x → ψ (φ y) = y := by
  let f := photo (K := K) p q
  let D := fderiv K f x
  have hr : D.range = ⊤ := LinearMap.range_eq_top.mpr h.2
  let E := h.1.implicitToOpenPartialHomeomorph f D hr
  have ht : Tendsto (fun v : D.ker => (f x,v)) (𝓝 0) (𝓝 (f x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨h.1.implicitFunction f D hr (f x),h.1.implicitFunction_apply_image hr,
    h.1.to_implicitFunction hr,ht.eventually (h.1.map_implicitFunction_eq hr),
    fun y => (E y).2,?_⟩
  filter_upwards [h.1.eq_implicitFunction hr] with y hy he
  rw [he] at hy; exact hy

theorem other_small (hn : n ≤ 8) {s : S K n} (h : Normalized s) : Other s := by
  obtain ⟨_,g,p,q,x,hx⟩ := h
  obtain ⟨ψ,h0,hd,hf,_⟩ := local_fiber hx.smooth
  have pos : 0 < finrank K (tangent p q x) := by have := fiber_dim hx.smooth; omega
  let : Nontrivial (tangent p q x) := finrank_pos_iff.mp pos
  have ht : Tendsto ψ (𝓝 0) (𝓝 x) :=
    (congrArg (fun a => Tendsto ψ (𝓝 0) (𝓝 a)) h0).mp hd.continuousAt.tendsto
  have H : ∀ᶠ z in 𝓝 x, ∀ i, eval z (sliceDen p q i) ≠ 0 :=
    eventually_all.mpr fun i => (OpenBox.isOpen_setOf_eval_ne_zero _).mem_nhds
      (eval_sliceDen_ne_zero p q hx.dom i)
  obtain ⟨v,hv,hnear,hden,hne⟩ : ∃ v, photo p q (ψ v) = photo p q x ∧
      (∃ t : S K n, t.toSource = sliceSource p (ψ v) ∧ Nice t) ∧
      (∀ i, eval (ψ v) (sliceDen p q i) ≠ 0) ∧ ψ v ≠ x := by
    by_contra! hn'
    have he : ψ =ᶠ[𝓝 0] fun _ => x := by
      filter_upwards [hf,ht.eventually hx.near,ht.eventually H] with v hv h1 h2
      exact hn' v hv h1 h2
    have he' := hd.hasFDerivAt.unique
      ((hasFDerivAt_const x 0 (𝕜 := K)).congr_of_eventuallyEq he)
    obtain ⟨u,hu⟩ := exists_ne (0 : tangent p q x)
    exact hu (Subtype.ext (DFunLike.congr_fun he' u))
  obtain ⟨t,hst,hnt⟩ := hnear
  have dom : ψ v ∈ sliceDom p q := by
    refine ⟨⟨t,hst⟩,fun j i => ?_⟩
    simpa only [eval_sliceDen] using hden (j,i,0)
  have he : (g • s).ordered = t.ordered :=
    ((ordered_eq_chart_iff_slice p q hx.source _).mpr ⟨hx.dom,rfl⟩).trans
      ((ordered_eq_chart_iff_slice p q hst _).mpr ⟨dom,hv⟩).symm
  refine ⟨t,he.symm.trans (Scene.ordered_smul _ _),hnt.1,?_⟩
  rintro ⟨a,ha⟩
  have e := slice_rigid hx.source hst hnt he (a := a * g⁻¹)
    (by rw [Scene.smul_camera,mul_smul,inv_smul_smul,ha])
  exact hne e.symm

def Ready (s : S K n) := Normalized s ∧ Other s

theorem from_fiber (s : S K 9) (hn : ∀ t : S K 9, t.ordered = s.ordered → Nice t)
    (q : Degree.Fiber s.ordered) (hq : q ≠ ⟨Quotient.mk _ s,rfl⟩) : Other s := by
  obtain ⟨q,hq'⟩ := q
  induction q using Quotient.inductionOn with
  | _ t =>
    have ht := hn t hq'
    refine ⟨t,hq',ht.1,?_⟩
    rintro ⟨g,hg⟩
    have he : g • s = t := same_scene ht hg ((Scene.ordered_smul g s).trans hq'.symm)
    exact hq (Subtype.ext (Quotient.sound ⟨g,he⟩))

def HasSecond (s : S K 9) :=
  ∃ q : Degree.Fiber s.ordered, q ≠ ⟨Quotient.mk _ s,rfl⟩

theorem second_complex : General (HasSecond (K := ℂ)) := by
  have hg := DegreeComplete.generic_degree
  rw [← DegreeComplete.dominant] at hg
  apply hg.preimage_ordered.mono
  rintro _ ⟨_,s,h,rfl⟩ t ht
  have et := Scene.toSource_injective ht
  subst t
  have hc := (show DegreeComplete.Conclusion s.ordered from h).count.fiber_card
  let p : Degree.Fiber s.ordered := ⟨Quotient.mk _ s,rfl⟩
  by_contra hn
  have H (q : Degree.Fiber s.ordered) : q = p := by
    by_contra he
    exact hn ⟨q,he⟩
  have := Nat.card_eq_one_iff_unique.mpr
    (show Subsingleton (Degree.Fiber s.ordered) ∧ Nonempty _ from
      ⟨⟨fun a b => (H a).trans (H b).symm⟩,⟨p⟩⟩)
  omega

theorem second_real : General (HasSecond (K := ℝ)) := by
  have hg := DegreeComplete.generic_degree
  rw [← DegreeComplete.dominant] at hg
  apply (DecoderRestriction.real_pullback hg.preimage_ordered).mono
  rintro _ ⟨_,_,hc,_,t,ht,rfl⟩ s rfl
  have h : DegreeComplete.Conclusion t.ordered := ht
  exact (h.real_part _ (Prefix.compatible (s := s) (t := t) hc)).2.2.2
    ⟨Quotient.mk _ s,rfl⟩

theorem ready (hd : orderedVariety K 9 J = Set.univ)
    (hsecond : General (HasSecond (K := K))) (hn : n ≤ 9) :
    General (Ready (K := K) (n := n)) := by
  have norm := general_normalized hd hn
  rcases hn.eq_or_lt with rfl|hlt
  · have h := nice_target (K := K)
    rw [← hd] at h
    apply ((GenericOn.inter isIrreducible_validSet norm hsecond).inter
      isIrreducible_validSet h.preimage_ordered).mono
    rintro _ ⟨_,⟨ha,hb⟩,s,hs,rfl⟩ t ht
    have e := Scene.toSource_injective ht
    subst t
    obtain ⟨q,hq⟩ := hb s rfl
    exact ⟨ha s rfl,from_fiber s hs q hq⟩
  · apply GenericOn.mono norm
    intro u hu s hs
    have H := hu.2 s hs
    exact ⟨H,other_small (by omega) H⟩

theorem complex (hn : n ≤ 9) : General (Ready (K := ℂ) (n := n)) :=
  ready DegreeComplete.dominant second_complex hn

theorem real (hn : n ≤ 9) : General (Ready (K := ℝ) (n := n)) :=
  ready Prefix.dominant_real second_real hn


open scoped ContDiff

theorem smooth_eval (p : MvPolynomial σ K) : ContDiff K ∞ fun x => eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; fun_prop
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h => simp only [map_mul,eval_X]; exact h.mul (by fun_prop)

/-- Smooth local inverse of the joint map (observations, free coordinates). -/
theorem smooth_fiber {s : S K n} {p : SP n} {q : IP n} {x : SV n → K}
    (h : Chart s p q x) :
    ∃ Φ : ImplicitFunctionData K (SV n → K) (IV n → K) (tangent p q x),
      Φ.pt = x ∧ Φ.leftFun = photo p q ∧ Φ.rightFun x = 0 ∧
      ContDiff K ∞ Φ.rightFun ∧
      ContDiffAt K ∞ Φ.implicitFunction.uncurry (Φ.prodFun Φ.pt) ∧
      (∀ᶠ y in 𝓝 Φ.pt, Φ.leftFun y = Φ.leftFun Φ.pt ↔
        Φ.implicitFunction (Φ.leftFun Φ.pt) (Φ.rightFun y) = y) ∧
      ∀ᶠ z in 𝓝 (Φ.prodFun Φ.pt), Φ.prodFun (Φ.implicitFunction z.1 z.2) = z := by
  let D := fderiv K (photo p q) x
  have hc := D.ker_closedComplemented_of_finiteDimensional_range
  let L := Classical.choose hc
  let Φ : ImplicitFunctionData K (SV n → K) (IV n → K) (tangent p q x) :=
    { leftFun := photo p q
      leftDeriv := D
      rightFun := fun y => L (y-x)
      rightDeriv := L
      pt := x
      hasStrictFDerivAt_leftFun := h.smooth.1
      hasStrictFDerivAt_rightFun :=
        L.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id x).sub_const x)
      range_leftDeriv := LinearMap.range_eq_top.mpr h.smooth.2
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hc)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hc) }
  have hr : ContDiff K ∞ Φ.rightFun :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hl : ContDiffAt K ∞ Φ.leftFun Φ.pt := by
    change ContDiffAt K ∞ (photo p q) x
    apply contDiffAt_pi.mpr
    intro i
    exact (smooth_eval _).contDiffAt.div (smooth_eval _).contDiffAt
      (eval_sliceDen_ne_zero p q h.dom i)
  exact ⟨Φ,rfl,rfl,by change L (x-x) = 0; simp,hr,
    ImplicitFunctionData.contDiffAt_implicitFunction hl hr.contDiffAt (by simp),
    Φ.leftFun_eq_iff_implicitFunction,Φ.prodFun_implicitFunction⟩

section Completion
open PairCompletion
variable {h r : ℕ} {O : Finset (Occ r)}

def Completed (s : S K h) (O : Finset (Occ r)) :=
  ∃ (t : S K h) (Q : Finset (Occ r)),
    t.ordered = s.ordered ∧ Distinct t.camera ∧
    (¬ ∃ g : PGL(4,K), g • s.camera = t.camera) ∧
    Covered (withRetained h O) ∧ Covered (withRetained h Q) ∧
    ∃ U : Set (World K r), IsOpen[(WA K r).topology] U ∧ U.Nonempty ∧
      ∀ w ∈ U, (∀ j, Valid (s.camera j) (join s.world w)) ∧ ∃ v : World K r,
        (∀ j, Valid (t.camera j) (join t.world v)) ∧
        observations s.camera (join s.world w) (withRetained h O) =
          observations t.camera (join t.world v) (withRetained h Q) ∧
        ∃ f : Occ (h+r) → Fin (h+r),
          (∀ o ∈ withRetained h O, (o.1,f o) ∈ withRetained h Q ∧
            obs s.camera (join s.world w) o = obs t.camera (join t.world v) (o.1,f o)) ∧
          (∀ j l, (j,l) ∈ withRetained h Q →
            ∃! o, o ∈ withRetained h O ∧ o.1 = j ∧ f o = l) ∧
          (∀ l, ∃ o ∈ withRetained h O, f o = l) ∧
          IsTracking Prod.fst (groupBy (withRetained h O) f) ∧
          (groupBy (withRetained h O) f).parts.card = h+r

theorem complete_partition {s : S K h} (hs : Ready s) (ho : Covered O)
    {P : Finpartition O} (hp : IsTracking Prod.fst P) (ht : tracks P 3 = ∅)
    (e : Fin r ≃ ↥P.parts) : Completed s O := by
  obtain ⟨t,he,hc,hne⟩ := hs.2
  obtain ⟨ha,hb,U,hu,hn,H⟩ := completion_tracking hs.1.1.1 hc hne s.valid t.valid
    (fun j => congrFun he.symm j) ho hp ht e
  refine ⟨t,_,he,hc,hne,ha,hb,U,hu,hn,fun w hw => ?_⟩
  obtain ⟨hw',v,hv,_,eq⟩ := H w hw
  exact ⟨hw',v,hv,eq,assignments hw' hv hb eq⟩

/-- Once the retained triples are removed, the residual excess is nonpositive. -/
theorem complete {s : S K h} (hs : Ready s) (ho : Covered O)
    (hk : excess O r ≤ 0) : Completed s O := by
  obtain ⟨P,hp,ht,he⟩ := split_true ho (T := ∅) (Finset.empty_subset _) (by simpa)
  have hc : Fintype.card P.parts = r := by
    rw [Fintype.card_coe,hp.card_parts_eq,ht]
    simp at he ⊢
    exact he
  exact complete_partition hs ho hp ht (Fintype.equivFinOfCardEq hc).symm

end Completion
end Unlabeled.Extend

