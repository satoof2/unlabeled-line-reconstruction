module

public import Unlabeled.FixedTrack
import Mathlib.Tactic

/-! Recognition of ten-line subsets, Proposition 12. -/
@[expose] public noncomputable section
namespace Unlabeled.Ten
open MvPolynomial Topology TopologicalSpace
open scoped Classical MatrixGroups

abbrev J := Fin 3
abbrev Data (n : ℕ) := OrderedData ℂ n J
abbrev S (n : ℕ) := Scene ℂ n J
abbrev A (n : ℕ) := imageAtlas ℂ n J
abbrev B (n : ℕ) := sourceAtlas ℂ n J
abbrev Picks (n : ℕ) := J → Fin 10 ↪ Fin n

variable {n m : ℕ}

def pick (e : Picks n) (u : Data n) : Data 10 := fun j i => u j (e j i)

def Same (e : Picks n) := ∀ j, Set.range (e j) = Set.range (e 0)

theorem factor {a b : Fin m ↪ Fin n} (h : Set.range a ⊆ Set.range b) :
    ∃ σ : LinePerm m, ∀ i, a i = b (σ i) := by
  choose f hf using fun i => h (show a i ∈ Set.range a from ⟨i,rfl⟩)
  have hi : Function.Injective f := fun i j he =>
    a.injective ((hf i).symm.trans ((congrArg b he).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun i => (hf i).symm⟩

theorem range_eq {a b : Fin m ↪ Fin n} (h : Set.range a ⊆ Set.range b) :
    Set.range a = Set.range b := by
  obtain ⟨σ,hσ⟩ := factor h
  refine Set.Subset.antisymm h ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨σ⁻¹ i,by rw [hσ]; simp⟩

/-- Nine labels in view zero contain every label seen in all three views. -/
theorem nine_cover {e : Picks n} (hne : ¬ Same e) :
    ∃ b : Fin 9 ↪ Fin n, ∀ k, k ∉ Set.range b → ∃ j, k ∉ Set.range (e j) := by
  have h : ∃ i j, e 0 i ∉ Set.range (e j) := by
    by_contra! hc
    apply hne
    intro j
    symm
    apply range_eq
    rintro _ ⟨i,rfl⟩
    exact hc i j
  obtain ⟨i,j,hij⟩ := h
  refine ⟨i.succAboveEmb.trans (e 0),?_⟩
  intro k hk
  by_cases h0 : k ∈ Set.range (e 0)
  · obtain ⟨l,rfl⟩ := h0
    by_cases hl : l = i
    · exact ⟨j,hl.symm ▸ hij⟩
    obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hl
    exact (hk ⟨z,congrArg (e 0) hz⟩).elim
  exact ⟨0,h0⟩

private theorem poly_open {α β : Type} (φ : β → MvPolynomial α ℂ)
    {O : Set (β → ℂ)} (ho : IsOpen[zariski ℂ β] O) :
    IsOpen[zariski ℂ α] (Zariski.polyMap φ ⁻¹' O) := by
  obtain ⟨R,rfl⟩ := isOpen_zariski_iff.mp ho
  refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' R,?_⟩
  ext x
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]

theorem continuous_rows {k : ℕ} (r : Fin k → J) (e : Fin k → Fin m ↪ Fin n) :
    @Continuous _ _ (A n).topology (imageAtlas ℂ m (Fin k)).topology
      (fun u j i => u (r j) (e j i)) := by
  let := (A n).topology
  let := (imageAtlas ℂ m (Fin k)).topology
  refine continuous_def.mpr fun O ho => (A n).isOpen_iff.mpr fun p => ?_
  let f : ImageVar m (Fin k) → ImageVar n J := fun i =>
    (r i.1,e i.1 i.2.1,i.2.2)
  let q := fun j i => p (r j) (e j i)
  convert poly_open (X ∘ f) ((imageAtlas ℂ m (Fin k)).isOpen_iff.mp ho q) using 1
  ext x
  have he : Zariski.polyMap (X ∘ f) x = x ∘ f := by funext i; simp [Zariski.polyMap]
  rw [Set.mem_preimage,Set.mem_preimage,Set.mem_preimage,he]
  rfl

theorem continuous_pick (e : Picks n) :
    @Continuous _ _ (A n).topology (A 10).topology (pick e) := continuous_rows id e

theorem pick_surjective (e : Picks n) : Function.Surjective (pick e) := by
  intro u
  exact ⟨fun j => Function.extend (e j) (u j) (fun _ => u j 0),
    funext fun j => funext fun i => (e j).injective.extend_apply (u j) (fun _ => u j 0) i⟩

def freeze (b : Fin 9 ↪ Fin n) (u v : Data n) : Data n :=
  fun j k => if k ∈ Set.range b then u j k else v j k

theorem continuous_freeze (b : Fin 9 ↪ Fin n) (u : Data n) :
    @Continuous _ _ (A n).topology (A n).topology (freeze b u) := by
  let := (A n).topology
  obtain ⟨q,y,rfl⟩ := (A n).cover u
  refine continuous_def.mpr fun O ho => (A n).isOpen_iff.mpr fun p => ?_
  let a := fun j k => if k ∈ Set.range b then q j k else p j k
  let φ : ImageVar n J → MvPolynomial (ImageVar n J) ℂ := fun i =>
    if i.2.1 ∈ Set.range b then C (y i) else X i
  have he (x : ImageVar n J → ℂ) : (A n).chart a (Zariski.polyMap φ x) =
      freeze b ((A n).chart q y) ((A n).chart p x) := by
    funext j k
    let L := projChart (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ))
    change L (a j k) (fun l => eval x (φ (j,k,l))) =
      if k ∈ Set.range b then L (q j k) (fun l => y (j,k,l)) else L (p j k) (fun l => x (j,k,l))
    by_cases hk : k ∈ Set.range b <;> simp only [a,φ,hk,↓reduceIte,eval_C,eval_X]
  convert poly_open φ ((A n).isOpen_iff.mp ho a) using 1
  ext x
  simp only [Set.mem_preimage,he]

/-- Only the selected coordinates need to be visible at this witness. -/
theorem perturb (e : Picks n) (w : World ℂ n) (d : J → Camera ℂ) {y : Data 10}
    (h : ∀ j i, ∃ v : Visible (d j) (w (e j i)), imageLine _ _ v = y j i)
    {O : Set (Data 10)} (ho : IsOpen[(A 10).topology] O) (hy : y ∈ O) :
    ∃ s : S n, pick e s.ordered ∈ O := by
  let := (B n).topology
  let := zariski ℂ (SourceVar n J)
  obtain ⟨a,x,hx⟩ := (B n).cover (w,fun j => (d j).point)
  let P (j : J) (i : Fin 10) := chartImage a (X (R := ℂ)) j (e j i)
  let D := {z : SourceVar n J → ℂ | ∀ j i, eval z ∘ P j i ≠ 0}
  have hop : IsOpen D := by
    simp only [D,Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
    simp only [Function.ne_iff,Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_zero _
  have hv (j i) : ∃ h0 : eval x ∘ P j i ≠ 0,
      Projectivization.mk ℂ _ h0 = y j i := by
    obtain ⟨v,hv⟩ := h j i
    have hp : (d j).point = Projectivization.mk ℂ (chartMat a x j) (chartMat_ne_zero a x j) :=
      congrFun (congrArg Prod.snd hx.symm) j
    have hr : (chartMat a x j).rank = 3 := by
      have hh := (d j).rank_eq
      rwa [hp] at hh
    have hc : d j = Camera.mk' (chartMat a x j) hr := Camera.ext hp
    have hw : w (e j i) = lineChart (a.1 (e j i)) (fun l => x (.inl (e j i,l))) :=
      congrFun (congrArg Prod.fst hx.symm) _
    unfold P
    rw [eval_chartImage]
    revert v
    rw [hc,hw]
    intro v hv
    rw [imageLine_mk hr (lineChart_isBasis _ _) v] at hv
    exact ⟨_,hv⟩
  let ψ : D → Data 10 := fun z j i => Projectivization.mk ℂ _ (z.property j i)
  have hreg : (A 10).IsRegular ψ :=
    .pi fun j => .pi fun i => projAtlas_isRegular (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ))
      (P j i) fun z : D => z.property j i
  have hu := (B n).isOpen_chart_image a (hreg.isOpen_preimage hop ho)
  let z : D := ⟨x,fun j i => (hv j i).choose⟩
  have hz : ψ z = y := funext fun j => funext fun i => (hv j i).choose_spec
  obtain ⟨_,⟨_,⟨u,hu',rfl⟩,rfl⟩,s,hs⟩ := dense_validSet.inter_open_nonempty _ hu
    ⟨_,x,⟨z,show ψ z ∈ O by rwa [hz],rfl⟩,rfl⟩
  have he : pick e s.ordered = ψ u := by
    funext j i
    obtain ⟨h0,h1⟩ := ordered_chart hs j (e j i)
    unfold pick ψ
    rw [h1]
    congr 1
    exact (eval_chartImage a u.val j (e j i)).symm
  exact ⟨s,he.symm ▸ (show ψ u ∈ O from hu')⟩

def pairs (d : J → Camera ℂ) (v : Data n) :=
  ∀ r : Fin 2 ↪ J, (fun j => v (r j)) ∈ twoViewLiftable (d (r 0)) (d (r 1))

theorem generic_pairs {d : J → Camera ℂ} (hd : TenIncidence.Centers d) :
    GenericOn (A n).topology {v | pairs d v} Set.univ := by
  let := (A n).topology
  let := (imageAtlas ℂ n (Fin 2)).topology
  have h (r : Fin 2 ↪ J) : GenericOn (A n).topology
      {v | (fun j => v (r j)) ∈ twoViewLiftable (d (r 0)) (d (r 1))} Set.univ := by
    have hc : Continuous (fun v : Data n => fun j => v (r j)) :=
      continuous_rows r (fun _ => Function.Embedding.refl _)
    apply GenericOn.of_isOpen ((isOpen_twoViewLiftable _ _).preimage hc)
    obtain ⟨u,hu⟩ := twoViewLiftable_nonempty (n := n) (hd.ne (r.injective.ne (by decide : (0 : Fin 2) ≠ 1)))
    let v := Function.extend r u (fun _ => u 0)
    have he : (fun j => v (r j)) = u := funext fun j => r.injective.extend_apply u (fun _ => u 0) j
    exact ⟨v,trivial,show (fun j => v (r j)) ∈ twoViewLiftable (d (r 0)) (d (r 1)) by rwa [he]⟩
  exact (GenericOn.iInter (isIrreducible_orderedData n J) h).mono fun _ hx =>
    Set.mem_iInter.mp hx.2

theorem pair_line {d : J → Camera ℂ} {v : Data n} (hv : pairs d v)
    (k : Fin n) (l : J) : ∃ L : Line ℂ, ∀ j, j ≠ l →
      ∃ h : Visible (d j) L, imageLine _ _ h = v j k := by
  let r : Fin 2 ↪ J := l.succAboveEmb
  obtain ⟨L,⟨u,w,hu,hw⟩,_⟩ := existsUnique_line_of_distinct_centers
    ((hv r).2.2.1 k) ((hv r).2.2.2 k)
  refine ⟨L,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
  fin_cases i
  · exact ⟨u,hu⟩
  · exact ⟨w,hw⟩

theorem generic_base (b : Fin 9 ↪ Fin n) :
    GenericOn (A n).topology
      {u | ∃ s : S 9, TenIncidence.Centers s.camera ∧
        ∀ j i, s.ordered j i = u j (b i)} Set.univ := by
  let := (A 9).topology
  let f : Data n → Data 9 := fun u j i => u j (b i)
  have hc : @Continuous _ _ (A n).topology (A 9).topology f := continuous_rows id (fun _ => b)
  have hs : Function.Surjective f := by
    intro y
    exact ⟨fun j => Function.extend b (y j) (fun _ => y j 0),funext fun j => funext fun i =>
      b.injective.extend_apply (y j) (fun _ => y j 0) i⟩
  have hg := DegreeCount.generic_common.preimage_of_dominant hc (Set.subset_univ _)
    (S := Set.univ) (fun y _ => subset_closure (by
      obtain ⟨u,rfl⟩ := hs y
      exact ⟨u,trivial,rfl⟩))
  refine hg.mono ?_
  intro u hu
  have h : DegreeCount.Common (f u) := hu.2
  obtain ⟨s,he⟩ := h.realized
  have hd := (h.ordinary s he (Transfer.normalizeTriple _ _ _)).1
  exact ⟨s,fun i j e => by_contra fun hn => hd i j hn e,fun j i => congrFun (congrFun he j) i⟩

theorem assemble (e : Picks n) (b : Fin 9 ↪ Fin n)
    (hb : ∀ k, k ∉ Set.range b → ∃ j, k ∉ Set.range (e j))
    (u v : Data n) (s : S 9) (hs : ∀ j i, s.ordered j i = u j (b i))
    (hv : pairs s.camera v) :
    ∃ w : World ℂ n, ∀ j i, ∃ h : Visible (s.camera j) (w (e j i)),
      imageLine _ _ h = pick e (freeze b u v) j i := by
  have hl (k : Fin n) : ∃ L : Line ℂ, ∀ j, k ∈ Set.range (e j) →
      ∃ h : Visible (s.camera j) L, imageLine _ _ h = freeze b u v j k := by
    by_cases hk : k ∈ Set.range b
    · obtain ⟨i,rfl⟩ := hk
      refine ⟨s.world i,fun j _ => ⟨(s.valid j).visible i,?_⟩⟩
      rw [freeze,ite_eq_left (show b i ∈ Set.range b from ⟨i,rfl⟩)]
      exact hs j i
    · obtain ⟨l,hl⟩ := hb k hk
      obtain ⟨L,hL⟩ := pair_line hv k l
      refine ⟨L,fun j hj => ?_⟩
      rw [freeze,ite_eq_right hk]
      exact hL j (fun he => hl (he ▸ hj))
  choose w hw using hl
  exact ⟨w,fun j i => hw _ j ⟨i,rfl⟩⟩

/-- Every nonempty target open is attained by a valid full scene. -/
theorem mixed_hits {e : Picks n} (hne : ¬ Same e)
    {O : Set (Data 10)} (ho : IsOpen[(A 10).topology] O) (hn : O.Nonempty) :
    ∃ s : S n, pick e s.ordered ∈ O := by
  let := (A n).topology
  let := (A 10).topology
  obtain ⟨b,hb⟩ := nine_cover hne
  obtain ⟨y,hy⟩ := hn
  obtain ⟨x,rfl⟩ := pick_surjective e y
  have ir := isIrreducible_orderedData (F := ℂ) n J
  have hp := ho.preimage (continuous_pick e)
  have hg := GenericOn.of_isOpen hp (V := Set.univ) ⟨x,trivial,hy⟩
  obtain ⟨u,_,hu,s,hd,hs⟩ := (hg.inter ir (generic_base b)).nonempty
  have eu : freeze b u u = u := by funext j i; simp [freeze]
  have hq := GenericOn.of_isOpen (hp.preimage (continuous_freeze b u))
    (V := Set.univ) ⟨u,trivial,by rw [Set.mem_preimage,eu]; exact hu⟩
  obtain ⟨v,_,hv,hpairs⟩ := (hq.inter ir (generic_pairs hd)).nonempty
  obtain ⟨w,hw⟩ := assemble e b hb u v s hs hpairs
  exact perturb e w s.camera hw ho hv

theorem mixed_dominant {e : Picks n} (hne : ¬ Same e) :
    @closure _ (A 10).topology (pick e '' orderedImage ℂ n J) = Set.univ := by
  let := (A 10).topology
  apply Set.eq_univ_of_forall
  intro x
  apply mem_closure_iff.mpr
  intro O ho hx
  obtain ⟨s,hs⟩ := mixed_hits hne ho ⟨x,hx⟩
  exact ⟨_,hs,s.ordered,⟨s,rfl⟩,rfl⟩

theorem mixed_dimension {e : Picks n} (hne : ¬ Same e) :
    (A 10).zdim (@closure _ (A 10).topology (pick e '' orderedImage ℂ n J)) = 60 := by
  rw [mixed_dominant hne]
  let q : J → Fin 10 → Fin 3 := fun _ _ => 2
  rw [(A 10).zdim_eq_chart_zdim (isIrreducible_orderedData 10 J)
    (show ((A 10).chart q ⁻¹' Set.univ).Nonempty from ⟨0,trivial⟩),
    Set.preimage_univ,Zariski.zdim_univ,Nat.card_eq_fintype_card]
  rfl

theorem generic_mixed {e : Picks n} (hne : ¬ Same e) :
    GenericOn (A n).topology {x | pick e x ∉ FixedTrack.V10} (orderedVariety ℂ n J) := by
  let := (A n).topology
  let := (A 10).topology
  have hc := (isClosed_orderedVariety (F := ℂ) (n := 10) (ι := J)).preimage (continuous_pick e)
  apply GenericOn.of_isClosed_not_subset hc
  intro h
  have sub : pick e '' orderedImage ℂ n J ⊆ FixedTrack.V10 := by
    rintro _ ⟨x,hx,rfl⟩
    exact h (subset_orderedVariety hx)
  have he := closure_minimal sub isClosed_orderedVariety
  have eq : closure (pick e '' orderedImage ℂ n J) = FixedTrack.V10 :=
    Set.Subset.antisymm he (by rw [mixed_dominant hne]; exact Set.subset_univ _)
  have hd := mixed_dimension hne
  rw [eq,FixedTrack.dimension] at hd
  contradiction

def restrictSource (a : Fin 10 ↪ Fin n) (p : Source ℂ n J) : Source ℂ 10 J :=
  (p.1 ∘ a,p.2)

theorem continuous_restrict (a : Fin 10 ↪ Fin n) :
    @Continuous _ _ (B n).topology (B 10).topology (restrictSource a) := by
  let := (B n).topology
  let := (B 10).topology
  refine continuous_def.mpr fun U hu => (B n).isOpen_iff.mpr fun p => ?_
  let f : SourceVar 10 J → SourceVar n J := Sum.map (fun i => (a i.1,i.2)) id
  convert poly_open (X ∘ f) ((B 10).isOpen_iff.mp hu (p.1 ∘ a,p.2)) using 1
  ext x
  have he : Zariski.polyMap (X ∘ f) x = x ∘ f := by funext i; simp [Zariski.polyMap]
  rw [Set.mem_preimage,Set.mem_preimage,Set.mem_preimage,he]
  rfl

theorem generic_restrict (a : Fin 10 ↪ Fin n) :
    GenericOn (B n).topology
      {p | ∀ s : S n, s.toSource = p → FixedTrack.Reconstructs (s.select a)}
      (validSet ℂ n J) := by
  let := (B n).topology
  let := (B 10).topology
  obtain ⟨O,ho,⟨p,_,hp⟩,hs⟩ := FixedTrack.generic_source
  let x : Source ℂ n J := (Function.extend a p.1 (fun _ => p.1 0),p.2)
  have hx : restrictSource a x = p := Prod.ext
    (funext fun i => a.injective.extend_apply p.1 (fun _ => p.1 0) i) rfl
  have hu := ho.preimage (continuous_restrict a)
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ hu
    ⟨x,by rw [Set.mem_preimage,hx]; exact hp⟩
  refine ⟨_,hu,⟨y,hv,hy⟩,?_⟩
  rintro _ ⟨_,hm⟩ s rfl
  exact hs ⟨⟨s.select a,rfl⟩,hm⟩ _ rfl

/-- With the competitor's names fixed, all three lists must use the very
same injection. The conclusion includes all three cameras and ten lines. -/
def Recognizes (s : S n) :=
  ∀ (e : Picks n) (t : S 10), t.ordered = pick e s.ordered →
    (∀ j, e j = e 0) ∧ ∃ a : PGL(4,ℂ), a • s.select (e 0) = t

theorem generic_recognizes (n : ℕ) :
    GenericOn (B n).topology {p | ∀ s : S n, s.toSource = p → Recognizes s}
      (validSet ℂ n J) := by
  have hm := GenericOn.iInter isIrreducible_orderedVariety
    fun e : {e : Picks n // ¬ Same e} => generic_mixed e.property
  have hr := GenericOn.iInter isIrreducible_validSet
    (fun a : Fin 10 ↪ Fin n => generic_restrict a)
  refine (hm.preimage_ordered.inter isIrreducible_validSet hr).mono ?_
  rintro _ ⟨_,⟨u,hu,rfl⟩,hp⟩ s hs e t ht
  have he : s = u := Scene.toSource_injective hs
  subst u
  have h : Same e := by
    by_contra hn
    exact Set.mem_iInter.mp hu (⟨e,hn⟩ : {e : Picks n // ¬ Same e})
      (subset_orderedVariety ⟨t,ht⟩)
  choose g hg using fun j => factor (h j).le
  have ho : t.ordered = relabel g (s.select (e 0)).ordered := by
    rw [ht]
    exact funext fun j => funext fun i => congrArg (s.ordered j) (hg j i)
  obtain ⟨⟨σ,hσ⟩,a,ha⟩ := Set.mem_iInter.mp hp (e 0) s rfl g t ho
  have h0 : g 0 = 1 := Equiv.ext fun i => (e 0).injective (hg 0 i).symm
  rw [h0,Scene.rename_one] at ha
  refine ⟨fun j => Function.Embedding.ext fun i => ?_,a,ha⟩
  rw [hg j i,show g j = g 0 by rw [hσ],h0]
  rfl

/-- The ten selected observations in each view, forgetting the order. -/
def selected (s : S n) (e : Picks n) (j : J) :=
  ((s.valid j).select (e j)).observation

theorem enumerate (s : S n) (O : J → Finset (ImageLine ℂ))
    (h : ∀ j, O j ⊆ s.observation j ∧ (O j).card = 10) :
    ∃ e : Picks n, selected s e = O := by
  have key (j : J) : ∃ a : Fin 10 ↪ Fin n, ((s.valid j).select a).observation = O j := by
    let f : Fin 10 ≃ ↥(O j) := (Fintype.equivFinOfCardEq (by simpa using (h j).2)).symm
    choose k hk using fun i => ((s.valid j).mem_observation (f i)).mp ((h j).1 (f i).property)
    have hi : Function.Injective k := by
      intro i l he
      apply f.injective
      apply Subtype.ext
      rw [← hk,← hk,he]
    refine ⟨⟨k,hi⟩,?_⟩
    ext x
    rw [Valid.mem_observation]
    constructor
    · rintro ⟨i,rfl⟩
      change (s.valid j).ordered (k i) ∈ O j
      rw [hk]
      exact (f i).property
    · intro hx
      obtain ⟨i,he⟩ := f.surjective ⟨x,hx⟩
      exact ⟨i,(hk i).trans (congrArg Subtype.val he)⟩
  choose e he using key
  exact ⟨e,funext he⟩

theorem selected_iff {s : S n} {e : Picks n} {t : S 10} :
    t.observation = selected s e ↔
      ∃ g : FixedTrack.G, t.ordered = relabel g (pick e s.ordered) := by
  constructor
  · intro he
    choose g hg using fun j =>
      ((((s.valid j).select (e j)).observation_eq_iff (t.valid j)).mp (congrFun he j)).exists
    exact ⟨g,funext fun j => funext (hg j)⟩
  · rintro ⟨g,hg⟩
    funext j
    let u := (s.valid j).select (e j)
    apply (u.observation_eq_iff (t.valid j)).mpr
    exact ⟨g j,congrFun (congrFun hg j),fun σ hσ => Equiv.ext fun i =>
      u.ordered_injective ((hσ i).symm.trans (congrFun (congrFun hg j) i))⟩

def reorder (e : Picks n) (g : FixedTrack.G) : Picks n :=
  fun j => (g j).toEmbedding.trans (e j)

theorem reordered_range (e : Picks n) (g : FixedTrack.G) (j : J) :
    Set.range (reorder e g j) = Set.range (e j) :=
  range_eq (by rintro _ ⟨i,rfl⟩; exact ⟨g j i,rfl⟩)

theorem Recognizes.explains_iff {s : S n} (hs : Recognizes s) (e : Picks n) :
    (∃ t : S 10, t.observation = selected s e) ↔ Same e := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨g,hg⟩ := selected_iff.mp ht
    have h := (hs (reorder e g) t hg).1
    intro j
    rw [← reordered_range e g j,← reordered_range e g 0,h j]
  · intro h
    choose g hg using fun j => factor (h j).ge
    exact ⟨s.select (e 0),selected_iff.mpr ⟨g,funext fun j => funext fun i =>
      congrArg (s.ordered j) (hg j i)⟩⟩

theorem Recognizes.unique {s : S n} (hs : Recognizes s) {e : Picks n} {t : S 10}
    (ht : t.observation = selected s e) :
    (s.select (e 0)).toClass = t.toClass := by
  obtain ⟨g,hg⟩ := selected_iff.mp ht
  obtain ⟨a,ha⟩ := (hs (reorder e g) t hg).2
  exact Scene.toClass_eq_iff.mpr ⟨a,g 0,ha.symm⟩

theorem Recognizes.matching {s : S n} (hs : Recognizes s) {e : Picks n} (he : Same e) :
    ∃! g : FixedTrack.G, g 0 = 1 ∧
      relabel g (pick e s.ordered) ∈ orderedImage ℂ 10 J := by
  choose g hg using fun j => factor (he j).ge
  have h0 : g 0 = 1 := Equiv.ext fun i => (e 0).injective (hg 0 i).symm
  refine ⟨g,⟨h0,s.select (e 0),funext fun j => funext fun i =>
    congrArg (s.ordered j) (hg j i)⟩,?_⟩
  rintro f ⟨hf,t,ht⟩
  have h := (hs (reorder e f) t ht).1
  refine funext fun j => Equiv.ext fun i => (e j).injective ?_
  rw [← hg]
  have hi : e j (f j i) = e 0 (f 0 i) := DFunLike.congr_fun (h j) i
  rwa [hf] at hi

/-- Coordinates on the three cameras fix the same projectivity on
overlapping ten-line selections, even if the competing scene is special. -/
def Full (s : S n) :=
  ∀ (g : J → LinePerm n) (t : S n), t.ordered = relabel g s.ordered →
    (∀ j, g j = g 0) ∧ ∃! a : PGL(4,ℂ), a • s.rename (g 0) = t

theorem extend (hn : 10 ≤ n) {s : S n} (hs : Recognizes s)
    (hd : TenIncidence.Centers s.camera) : Full s := by
  intro g t ht
  let b := Fin.castLEEmb hn
  let E (f : Fin 10 ↪ Fin n) : Picks n := fun j => f.trans (g j).toEmbedding
  have h (f : Fin 10 ↪ Fin n) : (∀ j, E f j = E f 0) ∧
      ∃ a : PGL(4,ℂ), a • s.select (E f 0) = t.select f :=
    hs (E f) (t.select f) (funext fun j => funext fun i => congrFun (congrFun ht j) (f i))
  obtain ⟨a,ha⟩ := (h b).2
  have hc : a • s.camera = t.camera := congrArg Scene.camera ha
  have uniq (d : PGL(4,ℂ)) (he : d • s.camera = t.camera) : d = a :=
    smul_camera_pair_injective (hd.ne (by decide : (0:J) ≠ 1))
      (congrFun (he.trans hc.symm) 0) (congrFun (he.trans hc.symm) 1)
  let f (i : Fin n) := b.trans (Equiv.swap (b 0) i).toEmbedding
  have hf (i : Fin n) : f i 0 = i := by simp [f]
  constructor
  · intro j
    apply Equiv.ext
    intro i
    have hh : g j (f i 0) = g 0 (f i 0) := DFunLike.congr_fun ((h (f i)).1 j) 0
    rwa [hf] at hh
  · refine ⟨a,Scene.ext (funext fun i => ?_) hc,fun d he => uniq d (congrArg Scene.camera he)⟩
    obtain ⟨d,he⟩ := (h (f i)).2
    have ed := uniq d (congrArg Scene.camera he)
    subst d
    have hi : a • s.world (g 0 (f i 0)) = t.world (f i 0) :=
      congrFun (congrArg Scene.world he) 0
    rw [hf] at hi
    exact hi

theorem Full.unique {s : S n} (hs : Full s) {t : S n} (ho : t.observation = s.observation) :
    s.toClass = t.toClass := by
  obtain ⟨g,hg,_⟩ := (s.observation_eq_iff t).mp ho
  obtain ⟨a,ha,_⟩ := (hs g t hg).2
  exact Scene.toClass_eq_iff.mpr ⟨a,g 0,ha.symm⟩

structure Result (s : S n) : Prop where
  recognizes : Recognizes s
  subsets : ∀ e : Picks n, (∃ t : S 10, t.observation = selected s e) ↔ Same e
  unique : ∀ (e : Picks n) (t : S 10), t.observation = selected s e →
    (s.select (e 0)).toClass = t.toClass
  matching : ∀ e : Picks n, Same e → ∃! g : FixedTrack.G, g 0 = 1 ∧
    relabel g (pick e s.ordered) ∈ orderedImage ℂ 10 J
  full : Full s

theorem proposition_twelve (hn : 10 ≤ n) :
    GenericOn (B n).topology {p | ∀ s : S n, s.toSource = p → Result s}
      (validSet ℂ n J) := by
  have hg := Transfer.generic_no_mixed_distinct_centers (F := ℂ) (show 5 ≤ n by omega)
  refine ((generic_recognizes n).inter isIrreducible_validSet hg).mono ?_
  rintro _ ⟨_,h,t,⟨hd,_⟩,rfl⟩ s hs
  have he : s = t := Scene.toSource_injective hs
  subst t
  have hr := h s rfl
  exact ⟨hr,hr.explains_iff,fun _ _ => hr.unique,fun _ => hr.matching,extend hn hr hd⟩

/-- An order-free version for the actual ten-element subsets. -/
theorem Recognizes.finsets {s : S n} (hs : Recognizes s)
    (O : J → Finset (ImageLine ℂ)) (h : ∀ j, O j ⊆ s.observation j ∧ (O j).card = 10) :
    (∃ t : S 10, t.observation = O) ↔
      ∃ a : Fin 10 ↪ Fin n, (s.select a).observation = O ∧
        ∀ t : S 10, t.observation = O → (s.select a).toClass = t.toClass := by
  obtain ⟨e,rfl⟩ := enumerate s O h
  constructor
  · intro he
    have hsame := (hs.explains_iff e).mp he
    refine ⟨e 0,selected_iff.mpr ?_,fun _ ht => hs.unique ht⟩
    choose g hg using fun j => factor (hsame j).ge
    exact ⟨g,funext fun j => funext fun i => congrArg (s.ordered j) (hg j i)⟩
  · rintro ⟨a,ha,_⟩
    exact ⟨s.select a,ha⟩

theorem Full.card {s : S n} (hs : Full s) :
    Nat.card (orderedSceneClassLifts s.ordered) = 1 := by
  let c : OrderedSceneClass ℂ n J := Quotient.mk _ s
  have hc : orderedSceneClassLifts s.ordered = {c} := by
    ext C
    constructor
    · rintro ⟨t,rfl,ht⟩
      obtain ⟨a,ha,_⟩ := (hs 1 t ht).2
      exact Quotient.sound ⟨a,ha⟩
    · rintro (rfl : C = c)
      exact ⟨s,rfl,rfl⟩
  rw [hc]
  simp

theorem generic_target (hn : 10 ≤ n) :
    GenericOn (A n).topology
      {x | (∃ s : S n, s.ordered = x ∧ Result s) ∧ Nat.card (orderedSceneClassLifts x) = 1}
      (orderedVariety ℂ n J) := by
  let := (B n).topology
  obtain ⟨O,ho,hne,hO⟩ := proposition_twelve hn
  refine (genericOn_orderedImageOn (isOpen_validSet.inter ho) hne).mono ?_
  rintro _ ⟨_,s,hs,rfl⟩
  have hr := hO hs s rfl
  exact ⟨⟨s,rfl,hr⟩,hr.full.card⟩

theorem stabilizer_iff (hn : 10 ≤ n) (g : J → LinePerm n) :
    relabel g '' orderedVariety ℂ n J = orderedVariety ℂ n J ↔
      ∃ σ, g = fun _ => σ := by
  constructor
  · intro hg
    obtain ⟨_,_,⟨⟨s,rfl,hs⟩,_⟩,_,ht⟩ := ((generic_target hn).inter
      isIrreducible_orderedVariety genericOn_relabel_iff).nonempty
    obtain ⟨t,he⟩ := (ht g).mpr hg
    exact ⟨g 0,funext (hs.full g t he).1⟩
  · rintro ⟨σ,rfl⟩
    exact diagonal_orderedVariety σ

end Unlabeled.Ten
