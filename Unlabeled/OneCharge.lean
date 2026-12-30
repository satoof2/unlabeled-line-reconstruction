module

public import Unlabeled.PartialFiber
public import Unlabeled.PartialEight
public import Unlabeled.FreeThree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.OneCharge
open Finset CappedErrors PartialFiber FiveRigid Zariski
open scoped Classical Matrix MatrixGroups

variable {n m s r : ℕ}

def Aligned (w v : World ℂ n) (k : ℕ) :=
  ∃ (l : Finset (Fin n)) (p : Matching l n) (g : PGL(4,ℂ)),
    k ≤ l.card ∧ Realizes w v p g

/-- The direction of all partial injections is competitor to true. -/
structure Matches (t u : Scene ℂ n (Fin m)) where
  kept : Fin m → Finset (Fin n)
  map : ∀ j, Matching (kept j) n
  agree : ∀ j i, t.ordered j (map j i) = u.ordered j i
  budget : ∑ j, (n - (kept j).card) ≤ 2*n

variable {t u : Scene ℂ n (Fin m)}

def Matches.loss (M : Matches t u) (j : Fin m) := n - (M.kept j).card

theorem Matches.card (M : Matches t u) (j) : (M.kept j).card = n - M.loss j := by
  have h := card_le_univ (M.kept j)
  rw [Fintype.card_fin] at h
  unfold loss
  omega

def ofCapped {R : OrderedData ℂ n (Fin m)} {c c' : ℕ}
    (A : CappedExplanation R t.ordered 1 c) (B : CappedExplanation R u.ordered 1 c') :
    Matches t u where
  kept := matched B A
  map j := ⟨fun i => common B A j i,fun i k h =>
    (common B A j).injective (Subtype.ext h)⟩
  agree j i := (CappedErrors.agree B A j i).symm
  budget := by
    refine le_trans (sum_le_sum (g := deficit B A) ?_) ?_
    · intro j _
      rw [matched_card_eq]
      omega
    · simpa using sum_deficit_le B A

def table (M : Matches t u) (d : Fin s ↪ Fin m) : Finset (Fin s × Fin n × Fin n) :=
  univ.filter fun r => ∃ h : r.2.2 ∈ M.kept (d r.1), M.map (d r.1) ⟨r.2.2,h⟩ = r.2.1

def entry (M : Matches t u) (d : Fin s ↪ Fin m) (j : Fin s)
    (i : ↥(M.kept (d j))) : ↥(table M d) :=
  ⟨(j,M.map (d j) i,i),mem_filter.mpr ⟨mem_univ _,i.property,rfl⟩⟩

theorem common_five (M : Matches t u) (d : Fin s ↪ Fin m)
    (j k : Fin s) (h : j ≠ k) (hb : 5 ≤ (M.kept (d j) ∩ M.kept (d k)).card) :
    CommonFive (leftRows (table M d)) (rightRows (table M d)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 5) (β := ↥(M.kept (d j) ∩ M.kept (d k) : Finset (Fin n)))
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact hb)
  let a : Fin 5 ↪ ↥(M.kept (d j)) :=
    ⟨fun i => ⟨e i,(mem_inter.mp (e i).property).1⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : ↥(M.kept (d j)) => z.val) h))⟩
  let b : Fin 5 ↪ ↥(M.kept (d k)) :=
    ⟨fun i => ⟨e i,(mem_inter.mp (e i).property).2⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : ↥(M.kept (d k)) => z.val) h))⟩
  exact ⟨j,k,⟨fun i => e i,fun _ _ h => e.injective (Subtype.ext h)⟩,
    a.trans (M.map _),b.trans (M.map _),fun i => entry M d j (a i),
    fun i => entry M d k (b i),h,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

def restrict (t : Scene ℂ n (Fin m)) (d : Fin s ↪ Fin m) : Scene ℂ n (Fin s) :=
  ⟨t.world,t.camera ∘ d,fun j => t.valid (d j)⟩

theorem table_selected (M : Matches t u) (d : Fin s ↪ Fin m) :
    selected d (leftRows (table M d)) (rightRows (table M d))
      t.toSource (restrict u d).toSource := by
  refine ⟨(restrict t d).ordered,(restrict u d).ordered,⟨restrict t d,rfl⟩,
    ⟨restrict u d,rfl⟩,?_⟩
  rintro ⟨⟨j,a,b⟩,h⟩
  obtain ⟨hb,ha⟩ := (mem_filter.mp h).2
  change M.map (d j) ⟨b,hb⟩ = a at ha
  change t.ordered (d j) a = u.ordered (d j) b
  rw [← ha]
  exact M.agree (d j) ⟨b,hb⟩

theorem align_of_excluded (M : Matches t u) {E : rel n m s} {e : Fin r ↪ Fin m}
    {k : ℕ} (hc : ∀ j, max 6 k ≤ (M.kept (e j)).card)
    (h : Excluded E e t.toSource) (y : Src n s) (hy : E t.toSource y)
    (hw : y.1 = u.world) : Aligned t.world u.world k := by
  by_contra hn
  apply h t rfl y hy
  intro j
  rw [hw]
  exact ⟨_,M.map (e j),u.camera (e j),u.valid (e j),(max_le_iff.mp (hc j)).1,
    M.agree (e j),fun ⟨g,hg⟩ => hn ⟨_,_,g,(max_le_iff.mp (hc j)).2,hg⟩⟩

def Safe (x : Src n m) :=
  ∀ s r : ℕ, ∀ a : Pattern n m s r, passes a x

theorem safe_generic (n m : ℕ) :
    GenericOn (SA n (Fin m)).topology {x | Safe x} (validSet ℂ n (Fin m)) := by
  let U := fun i : Fin (m+1) × Fin (m+1) => AllPatterns n m i
  have hh : ∀ i, GenericOn (SA n (Fin m)).topology (U i) (validSet ℂ n (Fin m)) :=
    fun _ => generic_all _ _ _ _
  apply (GenericOn.iInter isIrreducible_validSet hh).mono
  rintro x ⟨_,hx⟩ s r a
  have hs := Fintype.card_le_of_injective _ a.1.injective
  have hr := Fintype.card_le_of_injective _ a.2.1.injective
  simp only [Fintype.card_fin] at hs hr
  exact Set.mem_iInter.mp hx (⟨s,by omega⟩,⟨r,by omega⟩) a

def observed (M : Matches t u) (j : Fin m) : Finset (Fin n) := univ.map (M.map j)

theorem observed_compl (M : Matches t u) (j) :
    (observed M j)ᶜ.card = M.loss j := by
  simp [observed,Matches.loss,card_compl]

theorem missing (M : Matches t u) (d : Fin s ↪ Fin m) :
    Nat.card {i // i ∉ Set.range (leftRows (table M d))} ≤ ∑ j, M.loss (d j) := by
  let A := univ.sigma fun j => (observed M (d j))ᶜ
  have he : A.card = ∑ j, M.loss (d j) := by simp [A,card_sigma,observed_compl]
  rw [← he,show A.card = Nat.card ↥A by simp [Nat.card_eq_fintype_card]]
  let f : {i // i ∉ Set.range (leftRows (table M d))} → ↥A :=
    fun i => ⟨⟨i.val.1,i.val.2⟩,mem_sigma.mpr ⟨mem_univ _,mem_compl.mpr (by
      intro h
      obtain ⟨k,_,hk⟩ := mem_map.mp h
      exact i.property ⟨entry M d i.val.1 k,Prod.ext rfl hk⟩)⟩⟩
  apply Nat.card_le_card_of_injective f
  intro i j h
  exact Subtype.ext (congrArg (fun a : ↥A => (a.val.1,a.val.2)) h)

theorem four_rank {t u : Scene ℂ 9 (Fin m)} (M : Matches t u) (d : Fin 4 ↪ Fin m)
    (h : ∀ j, M.loss (d j) = 1) : 61 ≤ PartialFiber.rank (leftRows (table M d)) := by
  choose miss hm using fun j => card_eq_one.mp ((observed_compl M (d j)).trans (h j))
  refine (PartialEight.four_view_lower miss).trans (rank_lower (PartialEight.retained miss) ?_)
  rintro _ ⟨⟨j,i,k⟩,rfl⟩
  have hm' : (miss j).succAbove i ∈ observed M (d j) := by
    by_contra hn
    have e := mem_compl.mpr hn
    rw [hm j,mem_singleton] at e
    exact (miss j).succAbove_ne i e
  obtain ⟨l,_,hl⟩ := mem_map.mp hm'
  exact ⟨(entry M d j l,k),Prod.ext rfl (Prod.ext hl rfl)⟩


theorem choose_views (S : Finset (Fin m)) (hs : s ≤ S.card) :
    ∃ d : Fin s ↪ Fin m, ∀ i, d i ∈ S := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs
  exact ⟨(T.orderEmbOfFin hc).toEmbedding,fun i => ht (T.orderEmbOfFin_mem hc i)⟩

theorem initial (M : Matches t u) (hn : 9 ≤ n) (hg : Safe t.toSource)
    (d : Fin s ↪ Fin m) (j k : Fin s) (hjk : j ≠ k)
    (h5 : 5 ≤ (M.kept (d j) ∩ M.kept (d k)).card)
    (cost : 4*n + 11*s < PartialFiber.rank (leftRows (table M d)) +
      (uCount M.loss - s) + 15) : Aligned t.world u.world (n-3) := by
  let U := univ.filter fun i => M.loss i ≤ 3
  let D := univ.image d
  have hd : D.card ≤ s := card_image_le.trans (by simp)
  have hU : U.card = uCount M.loss := rfl
  obtain ⟨e,he⟩ := choose_views (s := uCount M.loss - s) (U \ D)
    (by have := le_card_sdiff D U; omega)
  have hde (j i) : d j ≠ e i :=
    fun h => (mem_sdiff.mp (he i)).2 (mem_image.mpr ⟨j,mem_univ _,h⟩)
  have hh := hg s _ (d,e,table M d) hde (common_five M d j k hjk h5) cost
  apply align_of_excluded M _ hh _ (table_selected M d) rfl
  intro i
  have hl : M.loss (e i) ≤ 3 := (mem_filter.mp (mem_sdiff.mp (he i)).1).2
  change max 6 (n-3) ≤ (M.kept (e i)).card
  rw [M.card]
  omega

theorem appendixB1_align (M : Matches t u) (hn : 9 ≤ n) (hm : m = n+2)
    (hg : Safe t.toSource) : Aligned t.world u.world (n-3) := by
  have hcard : Fintype.card (Fin m) = m0 n 1 := by rw [Fintype.card_fin,hm]; unfold m0; omega
  obtain ⟨e,he,hs,_,_,hz,_,hu⟩ := exists_monotone_equiv hcard M.loss
  have hsum : ∑ j, (M.loss ∘ e) j ≤ 2*n := by
    simp only [Function.comp_apply,hs]; exact M.budget
  obtain ⟨hD,hcases⟩ := appendixB1 hn he hsum
  rcases hcases with hr|⟨hn9,hz0,hu9,hfour,_⟩
  · have hm3 : 3 ≤ m0 n 1 := by unfold m0; omega
    let d := (Fin.castLEEmb hm3).trans e.toEmbedding
    have heq : ∑ j, M.loss (d j) = minThreeSum hm3 (M.loss ∘ e) := by
      simp [Fin.sum_univ_succ,d,minThreeSum,add_assoc]
      rfl
    apply initial M hn hg d 0 1 (by decide)
    · have h := FreeThree.overlap (M.kept (d 0)) (M.kept (d 1))
      rw [M.card,M.card] at h
      rw [Fin.sum_univ_three] at heq
      omega
    · apply three_view_cost _ hn ((missing_rows _).trans
        (Nat.mul_le_mul_left 2 (missing M d)))
      omega
  · subst n
    obtain ⟨a,ha⟩ := choose_views (s := 4)
      (univ.filter fun j => (M.loss ∘ e) j ≤ 1) hfour
    let d := a.trans e.toEmbedding
    have eq (j) : M.loss (d j) = 1 := by
      have hl : M.loss (d j) ≤ 1 := (mem_filter.mp (ha j)).2
      have hn0 : M.loss (d j) ≠ 0 := by
        intro h
        have hp : 0 < zCount (M.loss ∘ e) :=
          card_pos.mpr ⟨a j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        omega
      omega
    apply initial M (by decide) hg d 0 1 (by decide)
    · have h := FreeThree.overlap (M.kept (d 0)) (M.kept (d 1))
      rw [M.card,M.card,eq,eq] at h
      omega
    · have := four_rank M d eq
      omega


/-! B.2. Record six fixed spatial lines along with the two images, before
deleting any entries. Only the true augmented map needs generic injectivity. -/
open MvPolynomial Topology
section Clear
open Matrix
variable {F : Type*} [Field F]
private abbrev Test (n : ℕ) := {p : Fin 2 × Fin 2 // p.1 ≠ p.2} × Fin n
private def ordinaryTest (t : Test n) (s : Scene F n (Fin 2)) :=
  ∀ v ∈ (s.camera t.1.val.2).center, v ∈ backproj (s.camera t.1.val.1)
    (s.ordered t.1.val.1 t.2) → v = 0

-- The determinant test from Bundle.ordinaryTest, with two views and arbitrary n.
private abbrev SV (n : ℕ) := SourceVar n (Fin 2)
private def piv : SourcePivot n (Fin 2) := (fun _ => 1, fun _ => 0)

private def stack {R : Type*} [CommRing R] (t : Test n) (x : SV n → R) : Matrix (Fin 4) (Fin 4) R :=
  let B := chartMat piv x t.1.val.2
  let a := (chartMat piv x t.1.val.1)ᵀ *ᵥ chartImage piv x t.1.val.1 t.2
  Matrix.of ![B 0,B 1,B 2,a]

private theorem eval_stack (t : Test n) (x : SV n → F) :
    eval x (stack t X).det = (stack t x).det := by
  rw [RingHom.map_det]
  congr 1
  have hm (j : Fin 2) : (chartMat piv X j).map (eval x) = chartMat piv x j := by
    rw [map_chartMat,eval_comp_X]
  have ev (j : Fin 2) (i : Fin n) (k : Fin 4) :
      eval x (((chartMat piv X j)ᵀ *ᵥ chartImage piv X j i) k) =
        ((chartMat piv x j)ᵀ *ᵥ chartImage piv x j i) k := by
    rw [RingHom.map_mulVec,eval_chartImage,← hm j]
    rfl
  ext i k
  fin_cases i
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 0 k) (hm _)
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 1 k) (hm _)
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 2 k) (hm _)
  · exact ev _ _ _

private theorem stack_witness (t : Test n) : ∃ x : SV n → F, (stack t x).det ≠ 0 := by
  let D (j : Fin 2) := if j = t.1.val.1 then thirdMatrix F else lastMatrix F
  let f (j : Fin 2) := (matEquiv F).symm (D j)
  let x : SV n → F := Sum.elim (fun _ => 0) (fun u => f u.1 u.2.succ)
  have hf (j : Fin 2) : f j 0 = 1 := by unfold f D; split <;> rfl
  have hm (j : Fin 2) : chartMat piv x j = D j := by
    have hh : homog (d := 11) 0 (fun k => f j k.succ) = f j := by
      ext l
      cases l using Fin.cases
      · simp [hf]
      · next k => simpa only [Fin.succAbove_zero] using homog_succAbove (d := 11) 0 (fun k => f j k.succ) k
    change matEquiv F (homog (d := 11) 0 (fun k => f j k.succ)) = D j
    rw [hh]
    exact (matEquiv F).apply_symm_apply _
  have h1 : chartMat piv x t.1.val.1 = thirdMatrix F := by simp [hm,D]
  have h2 : chartMat piv x t.1.val.2 = lastMatrix F := by simp [hm,D,Ne.symm t.1.property]
  have he : stack t x = 1 := by
    unfold stack chartImage
    rw [h1,h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [piv,x,lineU,lineV,thirdMatrix,lastMatrix,dotProduct,Fin.sum_univ_four,cross_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  exact ⟨x,by rw [he,det_one]; exact one_ne_zero⟩

private theorem clear_of_stack (t : Test n) {x : SV n → F} {s : Scene F n (Fin 2)}
    (h : s.toSource = (sourceAtlas F n (Fin 2)).chart piv x) (hn : (stack t x).det ≠ 0) :
    ordinaryTest t s := by
  have hr := (chart_mem_validSet_iff piv x).mp ⟨s,h⟩
  have hc (j : Fin 2) : s.camera j = Camera.mk' (chartMat piv x j) (hr j).1 := by
    rw [sourceAtlas_chart] at h
    exact Camera.ext (congrFun (congrArg Prod.snd h) j)
  obtain ⟨hu,he⟩ := ordered_chart h t.1.val.1 t.2
  intro v hv ha
  rw [hc,Camera.center_mk',LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
  rw [hc,he,backproj_mk,LinearMap.mem_ker] at ha
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  ext i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact ha

private theorem generic_ordinaryTest [Infinite F] (t : Test n) :
    GenericOn (sourceAtlas F n (Fin 2)).topology
      (Scene.toSource '' {s : Scene F n (Fin 2) | ordinaryTest t s}) (validSet F n (Fin 2)) := by
  let S := sourceAtlas F n (Fin 2)
  let U : Set (Source F n (Fin 2)) := {u | ∀ s : Scene F n (Fin 2), s.toSource = u → ordinaryTest t s}
  have g : GenericOn S.topology U Set.univ := by
    apply S.genericOn_of_chart_genericIn piv
    obtain ⟨x,hx⟩ := stack_witness (F := F) t
    refine ⟨(stack t X).det,Zariski.notMem_vanishingIdeal.mpr
      ⟨x,Set.mem_univ _,by rwa [eval_stack]⟩,?_⟩
    intro y _ hy s hs
    rw [eval_stack] at hy
    exact clear_of_stack t hs hy
  have v : GenericOn S.topology (validSet F n (Fin 2)) Set.univ :=
    GenericOn.of_isOpen isOpen_validSet (by simpa using
      (validSet_nonempty (F := F) (n := n) (ι := Fin 2)))
  obtain ⟨O,ho,⟨u,_,hu⟩,sub⟩ := g.inter isIrreducible_source v
  refine ⟨O,ho,⟨u,(sub ⟨Set.mem_univ _,hu⟩).2,hu⟩,?_⟩
  rintro _ ⟨⟨s,rfl⟩,hs⟩
  exact ⟨s,(sub ⟨Set.mem_univ _,hs⟩).1 s rfl,rfl⟩

end Clear

def Clear (s : Scene ℂ n (Fin 2)) := s.ordered ∈ twoViewLiftable (s.camera 0) (s.camera 1)

theorem generic_clear (n : ℕ) :
    GenericOn (SA n (Fin 2)).topology (Scene.toSource '' {s | Clear s})
      (validSet ℂ n (Fin 2)) := by
  apply (GenericOn.iInter isIrreducible_validSet
    (fun t : Test n => generic_ordinaryTest (F := ℂ) t)).mono
  rintro x ⟨⟨s,rfl⟩,hx⟩
  have h (t : Test n) : ordinaryTest t s := by
    obtain ⟨u,hu,e⟩ := Set.mem_iInter.mp hx t
    exact Scene.toSource_injective e ▸ hu
  have hn (j k : Fin 2) (hj : j ≠ k) (i : Fin n) :
      ¬ (s.camera k).center ≤ backproj (s.camera j) (s.ordered j i) := by
    intro he
    have hz : (s.camera k).center = ⊥ :=
      eq_bot_iff.mpr fun v hv => h (⟨(j,k),hj⟩,i) v hv (he hv)
    have := (s.camera k).finrank_center
    rw [hz] at this
    simp at this
  exact ⟨s,⟨(s.valid 0).injective,(s.valid 1).injective,
    hn 0 1 (by decide),hn 1 0 (by decide)⟩,rfl⟩

private theorem isOpen_polyMap_preimage {A B : Type} (φ : B → MvPolynomial A ℂ)
    {U : Set (B → ℂ)} (hU : IsOpen[zariski ℂ B] U) :
    IsOpen[zariski ℂ A] (polyMap φ ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.mp hU
  refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]


abbrev PairScene (n : ℕ) := Scene ℂ n (Fin 2)
abbrev pairAtlas (n : ℕ) := SA n (Fin 2)

def Recoverable (s : PairScene n) :=
  Clear s ∧ ∀ j, SixAgreement.Identifies s.world (s.camera j).point

private theorem camera_choice (hn : 6 ≤ n) (a : Pivot n 2) (x : Coord n 2 → ℂ)
    (s : PairScene n) (hs : s.toSource = (pairAtlas n).chart a x)
    (hw : SixAgreement.Strong s.world) {U : Set (Coord n 2 → ℂ)}
    (hu : IsOpen[zariski ℂ (Coord n 2)] U) (hx : x ∈ U) :
    ∃ y ∈ U, ∀ j, SixAgreement.Identifies ((pairAtlas n).chart a y).1
      (((pairAtlas n).chart a y).2 j) := by
  let := zariski ℂ (Coord n 2)
  let := (matAtlas ℂ).topology
  let e := Function.Embedding.refl (Fin 2)
  let := zariski ℂ (Block 2)
  have hne : (validCameras s.world).Nonempty := ⟨_,_,rfl,s.valid 0⟩
  obtain ⟨O,hO,hno,ho⟩ := SixAgreement.generic_identifies hn hw
  let W := validCameras s.world ∩ O
  have wo : IsOpen W := (isOpen_validCameras _).inter hO
  let A (j : Fin 2) := {v : Block 2 → ℂ | (matAtlas ℂ).chart (a.2 j) (fun k => v (j,k)) ∈ W}
  have gen (j : Fin 2) : GenericIn (A j) Set.univ := by
    let φ : Fin 11 → MvPolynomial (Block 2) ℂ := fun k => X (j,k)
    have he : A j = polyMap φ ⁻¹' ((matAtlas ℂ).chart (a.2 j) ⁻¹' W) := by
      have eq : polyMap φ = fun v k => v (j,k) := by funext v k; simp [φ,polyMap]
      rw [eq]; rfl
    have op : IsOpen (A j) := he.symm ▸
      isOpen_polyMap_preimage φ ((matAtlas ℂ).isOpen_iff.mp wo (a.2 j))
    obtain ⟨_,_,hw',v,rfl⟩ := isIrreducible_cameraSpace.isPreirreducible W _
      wo ((matAtlas ℂ).isOpen_range_chart (a.2 j))
      ⟨_,trivial,hno.some_mem⟩ ⟨_,trivial,0,rfl⟩
    exact genericOn_zariski_iff.mp (GenericOn.of_isOpen op ⟨fun i => v i.2,trivial,hw'⟩)
  have hv : GenericIn (replaceCam e x ⁻¹' U) Set.univ :=
    genericOn_zariski_iff.mp (GenericOn.of_isOpen (replace_open e x hu)
      ⟨_,trivial,show replaceCam e x (fun i => x (.inr (e i.1,i.2))) ∈ U by rwa [replace_eq]⟩)
  obtain ⟨z,⟨hz,ha⟩,_⟩ := (hv.inter isIrred_univ (GenericIn.iInter isIrred_univ gen)).nonempty
  refine ⟨_,hz,fun j => ?_⟩
  have eq : ((pairAtlas n).chart a (replaceCam e x z)).1 = s.world := congrArg Prod.fst hs.symm
  rw [eq]
  have he : (fun k => replaceCam e x z (.inr (j,k))) = fun k => z (j,k) := by
    funext k
    have h : j ∈ Set.range e := ⟨j,rfl⟩
    simp only [replaceCam,Sum.elim_inr,dite_eq_left h]
    rw [show h.choose = j from h.choose_spec]
  change SixAgreement.Identifies _ ((matAtlas ℂ).chart (a.2 j)
    (fun k => replaceCam e x z (.inr (j,k))))
  rw [he]
  exact ho (Set.mem_iInter.mp ha j)

theorem dense_recoverable (hn : 6 ≤ n) {O : Set (Src n 2)}
    (ho : IsOpen[(pairAtlas n).topology] O) (hne : O.Nonempty) :
    ∃ s : PairScene n, s.toSource ∈ O ∧ Recoverable s := by
  let := (pairAtlas n).topology
  obtain ⟨W,hw,hwne,hsub⟩ := generic_clear n
  obtain ⟨_,hv,hO⟩ := dense_validSet.inter_open_nonempty O ho hne
  have g := (generic_worlds n 2).inter isIrreducible_validSet
    ((GenericOn.of_isOpen ho ⟨_,hO,hv⟩).inter isIrreducible_validSet (GenericOn.of_isOpen hw hwne))
  obtain ⟨_,⟨s,rfl⟩,⟨hgood,_⟩,h1,h2⟩ := g.nonempty
  obtain ⟨a,x,hx⟩ := (pairAtlas n).cover s.toSource
  have op := (pairAtlas n).isOpen_iff.mp (isOpen_validSet.inter (ho.inter hw)) a
  obtain ⟨y,hy,hy'⟩ := camera_choice hn a x s hx.symm hgood.1 op
    (by rw [Set.mem_preimage,hx]; exact ⟨⟨s,rfl⟩,h1,h2⟩)
  obtain ⟨v,hv',he⟩ := hsub ⟨hy.1,hy.2.2⟩
  refine ⟨v,he.symm ▸ hy.2.1,hv',?_⟩
  rw [← he] at hy'
  exact hy'

theorem recover (s v : PairScene n) (h : Recoverable s) (e : Fin 6 ↪ Fin n)
    (hw : s.world ∘ e = v.world ∘ e) (he : s.ordered = v.ordered) : s = v := by
  have hc : v.camera = s.camera := by
    funext j
    have hv := (v.valid j).select e
    have hh : ∃ h : Valid (v.camera j) (s.world ∘ e), h.ordered = s.ordered j ∘ e := by
      rw [hw,he]
      exact ⟨hv,rfl⟩
    obtain ⟨u,hu⟩ := hh
    exact (h.2 j _ (s.valid j) rfl e e _ u hu).2
  obtain ⟨_,_,uniq⟩ := existsUnique_world_of_twoViewLiftable h.1
  apply Scene.ext _ hc.symm
  apply Eq.trans (uniq s.world ⟨s.valid 0,s.valid 1,rfl,rfl⟩)
  symm
  apply uniq
  rw [← hc,he]
  exact ⟨v.valid 0,v.valid 1,rfl,rfl⟩


/- B.2. Keep six world lines in the output, in the same chart on both sides.
The full output identifies a general scene. Forgetting one image line costs
at most two coordinates. The upper bound over the resulting target applies
even to competitors with coincident back-projection planes. -/
section Augmented
abbrev PairVar (n : ℕ) := Coord n 2
abbrev Anchors := Fin 6 × Fin 2 × Fin 2
abbrev Output (α : Type) := Anchors ⊕ (α × Fin 2)
abbrev Obs (n : ℕ) := Fin 2 × Fin n
abbrev Rat (n : ℕ) := MvPolynomial (PairVar n) ℂ

variable {α : Type} (p : Pivot n 2) (e : Fin 6 ↪ Fin n) (a : α → Obs n)

def numerator : Output α → Rat n
  | .inl i => X (.inl (e i.1,i.2))
  | .inr i => chartImage p X (a i.1).1 (a i.1).2 ((2 : Fin 3).succAbove i.2)

def denominator : Output α → Rat n
  | .inl _ => 1
  | .inr i => chartImage p X (a i.1).1 (a i.1).2 2

def readPair := ratMap (numerator p e a) (denominator p a)
def fullPair := readPair p e (id : Obs n → Obs n)

def patch (n : ℕ) := Scene.toSource ''
  (Scene.ordered ⁻¹' Set.range ((imageAtlas ℂ n (Fin 2)).chart (fun _ _ => 2)))

def domain := (pairAtlas n).chart p ⁻¹' patch n

theorem patch_open : IsOpen[(pairAtlas n).topology] (patch n) :=
  isOpen_ordered_preimage ((imageAtlas ℂ n (Fin 2)).isOpen_range_chart _)

theorem patch_ne (n : ℕ) : (patch n).Nonempty := by
  let A := imageAtlas ℂ n (Fin 2)
  let := A.topology
  obtain ⟨O,ho,hne,hsub⟩ := isOpen_twoView_subset_orderedImage (F := ℂ) n
  obtain ⟨y,_,hy,h⟩ := (isIrreducible_orderedData (F := ℂ) n (Fin 2)).isPreirreducible
    _ _ ho (A.isOpen_range_chart (fun _ _ => 2)) ⟨_,trivial,hne.some_mem⟩ ⟨_,trivial,0,rfl⟩
  obtain ⟨s,rfl⟩ := hsub hy
  exact ⟨_,s,h,rfl⟩

theorem dom_generic : GenericIn (domain p) Set.univ := by
  let := (pairAtlas n).topology
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (dense_of_isOpen_source patch_open (patch_ne n)).inter_open_nonempty
    _ ((pairAtlas n).isOpen_range_chart p) ⟨_,0,rfl⟩
  exact genericOn_zariski_iff.mp (GenericOn.of_isOpen
    ((pairAtlas n).isOpen_iff.mp patch_open p) ⟨x,trivial,hx⟩)

theorem dom_irred : IsIrred (domain p) := by
  simpa only [Set.inter_univ] using (dom_generic p).isIrred_inter isIrred_univ

theorem dom_pc : IsPolyConstructible (domain p) :=
  (pairAtlas n).isPolyConstructible_preimage_of_isOpen p patch_open

theorem dom_dim : zdim (domain p) = 4*n+22 := by
  have h := (dom_generic p).zdim_inter isIrred_univ
  rw [Set.inter_univ,zdim_univ,Nat.card_eq_fintype_card,card_sourceVar,Fintype.card_fin] at h
  exact h

theorem read_spec {x : PairVar n → ℂ} {s : PairScene n}
    (hs : s.toSource = (pairAtlas n).chart p x) {i : α} {z : Fin 2 → ℂ}
    (hz : s.ordered (a i).1 (a i).2 = affineLine z) (k : Fin 2) :
    eval x (denominator p a (.inr (i,k))) ≠ 0 ∧ readPair p e a x (.inr (i,k)) = z k := by
  obtain ⟨h0,h1⟩ := ordered_chart hs (a i).1 (a i).2
  rw [h1] at hz
  have h := (mk_eq_projChart_iff (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)) h0 2 _).mp hz
  have ev (j) := congrFun (eval_chartImage p x (a i).1 (a i).2) j
  simp only [Function.comp_apply] at ev
  simp only [readPair,ratMap,denominator,numerator,ev]
  exact ⟨h.1,((eq_div_iff h.1).mpr (h.2 k)).symm⟩

theorem read_anchor (x : PairVar n → ℂ) (i : Anchors) :
    readPair p e a x (.inl i) = x (.inl (e i.1,i.2)) := by
  simp [readPair,ratMap,numerator,denominator]

theorem den_ne (x) (hx : x ∈ domain p) (i : Output α) :
    eval x (denominator p a i) ≠ 0 := by
  rcases i with i|⟨i,k⟩
  · simp [denominator]
  obtain ⟨s,⟨y,hy⟩,hs⟩ := hx
  have ev := (ordered_eq_chart_iff hs _ _).mp hy.symm (a i).1 (a i).2
  have he := congrFun (eval_chartImage p x (a i).1 (a i).2) 2
  simp only [Function.comp_apply] at he
  rw [denominator,he]
  exact ev.1

theorem full_inj_at (x : PairVar n → ℂ) (hx : x ∈ domain p)
    {s : PairScene n} (hs : s.toSource = (pairAtlas n).chart p x) (h : Recoverable s)
    {y} (hy : y ∈ domain p) (he : fullPair p e y = fullPair p e x) : y = x := by
  obtain ⟨u,⟨b,hb⟩,hu⟩ := hy
  obtain ⟨s',⟨c,hc⟩,hs'⟩ := hx
  have hss : s' = s := Scene.toSource_injective (hs'.trans hs.symm)
  subst s'
  have eq : s.world ∘ e = u.world ∘ e := by
    funext i
    change s.toSource.1 (e i) = u.toSource.1 (e i)
    rw [hs,hu]
    apply congrArg (lineChart (p.1 (e i)))
    funext k
    have ha := congrFun he (.inl (i,k))
    simp only [fullPair,read_anchor] at ha
    exact ha.symm
  have out : s.ordered = u.ordered := by
    rw [← hc,← hb]
    apply congrArg
    funext ⟨j,i,k⟩
    have l := read_spec p e (id : Obs n → Obs n) hs (i := (j,i))
      (z := fun k => c (j,i,k)) (congrFun (congrFun hc.symm j) i) k
    have r := read_spec p e (id : Obs n → Obs n) hu (i := (j,i))
      (z := fun k => b (j,i,k)) (congrFun (congrFun hb.symm j) i) k
    exact l.2.symm.trans ((congrFun he.symm (.inr ((j,i),k))).trans r.2)
  exact (pairAtlas n).injective p (hu.symm.trans ((congrArg Scene.toSource
    (recover _ _ h e eq out).symm).trans hs))

theorem full_dim (hn : 6 ≤ n) : zdim (fullPair p e '' domain p) = 4*n+22 := by
  have hd := den_ne p (id : Obs n → Obs n)
  have hp := pullsBackZeros_ratMap (num := numerator p e id) hd
  have hg := hp.genericIn_preimage (genericIn_relative_lower (num := numerator p e id)
    (dom_irred p) (dom_pc p) hd)
  obtain ⟨O,ho,⟨x,hx,hxo⟩,hsub⟩ := genericIn_iff.mp hg
  let := zariski ℂ (PairVar n)
  have op := (pairAtlas n).isOpen_chart_image p
    (((pairAtlas n).isOpen_iff.mp patch_open p).inter ho)
  obtain ⟨s,⟨y,⟨hy,hyo⟩,hys⟩,hs⟩ := dense_recoverable hn op ⟨_,x,⟨hx,hxo⟩,rfl⟩
  have b := (hsub ⟨hy,hyo⟩).2
  change zdim (domain p) - zdim (zClosure (fullPair p e '' domain p)) ≤
    zdim {v ∈ domain p | fullPair p e v = fullPair p e y} at b
  have fin : {v ∈ domain p | fullPair p e v = fullPair p e y}.Finite :=
    (Set.finite_singleton y).subset fun _ h => full_inj_at p e y hy hys.symm hs h.1 h.2
  rw [dom_dim,zdim_zClosure,zdim_of_finite fin] at b
  exact le_antisymm ((zdim_image_le (num := numerator p e id) hd).trans_eq (dom_dim p)) (by omega)

def pick : Output α → Output (Obs n) := Sum.map id (fun i => (a i.1,i.2))

theorem partial_dim [Finite α] (hn : 6 ≤ n) :
    4*n+22 ≤ zdim (readPair p e a '' domain p) + 2 * Nat.card {i // i ∉ Set.range a} := by
  have h := deletion (pick a) ((dom_pc p).image_ratMap (num := numerator p e id)
    (den_ne p (id : Obs n → Obs n)))
  change zdim (fullPair p e '' domain p) ≤ zdim (readRows (pick a) '' (fullPair p e '' domain p)) + _ at h
  have eq : readRows (pick a) ∘ fullPair p e = readPair p e a := by
    funext x i
    cases i <;> rfl
  rw [full_dim p e hn,Set.image_image,← Function.comp_def,eq] at h
  refine h.trans (Nat.add_le_add_left (le_trans ?_ (missing_rows a)) _)
  let f : {i // i ∉ Set.range (rows a)} → {i // i ∉ Set.range (pick a)} :=
    fun i => ⟨.inr ((i.val.1,i.val.2.1),i.val.2.2),by
      rintro ⟨j|⟨j,k⟩,hj⟩
      · contradiction
      apply i.property
      exact ⟨(j,k),congrArg (fun z : Obs n × Fin 2 => (z.1.1,z.1.2,z.2)) (Sum.inr.inj hj)⟩⟩
  apply Nat.card_le_card_of_surjective f
  rintro ⟨i|⟨⟨j,l⟩,k⟩,h⟩
  · exact (h ⟨.inl i,rfl⟩).elim
  refine ⟨⟨(j,l,k),?_⟩,rfl⟩
  rintro ⟨z,hz⟩
  exact h ⟨.inr z,congrArg (fun w : Fin 2 × Fin n × Fin 2 => Sum.inr ((w.1,w.2.1),w.2.2)) hz⟩

variable (f : Fin 6 ↪ Fin n) (b : α → Obs n)

def anchored (d : Fin 2 ↪ Fin m) : rel n m 2 :=
  fun x y => selected d a b x y ∧ x.1 ∘ e = y.1 ∘ f

def compatible (v : Src n 2) := {y | ∃ t u : PairScene n,
  t.toSource = v ∧ u.toSource = (pairAtlas n).chart p y ∧
  t.world ∘ e = u.world ∘ f ∧ ∀ i, t.ordered (a i).1 (a i).2 = u.ordered (b i).1 (b i).2}

theorem generic_compatible [Finite α] (hn : 6 ≤ n) :
    GenericOn (pairAtlas n).topology {v | zdim (compatible p e a f b v) ≤
      2 * Nat.card {i // i ∉ Set.range a}} (validSet ℂ n (Fin 2)) := by
  let w : Pivot n 2 := (Function.extend e (p.1 ∘ f) (fun _ => 1),fun _ => 0)
  let S := {y | ∀ i, eval y (denominator p b i) ≠ 0}
  have hp := pullsBackZeros_ratMap (num := numerator w e a) (den_ne w a)
  have hg := PartialCost.generic_upper (I := Unit) (σ := fun _ => PairVar n)
    (S := fun _ => S) (num := fun _ => numerator p f b) (den := fun _ => denominator p b)
    (N := 4*n+22) (isIrred_zClosure.mpr (hp.isIrred_image (dom_irred w)))
    (fun _ => (zdim_le_card _).trans (by rw [Nat.card_eq_fintype_card,card_sourceVar,Fintype.card_fin]))
    (fun _ _ h => h)
  obtain ⟨O,ho,⟨x,hx,hxo⟩,hsub⟩ := genericIn_iff.mp (hp.genericIn_preimage hg)
  apply (pairAtlas n).genericOn_of_chart_genericIn w
  let := zariski ℂ (PairVar n)
  obtain ⟨v,hv0,hv⟩ := hx
  refine genericIn_iff.mpr ⟨domain w ∩ O,((pairAtlas n).isOpen_iff.mp patch_open w).inter ho,
    ⟨x,⟨v,hv⟩,⟨v,hv0,hv⟩,hxo⟩,?_⟩
  rintro z ⟨_,hz,hzo⟩
  have H := hsub ⟨hz,hzo⟩
  obtain ⟨t,⟨c,hc⟩,ht⟩ := hz
  let T := compatible p e a f b ((pairAtlas n).chart w z)
  change zdim T ≤ _
  have sub : T ⊆ {y ∈ S | readPair p f b y = readPair w e a z} := by
    rintro y ⟨t',u,ht',hu,hw,he⟩
    have hss : t' = t := Scene.toSource_injective (ht'.trans ht.symm)
    subst t'
    have h (i : α) (k : Fin 2) := read_spec p f b hu (i := i)
      (z := fun k => c ((a i).1,(a i).2,k))
      ((he i).symm.trans (congrFun (congrFun hc.symm _) _)) k
    constructor
    · rintro (i|⟨i,k⟩)
      · simp [denominator]
      exact (h i k).1
    funext i
    rcases i with i|⟨i,k⟩
    · rw [read_anchor,read_anchor]
      have eq : t.toSource.1 (e i.1) = u.toSource.1 (f i.1) := congrFun hw i.1
      rw [ht,hu] at eq
      change lineChart (w.1 (e i.1)) (fun k => z (.inl (e i.1,k))) =
        lineChart (p.1 (f i.1)) (fun k => y (.inl (f i.1,k))) at eq
      have ew : w.1 (e i.1) = p.1 (f i.1) := e.injective.extend_apply (p.1 ∘ f) (fun _ => 1) i.1
      rw [ew] at eq
      exact congrFun (lineChart_injective _ eq).symm i.2
    exact (h i k).2.trans (read_spec w e a ht (i := i)
      (z := fun k => c ((a i).1,(a i).2,k)) (congrFun (congrFun hc.symm _) _) k).2.symm
  rcases T.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,zdim_of_finite Set.finite_empty]; exact Nat.zero_le _
  have bound := H () ⟨y,(sub hy).1,(sub hy).2⟩
  rw [zdim_zClosure] at bound
  have key := (Nat.add_le_add_right (zdim_mono sub) _).trans bound
  change zdim T + zdim (readPair w e a '' domain w) ≤ 4*n+22 at key
  have low := partial_dim w e a hn
  omega

private theorem pc_line {A : Type} (r s : Equiv.Perm (Fin 4)) (g h : Fin 2 × Fin 2 → A) :
    IsPolyConstructible {z : A → ℂ | lineChart r (z ∘ g) = lineChart s (z ∘ h)} := by
  let U := lineU r (X (R := ℂ) ∘ g)
  let V := lineV r (X (R := ℂ) ∘ g)
  let D := minor U V (s 0) (s 1)
  have eq (z : A → ℂ) : lineChart r (z ∘ g) = lineChart s (z ∘ h) ↔
      eval z D ≠ 0 ∧ ∀ k, eval z (X (h k) * D - lineNum U V s k) = 0 := by
    have ex : eval z ∘ (X ∘ g) = z ∘ g := by funext i; simp
    simp only [D,U,V,map_sub,map_mul,eval_X,map_minor,map_lineNum,map_lineU,map_lineV,ex,sub_eq_zero]
    have hb := lineChart_isBasis r (z ∘ g)
    constructor
    · intro he
      have hn := (mem_range_lineChart_iff hb s).mp ⟨_,he.symm⟩
      refine ⟨hn,fun k => (eq_div_iff hn).mp ?_⟩
      exact congrFun (lineChart_injective s (he.symm.trans (lineChart_lineNum hb s hn).symm)) k
    rintro ⟨hn,he⟩
    exact (lineChart_lineNum hb s hn).symm.trans (congrArg (lineChart s)
      (funext fun k => ((eq_div_iff hn).mpr (he k)).symm))
  simp only [eq]
  rw [Set.ofPred_and]
  refine (IsPolyConstructible.setOf_ne_zero _).inter ?_
  rw [Set.ofPred_forall]
  exact IsPolyConstructible.iInter fun _ => IsPolyConstructible.setOf_eq_zero _

variable [Finite α] (d : Fin 2 ↪ Fin m)

theorem pc_anchored : Constructible (anchored e a f b d) := by
  intro w v
  unfold anchored
  rw [Set.ofPred_and]
  refine (pc_selected d a b w v).inter ?_
  simp only [funext_iff,Set.ofPred_forall]
  exact IsPolyConstructible.iInter fun i => pc_line (A := Coord n m ⊕ Coord n 2) (w.1 (e i)) (v.1 (f i))
    (fun k => .inl (.inl (e i,k))) (fun k => .inr (.inl (f i,k)))

theorem generic_anchor (hn : 6 ≤ n) (l : Fin r ↪ Fin m) (hl : ∀ j i, d j ≠ l i)
    (hr : 2 * Nat.card {i // i ∉ Set.range a} < r) :
    GenericOn (SA n (Fin m)).topology {x | Excluded (anchored e a f b d) l x}
      (validSet ℂ n (Fin m)) := by
  apply generic_fixed (pc_anchored e a f b d) (fun x y h => selected_valid x y h.1) _ hr
  · rw [Set.ofPred_forall]
    apply GenericOn.iInter isIrreducible_validSet
    intro v
    apply (generic_cut d 0 (generic_compatible v e a f b hn)).mono
    rintro x ⟨⟨t,ht⟩,hh⟩
    subst x
    refine le_trans (zdim_mono ?_) hh
    rintro y ⟨hy,he⟩
    obtain ⟨u,hu⟩ := selected_valid _ _ hy
    rw [← hu] at hy
    refine ⟨restrict t d,u,rfl,hu,?_,(cond_iff (t := restrict t d) rfl u).mp hy⟩
    rw [← hu] at he
    exact he
  · intro x x' y hw hc h
    exact ⟨selected_stable hl _ _ _ hw hc h.1,hw ▸ h.2⟩

def Tests (r : ℕ) (x : Src n m) :=
  ∀ (P : Pattern n m 2 r) (e f : Fin 6 ↪ Fin n),
    (∀ j i, P.1 j ≠ P.2.1 i) →
    2 * Nat.card {i // i ∉ Set.range (leftRows P.2.2)} < r →
    Excluded (anchored e (leftRows P.2.2) f (rightRows P.2.2) P.1) P.2.1 x

theorem generic_tests (hn : 6 ≤ n) (r m : ℕ) :
    GenericOn (SA n (Fin m)).topology {x | Tests r x} (validSet ℂ n (Fin m)) := by
  unfold Tests
  rw [Set.ofPred_forall]

  apply GenericOn.iInter isIrreducible_validSet
  rintro ⟨d,l,L⟩
  rw [Set.ofPred_forall]
  apply GenericOn.iInter isIrreducible_validSet
  intro e
  rw [Set.ofPred_forall]
  apply GenericOn.iInter isIrreducible_validSet
  intro f
  by_cases h : (∀ j i, d j ≠ l i) ∧ 2 * Nat.card {i // i ∉ Set.range (leftRows L)} < r
  · exact (generic_anchor e (leftRows L) f (rightRows L) d hn l h.1 h.2).mono fun _ hx _ _ => hx.2
  · let := (SA n (Fin m)).topology
    exact ⟨Set.univ,isOpen_univ,⟨_,validSet_nonempty.some_mem,trivial⟩,
      fun _ _ he hr => False.elim (h ⟨he,hr⟩)⟩

theorem pair_align (M : Matches t u) (hn : 9 ≤ n) (hg : Tests r t.toSource)
    (hw : t.world ∘ e = u.world ∘ f) (i j : Fin m) (hne : i ≠ j)
    (hl : 2 * (M.loss i + M.loss j) < r)
    (hc : r ≤ (FreeThree.good M.loss \ {i,j}).card) :
    Aligned t.world u.world (n-2) := by
  let d : Fin 2 ↪ Fin m := ⟨![i,j],by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hne,hne.symm]⟩
  obtain ⟨l,hh⟩ := choose_views _ hc
  have sep (k z) : d k ≠ l z := by
    have h := (mem_sdiff.mp (hh z)).2
    intro h0
    apply h
    rw [← h0]
    fin_cases k <;> simp [d] <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hm := missing M d
  rw [Fin.sum_univ_two] at hm
  change _ ≤ M.loss i + M.loss j at hm
  have ex := hg ⟨d,l,table M d⟩ e f sep (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hm) hl)
  apply align_of_excluded M _ ex (restrict u d).toSource ⟨table_selected M d,hw⟩ rfl
  intro k
  have h : M.loss (l k) ≤ 2 := (mem_filter.mp (mem_sdiff.mp (hh k)).1).2
  change max 6 (n-2) ≤ (M.kept (l k)).card
  rw [M.card]
  omega

theorem appendixB2_align (M : Matches t u) (hn : 9 ≤ n) (hm : m = n+2)
    (h1 : Tests 1 t.toSource) (h5 : Tests 5 t.toSource)
    (ha : Aligned t.world u.world (n-3)) : Aligned t.world u.world (n-2) := by
  obtain ⟨L,P,g,hL,hg⟩ := ha
  obtain ⟨f,hf⟩ := choose_views L (show 6 ≤ L.card by omega)
  let F : Fin 6 ↪ ↥L := ⟨fun i => ⟨f i,hf i⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  have hw : t.world ∘ (F.trans P) = (g • u).world ∘ f := funext fun i => (hg (F i)).symm
  let N : Matches t (g • u) := ⟨M.kept,M.map,by rw [Scene.ordered_smul]; exact M.agree,M.budget⟩
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (s := L) (show 3 ≤ L.card by omega)
  obtain ⟨i,j,hij,_,h⟩ := FreeThree.select hn (by rw [Fintype.card_fin,hm] : Fintype.card (Fin m) = n+2)
    N.loss N.budget N.kept N.card B hb
  have result : Aligned t.world (g • u).world (n-2) := by
    rcases h with ⟨_,hi,hj,hc⟩|⟨_,hi,hj,_,hc⟩
    · exact pair_align _ _ N hn h1 hw i j hij (by simp [Matches.loss,hi,hj]) (by convert Nat.succ_le_of_lt hc using 1; congr 1; ext; simp)
    · exact pair_align _ _ N hn h5 hw i j hij (by omega) (by convert Nat.succ_le_of_lt hc using 1; congr 1; ext; simp)
  obtain ⟨S,Q,k,hS,hk⟩ := result
  refine ⟨S,Q,k*g,hS,fun i => ?_⟩
  rw [mul_smul]
  exact hk i

def Good (x : Src n m) := Safe x ∧ Tests 1 x ∧ Tests 5 x

theorem generic_good (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (SA n (Fin m)).topology {x | Good x} (validSet ℂ n (Fin m)) := by
  have h : 6 ≤ n := by omega
  exact (safe_generic n m).inter isIrreducible_validSet
    ((generic_tests h 1 m).inter isIrreducible_validSet (generic_tests h 5 m))

theorem oneCharge (hn : 9 ≤ n) (hm : m = n+2) (ht : Good t.toSource)
    (M : Matches t u) : Aligned t.world u.world (n-2) :=
  appendixB2_align M hn hm ht.2.1 ht.2.2 (appendixB1_align M hn hm ht.1)

theorem oneCharge_capped (hn : 9 ≤ n) (hm : m = n+2) (ht : Good t.toSource)
    {R : OrderedData ℂ n (Fin m)} {c c' : ℕ}
    (A : CappedExplanation R t.ordered 1 c) (B : CappedExplanation R u.ordered 1 c') :
    Aligned t.world u.world (n-2) :=
  oneCharge hn hm ht (ofCapped A B)

end Augmented
end Unlabeled.OneCharge
