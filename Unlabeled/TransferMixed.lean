module

public import Unlabeled.TransferGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace Unlabeled.Transfer
open MvPolynomial Topology
open scoped Matrix
variable {F : Type*} [Field F] {n : ℕ}

abbrev TripleMat (R : Type*) := Fin 3 → Matrix (Fin 3) (Fin 4) R

/-- The columns 0,2,3 of the three back-projected planes. -/
def planeMinor {R : Type*} [CommRing R] (M : TripleMat R) (x : Fin 3 → Fin 3 → R) :=
  (Matrix.of fun i k : Fin 3 => ((M i)ᵀ *ᵥ x i) (![0,2,3] k)).det

private theorem map_minor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : TripleMat R) (x : Fin 3 → Fin 3 → R) :
    f (planeMinor M x) = planeMinor (fun i => (M i).map f) (fun i => f ∘ x i) := by
  unfold planeMinor
  rw [RingHom.map_det]
  congr 1
  ext i k
  exact f.map_mulVec (M i)ᵀ (x i) _

private theorem minor_scale (M : TripleMat F) (x : Fin 3 → V3 F) (a b : Fin 3 → Fˣ) :
    planeMinor (fun i => (a i).val • M i) (fun i => (b i).val • x i) = 0 ↔
      planeMinor M x = 0 := by
  have e : planeMinor (fun i => (a i).val • M i) (fun i => (b i).val • x i) =
      (∏ i, ((a i).val * (b i).val)) * planeMinor M x := by
    unfold planeMinor
    rw [← Matrix.det_mul_column (fun i => (a i).val * (b i).val)]
    congr 1
    ext i k
    simp [Matrix.smul_mulVec, Matrix.mulVec_smul, mul_assoc, mul_left_comm]
  rw [e, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.mpr
    fun i _ => mul_ne_zero (a i).ne_zero (b i).ne_zero)]

private theorem slice_line (L : Line F) :
    ∃ w ∈ L.space, w ≠ 0 ∧ w 1 = 0 := by
  obtain ⟨u,v,h⟩ := L.exists_isBasis
  have hu : u ∈ L.space := h ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hv : v ∈ L.space := by rw [← h]; exact Submodule.subset_span (by simp)
  have hi := LinearIndependent.pair_iff.mp h.linearIndependent
  by_cases he : u 1 = 0
  · exact ⟨u,hu,fun e => one_ne_zero (hi 1 0 (by simp [e])).1, he⟩
  refine ⟨v 1 • u + (-u 1) • v, L.space.add_mem (L.space.smul_mem _ hu)
    (L.space.smul_mem _ hv), fun e => he (neg_eq_zero.mp (hi _ _ e).2), ?_⟩
  simp [mul_comm]

def planeZero (d : Fin 3 → Camera F) : Set (Data F 3) :=
  {h | planeMinor (fun j => (d j).matrix) (fun j => (h j 0).rep) = 0}

theorem actual_planeZero (d : Fin 3 → Camera F) :
    actual (d 0) (d 1) (d 2) ⊆ planeZero d := by
  rintro h ⟨L,hL⟩
  have ed : cams (d 0) (d 1) (d 2) = d := by funext j; fin_cases j <;> rfl
  rw [ed] at hL
  obtain ⟨w,hw,hn,h1⟩ := slice_line L
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![w 0,w 2,w 3], ?_, ?_⟩
  · intro e
    have h0 : w 0 = 0 := congrFun e 0
    have h2 : w 2 = 0 := congrFun e 1
    have h3 : w 3 = 0 := congrFun e 2
    apply hn
    funext k
    fin_cases k <;> assumption
  · funext j
    obtain ⟨hv,he⟩ := hL j
    have hz : (d j).matrixᵀ *ᵥ (h j 0).rep ⬝ᵥ w = 0 :=
      (imageLine_eq_iff_le_backproj hv _).mp he hw
    change (fun k => ((d j).matrixᵀ *ᵥ (h j 0).rep) (![0,2,3] k)) ⬝ᵥ ![w 0,w 2,w 3] = 0
    simpa [dotProduct, Fin.sum_univ_succ, h1] using hz

theorem closed_planeZero (d : Fin 3 → Camera F) :
    IsClosed[(atlas F 3).topology] (planeZero d) := by
  let := (atlas F 3).topology
  apply isOpen_compl_iff.mp
  refine (atlas F 3).isOpen_iff.mpr fun a => ?_
  let M := fun i => (d i).matrix
  let P := planeMinor (fun i => (M i).map (C : F →+* MvPolynomial (Idx 3) F)) (hvect a)
  convert isOpen_ne_zero P using 1
  ext s
  choose u hu using hvect_rep a s
  change (¬ planeMinor M (fun j => (chart a s j 0).rep) = 0) ↔ eval s P ≠ 0
  unfold P
  rw [map_minor]
  have em : (fun i => ((M i).map C).map (eval s)) = M := by
    funext i; ext; simp
  rw [em, ← funext hu]
  simpa using (not_congr (minor_scale M (fun j => (chart a s j 0).rep)
    (fun _ => 1) u)).symm

theorem variety_planeZero (d : Fin 3 → Camera F) : variety d ⊆ planeZero d := by
  let := (atlas F 3).topology
  exact closure_minimal (actual_planeZero d) (closed_planeZero d)

def Mixed (l : Fin 3 → Fin n) := ¬ (l 0 = l 2 ∧ l 1 = l 2)

theorem mixed_iff (l : Fin 3 → Fin n) : Mixed l ↔ ∃ j k, l j ≠ l k := by
  constructor
  · intro h
    by_contra! e
    exact h ⟨e 0 2, e 1 2⟩
  · rintro ⟨j,k,h⟩ ⟨e₀,e₁⟩
    have e (i : Fin 3) : l i = l 2 := by fin_cases i <;> first | exact e₀ | exact e₁ | rfl
    exact h ((e j).trans (e k).symm)

def mixedData (s : Scene F n (Fin 3)) (l : Fin 3 → Fin n) : Data F 3 :=
  fun j _ => s.ordered j (l j)

def mixedMinor {R : Type*} [CommRing R] (c : SourcePivot n (Fin 3))
    (l : Fin 3 → Fin n) (x : SourceVar n (Fin 3) → R) :=
  planeMinor (chartMat c x) (fun j => chartImage c x j (l j))

theorem mixedMinor_eval (c : SourcePivot n (Fin 3)) (l : Fin 3 → Fin n)
    (x : SourceVar n (Fin 3) → F) :
    eval x (mixedMinor c l MvPolynomial.X) = mixedMinor c l x := by
  simp only [mixedMinor, map_minor, map_chartMat, map_chartImage, eval_comp_X]

theorem outside_of_minor {s : Scene F n (Fin 3)} {c : SourcePivot n (Fin 3)}
    {x : SourceVar n (Fin 3) → F} (hs : s.toSource = (sourceAtlas F n (Fin 3)).chart c x)
    (l : Fin 3 → Fin n) (hn : mixedMinor c l x ≠ 0) :
    mixedData s l ∉ variety s.camera := by
  intro h
  have hM (j : Fin 3) : ∃ a : Fˣ, a.val • (s.camera j).matrix = chartMat c x j := by
    have e : (s.camera j).point = Projectivization.mk F (chartMat c x j)
        (chartMat_ne_zero c x j) := congrFun (congrArg Prod.snd hs) j
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mp
      (e.symm.trans (s.camera j).point.mk_rep.symm)
  have hI (j : Fin 3) : ∃ a : Fˣ, a.val • (mixedData s l j 0).rep =
      chartImage c x j (l j) := by
    obtain ⟨_,e⟩ := ordered_chart hs j (l j)
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mp
      (e.symm.trans (s.ordered j (l j)).mk_rep.symm)
  choose a ha using hM
  choose b hb using hI
  have he := (minor_scale (fun j => (s.camera j).matrix)
    (fun j => (mixedData s l j 0).rep) a b).mpr (variety_planeZero s.camera h)
  rw [funext ha, funext hb] at he
  exact hn he

private def pivot (n : ℕ) : SourcePivot n (Fin 3) := (fun _ => Equiv.refl _, fun _ => 0)

private def testMat (F : Type*) [Field F] (j : Fin 3) : Matrix (Fin 3) (Fin 4) F :=
  !![1,0,0,0; 0,1,0,0; 0,0,![1,0,1] j,![0,1,1] j]

private def testPoint (a b : Fin n → F) : SourceVar n (Fin 3) → F
  | .inl (i,k) => !![a i,0; b i,0] k.1 k.2
  | .inr (j,k) => (matEquiv F).symm (testMat F j) ((0 : Fin 12).succAbove k)

private theorem test_matrix (a b : Fin n → F) (j : Fin 3) :
    chartMat (pivot n) (testPoint a b) j = testMat F j := by
  let w := (matEquiv F).symm (testMat F j)
  have h : homog (d := 11) 0 (fun k => w ((0 : Fin 12).succAbove k)) = w := by
    funext k
    revert k
    refine (Fin.forall_iff_succAbove (0 : Fin 12)).mpr ?_
    exact ⟨by rw [homog_same]; rfl, fun k => homog_succAbove _ _ _⟩
  change matEquiv F (homog (d := 11) 0 (fun k => w ((0 : Fin 12).succAbove k))) = _
  rw [h]
  exact (matEquiv F).apply_symm_apply _

private theorem test_minor (l : Fin 3 → Fin n) (a b : Fin n → F) :
    mixedMinor (pivot n) l (testPoint a b) =
      a (l 0) + b (l 1) - (a (l 2) + b (l 2)) := by
  unfold mixedMinor planeMinor chartImage
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, test_matrix]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    cross_apply, lineU, lineV, pivot, testPoint, testMat]
  ring

/-- A witness in the ambient source chart suffices before intersecting with validity. -/
private theorem mixed_witness (l : Fin 3 → Fin n) (hl : Mixed l) :
    ∃ x : SourceVar n (Fin 3) → F, mixedMinor (pivot n) l x ≠ 0 := by
  by_cases h : l 0 = l 2
  · have h' : l 1 ≠ l 2 := fun e => hl ⟨h,e⟩
    refine ⟨testPoint (fun _ => 0) (fun i => if i = l 2 then 0 else 1), ?_⟩
    simp [test_minor, h']
  · refine ⟨testPoint (fun i => if i = l 2 then 0 else 1) (fun _ => 0), ?_⟩
    simp [test_minor, h]

def NoMixed (s : Scene F n (Fin 3)) : Prop :=
  ∀ l, Mixed l → mixedData s l ∉ variety s.camera

private theorem generic_one [Infinite F] (l : Fin 3 → Fin n) (hl : Mixed l) :
    GenericOn (sourceAtlas F n (Fin 3)).topology
      {z | ∀ s : Scene F n (Fin 3), s.toSource = z → mixedData s l ∉ variety s.camera}
      (validSet F n (Fin 3)) := by
  let := (sourceAtlas F n (Fin 3)).topology
  let P : MvPolynomial (SourceVar n (Fin 3)) F := mixedMinor (pivot n) l MvPolynomial.X
  have ho := (sourceAtlas F n (Fin 3)).isOpen_chart_image (pivot n) (isOpen_ne_zero P)
  obtain ⟨x,hx⟩ := mixed_witness (F := F) l hl
  have hpx : eval x P ≠ 0 := by rwa [show eval x P = _ from mixedMinor_eval _ _ x]
  refine ⟨_,ho, ?_, ?_⟩
  · rw [Set.inter_comm]
    exact dense_validSet.inter_open_nonempty _ ho ⟨_,x,hpx,rfl⟩
  rintro z ⟨_,y,hy,he⟩ s hs
  exact outside_of_minor (hs.trans he.symm) l (by rwa [← mixedMinor_eval])

theorem generic_mixed_outside_X [Infinite F] :
    GenericOn (sourceAtlas F n (Fin 3)).topology
      (Scene.toSource '' {s : Scene F n (Fin 3) | NoMixed s})
      (validSet F n (Fin 3)) := by
  let U := fun l : {l : Fin 3 → Fin n // Mixed l} =>
    {z | ∀ s : Scene F n (Fin 3), s.toSource = z → mixedData s l.val ∉ variety s.camera}
  have h := GenericOn.iInter (U := U) isIrreducible_validSet
    (fun l => generic_one l.val l.property)
  apply h.mono
  rintro z ⟨⟨s,hs⟩,hz⟩
  exact ⟨s,fun l hl => Set.mem_iInter.mp hz ⟨l,hl⟩ s hs,hs⟩

theorem exists_open_noMixed [Infinite F] :
    ∃ U : Set (Source F n (Fin 3)), IsOpen[(sourceAtlas F n (Fin 3)).topology] U ∧
      U.Nonempty ∧ U ⊆ validSet F n (Fin 3) ∧
      ∀ s : Scene F n (Fin 3), s.toSource ∈ U → NoMixed s := by
  let := (sourceAtlas F n (Fin 3)).topology
  obtain ⟨O,ho,hn,h⟩ := generic_mixed_outside_X (F := F) (n := n)
  refine ⟨_, isOpen_validSet.inter ho, hn, Set.inter_subset_left, ?_⟩
  intro s hs
  obtain ⟨t,ht,e⟩ := h hs
  exact Scene.toSource_injective e ▸ (show NoMixed t from ht)

end Unlabeled.Transfer
