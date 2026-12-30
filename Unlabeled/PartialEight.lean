module

public import Unlabeled.JetInput
public import Unlabeled.IncidenceDiff
public import Unlabeled.Separating
public import Unlabeled.RelativeFiber
public import Unlabeled.Two

/-! # Removing the last observation of eight lines in four views -/
@[expose] public noncomputable section
namespace Unlabeled.PartialEight
open Matrix Modular JetInput

abbrev Row := IncRow (Fin 4) (Fin 8)
abbrev Col := NormIndex (Fin 4) 3

def keep (i : Fin 62) : Row := (rowEquiv 4 8).symm (i.castLE (by decide))

theorem keep_injective : Function.Injective keep := by
  intro i j e
  exact Fin.ext (congrArg (@Fin.val 64) ((rowEquiv 4 8).symm.injective e))

theorem keep_range (j : Fin 4) (i : Fin 8) (s : Fin 2) :
    (j,i,s) ∈ Set.range keep ↔ ¬(j = 3 ∧ i = 7) := by
  have hv := rowEquiv_val j i s
  constructor
  · rintro ⟨k,hk⟩
    have he := congrArg Fin.val ((rowEquiv 4 8).symm_apply_eq.mp hk)
    simp only [Fin.val_castLE] at he
    omega
  · intro hn
    exact ⟨⟨(rowEquiv 4 8 (j,i,s)).val,by omega⟩,(rowEquiv 4 8).symm_apply_apply _⟩

theorem deleted_rows (s : Fin 2) : (rowEquiv 4 8 (3,7,s)).val = 62 + s.val := by
  rw [rowEquiv_val]; rfl

def partialJ : Matrix (Fin 62) (Fin 61) ℤ := J8.submatrix (Fin.castLE (by decide)) id

theorem partial_rank_mod : (partialJ.map (Int.cast : ℤ → ZMod certPrime)).rank = 61 := by
  exact (rank_le_card_width _).antisymm
    (card_le_rank_of_minor _ (Fin.castLE (by decide)) id J8Minor_ne)

theorem partial_rank (K : Type*) [Field K] [CharZero K] :
    (partialJ.map (Int.cast : ℤ → K)).rank = 61 :=
  rank_eq_card_cols_of_zmod certPrime K partialJ (Fin.castLE (by decide)) id rfl J8Minor_ne

section Blocks
variable {K : Type*} [Field K]
variable (r : Fin 4 → Fin 8 → Fin 3) (C : Fin 4 → Matrix (Fin 3) (Fin 4) K)
  (x : Fin 8 → Fin 2 → Fin 4 → K)

theorem delete_mul {α : Type*} (D : Matrix Row α K) :
    (imageMatrix r C x * D).submatrix keep id =
      (imageMatrix r C x).submatrix keep keep * D.submatrix keep id := by
  ext a b
  rw [submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  let f (k : Row) := imageMatrix r C x (keep a) k * D k b
  change ∑ k, f k = ∑ i, f (keep i)
  rw [← Finset.sum_image keep_injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  rintro ⟨j,i,s⟩ _ hn
  have hmiss : (j,i,s) ∉ Set.range keep := by simpa using hn
  have ha : keep a ∈ Set.range keep := ⟨a,rfl⟩
  unfold f
  generalize keep a = p at ha ⊢
  obtain ⟨j',i',s'⟩ := p
  rw [keep_range] at ha hmiss
  by_cases hj : j' = j
  · have hi : i' ≠ i := by rintro rfl; subst j; exact hmiss ha
    simp [imageMatrix,imageBlock_apply,hi]
  simp [imageMatrix,hj]

private def obs (i : Fin 31) : Fin 4 × Fin 8 :=
  (finProdFinEquiv (m := 4) (n := 8)).symm (i.castLE (by decide))

private def order : Fin 2 × Fin 31 ≃ Fin 62 :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

private theorem index_eq : ∀ i : Fin 31, ∀ s : Fin 2,
    keep (order (s,i)) = ((obs i).1,(obs i).2,s) := by decide +kernel

theorem delete_unit (h : ∀ j i, lineVec (C j) (x i) (r j i) ≠ 0) :
    IsUnit ((imageMatrix r C x).submatrix keep keep).det := by
  let B (i : Fin 31) := Matrix.of fun s t : Fin 2 =>
    (C (obs i).1 *ᵥ x (obs i).2 s) ((r (obs i).1 (obs i).2).succAbove t)
  have e : ((imageMatrix r C x).submatrix keep keep).submatrix order order =
      blockDiagonal B := by
    ext ⟨s,i⟩ ⟨t,j⟩
    rw [submatrix_apply,submatrix_apply,index_eq,index_eq,blockDiagonal_apply]
    by_cases hij : i = j
    · subst j; simp [imageMatrix,imageBlock_apply,B]
    have hn : obs i ≠ obs j := fun he => hij (Fin.ext
      (congrArg (@Fin.val 32) ((finProdFinEquiv (m := 4) (n := 8)).symm.injective he)))
    by_cases h1 : (obs i).1 = (obs j).1
    · have h2 : (obs i).2 ≠ (obs j).2 := fun hh => hn (Prod.ext h1 hh)
      simp [imageMatrix,imageBlock_apply,h1,h2,hij]
    simp [imageMatrix,h1,hij]
  rw [← det_submatrix_equiv_self order,e,det_blockDiagonal,isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  unfold B
  rw [det_imageBlock_line]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h _ _)

end Blocks

def point : Col → ℤ :=
  Sum.elim (fun p => cameras (p.1.castLE (by decide)) p.2)
    (fun i => world ((normVarEquiv 3 i).castLE (by decide)))

def cam {R : Type*} [CommRing R] (u : Col → R) (j : Fin 4) :=
  normCamera fun g => u (.inl (j,g))

def lines {R : Type*} [CommRing R] (u : Col → R) :=
  normLines (t := 3) fun k => u (.inr k)

def jac {R : Type*} [CommRing R] (u : Col → R) :=
  incidence (fun j i => lineVec (cam u j) (lines u i)) (cam u) (lines u)
    (fun _ => normCameraDir) normWorldDir

theorem map_jac {R : Type*} [CommRing R] (f : ℤ →+* R) :
    partialJ.map f = (jac (f ∘ point)).submatrix keep (normColEquiv 4 3).symm := by
  have h : partialJ = (jac point).submatrix keep (normColEquiv 4 3).symm := rfl
  rw [h,← Matrix.submatrix_map]
  unfold jac
  rw [map_incidence_lineVec]
  simp only [Function.comp_def,cam,lines,map_normCamera,
    map_normCameraDir,map_normLines,map_normWorldDir]
  rfl

theorem nonzero : ∀ j i, lineVec (cam point j) (lines point i) 2 ≠ 0 := by
  decide +kernel

section Differential
variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

def input : Col → K := Int.castRingHom K ∘ point
def pivot : Fin 4 → Fin 8 → Fin 3 := fun _ _ => 2
def weight (j : Fin 4) (i : Fin 8) := rawImage (normLift (input K)) j i 2

omit [CompleteSpace K] in
theorem in_chart (j i) : weight K j i ≠ 0 := by
  have hh : Int.castRingHom K (lineVec (cam point j) (lines point i) 2) ≠ 0 := by
    simpa using (nonzero j i)
  rw [map_lineVec] at hh
  simp only [cam,lines,map_normCamera,map_normLines] at hh
  exact hh

def differential : Matrix (Fin 62) (Fin 61) K :=
  (derivMatrix (fderiv K (imaging pivot (weight K) ∘ normLift) (input K))).submatrix
    keep (normColEquiv 4 3).symm

def changeRows := (imageMatrix pivot (cam (input K)) (lines (input K))).submatrix keep keep

omit [CompleteSpace K] in
theorem changeRows_unit : IsUnit (changeRows K).det :=
  delete_unit _ _ _ (in_chart K)

theorem differential_equation :
    -(changeRows K) * differential K = partialJ.map (Int.cast : ℤ → K) := by
  have hh : ∀ j i, rawImage (normLift (input K)) j i (pivot j i) ≠ 0 := in_chart K
  have he := normImaging_matrix pivot (weight K) (input K) hh
  have hr : chartRep pivot (weight K) (normLift (input K)) =
      rawImage (normLift (input K)) := by
    funext j i
    unfold chartRep
    rw [show weight K j i = rawImage (normLift (input K)) j i (pivot j i) from rfl,
      div_self (hh j i),one_smul]
  rw [hr] at he
  let D := derivMatrix (fderiv K (imaging pivot (weight K) ∘ normLift) (input K))
  change imageMatrix pivot (cam (input K)) (lines (input K)) * D = -jac (input K) at he
  have h := delete_mul pivot (cam (input K)) (lines (input K))
    (D.submatrix id (normColEquiv 4 3).symm)
  have hs : (imageMatrix pivot (cam (input K)) (lines (input K)) * D).submatrix
      keep (normColEquiv 4 3).symm = changeRows K * differential K := h
  rw [he] at hs
  rw [Matrix.neg_mul,← hs]
  refine Eq.trans ?_ (map_jac (Int.castRingHom K)).symm
  ext i j
  simp [input]

theorem differential_rank : (differential K).rank = 61 := by
  have h := Matrix.rank_mul_le_right (-(changeRows K)) (differential K)
  rw [differential_equation,partial_rank] at h
  exact le_antisymm (rank_le_card_width _) h

def partialImaging (u : Col → K) (i : Fin 62) :=
  imaging pivot (weight K) (normLift u) (keep i)

theorem full_diff :
    DifferentiableAt K (imaging pivot (weight K) ∘ normLift) (input K) :=
  (imaging_diff pivot (weight K) _ (in_chart K)).comp _ (normLift_deriv _).differentiableAt

theorem partial_diff : DifferentiableAt K (partialImaging K) (input K) :=
  differentiableAt_pi.mpr fun i => differentiableAt_pi.mp (full_diff K) (keep i)

theorem partial_matrix :
    (derivMatrix (fderiv K (partialImaging K) (input K))).submatrix
      id (normColEquiv 4 3).symm = differential K := by
  ext i j
  have h := (fderiv_apply (partial_diff K) i).symm.trans (fderiv_apply (full_diff K) (keep i))
  exact congrArg (fun g : (Col → K) →L[K] K =>
    g (Pi.single ((normColEquiv 4 3).symm j) 1)) h

theorem partialImaging_rank :
    (derivMatrix (fderiv K (partialImaging K) (input K))).rank = 61 := by
  apply le_antisymm
  · simpa only [Fintype.card_congr (normColEquiv 4 3), Fintype.card_fin] using
      (derivMatrix (fderiv K (partialImaging K) (input K))).rank_le_card_width
  · rw [← differential_rank K, ← partial_matrix]
    exact Matrix.rank_submatrix_le _ _ _

end Differential

/-- Numerical step of B.1 after deleting the most frequently missing line. -/
theorem reinsert_bound (a base gain : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4)
    (hb : (if a = 1 then 57 else 61 - 2 * (4 - a)) ≤ base)
    (hg : 2 * min 2 (4 - a) ≤ gain) : 61 ≤ base + gain := by
  split at hb <;> omega

end Unlabeled.PartialEight

namespace Unlabeled.PartialEight
open Separating Zariski MvPolynomial Module Topology Jets Tests

set_option maxHeartbeats 4000000 in
private theorem integer_valid :
    (∀ j, ((cam point j).submatrix id Fin.castSucc).det ≠ 0) ∧
    (∀ j i k, i ≠ k →
      lineVec (cam point j) (lines point i) 0 * lineVec (cam point j) (lines point k) 2 ≠
      lineVec (cam point j) (lines point k) 0 * lineVec (cam point j) (lines point i) 2) := by
  decide +kernel

theorem input_valid : input ℂ ∈ validNormSet 4 3 := by
  let f := Int.castRingHom ℂ
  refine ⟨fun j => ?_, in_chart ℂ, fun j i k h => ?_⟩
  · have h : f ((cam point j).submatrix id Fin.castSucc).det ≠ 0 := by
      simpa [f] using integer_valid.1 j
    rw [RingHom.map_det] at h
    change (((cam point j).map f).submatrix id Fin.castSucc).det ≠ 0 at h
    simp only [cam, map_normCamera] at h
    exact h
  · have hn := (Int.cast_injective (α := ℂ)).ne (integer_valid.2 j i k h)
    change f _ ≠ f _ at hn
    simp only [map_mul, map_lineVec, cam, lines, map_normCamera, map_normLines] at hn
    exact hn

abbrev dataSet (n : ℕ) :=
  (imageAtlas ℂ n (Fin 4)).chart (fun _ _ => 2) ⁻¹' orderedImage ℂ n (Fin 4)

def readRows {ι κ : Type} (p : κ → ι) (x : ι → ℂ) : κ → ℂ := fun i => x (p i)

theorem read_le {ι κ : Type} [Finite ι] [Finite κ] (p : κ → ι) (S : Set (ι → ℂ)) :
    zdim (readRows p '' S) ≤ zdim S := by
  have e : readRows p = polyMap (fun i => X (p i)) := by
    funext x i
    simp [polyMap, readRows]
  rw [e]
  exact zdim_image_polyMap_le _ _

theorem partial_lower : 61 ≤ zdim (readRows keep '' dataSet 8) := by
  let w : Row → ℂ := fun r => weight ℂ r.1 r.2.1
  let f : (Col → ℂ) → Row → ℂ := fun x => imaging pivot (weight ℂ) (normLift x)
  let N := fun r => C (w r) * normImgNum ℂ 4 3 r
  have he : Set.EqOn f (ratMap N (normImgDen ℂ 4 3)) (validNormSet 4 3) := by
    intro x _
    funext r
    have e := congrFun (imaging_normLift_eq_ratMap x) r
    simp only [ratMap, N, map_mul, eval_C, mul_div_assoc]
    unfold ratMap at e
    rw [← e]
    simp [f, imaging, chartRep, w, pivot, r2, div_eq_mul_inv, mul_assoc]
  have h := finrank_fderiv_proj_le_zdim_proj_of_eqOn
    ((isOpen_euclidean_validNormSet 4 3).mem_nhds input_valid)
    ((inChart_r2_iff_normImgDen (input ℂ)).1 (in_chart ℂ)) he keep
  let D := fderiv ℂ (partialImaging ℂ) (input ℂ)
  have hD : (derivMatrix D).mulVecLin = D.toLinearMap :=
    LinearMap.ext (derivMatrix_mulVec D)
  have hr := partialImaging_rank ℂ
  change (derivMatrix D).rank = 61 at hr
  rw [Matrix.rank,hD] at hr
  rw [← hr]
  apply h.trans
  rw [zdim_zClosure]
  refine (zdim_mono ?_).trans (zdim_image_polyMap_le
    (fun i => C (w (keep i)) * X i) (readRows keep '' dataSet 8))
  rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
  refine ⟨_, ⟨_, validNormSet_maps_to_orderedImage 4 3 ⟨x,hx,rfl⟩,rfl⟩, ?_⟩
  funext i
  simp only [polyMap, map_mul, eval_C, eval_X, readRows, he hx, ratMap, N, mul_div_assoc]


abbrev V (n : ℕ) := ImageVar n (Fin 4)
def lastDrop (j : Fin 4) (i : Fin 8) (k : Fin 62) : Row :=
  (Equiv.swap 3 j (keep k).1, Equiv.swap 7 i (keep k).2.1, (keep k).2.2)

theorem data_dim : zdim (dataSet 8) = 61 := by
  rw [← zdim_zClosure, dataSet, Atlas.zClosure_preimage_chart]
  exact zdim_orderedVariety_eight_four

theorem single_delete (j : Fin 4) (i : Fin 8) :
    zdim (readRows (lastDrop j i) '' dataSet 8) = 61 := by
  refine le_antisymm ((read_le _ _).trans_eq data_dim) (partial_lower.trans (zdim_mono ?_))
  rintro _ ⟨x, ⟨s,hs⟩,rfl⟩
  let a := Equiv.swap 3 j
  let b := Equiv.swap 7 i
  let y : Row → ℂ := fun r => x (a r.1,b r.2.1,r.2.2)
  let t := s.rename b
  let u : Scene ℂ 8 (Fin 4) := ⟨t.world, t.camera ∘ a, fun k => t.valid (a k)⟩
  refine ⟨y, ⟨u, ?_⟩, ?_⟩
  · funext k l
    exact congrFun (congrFun hs (a k)) (b l)
  · funext k
    simp [readRows, y, a, b, lastDrop]

private theorem data_nonempty : (dataSet 8).Nonempty :=
  ⟨_, validNormSet_maps_to_orderedImage 4 3 ⟨_,input_valid,rfl⟩⟩

abbrev Good (x : Row → ℂ) : Prop :=
  ∃ s : Scene ℂ 8 (Fin 4),
    s.ordered = (imageAtlas ℂ 8 (Fin 4)).chart (fun _ _ => 2) x ∧
      (s.camera 1).center ≠ (s.camera 2).center

theorem good_base (i : Fin 8) :
    zdim (readRows (lastDrop 3 i) '' {x | Good x}) = 61 := by
  let A := imageAtlas ℂ 8 (Fin 4)
  let q : Fin 4 → Fin 8 → Fin 3 := fun _ _ => 2
  let B := A.chart q ⁻¹' orderedVariety ℂ 8 (Fin 4)
  have hB : zClosure (dataSet 8) = B := A.zClosure_preimage_chart q _
  have hn : B.Nonempty := data_nonempty.mono (Set.preimage_mono subset_orderedVariety)
  have hir : IsIrred B := A.isIrred_preimage_chart q isIrreducible_orderedVariety hn
  have hgen := A.genericIn_preimage_chart q isIrreducible_orderedVariety hn
    (genericOn_distinct_centers_all_pairs (by decide : 5 ≤ 8))
  have sub : {x | Good x} ⊆ dataSet 8 := fun _ ⟨s,h,_⟩ => ⟨s,h⟩
  have eq : zClosure {x | Good x} = zClosure (dataSet 8) := by
    refine Set.Subset.antisymm (zClosure_mono sub) ?_
    change GenericIn _ B at hgen
    rw [← hB] at hgen hir
    have hg := hgen.of_zClosure
    rw [← hg.zClosure_inter (isIrred_zClosure.mp hir)]
    apply zClosure_mono
    rintro x ⟨h, s, hs⟩
    refine ⟨s,hs,fun e => h 1 2 (by decide) 1 ?_⟩
    rw [← hs]
    exact homographyRelated_of_center_eq (s.valid 1) (s.valid 2) e
  rw [← zdim_zClosure, ← single_delete 3 i, ← zdim_zClosure (readRows _ '' dataSet 8)]
  exact congrArg zdim ((pullsBackZeros_comp (lastDrop 3 i) (dataSet 8)).zClosure_image_eq
    sub (zClosure_eq_iff.mp eq))

private theorem lift_open {n : ℕ} {c d : Camera ℂ} (h : c.center ≠ d.center) :
    GenericIn ((imageAtlas ℂ n (Fin 2)).chart (fun _ _ => 2) ⁻¹' twoViewLiftable c d)
      Set.univ := by
  let A := imageAtlas ℂ n (Fin 2)
  let := A.topology
  let q : Fin 2 → Fin n → Fin 3 := fun _ _ => 2
  have ho := isOpen_twoViewLiftable (n := n) c d
  obtain ⟨_, -, ⟨x,rfl⟩, hx⟩ := (isIrreducible_orderedData (F := ℂ) n (Fin 2)).isPreirreducible
    _ _ (A.isOpen_range_chart q) ho ⟨_,trivial,0,rfl⟩
      ⟨_,trivial,(twoViewLiftable_nonempty h).some_mem⟩
  exact genericOn_zariski_iff.mp (GenericOn.of_isOpen ((A.isOpen_iff.mp ho) q) ⟨x,trivial,hx⟩)

private theorem data9_nonempty : (dataSet 9).Nonempty := by
  obtain ⟨x,hx,_⟩ := (lift_open (n := 9) (stdCam1_center_ne_stdCam2 (F := ℂ))).nonempty
  obtain ⟨s,hs⟩ := twoViewLiftable_subset_orderedImage _ _ hx
  exact ⟨fun r => x (0,r.2), ⟨s.world,fun _ => s.camera 0,fun _ => s.valid 0⟩,
    funext fun _ => congrFun hs 0⟩

abbrev affineLine (y : Fin 2 → ℂ) := projChart (LinearEquiv.refl ℂ (Fin 3 → ℂ)) 2 y

/-- A partially visible configuration suffices for membership in the projected
closure. Only the retained rows need nonzero denominators at this configuration. -/
theorem partial_realization {κ : Type} [Finite κ] (p : κ → V 9)
    (w : World ℂ 9) (d : Fin 4 → Camera ℂ) (z : κ → ℂ)
    (h : ∀ k, ∃ (v : Visible (d (p k).1) (w (p k).2.1)) (y : Fin 2 → ℂ),
      imageLine _ _ v = affineLine y ∧ z k = y (p k).2.2) :
    z ∈ zClosure (readRows p '' dataSet 9) := by
  let A := sourceAtlas ℂ 9 (Fin 4)
  let := A.topology
  let B := imageAtlas ℂ 9 (Fin 4)
  let q : Fin 4 → Fin 9 → Fin 3 := fun _ _ => 2
  let U := Scene.toSource '' (Scene.ordered ⁻¹' Set.range (B.chart q))
  have ho := isOpen_ordered_preimage (B.isOpen_range_chart q)
  obtain ⟨y,s,hs⟩ := data9_nonempty
  have hd := dense_of_isOpen_source ho ⟨_,s, ⟨y,hs.symm⟩,rfl⟩
  obtain ⟨c,x,hx⟩ := A.cover (w,fun j => (d j).point)
  let den : κ → MvPolynomial (SourceVar 9 (Fin 4)) ℂ :=
    fun k => chartImage c X (p k).1 (p k).2.1 2
  let num : κ → MvPolynomial (SourceVar 9 (Fin 4)) ℂ :=
    fun k => chartImage c X (p k).1 (p k).2.1 ((2 : Fin 3).succAbove (p k).2.2)
  have ev (t : SourceVar 9 (Fin 4) → ℂ) (j i a) :
      eval t (chartImage c X j i a) = chartImage c t j i a :=
    congrFun (eval_chartImage c t j i) a
  have ex (k) : eval x (den k) ≠ 0 ∧ z k * eval x (den k) = eval x (num k) := by
    obtain ⟨v,b,hb,hz⟩ := h k
    let j := (p k).1
    let i := (p k).2.1
    have ep : (d j).point = Projectivization.mk ℂ (chartMat c x j) (chartMat_ne_zero c x j) :=
      congrFun (congrArg Prod.snd hx.symm) j
    have hr : (chartMat c x j).rank = 3 := by
      have e := (d j).rank_eq
      rwa [ep] at e
    have ec : d j = Camera.mk' (chartMat c x j) hr := Camera.ext ep
    have ew : w i = lineChart (c.1 i) (fun a => x (.inl (i,a))) :=
      congrFun (congrArg Prod.fst hx.symm) i
    change imageLine (d j) (w i) v = _ at hb
    rw [hz]
    change Visible (d j) (w i) at v
    revert v
    rw [ec,ew]
    intro v hb
    rw [imageLine_mk hr (lineChart_isBasis _ _) v] at hb
    have e := (mk_eq_projChart_iff (LinearEquiv.refl ℂ (Fin 3 → ℂ)) _ 2 b).mp hb
    unfold den num
    rw [ev,ev]
    exact ⟨e.1,e.2 _⟩
  let S := {t | ∀ k, eval t (den k) ≠ 0}
  let T := A.chart c ⁻¹' U
  have ht : zClosure T = Set.univ := by
    unfold T
    rw [Atlas.zClosure_preimage_chart, hd.closure_eq, Set.preimage_univ]
  have sub : T ⊆ S ∧ ratMap num den '' T ⊆ readRows p '' dataSet 9 := by
    have key (t) (ht : t ∈ T) : t ∈ S ∧ ratMap num den t ∈ readRows p '' dataSet 9 := by
      obtain ⟨s,⟨y,hy⟩,hs⟩ := ht
      have e := (ordered_eq_chart_iff hs q y).mp hy.symm
      refine ⟨fun k => ?_,y,⟨s,hy.symm⟩,?_⟩
      · unfold den
        rw [ev]
        exact (e _ _).1
      · funext k
        unfold readRows ratMap num den
        rw [ev,ev]
        exact (eq_div_iff (e _ _).1).mpr ((e _ _).2 _)
    exact ⟨fun t h => (key t h).1, Set.image_subset_iff.mpr fun t h => (key t h).2⟩
  have eq : zClosure T = zClosure S := subset_antisymm (zClosure_mono sub.1)
    (by rw [ht]; exact Set.subset_univ _)
  apply zClosure_mono sub.2
  rw [(pullsBackZeros_ratMap (num := num) (den := den) (S := S) (fun _ h => h)).zClosure_image_eq
    sub.1 (zClosure_eq_iff.mp eq)]
  exact subset_zClosure _ ⟨x,fun k => (ex k).1,
    funext fun k => ((eq_div_iff (ex k).1).mpr (ex k).2).symm⟩


abbrev PairRows := ImageVar 1 (Fin 2)
abbrev AugRows := Fin 62 ⊕ PairRows

def aug (l : Fin 9) (i : Fin 8) : AugRows → V 9
  | .inl k => let r := lastDrop 3 i k
              (r.1,l.succAbove r.2.1,r.2.2)
  | .inr r => (if r.1 = 0 then 1 else 2,l,r.2.2)

private theorem reinsert (l : Fin 9) (i : Fin 8) {x : Row → ℂ} (hx : Good x) :
    ∃ T : Set (PairRows → ℂ), zdim T = 4 ∧
      ∀ y ∈ T, Sum.elim (readRows (lastDrop 3 i) x) y ∈
        zClosure (readRows (aug l i) '' dataSet 9) := by
  obtain ⟨s,hs,hd⟩ := hx
  let T := (imageAtlas ℂ 1 (Fin 2)).chart (fun _ _ => 2) ⁻¹'
    twoViewLiftable (s.camera 1) (s.camera 2)
  have ht : GenericIn T Set.univ := lift_open hd
  refine ⟨T, ?_, fun y hy => ?_⟩
  · have hh := ht.zdim_inter isIrred_univ
    rw [Set.inter_univ,zdim_univ,Nat.card_eq_fintype_card] at hh
    exact hh.trans (by decide)
  · obtain ⟨L, ⟨v₁,v₂,h₁,h₂⟩, -⟩ :=
      existsUnique_line_of_distinct_centers (hy.2.2.1 0) (hy.2.2.2 0)
    let w : World ℂ 9 := Fin.insertNth l L s.world
    apply partial_realization _ w s.camera
    rintro (k|⟨j,u,b⟩)
    · let r := lastDrop 3 i k
      change ∃ (v : Visible (s.camera r.1) (w (l.succAbove r.2.1))) (z : Fin 2 → ℂ),
        imageLine _ _ v = affineLine z ∧ x r = z r.2.2
      simp only [w, Fin.insertNth_apply_succAbove]
      exact ⟨(s.valid _).visible _,fun b => x (r.1,r.2.1,b),congrFun (congrFun hs _) _,rfl⟩
    · fin_cases u
      fin_cases j
      · simp only [aug, w, Fin.insertNth_apply_same, Sum.elim_inr]
        exact ⟨v₁,fun a => y (0,0,a),h₁,rfl⟩
      · simp only [aug, w,
          Fin.insertNth_apply_same, Sum.elim_inr]
        exact ⟨v₂,fun a => y (1,0,a),h₂,rfl⟩

private theorem read_rat {ι κ : Type} (p : κ → ι) :
    readRows p = ratMap (fun i => X (p i)) (fun _ => 1) := by
  funext x i
  simp [readRows,ratMap]

theorem augmented_lower (l : Fin 9) (i : Fin 8) :
    65 ≤ zdim (readRows (aug l i) '' dataSet 9) := by
  let B := readRows (lastDrop 3 i) '' {x | Good x}
  let W := zClosure (readRows (aug l i) '' dataSet 9)
  let p : Fin 62 → AugRows := Sum.inl
  let q : PairRows → AugRows := Sum.inr
  let S := W ∩ readRows p ⁻¹' B
  have hb : zdim B = 61 := good_base i
  have hn : B.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,zdim_empty] at hb
    contradiction
  have lift (b) (h : b ∈ B) :
      ∃ T : Set (PairRows → ℂ), zdim T = 4 ∧ ∀ y ∈ T, Sum.elim b y ∈ S := by
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨T,ht,hm⟩ := reinsert l i hx
    exact ⟨T,ht,fun y hy => ⟨hm y hy,x,hx,rfl⟩⟩
  have eq : readRows p '' S = B := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => h.2) ?_
    intro b h
    obtain ⟨T,ht,hm⟩ := lift b h
    have ne : T.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he,zdim_empty] at ht
      contradiction
    exact ⟨_,hm _ ne.some_mem,rfl⟩
  have hl : zdim (readRows p '' S) + 4 ≤ zdim S := by
    have ns := Set.image_nonempty.mp (eq.symm ▸ hn : (readRows p '' S).Nonempty)
    rw [read_rat]
    apply zdim_image_add_le_of_fiber_ge ns (by simp)
    rw [← read_rat,eq]
    intro b h
    obtain ⟨T,ht,hm⟩ := lift b h
    refine ht.ge.trans ((zdim_mono ?_).trans (read_le q _))
    exact fun y hy => ⟨Sum.elim b y,⟨hm y hy,rfl⟩,rfl⟩
  rw [eq,hb] at hl
  rw [← zdim_zClosure]
  exact hl.trans (zdim_mono Set.inter_subset_left)

/-- Coordinates retained when view j omits label miss j. -/
def retained (miss : Fin 4 → Fin 9) (r : Row) : V 9 :=
  (r.1, (miss r.1).succAbove r.2.1, r.2.2)

/-- Put back just the missing entries of the two middle views. -/
def padded (miss : Fin 4 → Fin 9) : Row ⊕ PairRows → V 9
  | .inl k => retained miss k
  | .inr r => let j : Fin 4 := if r.1 = 0 then 1 else 2
              (j, miss j, r.2.2)

private theorem padded_range (miss : Fin 4 → Fin 9) (j : Fin 4) (i : Fin 9) (b : Fin 2)
    (h : i = miss j → j = 1 ∨ j = 2) :
    ∃ r, padded miss r = (j,i,b) := by
  by_cases e : i = miss j
  · rcases h e with rfl|rfl
    · exact ⟨.inr (0,0,b),by rw [e]; rfl⟩
    · exact ⟨.inr (1,0,b),by rw [e]; rfl⟩
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq e
  exact ⟨.inl (j,k,b),by rw [← hk]; rfl⟩

private theorem aug_factor (miss : Fin 4 → Fin 9) :
    ∃ (i : Fin 8) (f : AugRows → Row ⊕ PairRows),
      ∀ k, padded miss (f k) = aug (miss 0) i k := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 8, miss 3 ≠ miss 0 → (miss 0).succAbove i = miss 3 := by
    by_cases e : miss 3 = miss 0
    · exact ⟨0,fun h => (h e).elim⟩
    · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq e
      exact ⟨i,fun _ => hi⟩
  refine ⟨i,?_⟩
  suffices h : ∀ k, ∃ r, padded miss r = aug (miss 0) i k from Classical.axiomOfChoice h
  intro k
  rcases k with k|⟨j,u,b⟩
  · simp only [aug,lastDrop,Equiv.swap_self,Equiv.refl_apply]
    apply padded_range
    intro e
    have ne := (miss 0).succAbove_ne (Equiv.swap 7 i (keep k).2.1)
    have h0 : (keep k).1 ≠ 0 := fun h => ne (e.trans (congrArg miss h))
    have h3 : (keep k).1 ≠ 3 := by
      intro h
      have he := e.trans (congrArg miss h)
      have hk := Fin.succAbove_right_injective (he.trans (hi (fun a => ne (he.trans a))).symm)
      have h7 := (Equiv.swap 7 i).injective (hk.trans (Equiv.swap_apply_left 7 i).symm)
      exact (keep_range _ _ _).mp ⟨k,rfl⟩ ⟨h,h7⟩
    omega
  · apply padded_range
    intro _
    split <;> simp

private theorem padded_dim (miss : Fin 4 → Fin 9) :
    zdim (readRows (padded miss) '' dataSet 9) ≤
      zdim (readRows (retained miss) '' dataSet 9) + 4 := by
  let S := readRows (padded miss) '' dataSet 9
  have hc : IsPolyConstructible (dataSet 9) := by
    let := (sourceAtlas ℂ 9 (Fin 4)).topology
    unfold dataSet
    rw [← orderedImageOn_univ]
    exact isPolyConstructible_chart_orderedImageOn isOpen_univ _
  have hs : IsPolyConstructible S := hc.image_comp (padded miss)
  let p : Row → Row ⊕ PairRows := Sum.inl
  have ep : readRows p '' S = readRows (retained miss) '' dataSet 9 := by
    unfold S
    rw [Set.image_image]
    rfl
  rw [← ep,read_rat p]
  apply zdim_le_image_add_of_fiber_le hs (by simp)
  rw [← read_rat]
  intro z _
  let P : Row ⊕ PairRows → MvPolynomial PairRows ℂ := Sum.elim (fun r => C (z r)) X
  have hsub : {x ∈ S | readRows p x = z} ⊆ polyMap P '' Set.univ := by
    rintro x ⟨_,hx⟩
    refine ⟨fun b => x (.inr b),trivial,?_⟩
    funext r
    cases r with
    | inl r =>
      simp only [polyMap,P,Sum.elim_inl,eval_C]
      exact (congrFun hx r).symm
    | inr r => simp [polyMap,P]
  refine (zdim_mono hsub).trans ((zdim_image_polyMap_le _ _).trans ?_)
  rw [zdim_univ,Nat.card_eq_fintype_card]
  decide

/-- Appendix B.1, including repeated omissions. The label omitted in view 0
can always play the role of the ninth line. Omit the appropriate eighth-line
entry in view 3 (any one if the ninth label is also missing there). -/
theorem four_view_lower (miss : Fin 4 → Fin 9) :
    61 ≤ zdim (readRows (retained miss) '' dataSet 9) := by
  obtain ⟨i,f,hf⟩ := aug_factor miss
  have sub : readRows (aug (miss 0) i) '' dataSet 9 ⊆
      readRows f '' (readRows (padded miss) '' dataSet 9) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,funext fun k => congrArg x (hf k)⟩
  have h := (augmented_lower (miss 0) i).trans
    ((zdim_mono sub).trans ((read_le f _).trans (padded_dim miss)))
  omega

theorem four_view_closure_lower (miss : Fin 4 → Fin 9) :
    61 ≤ zdim (zClosure (readRows (retained miss) '' dataSet 9)) := by
  rw [zdim_zClosure]
  exact four_view_lower miss

/-- Restricting the generating scene to any prescribed nonempty source open
does not change the projected closure. -/
theorem four_view_lower_on (miss : Fin 4 → Fin 9)
    {U : Set (Source ℂ 9 (Fin 4))}
    (ho : IsOpen[(sourceAtlas ℂ 9 (Fin 4)).topology] U) (hne : U.Nonempty) :
    61 ≤ zdim (zClosure (readRows (retained miss) ''
      ((imageAtlas ℂ 9 (Fin 4)).chart (fun _ _ => 2) ⁻¹' orderedImageOn U))) := by
  let A := imageAtlas ℂ 9 (Fin 4)
  let q : Fin 4 → Fin 9 → Fin 3 := fun _ _ => 2
  let T := A.chart q ⁻¹' orderedImageOn U
  have sub : T ⊆ dataSet 9 := Set.preimage_mono (orderedImageOn_subset U)
  have eq : zClosure T = zClosure (dataSet 9) := by
    unfold T dataSet
    rw [Atlas.zClosure_preimage_chart, Atlas.zClosure_preimage_chart,
      closure_orderedImageOn ho hne]
    rfl
  have hp : zClosure (readRows (retained miss) '' T) =
      zClosure (readRows (retained miss) '' dataSet 9) :=
    (pullsBackZeros_comp (retained miss) (dataSet 9)).zClosure_image_eq sub
      (zClosure_eq_iff.mp eq)
  exact (four_view_closure_lower miss).trans_eq (congrArg zdim hp.symm)

end Unlabeled.PartialEight
