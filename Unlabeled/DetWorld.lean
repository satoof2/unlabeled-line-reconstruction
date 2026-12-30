module

public import Unlabeled.DetExceptional
public import Unlabeled.DetHypersurface
public import Unlabeled.DetKernel

/-! # The determinant of a six-line world (Proposition 5)

All bases are arbitrary. We work with the polynomial on all eighteen coordinates,
using normalized representatives only on the affine charts.
-/
@[expose] public noncomputable section
namespace Unlabeled.Det
open Zariski MvPolynomial SixPerm DetHypersurface
open scoped Classical LinearAlgebra.Projectivization

variable {K : Type*} [Field K] {w : World K 6} {x : Frame6 K}

def detPoly (x : Frame6 K) : MvPolynomial Block K :=
  (cameraMatrix (fun i j => X (i,j)) (fun i s k => C (x i s k))).det

theorem eval₂_detPoly {R : Type*} [CommRing R] (f : K →+* R) (h : Block → R) :
    eval₂Hom f h (detPoly x) =
      (cameraMatrix (fun i j => h (i,j)) (fun i s k => f (x i s k))).det := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, cameraMatrix_apply]

theorem eval_detPoly (h : Block → K) :
    eval h (detPoly x) = (cameraMatrix (fun i j => h (i,j)) x).det :=
  eval₂_detPoly (RingHom.id K) h

theorem multi_detPoly (x : Frame6 K) : Multi (detPoly x) := by
  refine ⟨fun _ => 2, fun t h => ?_⟩
  rw [eval_detPoly, eval_detPoly]
  exact Det.scale x (fun i j => h (i,j)) t

theorem detPoly_ne (hs : PairwiseSkew x) : detPoly x ≠ 0 := by
  intro hz
  have h := eval_detPoly (x := x) (fun j => standard j.1 j.2)
  rw [hz, map_zero] at h
  apply matching_ne_zero x 1 _ h.symm
  intro k
  exact hs _ _ (fun e => absurd (congrArg Prod.snd (pairIndex.injective e)) (show (0 : Fin 2) ≠ 1 by decide))

def detZero (x : Frame6 K) : Set (Fin 6 → ImageLine K) :=
  {p | ∃ (h : Reps6 K) (hn : ∀ i, h i ≠ 0),
    (fun i => Projectivization.mk K (h i) (hn i)) = p ∧ (cameraMatrix h x).det = 0}

theorem normal_ne (q : Pivot) (y : ViewCoords K) (i : Fin 6) : normal q y i ≠ 0 := by
  intro e
  have := congrFun e (q i)
  simp [normal] at this

theorem defines_detZero (x : Frame6 K) : Defines (detPoly x) (detZero x) := by
  intro q y
  rw [eval_detPoly]
  constructor
  · exact fun h => ⟨normal q y, normal_ne q y, rfl, h⟩
  rintro ⟨h, hn, he, hz⟩
  have aux (i : Fin 6) : ∃ a : K, a • h i = normal q y i :=
    (Projectivization.mk_eq_mk_iff' K _ _ (normal_ne q y i) (hn i)).mp (congrFun he.symm i)
  choose a ha using aux
  change (cameraMatrix (normal q y) x).det = 0
  rw [show normal q y = fun i j => a i * h i j from (funext ha).symm,
    Det.scale, hz, mul_zero]

theorem image_subset_detZero (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    worldViewImage w ⊆ detZero x := by
  rintro _ ⟨c,hv,rfl⟩
  induction c using Camera.ind with
  | h M hr =>
    refine ⟨fun i => lineVec M (x i), fun i => (visible_mk'_iff hr (hb i)).mp (hv.visible i),
      ?_, incidence x M (Camera.ne_zero_of_rank hr)⟩
    exact funext fun i => (imageLine_mk hr (hb i) (hv.visible i)).symm

variable [IsAlgClosed K]

theorem det_zero_eq_worldVariety (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) : detZero x = worldVariety w := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨q,y,rfl⟩ := (viewAtlas K 6).cover p
    have hy : y ∈ zClosure ((zClosure (invalidKernel w x q))ᶜ ∩ ((viewAtlas K 6).chart q ⁻¹' detZero x)) := patch_dense (multi_detPoly x) (detPoly_ne (hw.skew hb))
      (defines_detZero x) q (hw.invalid_bound hb q) hp
    change y ∈ (viewAtlas K 6).chart q ⁻¹' worldVariety w
    rw [worldVariety, ← Atlas.zClosure_preimage_chart]
    refine zClosure_mono ?_ hy
    rintro z ⟨hn,hz⟩
    have hd := (defines_detZero x q z).mpr hz
    rw [eval_detPoly] at hd
    obtain ⟨M,hm,hi⟩ := (SixPerm.det_eq_zero_iff (normal q z) x).mp hd
    by_cases hv : ∃ hr : M.rank = 3, Valid (Camera.mk' M hr) w
    · obtain ⟨hr,hv⟩ := hv
      exact ⟨_,hv,(kernel_iff hb (normal_ne q z) hv).mp (incides_iff.mp hi)⟩
    · exact False.elim (hn (subset_zClosure _ ⟨M,hm,hi,fun hr h => hv ⟨hr,h⟩⟩))
  · intro p hp
    obtain ⟨q,y,rfl⟩ := (viewAtlas K 6).cover p
    change y ∈ (viewAtlas K 6).chart q ⁻¹' worldVariety w at hp
    rw [worldVariety, ← Atlas.zClosure_preimage_chart] at hp
    change y ∈ (viewAtlas K 6).chart q ⁻¹' detZero x
    rw [patch_zeros (defines_detZero x)]
    apply (mem_zClosure.mp hp) _
    apply mem_vanishingIdeal.mpr
    intro z hz
    have he : z ∈ (viewAtlas K 6).chart q ⁻¹' detZero x := image_subset_detZero hb hz
    rw [patch_zeros (defines_detZero x)] at he
    exact he

theorem defines_worldVariety (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) : Defines (detPoly x) (worldVariety w) :=
  det_zero_eq_worldVariety hw hb ▸ defines_detZero x

theorem world_patch_dim (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (q : Pivot)
    (hne : ((viewAtlas K 6).chart q ⁻¹' worldVariety w).Nonempty) :
    zdim ((viewAtlas K 6).chart q ⁻¹' worldVariety w) = 11 :=
  patch_dim (multi_detPoly x) (detPoly_ne (hw.skew hb)) (defines_worldVariety hw hb) q hne


omit [IsAlgClosed K] in
theorem SixPosition.injective (hw : SixPosition w) : Function.Injective w := by
  obtain ⟨u,hs,ht,hu⟩ := hw
  intro i j e
  by_contra hij
  let z : Frame6 K := fun k => if k = j then unpack u i else unpack u k
  have hb : ∀ k, (w k).IsBasis (z k 0) (z k 1) := by
    intro k
    unfold z
    split
    · subst k
      rw [← e]
      exact hu i
    · exact hu k
  have hw' : SixPosition w := ⟨u,hs,ht,hu⟩
  apply hw'.skew hb i j hij
  unfold edge
  apply Matrix.det_zero_of_row_eq (i := bases (0,0)) (j := bases (1,0))
  · exact bases.injective.ne (by decide)
  funext l
  simp [z,hij]

theorem camera_nonempty (hw : SixPosition w) : (validCameras w).Nonempty :=
  (validCameras_nonempty_iff w).mpr hw.injective

/-- All projective camera points over one ordered image, with validity imposed. -/
def fiber (w : World K 6) (p : Fin 6 → ImageLine K) :=
  Camera.point '' {c | ∃ hv : Valid c w, hv.ordered = p}

private def outputs11 (x : Frame6 K) (r : Fin 12) (i : Fin 6) :
    Fin 3 → MvPolynomial (Fin 11) K :=
  lineVec (matOf (homog (d := 11) r X)) (fun s k => C (x i s k))

omit [IsAlgClosed K] in
private theorem eval_outputs11 (r : Fin 12) (z : Fin 11 → K) (i : Fin 6) (a : Fin 3) :
    eval z (outputs11 x r i a) =
      lineVec (matOf (homog (d := 11) r z)) (x i) a := by
  rw [outputs11, map_lineVec, map_matOf, map_homog]
  simp [Function.comp_def]

/-- Finiteness holds on each target patch meeting the variety. The rational maps
are allowed to have larger domains than the valid cameras. -/
theorem generic_finite_patch (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (q : Pivot)
    (hne : ((viewAtlas K 6).chart q ⁻¹' worldVariety w).Nonempty) :
    GenericIn ((viewAtlas K 6).chart q ⁻¹' {p | (fiber w p).Finite})
      ((viewAtlas K 6).chart q ⁻¹' worldVariety w) := by
  let N (r : Fin 12) (t : Patch) := outputs11 x r t.1 ((q t.1).succAbove t.2)
  let D (r : Fin 12) (t : Patch) := outputs11 x r t.1 (q t.1)
  let S (r : Fin 12) := {z : Fin 11 → K | ∀ t, eval z (D r t) ≠ 0}
  have hi := (viewAtlas K 6).isIrred_preimage_chart q
    (isIrreducible_worldVariety (camera_nonempty hw)) hne
  have hg := genericIn_forall_finite_fiber (σ := fun _ : Fin 12 => Fin 11)
    (S := S) (num := N) (den := D) (fun _ _ hz => hz) hi (fun r => by
      rw [world_patch_dim hw hb q hne]
      simpa using zdim_le_card (S r))
  refine hg.mono ?_
  rintro y ⟨hy,_⟩
  change (fiber w ((viewAtlas K 6).chart q y)).Finite
  refine (Set.finite_iUnion (fun r => (hy r).image ((matAtlas K).chart r))).subset ?_
  rintro _ ⟨c,⟨hv,ho⟩,rfl⟩
  obtain ⟨r,z,hz⟩ := (matAtlas K).cover c.point
  refine Set.mem_iUnion.mpr ⟨r,z,?_,hz⟩
  let M := matOf (homog (d := 11) r z)
  have hr : M.rank = 3 := (congrArg projRank hz).trans c.rank_eq
  have hc : c = Camera.mk' M hr := Camera.ext hz.symm
  subst c
  have hh (i : Fin 6) : lineVec M (x i) (q i) ≠ 0 ∧
      ∀ k, y (i,k) * lineVec M (x i) (q i) = lineVec M (x i) ((q i).succAbove k) := by
    have h := congrFun ho i
    unfold Valid.ordered at h
    rw [imageLine_mk hr (hb i)] at h
    exact (mk_eq_projChart_iff (d := 2) (LinearEquiv.refl K (Fin 3 → K))
      (v := lineVec M (x i)) ((visible_mk'_iff hr (hb i)).mp (hv.visible i))
      (q i) (fun k => y (i,k))).mp h
  constructor
  · intro t
    simp only [D,eval_outputs11]
    exact (hh t.1).1
  · funext t
    simp only [ratMap,N,D,eval_outputs11]
    exact (div_eq_iff (hh t.1).1).mpr ((hh t.1).2 t.2).symm

theorem generic_finite_realized (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    GenericOn (viewAtlas K 6).topology
      ({p | (fiber w p).Finite} ∩ worldViewImage w) (worldVariety w) := by
  have hn := camera_nonempty hw
  have hi := isIrreducible_worldVariety hn
  obtain ⟨p,hp⟩ := hi.1
  obtain ⟨q,y,rfl⟩ := (viewAtlas K 6).cover p
  exact GenericOn.inter hi ((viewAtlas K 6).genericOn_of_chart_genericIn q
    (generic_finite_patch hw hb q ⟨y,hp⟩)) (genericOn_worldViewImage hn)

omit [IsAlgClosed K] in
private theorem kernel_data (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    {h : Reps6 K} (hn : ∀ i, h i ≠ 0)
    (hp : (fun i => Projectivization.mk K (h i) (hn i)) ∈
      {p | (fiber w p).Finite} ∩ worldViewImage w) :
    (validKernel w (cameraMatrix h x)).Finite ∧
    (validKernel w (cameraMatrix h x)).Nonempty := by
  rw [validKernel_eq hb hn]
  obtain ⟨hf,c,hv,he⟩ := hp
  exact ⟨hf,c.point,c,⟨hv,he⟩,rfl⟩

/-- The rank assertion holds for every choice of image representatives.
Uniqueness is among all valid projective cameras. -/
theorem generic_rank_eleven_unique (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    GenericOn (viewAtlas K 6).topology
      {p | (∀ (h : Reps6 K) (hn : ∀ i, h i ≠ 0),
        (fun i => Projectivization.mk K (h i) (hn i)) = p → (cameraMatrix h x).rank = 11) ∧
        ∃! c, ∃ hv : Valid c w, hv.ordered = p} (worldVariety w) := by
  apply (generic_finite_realized hw hb).mono
  rintro p ⟨_,hp⟩
  constructor
  · rintro h hn rfl
    obtain ⟨hf,he⟩ := kernel_data hb hn hp
    exact (rank_eleven_of_finite_valid_kernel hf he).1
  · obtain ⟨q,y,rfl⟩ := (viewAtlas K 6).cover p
    obtain ⟨hf,he⟩ := kernel_data hb (normal_ne q y) hp
    exact unique_camera hb (normal_ne q y) hf he

omit [IsAlgClosed K] in
theorem eval_detPoly_block (x : Frame6 K) (h : Reps6 K) (i : Fin 6) (d : Fin 3 → K) :
    eval₂Hom Polynomial.C (fun j : Block => Polynomial.C (h j.1 j.2) +
      if j.1 = i then Polynomial.X * Polynomial.C (d j.2) else 0) (detPoly x) =
      blockDet x h i d := by
  rw [eval₂_detPoly, blockDet]

theorem simple_detPoly (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) : Simple (detPoly x) := by
  obtain ⟨p,_,hp⟩ := (generic_finite_realized hw hb).nonempty
  obtain ⟨q,y,rfl⟩ := (viewAtlas K 6).cover p
  obtain ⟨hf,he⟩ := kernel_data hb (normal_ne q y) hp
  obtain ⟨hz,i,k,hk⟩ := det_block_linearCoeff_ne_zero hb (normal_ne q y) hf he
  let d : Fin 3 → K := Pi.single k 1
  let v (j : Block) := Polynomial.C (normal q y j.1 j.2) +
    if j.1 = i then Polynomial.X * Polynomial.C (d j.2) else 0
  refine simple_of_arc v (lift q y) ?_ ?_ ?_
  · intro j
    unfold v
    split <;> simp [lift,normal]
  · rw [eval_detPoly]
    exact hz
  · rw [eval_detPoly_block x (normal q y) i (Pi.single k 1)]
    exact hk

/-- Proportionality in the full polynomial ring, for arbitrary bases of both worlds. -/
theorem det_proportional {w' : World K 6} {x' : Frame6 K}
    (hw : SixPosition w) (hw' : SixPosition w')
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hb' : ∀ i, (w' i).IsBasis (x' i 0) (x' i 1))
    (he : worldVariety w = worldVariety w') :
    ∃ c : K, c ≠ 0 ∧ detPoly x' = detPoly x * C c := by
  have hd := defines_worldVariety hw' hb'
  rw [← he] at hd
  exact associated_of_same_projective_zero (multi_detPoly x) (multi_detPoly x')
    (defines_worldVariety hw hb) hd (isIrreducible_worldVariety (camera_nonempty hw))
    (simple_detPoly hw hb) (simple_detPoly hw' hb')

end Unlabeled.Det
