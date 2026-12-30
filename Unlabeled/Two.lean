module

public import Unlabeled.Generic
public import Unlabeled.ImageDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Two views, distinct centers, and the 7-dimensional slice (Lemma 3)

Proves Lemma 3 (`lem:two`) of the paper and provides the finite-pivot 7-variable slice of pairs of
distinct-center cameras needed for Lifts and Real.

* **Trivial stabilizer**: `eq_one_of_smul_camera_eq` and `smul_camera_pair_injective` show that any
  element of `PGL(4, F)` fixing two cameras with distinct centers is the identity.
* **Back-projection and unique lifting**: `backproj c x` is the back-projection plane of an image
  line `x`. When two cameras have distinct centers and each plane avoids the other center, their
  intersection is the unique visible line projecting to `(x₁, x₂)`
  (`existsUnique_line_of_distinct_centers`). Independently for `n` lines, this gives a nonempty
  Zariski open subset `twoViewLiftable c₁ c₂ ⊆ OrderedData F n (Fin 2)` inside `orderedImage`,
  proving dominance of two views (`orderedVariety_two_eq_univ`).
* **Excluding coincident centers**: two cameras with the same center induce a `GL(3, F)` homography
  between their images (`homographyRelated_of_center_eq`). For `n ≥ 5`, `homographyFreeSet` is a
  nonempty Zariski open set of two-view data admitting no such homography, hence no coincident-center
  lift (`genericOn_distinct_centers_two`, `genericOn_distinct_centers_all_pairs`).
* **7-variable slice across all pivots**: `TwoPivot` (18 pivots) and `TwoSliceVar` (7 variables)
  normalize any distinct-center camera pair by `PGL(4, F)` to `(sliceCam1, sliceCam2 p z)`
  (`exists_twoSlice_of_distinct_centers`), rigidly within each pivot (`twoSlice_rigid`).
* **7-dimensional reconstruction family modulo projectivity**: for general two-view data
  (`n ≥ 5`, in particular `n ≥ 6`), every lift has distinct centers, at most `t ≤ 2` lines have
  coinciding back-projection planes (`twoSliceStratum_empty_of_card_gt_two`), each stratum of size
  `t` has dimension at most `7 - t` (`zdim_twoSliceStratum_le`), every slice fiber has dimension at
  most `7` (`zdim_twoSliceFiber_le`), and a slice meeting a generic lift has dimension exactly `7`
  (`zdim_twoSliceFiber_eq_seven`).

Everything works over an arbitrary field `F` (with `[Infinite F]` for nonemptiness of open sets and
dimension `7`), covering both `ℂ` and `ℝ`.
-/

@[expose] public noncomputable section

open Module MvPolynomial Topology
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Unlabeled

variable {F : Type*} [Field F]

/-! ### Auxiliary linear-algebra helpers -/

private theorem transpose_mulVec_dotProduct {m k : ℕ} (C : Matrix (Fin m) (Fin k) F)
    (u : Fin m → F) (v : Fin k → F) : (Cᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (C *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem finrank_ker_dotProductBilin {d : ℕ} {v : Fin (d + 1) → F} (hv : v ≠ 0) :
    finrank F (LinearMap.ker (dotProductBilin F F v)) = d := by
  let φ : (Fin (d + 1) → F) →ₗ[F] F := dotProductBilin F F v
  have hφ : φ ≠ 0 := fun h0 => hv (funext fun i => by
    have := LinearMap.congr_fun h0 (Pi.single i 1)
    simpa [φ] using this)
  have hd := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : finrank F (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ), finrank_top, Module.finrank_self]
  rw [hrange, finrank_fin_fun] at hd
  dsimp only [φ] at hd
  omega

private theorem det_ne_zero_of_mulVec_injective {d : ℕ} {M : Matrix (Fin d) (Fin d) F}
    (hinj : ∀ v : Fin d → F, M *ᵥ v = 0 → v = 0) : M.det ≠ 0 := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.2 fun v₁ v₂ h => sub_eq_zero.1 (hinj (v₁ - v₂) (by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact h))
  let hbi := LinearEquiv.ofBijective M.mulVecLin
    ⟨LinearMap.ker_eq_bot.1 hker,
      LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)⟩
  let invM : Matrix (Fin d) (Fin d) F := LinearMap.toMatrix' hbi.symm.toLinearMap
  have hmul : M * invM = 1 := by
    ext i j
    have h := congrFun (hbi.apply_symm_apply (Pi.single j (1 : F))) i
    change (M *ᵥ hbi.symm (Pi.single j (1 : F))) i = (Pi.single j (1 : F) : Fin d → F) i at h
    have h1 : (M * invM) i j = (M *ᵥ hbi.symm (Pi.single j (1 : F))) i := by
      simp [invM, Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply]
    rw [h1, h]
    simp [Matrix.one_apply, Pi.single_apply]
  intro h0
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

private theorem imageAtlas_chart_rep {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → Fin n → Fin 3) (y : ImageVar n ι → F) (j : ι) (i : Fin n) :
    ∃ a : Fˣ, a.val • ((imageAtlas F n ι).chart q y j i).rep =
      homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
  have hmk : Projectivization.mk F (homog (d := 2) (q j i) (fun k => y (j, i, k))) (by
      intro h; have := congrFun h (q j i); simp at this) =
      (imageAtlas F n ι).chart q y j i := rfl
  exact (Projectivization.mk_eq_mk_iff F _ _ _ _).1
    (hmk.trans ((imageAtlas F n ι).chart q y j i).mk_rep.symm)

/-! ### Row spaces and trivial stabilizer of distinct-center cameras -/

section Stabilizer

/-- The row space of a `3 × 4` matrix, as a subspace of `F⁴`. -/
def rowSpace (C : Matrix (Fin 3) (Fin 4) F) : Submodule F (Fin 4 → F) :=
  LinearMap.range Cᵀ.mulVecLin

theorem mem_ker_iff_forall_dot_rowSpace (C : Matrix (Fin 3) (Fin 4) F) (v : Fin 4 → F) :
    v ∈ LinearMap.ker C.mulVecLin ↔ ∀ w ∈ rowSpace C, w ⬝ᵥ v = 0 := by
  constructor
  · rintro hv _ ⟨u, rfl⟩
    change (Cᵀ *ᵥ u) ⬝ᵥ v = 0
    rw [transpose_mulVec_dotProduct, show C *ᵥ v = 0 from hv, dotProduct_zero]
  · intro h
    ext i
    have hi : C i ∈ rowSpace C := ⟨Pi.single i 1, by
      ext j
      simp⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using h (C i) hi

theorem finrank_rowSpace {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) :
    finrank F (rowSpace C) = 3 := by
  change Cᵀ.rank = 3
  rw [Matrix.rank_transpose, hC]

theorem center_eq_iff_rowSpace_eq (c₁ c₂ : Camera F) :
    c₁.center = c₂.center ↔ rowSpace c₁.matrix = rowSpace c₂.matrix := by
  constructor
  · intro h
    -- Both row spaces have dim 3 and lie in the orthogonal complement of `c₁.center`.
    obtain ⟨v₀, hv₀, hv₀_mem⟩ : ∃ v₀ : Fin 4 → F, v₀ ≠ 0 ∧ v₀ ∈ c₁.center := by
      have hne : c₁.center ≠ ⊥ := fun hb => by
        have := c₁.finrank_center; rw [hb, finrank_bot] at this; omega
      obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hvn, hv⟩
    have hker : finrank F (LinearMap.ker (dotProductBilin F F v₀)) = 3 :=
      finrank_ker_dotProductBilin hv₀
    have hle1 : rowSpace c₁.matrix ≤ LinearMap.ker (dotProductBilin F F v₀) := fun w hw => by
      change v₀ ⬝ᵥ w = 0
      rw [dotProduct_comm]
      exact (mem_ker_iff_forall_dot_rowSpace c₁.matrix v₀).1 hv₀_mem w hw
    have hle2 : rowSpace c₂.matrix ≤ LinearMap.ker (dotProductBilin F F v₀) := fun w hw => by
      change v₀ ⬝ᵥ w = 0
      rw [dotProduct_comm]
      have hv₂ : v₀ ∈ c₂.center := h ▸ hv₀_mem
      exact (mem_ker_iff_forall_dot_rowSpace c₂.matrix v₀).1 hv₂ w hw
    have heq1 := Submodule.eq_of_le_of_finrank_eq hle1
      ((finrank_rowSpace c₁.rank_matrix).trans hker.symm)
    have heq2 := Submodule.eq_of_le_of_finrank_eq hle2
      ((finrank_rowSpace c₂.rank_matrix).trans hker.symm)
    exact heq1.trans heq2.symm
  · intro h
    ext v
    change v ∈ LinearMap.ker c₁.matrix.mulVecLin ↔ v ∈ LinearMap.ker c₂.matrix.mulVecLin
    rw [mem_ker_iff_forall_dot_rowSpace, mem_ker_iff_forall_dot_rowSpace, h]

/-- **Lemma 3 (stabilizer)**: A projectivity fixing two cameras with distinct centers is the
identity. -/
theorem eq_one_of_smul_camera_eq {c₁ c₂ : Camera F} (hdist : c₁.center ≠ c₂.center)
    {g : PGL(4, F)} (h₁ : g • c₁ = c₁) (h₂ : g • c₂ = c₂) : g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  have h1' : Camera.mk' (c₁.matrix * (G⁻¹).val) ((rank_mul_inv G c₁.matrix).trans c₁.rank_matrix) =
      Camera.mk' c₁.matrix c₁.rank_matrix := by
    rw [← Camera.smul_mk' G c₁.rank_matrix, c₁.mk'_matrix, ← mk_smul_camera, h₁]
  have h2' : Camera.mk' (c₂.matrix * (G⁻¹).val) ((rank_mul_inv G c₂.matrix).trans c₂.rank_matrix) =
      Camera.mk' c₂.matrix c₂.rank_matrix := by
    rw [← Camera.smul_mk' G c₂.rank_matrix, c₂.mk'_matrix, ← mk_smul_camera, h₂]
  obtain ⟨a₁, ha₁⟩ := (Camera.mk'_eq_iff _ _).1 h1'
  obtain ⟨a₂, ha₂⟩ := (Camera.mk'_eq_iff _ _).1 h2'
  let T : (Fin 4 → F) →ₗ[F] (Fin 4 → F) := (G⁻¹).valᵀ.mulVecLin
  have hT1 : ∀ w ∈ rowSpace c₁.matrix, T w = a₁.val • w := by
    rintro _ ⟨u, rfl⟩
    change (G⁻¹).valᵀ *ᵥ (c₁.matrixᵀ *ᵥ u) = a₁.val • (c₁.matrixᵀ *ᵥ u)
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← ha₁, Units.smul_def,
      Matrix.transpose_smul, Matrix.smul_mulVec]
  have hT2 : ∀ w ∈ rowSpace c₂.matrix, T w = a₂.val • w := by
    rintro _ ⟨u, rfl⟩
    change (G⁻¹).valᵀ *ᵥ (c₂.matrixᵀ *ᵥ u) = a₂.val • (c₂.matrixᵀ *ᵥ u)
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← ha₂, Units.smul_def,
      Matrix.transpose_smul, Matrix.smul_mulVec]
  have hne_row : rowSpace c₁.matrix ≠ rowSpace c₂.matrix :=
    fun h => hdist ((center_eq_iff_rowSpace_eq c₁ c₂).2 h)
  have hlt : rowSpace c₁.matrix < rowSpace c₁.matrix ⊔ rowSpace c₂.matrix :=
    lt_of_le_of_ne le_sup_left fun heq => hne_row (Submodule.eq_of_le_of_finrank_eq
      (heq ▸ le_sup_right) ((finrank_rowSpace c₂.rank_matrix).trans
        (finrank_rowSpace c₁.rank_matrix).symm)).symm
  have hsup : rowSpace c₁.matrix ⊔ rowSpace c₂.matrix = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hgt : 3 < finrank F (rowSpace c₁.matrix ⊔ rowSpace c₂.matrix : Submodule F (Fin 4 → F)) :=
      (finrank_rowSpace c₁.rank_matrix) ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hle : finrank F (rowSpace c₁.matrix ⊔ rowSpace c₂.matrix : Submodule F (Fin 4 → F)) ≤ 4 :=
      (Submodule.finrank_le _).trans (by rw [finrank_fin_fun])
    rw [finrank_fin_fun]; omega
  have hinf_pos : 0 < finrank F (rowSpace c₁.matrix ⊓ rowSpace c₂.matrix : Submodule F (Fin 4 → F)) := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace c₁.matrix) (rowSpace c₂.matrix)
    rw [hsup, finrank_top, finrank_fin_fun, finrank_rowSpace c₁.rank_matrix,
      finrank_rowSpace c₂.rank_matrix] at hd
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := rowSpace c₁.matrix ⊓ rowSpace c₂.matrix)
    (fun hb => by rw [hb, finrank_bot] at hinf_pos; omega)
  have ha : a₁ = a₂ := Units.ext <| smul_left_injective F hw0
    ((hT1 w hw.1).symm.trans (hT2 w hw.2))
  have hTall : ∀ v : Fin 4 → F, T v = a₁.val • v := fun v => by
    have hv : v ∈ rowSpace c₁.matrix ⊔ rowSpace c₂.matrix := hsup ▸ Submodule.mem_top
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, hT1 w₁ hw₁, hT2 w₂ hw₂, ← ha, smul_add]
  have hGinv : (G⁻¹).val = a₁.val • (1 : Matrix (Fin 4) (Fin 4) F) := by
    apply Matrix.transpose_injective
    ext i j
    have := congrFun (hTall (Pi.single j 1)) i
    simpa [T, Matrix.mulVec_single, Matrix.one_apply, Matrix.transpose_apply,
      Pi.single_apply, eq_comm] using this
  have hG : G = Matrix.GeneralLinearGroup.scalar (Fin 4) a₁⁻¹ := by
    apply inv_injective
    apply Units.ext
    rw [hGinv, ← map_inv, inv_inv, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hG, Matrix.ProjGenLinGroup.mk_scalar]

theorem smul_camera_pair_injective {c₁ c₂ : Camera F} (hdist : c₁.center ≠ c₂.center)
    {g₁ g₂ : PGL(4, F)} (h₁ : g₁ • c₁ = g₂ • c₁) (h₂ : g₁ • c₂ = g₂ • c₂) : g₁ = g₂ := by
  have h : g₂⁻¹ * g₁ = 1 := eq_one_of_smul_camera_eq hdist
    (by rw [mul_smul, h₁, inv_smul_smul]) (by rw [mul_smul, h₂, inv_smul_smul])
  exact eq_of_inv_mul_eq_one h |>.symm

theorem eq_one_of_smul_scene_eq {n : ℕ} {ι : Type*} {s : Scene F n ι} {j₁ j₂ : ι}
    (hdist : (s.camera j₁).center ≠ (s.camera j₂).center) {g : PGL(4, F)} (h : g • s = s) :
    g = 1 :=
  eq_one_of_smul_camera_eq hdist
    (congrFun (congrArg Scene.camera h) j₁) (congrFun (congrArg Scene.camera h) j₂)

end Stabilizer

/-! ### Back-projection planes and unique line lifting -/

section Backproj

/-- The back-projection plane of an image line `x` under a camera `c`, defined as the kernel of
`v ↦ x.rep ⬝ᵥ (c.matrix *ᵥ v)`. -/
def backproj (c : Camera F) (x : ImageLine F) : Submodule F (Fin 4 → F) :=
  LinearMap.ker (dotProductBilin F F (c.matrixᵀ *ᵥ x.rep))

theorem mem_backproj_iff (c : Camera F) (x : ImageLine F) (v : Fin 4 → F) :
    v ∈ backproj c x ↔ x.rep ⬝ᵥ (c.matrix *ᵥ v) = 0 := by
  change (c.matrixᵀ *ᵥ x.rep) ⬝ᵥ v = 0 ↔ _
  rw [transpose_mulVec_dotProduct]

theorem backproj_mk {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3)
    {u : Fin 3 → F} (hu : u ≠ 0) :
    backproj (Camera.mk' C hC) (Projectivization.mk F u hu) =
      LinearMap.ker (dotProductBilin F F (Cᵀ *ᵥ u)) := by
  obtain ⟨a, ha, hM⟩ := Camera.exists_smul_eq_matrix hC
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1
    (Projectivization.mk F u hu).mk_rep
  ext v
  rw [mem_backproj_iff, LinearMap.mem_ker]
  change _ ↔ (Cᵀ *ᵥ u) ⬝ᵥ v = 0
  rw [transpose_mulVec_dotProduct, ← hM, ← hb,
    Units.smul_def, smul_dotProduct, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero, or_iff_right b.ne_zero,
    or_iff_right ha]

theorem transpose_mulVec_ne_zero {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3)
    {u : Fin 3 → F} (hu : u ≠ 0) : Cᵀ *ᵥ u ≠ 0 := by
  intro h0
  have hker : finrank F (LinearMap.ker Cᵀ.mulVecLin) = 0 := by
    have hd := LinearMap.finrank_range_add_finrank_ker Cᵀ.mulVecLin
    have hr : finrank F (LinearMap.range Cᵀ.mulVecLin) = 3 := finrank_rowSpace hC
    rw [hr, Module.finrank_fin_fun F] at hd
    omega
  have hbot : LinearMap.ker Cᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hker
  have hmem : u ∈ (⊥ : Submodule F (Fin 3 → F)) := hbot ▸ LinearMap.mem_ker.2 h0
  exact hu hmem

theorem finrank_backproj (c : Camera F) (x : ImageLine F) :
    finrank F (backproj c x) = 3 :=
  finrank_ker_dotProductBilin (transpose_mulVec_ne_zero c.rank_matrix x.rep_ne_zero)

theorem center_le_backproj (c : Camera F) (x : ImageLine F) : c.center ≤ backproj c x := by
  intro v hv
  rw [mem_backproj_iff, show c.matrix *ᵥ v = 0 from hv, dotProduct_zero]

/-- A visible line projects to `x` under `c` if and only if it lies in the back-projection plane
`backproj c x`. -/
theorem imageLine_eq_iff_le_backproj {c : Camera F} {L : Line F} (h : Visible c L)
    (x : ImageLine F) : imageLine c L h = x ↔ L.space ≤ backproj c x := by
  induction c using Camera.ind with
  | h C hC =>
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  have hmem : ∀ y : Fin 3 → F, y ∈ (Camera.mk' C hC).image L.space ↔ imageVec C u v ⬝ᵥ y = 0 :=
    mem_image_iff hC hb h
  have hker_dim : finrank F (LinearMap.ker (dotProductBilin F F x.rep)) = 2 :=
    finrank_ker_dotProductBilin x.rep_ne_zero
  constructor
  · intro heq w hw
    rw [← x.mk_rep, backproj_mk hC x.rep_ne_zero, LinearMap.mem_ker]
    change (Cᵀ *ᵥ x.rep) ⬝ᵥ w = 0
    rw [transpose_mulVec_dotProduct]
    rw [imageLine_mk hC hb h, ← x.mk_rep, Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    have hw_img : C *ᵥ w ∈ (Camera.mk' C hC).image L.space := by
      rw [Camera.image_mk']; exact ⟨w, hw, rfl⟩
    have h0 := (hmem (C *ᵥ w)).1 hw_img
    rw [← ha, Units.smul_def, smul_dotProduct, smul_eq_mul, mul_eq_zero,
      or_iff_right a.ne_zero] at h0
    exact h0
  · intro hle
    have hsub : (Camera.mk' C hC).image L.space ≤ LinearMap.ker (dotProductBilin F F x.rep) := by
      rw [Camera.image_mk']
      rintro _ ⟨w, hw, rfl⟩
      have h1 := hle hw
      rw [← x.mk_rep, backproj_mk hC x.rep_ne_zero, LinearMap.mem_ker] at h1
      change (Cᵀ *ᵥ x.rep) ⬝ᵥ w = 0 at h1
      rw [transpose_mulVec_dotProduct] at h1
      exact h1
    have heq_sub : (Camera.mk' C hC).image L.space = LinearMap.ker (dotProductBilin F F x.rep) :=
      Submodule.eq_of_le_of_finrank_eq hsub (h.trans hker_dim.symm)
    have hperp : ∀ y : Fin 3 → F, x.rep ⬝ᵥ y = 0 → imageVec C u v ⬝ᵥ y = 0 := fun y hy =>
      (hmem y).1 (heq_sub.symm ▸ hy)
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, x.rep k ≠ 0 := by
      by_contra! h0; exact x.rep_ne_zero (funext h0)
    let a : F := imageVec C u v k / x.rep k
    have hprop : a • x.rep = imageVec C u v := by
      ext j
      let y : Fin 3 → F := x.rep k • Pi.single j 1 - x.rep j • Pi.single k 1
      have hy : x.rep ⬝ᵥ y = 0 := by
        simp [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      have h0 := hperp y hy
      simp only [y, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one,
        smul_eq_mul, sub_eq_zero] at h0
      simp only [Pi.smul_apply, smul_eq_mul, a]
      rw [div_mul_eq_mul_div, div_eq_iff hk]
      linear_combination -h0
    rw [imageLine_mk hC hb h, ← x.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨a, hprop⟩

theorem backproj_ne_of_not_center_le {c₁ c₂ : Camera F} {x₁ x₂ : ImageLine F}
    (h₁ : ¬ c₂.center ≤ backproj c₁ x₁) : backproj c₁ x₁ ≠ backproj c₂ x₂ :=
  fun heq => h₁ (heq ▸ center_le_backproj c₂ x₂)

/-- The intersection of two distinct back-projection planes is a line. -/
def backprojLine {c₁ c₂ : Camera F} {x₁ x₂ : ImageLine F}
    (hne : backproj c₁ x₁ ≠ backproj c₂ x₂) : Line F where
  space := backproj c₁ x₁ ⊓ backproj c₂ x₂
  finrank_eq := by
    have hlt : backproj c₁ x₁ < backproj c₁ x₁ ⊔ backproj c₂ x₂ :=
      lt_of_le_of_ne le_sup_left fun heq => hne (Submodule.eq_of_le_of_finrank_eq
        (heq ▸ le_sup_right) ((finrank_backproj c₂ x₂).trans (finrank_backproj c₁ x₁).symm)).symm
    have hsup : backproj c₁ x₁ ⊔ backproj c₂ x₂ = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hgt : 3 < finrank F (backproj c₁ x₁ ⊔ backproj c₂ x₂ : Submodule F (Fin 4 → F)) :=
        (finrank_backproj c₁ x₁) ▸ Submodule.finrank_lt_finrank_of_lt hlt
      have hle : finrank F (backproj c₁ x₁ ⊔ backproj c₂ x₂ : Submodule F (Fin 4 → F)) ≤ 4 :=
        (Submodule.finrank_le _).trans (by rw [finrank_fin_fun])
      rw [finrank_fin_fun]; omega
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (backproj c₁ x₁) (backproj c₂ x₂)
    rw [hsup, finrank_top, finrank_fin_fun, finrank_backproj, finrank_backproj] at hd
    omega

/-- **Lemma 3 (unique line lift)**: For two fixed cameras with distinct centers, if each
back-projection plane avoids the other center, there is a unique spatial line visible in both
cameras with the prescribed images. -/
theorem existsUnique_line_of_distinct_centers {c₁ c₂ : Camera F} {x₁ x₂ : ImageLine F}
    (h₁ : ¬ c₂.center ≤ backproj c₁ x₁) (h₂ : ¬ c₁.center ≤ backproj c₂ x₂) :
    ∃! L : Line F, ∃ (hv₁ : Visible c₁ L) (hv₂ : Visible c₂ L),
      imageLine c₁ L hv₁ = x₁ ∧ imageLine c₂ L hv₂ = x₂ := by
  let L := backprojLine (x₂ := x₂) (backproj_ne_of_not_center_le (x₂ := x₂) h₁)
  have hdisj (c : Camera F) (P : Submodule F (Fin 4 → F)) (hnot : ¬ c.center ≤ P) :
      Disjoint P c.center := by
    rw [disjoint_iff]
    by_contra hne
    have hpos : 0 < finrank F (P ⊓ c.center : Submodule F (Fin 4 → F)) := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have : 1 ≤ finrank F (P ⊓ c.center : Submodule F (Fin 4 → F)) := by
        rw [← finrank_span_singleton (K := F) hv0]
        exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
      omega
    have hle : finrank F (P ⊓ c.center : Submodule F (Fin 4 → F)) ≤ 1 :=
      c.finrank_center ▸ Submodule.finrank_mono inf_le_right
    have heq : P ⊓ c.center = c.center :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [c.finrank_center]; omega)
    exact hnot (heq ▸ inf_le_left)
  have hv₁ : Visible c₁ L := by
    rw [visible_iff_disjoint_center]
    exact (hdisj c₁ (backproj c₂ x₂) h₂).mono_left inf_le_right
  have hv₂ : Visible c₂ L := by
    rw [visible_iff_disjoint_center]
    exact (hdisj c₂ (backproj c₁ x₁) h₁).mono_left inf_le_left
  refine ⟨L, ⟨hv₁, hv₂, (imageLine_eq_iff_le_backproj hv₁ x₁).2 inf_le_left,
    (imageLine_eq_iff_le_backproj hv₂ x₂).2 inf_le_right⟩, ?_⟩
  rintro L' ⟨hv₁', hv₂', heq₁, heq₂⟩
  have hle : L'.space ≤ L.space :=
    le_inf ((imageLine_eq_iff_le_backproj hv₁' x₁).1 heq₁)
      ((imageLine_eq_iff_le_backproj hv₂' x₂).1 heq₂)
  exact Line.ext (Submodule.eq_of_le_of_finrank_eq hle (L'.finrank_eq.trans L.finrank_eq.symm))

/-- The open condition on two-view ordered data for a fixed pair of distinct-center cameras:
image lines in each view are pairwise distinct and each back-projection plane avoids the other
camera center. -/
def twoViewLiftable {n : ℕ} (c₁ c₂ : Camera F) : Set (OrderedData F n (Fin 2)) :=
  {h | Function.Injective (h 0) ∧ Function.Injective (h 1) ∧
    (∀ i, ¬ c₂.center ≤ backproj c₁ (h 0 i)) ∧ (∀ i, ¬ c₁.center ≤ backproj c₂ (h 1 i))}

/-- Every point of `twoViewLiftable c₁ c₂` lifts to a unique valid world for `(c₁, c₂)`. -/
theorem existsUnique_world_of_twoViewLiftable {n : ℕ} {c₁ c₂ : Camera F}
    {h : OrderedData F n (Fin 2)} (hh : h ∈ twoViewLiftable c₁ c₂) :
    ∃! w : World F n, ∃ (hv₁ : Valid c₁ w) (hv₂ : Valid c₂ w),
      hv₁.ordered = h 0 ∧ hv₂.ordered = h 1 := by
  choose w hw huniq using fun i => existsUnique_line_of_distinct_centers (hh.2.2.1 i) (hh.2.2.2 i)
  have hv₁ : Valid c₁ w := ⟨fun i => (hw i).choose, fun i j hij =>
    hh.1 ((hw i).choose_spec.choose_spec.1.symm.trans (hij.trans (hw j).choose_spec.choose_spec.1))⟩
  have hv₂ : Valid c₂ w := ⟨fun i => (hw i).choose_spec.choose, fun i j hij =>
    hh.2.1 ((hw i).choose_spec.choose_spec.2.symm.trans (hij.trans (hw j).choose_spec.choose_spec.2))⟩
  refine ⟨w, ⟨hv₁, hv₂, funext fun i => (hw i).choose_spec.choose_spec.1,
    funext fun i => (hw i).choose_spec.choose_spec.2⟩, ?_⟩
  rintro w' ⟨hv₁', hv₂', heq₁, heq₂⟩
  funext i
  exact huniq i (w' i) ⟨hv₁'.visible i, hv₂'.visible i, congrFun heq₁ i, congrFun heq₂ i⟩

theorem twoViewLiftable_subset_orderedImage {n : ℕ} (c₁ c₂ : Camera F) :
    twoViewLiftable c₁ c₂ ⊆ orderedImage F n (Fin 2) := by
  intro h hh
  obtain ⟨w, ⟨hv₁, hv₂, heq₁, heq₂⟩, -⟩ := existsUnique_world_of_twoViewLiftable hh
  refine ⟨⟨w, ![c₁, c₂], fun j => by fin_cases j <;> assumption⟩, ?_⟩
  funext j
  fin_cases j
  · exact heq₁
  · exact heq₂

/-- A nonzero vector spanning a camera center. -/
private theorem exists_center_generator (c : Camera F) :
    ∃ o : Fin 4 → F, o ≠ 0 ∧ c.center = Submodule.span F {o} := by
  have hne : c.center ≠ ⊥ := fun hb => by
    have := c.finrank_center; rw [hb, finrank_bot] at this; omega
  obtain ⟨o, ho_mem, ho_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨o, ho_ne, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_singleton_le_iff_mem _ _ |>.2 ho_mem) ?_).symm⟩
  rw [finrank_span_singleton ho_ne, c.finrank_center]

/-- Nonvanishing of a linear form `e ⬝ᵥ x ≠ 0` on `H = ImageLine F` is Zariski open. -/
theorem isOpen_imageLine_dot_ne_zero (e : Fin 3 → F) :
    IsOpen[(projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).topology]
      {x : ImageLine F | x.rep ⬝ᵥ e ≠ 0} := by
  refine (projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).isOpen_iff.2 fun r => ?_
  let p : MvPolynomial (Fin 2) F := ∑ k : Fin 3, homog (d := 2) r X k * C (e k)
  convert isOpen_ne_zero p using 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, p, map_sum, map_mul, eval_C]
  have hhom (k : Fin 3) : eval y (homog (d := 2) r X k) = homog (d := 2) r y k := by
    rw [← eval_comp_X y, ← map_homog, eval_comp_X]; rfl
  simp only [hhom]
  have hmk : Projectivization.mk F (homog (d := 2) r y) (by
      intro h; have := congrFun h r; simp at this) =
      (projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).chart r y := rfl
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1
    (hmk.trans ((projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).chart r y).mk_rep.symm)
  change ((projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).chart r y).rep ⬝ᵥ e ≠ 0 ↔
    homog (d := 2) r y ⬝ᵥ e ≠ 0
  have ha' : a.val • ((projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).chart r y).rep =
      homog (d := 2) r y := ha
  rw [← ha', smul_dotProduct, smul_eq_mul, mul_ne_zero_iff, and_iff_right a.ne_zero]

/-- `twoViewLiftable c₁ c₂` is Zariski open in `OrderedData F n (Fin 2)`. -/
theorem isOpen_twoViewLiftable {n : ℕ} (c₁ c₂ : Camera F) :
    IsOpen[(imageAtlas F n (Fin 2)).topology] (twoViewLiftable c₁ c₂) := by
  obtain ⟨o₁, ho₁_ne, ho₁_span⟩ := exists_center_generator c₁
  obtain ⟨o₂, ho₂_ne, ho₂_span⟩ := exists_center_generator c₂
  let e₁₂ : Fin 3 → F := c₁.matrix *ᵥ o₂
  let e₂₁ : Fin 3 → F := c₂.matrix *ᵥ o₁
  have hnot1 (x : ImageLine F) : ¬ c₂.center ≤ backproj c₁ x ↔ x.rep ⬝ᵥ e₁₂ ≠ 0 := by
    rw [ho₂_span, Submodule.span_singleton_le_iff_mem, mem_backproj_iff]
  have hnot2 (x : ImageLine F) : ¬ c₁.center ≤ backproj c₂ x ↔ x.rep ⬝ᵥ e₂₁ ≠ 0 := by
    rw [ho₁_span, Submodule.span_singleton_le_iff_mem, mem_backproj_iff]
  refine (imageAtlas F n (Fin 2)).isOpen_iff.2 fun q => ?_
  let := zariski F (ImageVar n (Fin 2))
  let vec (j : Fin 2) (i : Fin n) : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F :=
    homog (d := 2) (q j i) (fun k => X (j, i, k))
  have hvec (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
      eval y ∘ vec j i = homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
    rw [map_homog]; congr 1; funext k; simp
  have hrep_prop (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
      ∃ a : Fˣ, a.val • ((imageAtlas F n (Fin 2)).chart q y j i).rep = eval y ∘ vec j i := by
    rw [hvec]; exact imageAtlas_chart_rep q y j i
  have hne_cross (j : Fin 2) (i₁ i₂ : Fin n) :
      IsOpen {y : ImageVar n (Fin 2) → F | eval y ∘ (vec j i₁ ⨯₃ vec j i₂) ≠ 0} := by
    have : {y : ImageVar n (Fin 2) → F | eval y ∘ (vec j i₁ ⨯₃ vec j i₂) ≠ 0} =
        ⋃ k : Fin 3, {y | eval y ((vec j i₁ ⨯₃ vec j i₂) k) ≠ 0} := by
      ext y; simp [_root_.funext_iff]
    rw [this]
    exact isOpen_iUnion fun k => isOpen_ne_zero _
  have hdot_open (j : Fin 2) (i : Fin n) (e : Fin 3 → F) :
      IsOpen {y : ImageVar n (Fin 2) → F | eval y (∑ k : Fin 3, vec j i k * C (e k)) ≠ 0} :=
    isOpen_ne_zero _
  have hpre : (imageAtlas F n (Fin 2)).chart q ⁻¹' twoViewLiftable c₁ c₂ =
      (⋂ i₁, ⋂ i₂, ⋂ _ : i₁ ≠ i₂, {y | eval y ∘ (vec 0 i₁ ⨯₃ vec 0 i₂) ≠ 0}) ∩
      (⋂ i₁, ⋂ i₂, ⋂ _ : i₁ ≠ i₂, {y | eval y ∘ (vec 1 i₁ ⨯₃ vec 1 i₂) ≠ 0}) ∩
      (⋂ i, {y | eval y (∑ k : Fin 3, vec 0 i k * C (e₁₂ k)) ≠ 0}) ∩
      (⋂ i, {y | eval y (∑ k : Fin 3, vec 1 i k * C (e₂₁ k)) ≠ 0}) := by
    ext y
    simp only [Set.mem_preimage, twoViewLiftable, Set.mem_ofPred_eq, hnot1, hnot2,
      Set.mem_inter_iff, Set.mem_iInter, map_cross, map_sum, map_mul, eval_C]
    have hinj_iff (j : Fin 2) :
        Function.Injective ((imageAtlas F n (Fin 2)).chart q y j) ↔
          ∀ i₁ i₂, i₁ ≠ i₂ → (eval y ∘ vec j i₁) ⨯₃ (eval y ∘ vec j i₂) ≠ 0 := by
      constructor
      · intro hinj i₁ i₂ hne
        obtain ⟨a₁, ha₁⟩ := hrep_prop y j i₁
        obtain ⟨a₂, ha₂⟩ := hrep_prop y j i₂
        rw [← ha₁, ← ha₂]
        have hli : LinearIndependent F
            ![((imageAtlas F n (Fin 2)).chart q y j i₁).rep,
              ((imageAtlas F n (Fin 2)).chart q y j i₂).rep] := by
          rw [← Projectivization.independent_mk_iff_LinearIndependent
              (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _),
            Projectivization.mk_rep, Projectivization.mk_rep,
            Projectivization.independent_pair_iff_ne]
          exact hinj.ne hne
        have hcr : ((imageAtlas F n (Fin 2)).chart q y j i₁).rep ⨯₃
            ((imageAtlas F n (Fin 2)).chart q y j i₂).rep ≠ 0 :=
          crossProduct_ne_zero_iff_linearIndependent.2 hli
        intro h0
        have : (a₁.val * a₂.val) • (((imageAtlas F n (Fin 2)).chart q y j i₁).rep ⨯₃
            ((imageAtlas F n (Fin 2)).chart q y j i₂).rep) = 0 := by
          simpa [map_smul, smul_smul] using h0
        exact hcr ((smul_eq_zero.1 this).resolve_left (mul_ne_zero a₁.ne_zero a₂.ne_zero))
      · intro hcr i₁ i₂ heq
        by_contra hne
        obtain ⟨a₁, ha₁⟩ := hrep_prop y j i₁
        obtain ⟨a₂, ha₂⟩ := hrep_prop y j i₂
        have h0 := hcr i₁ i₂ hne
        rw [← ha₁, ← ha₂, heq] at h0
        apply h0
        ext k; fin_cases k <;> simp
    have hdot_iff (j : Fin 2) (i : Fin n) (e : Fin 3 → F) :
        ((imageAtlas F n (Fin 2)).chart q y j i).rep ⬝ᵥ e ≠ 0 ↔
          ∑ k : Fin 3, eval y (vec j i k) * e k ≠ 0 := by
      obtain ⟨a, ha⟩ := hrep_prop y j i
      change _ ↔ (eval y ∘ vec j i) ⬝ᵥ e ≠ 0
      rw [← ha, smul_dotProduct, smul_eq_mul, mul_ne_zero_iff, and_iff_right a.ne_zero]
    rw [hinj_iff 0, hinj_iff 1]
    simp only [hdot_iff]
    tauto
  rw [hpre]
  exact (((isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
      isOpen_iInter_of_finite fun _ => hne_cross 0 i₁ i₂).inter
    (isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
      isOpen_iInter_of_finite fun _ => hne_cross 1 i₁ i₂)).inter
    (isOpen_iInter_of_finite fun i => hdot_open 0 i e₁₂)).inter
    (isOpen_iInter_of_finite fun i => hdot_open 1 i e₂₁)

/-- Over an infinite field, `twoViewLiftable c₁ c₂` is nonempty whenever `c₁` and `c₂` have
distinct centers. -/
theorem twoViewLiftable_nonempty [Infinite F] {n : ℕ} {c₁ c₂ : Camera F}
    (hdist : c₁.center ≠ c₂.center) : (twoViewLiftable (n := n) c₁ c₂).Nonempty := by
  obtain ⟨o₁, ho₁_ne, ho₁_span⟩ := exists_center_generator c₁
  obtain ⟨o₂, ho₂_ne, ho₂_span⟩ := exists_center_generator c₂
  have he₁₂ : c₁.matrix *ᵥ o₂ ≠ 0 := fun h0 => hdist <| by
    rw [ho₁_span, ho₂_span]
    have hmem : o₂ ∈ c₁.center := h0
    have hle : Submodule.span F {o₂} ≤ c₁.center := Submodule.span_singleton_le_iff_mem _ _ |>.2 hmem
    rw [ho₁_span] at hle
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton ho₂_ne).trans (finrank_span_singleton ho₁_ne).symm)).symm
  have he₂₁ : c₂.matrix *ᵥ o₁ ≠ 0 := fun h0 => hdist <| by
    rw [ho₁_span, ho₂_span]
    have hmem : o₁ ∈ c₂.center := h0
    have hle : Submodule.span F {o₁} ≤ c₂.center := Submodule.span_singleton_le_iff_mem _ _ |>.2 hmem
    rw [ho₂_span] at hle
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton ho₁_ne).trans (finrank_span_singleton ho₂_ne).symm)
  -- Pick `n` distinct points of `H` avoiding a given linear condition `e ⬝ᵥ u = 0`.
  have hex_pts : ∀ e : Fin 3 → F, e ≠ 0 →
      ∃ f : Fin n → ImageLine F, Function.Injective f ∧ ∀ i, (f i).rep ⬝ᵥ e ≠ 0 := by
    intro e he
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, e k ≠ 0 := by by_contra! h; exact he (funext h)
    -- Pick a second index `l ≠ k`; use points `v(t) = Pi.single k 1 + t • Pi.single l 1`
    -- avoiding the at most one root of `e k + t * e l = 0`.
    let l : Fin 3 := if k = 0 then 1 else 0
    have hlk : l ≠ k := by fin_cases k <;> simp [l]
    have hS_inf : {t : F | e k + t * e l ≠ 0}.Infinite := by
      have hfin : {t : F | e k + t * e l = 0}.Finite := by
        by_cases hel : e l = 0
        · have : {t : F | e k + t * e l = 0} = ∅ := by
            ext t; simp [hel, hk]
          rw [this]; exact Set.finite_empty
        · refine (Set.finite_singleton (-e k / e l)).subset fun t ht => ?_
          rw [Set.mem_singleton_iff]
          rw [Set.mem_ofPred_eq] at ht
          field_simp; linear_combination ht
      have hdiff : (Set.univ \ {t : F | e k + t * e l = 0}).Infinite :=
        Set.infinite_univ.sdiff hfin
      simpa [Set.sdiff_eq, Set.compl_ofPred] using hdiff
    obtain ⟨T, hTsub, hTcard⟩ := hS_inf.exists_subset_card_eq n
    let emb : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
    let v (i : Fin n) : Fin 3 → F := Pi.single k 1 + (emb i).1 • Pi.single l 1
    have hv_ne (i : Fin n) : v i ≠ 0 := fun h0 => by
      have := congrFun h0 k
      simp [v, hlk.symm] at this
    refine ⟨fun i => Projectivization.mk F (v i) (hv_ne i), fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 hij
      have hk' := congrFun ha k
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hlk.symm, mul_zero, add_zero, mul_one] at hk'
      have hl' := congrFun ha l
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hlk, zero_add, mul_one, hk', one_mul] at hl'
      exact emb.injective (Subtype.ext hl'.symm)
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1
        (Projectivization.mk F (v i) (hv_ne i)).mk_rep.symm
      have hdot : v i ⬝ᵥ e ≠ 0 := by
        have hmem := hTsub (emb i).2
        simpa [v, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul] using hmem
      intro h0
      apply hdot
      rw [← ha, Units.smul_def, smul_dotProduct, smul_eq_mul, h0, mul_zero]
  obtain ⟨f₁, hf₁_inj, hf₁_dot⟩ := hex_pts (c₁.matrix *ᵥ o₂) he₁₂
  obtain ⟨f₂, hf₂_inj, hf₂_dot⟩ := hex_pts (c₂.matrix *ᵥ o₁) he₂₁
  refine ⟨![f₁, f₂], hf₁_inj, hf₂_inj, fun i hle => ?_, fun i hle => ?_⟩
  · rw [ho₂_span, Submodule.span_singleton_le_iff_mem, mem_backproj_iff] at hle
    exact hf₁_dot i hle
  · rw [ho₁_span, Submodule.span_singleton_le_iff_mem, mem_backproj_iff] at hle
    exact hf₂_dot i hle

/-- The projective space `(Hⁿ)ᵐ` is irreducible over any infinite field. -/
theorem isIrreducible_orderedData [Infinite F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @IsIrreducible _ (imageAtlas F n ι).topology (Set.univ : Set (OrderedData F n ι)) := by
  let D : Set (ι × (Fin n × Fin 3) → F) :=
    {z | ∀ j i, (fun k => z (j, i, k)) ≠ 0}
  have hD : IsOpen[zariski F (ι × (Fin n × Fin 3))] D := by
    let := zariski F (ι × (Fin n × Fin 3))
    have : D = ⋂ j, ⋂ i, ⋃ k, {z : ι × (Fin n × Fin 3) → F | eval z (X (j, i, k)) ≠ 0} := by
      ext z; simp [D, funext_iff]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_iUnion fun k => isOpen_ne_zero _
  have hne : D.Nonempty := ⟨fun _ => 1, fun _ _ h => one_ne_zero (congrFun h 0)⟩
  let ψ : D → OrderedData F n ι :=
    fun z j i => Projectivization.mk F (fun k => z.1 (j, i, k)) (z.2 j i)
  have hreg : (imageAtlas F n ι).IsRegular ψ :=
    .pi fun j => .pi fun i =>
      (projAtlas_isRegular (d := 2) (LinearEquiv.refl F (Fin 3 → F))
        (fun k => X (j, i, k)) fun z => by
          simpa [Function.comp_def, eval_X] using z.2 j i).congr fun z => by
            simp [ψ, Function.comp_def, eval_X]
  have hsurj : Function.Surjective ψ := by
    intro h
    refine ⟨⟨fun p => (h p.1 p.2.1).rep p.2.2, fun j i => (h j i).rep_ne_zero⟩, ?_⟩
    funext j i
    exact (h j i).mk_rep
  rw [← hsurj.range_eq]
  exact hreg.isIrreducible_range hD hne

/-- Two standard cameras with distinct centers: `[I₃ | 0]` (center `e₃`) and `[0 | I₃]`
(center `e₀`). -/
def stdCam1 (F : Type*) [Field F] : Camera F :=
  Camera.mk' (Matrix.of fun i j => if j.1 = i.1 then 1 else 0) (by
    rw [rank_eq_three_iff]
    refine ⟨Fin.castSucc, ?_⟩
    have : (Matrix.of (fun (i : Fin 3) (j : Fin 4) => if j.1 = i.1 then (1 : F) else 0)).submatrix
        id Fin.castSucc = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    rw [this, Matrix.det_one]; exact one_ne_zero)

def stdCam2 (F : Type*) [Field F] : Camera F :=
  Camera.mk' (Matrix.of fun i j => if j.1 = i.1 + 1 then 1 else 0) (by
    rw [rank_eq_three_iff]
    refine ⟨Fin.succ, ?_⟩
    have : (Matrix.of (fun (i : Fin 3) (j : Fin 4) => if j.1 = i.1 + 1 then (1 : F) else 0)).submatrix
        id Fin.succ = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    rw [this, Matrix.det_one]; exact one_ne_zero)

theorem stdCam1_center_ne_stdCam2 : (stdCam1 F).center ≠ (stdCam2 F).center := by
  intro h
  have hmem : (Pi.single 3 (1 : F) : Fin 4 → F) ∈ (stdCam1 F).center := by
    rw [stdCam1, Camera.center_mk', LinearMap.mem_ker]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [h, stdCam2, Camera.center_mk', LinearMap.mem_ker] at hmem
  have := congrFun hmem 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this

/-- **Lemma 3 (dominance of two views)**: Over any infinite field, the ordered two-view images
contain a nonempty Zariski open subset of `(Hⁿ)²`. -/
theorem isOpen_twoView_subset_orderedImage [Infinite F] (n : ℕ) :
    ∃ O, IsOpen[(imageAtlas F n (Fin 2)).topology] O ∧ O.Nonempty ∧
      O ⊆ orderedImage F n (Fin 2) :=
  ⟨twoViewLiftable (stdCam1 F) (stdCam2 F), isOpen_twoViewLiftable _ _,
    twoViewLiftable_nonempty stdCam1_center_ne_stdCam2, twoViewLiftable_subset_orderedImage _ _⟩

/-- Over any infinite field, `V_{n,2} = (Hⁿ)²`: the two-view observation map is dominant. -/
theorem orderedVariety_two_eq_univ [Infinite F] (n : ℕ) :
    orderedVariety F n (Fin 2) = Set.univ := by
  let := (imageAtlas F n (Fin 2)).topology
  obtain ⟨O, hO, hne, hsub⟩ := isOpen_twoView_subset_orderedImage (F := F) n
  have hpre : PreirreducibleSpace (OrderedData F n (Fin 2)) :=
    ⟨(isIrreducible_orderedData n (Fin 2)).isPreirreducible⟩
  have hdense : closure O = Set.univ := (hO.dense hne).closure_eq
  exact Set.eq_univ_of_univ_subset (hdense ▸ closure_mono hsub)

end Backproj

/-! ### Coincident centers and homography exclusion (`n ≥ 5`) -/

section Homography

/-- Cross-product identity: `(H *ᵥ a) ⨯₃ (H *ᵥ b) = H.adjugateᵀ *ᵥ (a ⨯₃ b)`. -/
theorem cross_mulVec (H : Matrix (Fin 3) (Fin 3) F) (a b : Fin 3 → F) :
    (H *ᵥ a) ⨯₃ (H *ᵥ b) = H.adjugateᵀ *ᵥ (a ⨯₃ b) := by
  ext k
  fin_cases k <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_apply,
      Matrix.det_fin_three, Matrix.updateRow_apply] <;> ring

/-- If two cameras have the same center, their matrices differ by a left invertible `3 × 3`
matrix. -/
theorem exists_gl_of_center_eq {c₁ c₂ : Camera F} (h : c₁.center = c₂.center) :
    ∃ H : GL (Fin 3) F, c₂.matrix = H.val * c₁.matrix := by
  -- Every row of `c₂.matrix` lies in `rowSpace c₁.matrix`, giving `H` with `c₂.matrix = H * c₁.matrix`.
  have hrow := (center_eq_iff_rowSpace_eq c₁ c₂).1 h
  have hex : ∀ i : Fin 3, ∃ u : Fin 3 → F, c₁.matrixᵀ *ᵥ u = c₂.matrix i := fun i => by
    have hi : c₂.matrix i ∈ rowSpace c₂.matrix := ⟨Pi.single i 1, by
      ext j; simp⟩
    rw [← hrow] at hi
    exact hi
  choose H_row hH_row using hex
  let H : Matrix (Fin 3) (Fin 3) F := Matrix.of H_row
  have hmul : c₂.matrix = H * c₁.matrix := by
    ext i j
    have := congrFun (hH_row i) j
    simpa [H, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this.symm
  have hrank : H.rank = 3 := by
    have hle := Matrix.rank_mul_le_left H c₁.matrix
    rw [← hmul, c₂.rank_matrix] at hle
    exact le_antisymm (Matrix.rank_le_height H) hle
  have hdet : H.det ≠ 0 := det_ne_zero_of_mulVec_injective fun v hv => by
    have hker : finrank F (LinearMap.ker H.mulVecLin) = 0 := by
      have hd := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
      rw [Module.finrank_fin_fun F] at hd
      change H.rank + _ = 3 at hd
      omega
    have hbot : LinearMap.ker H.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hker
    have hmem : v ∈ (⊥ : Submodule F (Fin 3 → F)) := hbot ▸ LinearMap.mem_ker.2 hv
    exact hmem
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero H hdet, hmul⟩

/-- Two one-view ordered images are related by a `PGL(3, F)` homography of the dual image plane. -/
def HomographyRelated {n : ℕ} (x y : Fin n → ImageLine F) : Prop :=
  ∃ A : GL (Fin 3) F, ∀ i,
    Projectivization.mk F (A.val *ᵥ (x i).rep) (fun h0 => (x i).rep_ne_zero <| by
      have := congrArg ((A⁻¹).val *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec] using this) = y i

/-- Coincident-center cameras produce homography-related ordered images. -/
theorem homographyRelated_of_center_eq {n : ℕ} {w : World F n} {c₁ c₂ : Camera F}
    (hv₁ : Valid c₁ w) (hv₂ : Valid c₂ w) (hcenter : c₁.center = c₂.center) :
    HomographyRelated hv₁.ordered hv₂.ordered := by
  obtain ⟨H, hH⟩ := exists_gl_of_center_eq hcenter
  have hdet : H.val.adjugateᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin]
    exact pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 H.isUnit).ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero H.val.adjugateᵀ hdet, fun i => ?_⟩
  obtain ⟨u, v, hb⟩ := (w i).exists_isBasis
  have hi1 : hv₁.ordered i = Projectivization.mk F (imageVec c₁.matrix u v)
      ((visible_mk'_iff c₁.rank_matrix hb).1 (c₁.mk'_matrix.symm ▸ hv₁.visible i)) := by
    change imageLine c₁ (w i) (hv₁.visible i) = _
    have h1 := imageLine_mk c₁.rank_matrix hb (c₁.mk'_matrix.symm ▸ hv₁.visible i)
    convert h1 using 2; exact c₁.mk'_matrix.symm
  have hi2 : hv₂.ordered i = Projectivization.mk F (imageVec c₂.matrix u v)
      ((visible_mk'_iff c₂.rank_matrix hb).1 (c₂.mk'_matrix.symm ▸ hv₂.visible i)) := by
    change imageLine c₂ (w i) (hv₂.visible i) = _
    have h2 := imageLine_mk c₂.rank_matrix hb (c₂.mk'_matrix.symm ▸ hv₂.visible i)
    convert h2 using 2; exact c₂.mk'_matrix.symm
  have himg : imageVec c₂.matrix u v = H.val.adjugateᵀ *ᵥ imageVec c₁.matrix u v := by
    simp only [imageVec, hH, ← Matrix.mulVec_mulVec, cross_mulVec]
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1
    (hi1.symm.trans (hv₁.ordered i).mk_rep.symm)
  rw [hi2, Projectivization.mk_eq_mk_iff']
  refine ⟨a.val⁻¹, ?_⟩
  change a.val⁻¹ • imageVec c₂.matrix u v = H.val.adjugateᵀ *ᵥ (hv₁.ordered i).rep
  have ha' : (hv₁.ordered i).rep = a.val⁻¹ • imageVec c₁.matrix u v := by
    rw [← ha, Units.smul_def, inv_smul_smul₀ a.ne_zero]
  rw [ha', Matrix.mulVec_smul, himg]

/-- Determinant of three column vectors in `R³`. -/
def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  (Matrix.of ![u, v, w]).det

theorem map_det3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v w : Fin 3 → R) :
    f (det3 u v w) = det3 (f ∘ u) (f ∘ v) (f ∘ w) := by
  rw [det3, det3, RingHom.map_det]
  congr 1; ext i j; fin_cases i <;> rfl

/-- Given four vectors `u₀, u₁, u₂, u₃` in general position in `R³`, the matrix whose columns are
`u₀, u₁, u₂` scaled so that their sum is `det3 u₀ u₁ u₂ • u₃`. By Cramer's rule, the scale factors
are `det3 u₃ u₁ u₂`, `det3 u₀ u₃ u₂`, `det3 u₀ u₁ u₃`. -/
def frameMat {R : Type*} [CommRing R] (u₀ u₁ u₂ u₃ : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c =>
    ![det3 u₃ u₁ u₂ * u₀ r, det3 u₀ u₃ u₂ * u₁ r, det3 u₀ u₁ u₃ * u₂ r] c

theorem map_frameMat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u₀ u₁ u₂ u₃ : Fin 3 → R) :
    (frameMat u₀ u₁ u₂ u₃).map f = frameMat (f ∘ u₀) (f ∘ u₁) (f ∘ u₂) (f ∘ u₃) := by
  ext r c
  fin_cases c <;> simp [frameMat, map_det3]

/-- Cramer's identity: `frameMat u₀ u₁ u₂ u₃ *ᵥ ![1, 1, 1] = det3 u₀ u₁ u₂ • u₃`. -/
theorem frameMat_mulVec_ones (u₀ u₁ u₂ u₃ : Fin 3 → F) :
    frameMat u₀ u₁ u₂ u₃ *ᵥ ![1, 1, 1] = det3 u₀ u₁ u₂ • u₃ := by
  ext r
  fin_cases r <;>
    simp [frameMat, det3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;>
    ring

theorem frameMat_mulVec_single_zero (u₀ u₁ u₂ u₃ : Fin 3 → F) :
    frameMat u₀ u₁ u₂ u₃ *ᵥ Pi.single 0 1 = det3 u₃ u₁ u₂ • u₀ := by
  ext r; simp [frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem frameMat_mulVec_single_one (u₀ u₁ u₂ u₃ : Fin 3 → F) :
    frameMat u₀ u₁ u₂ u₃ *ᵥ Pi.single 1 1 = det3 u₀ u₃ u₂ • u₁ := by
  ext r; simp [frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem frameMat_mulVec_single_two (u₀ u₁ u₂ u₃ : Fin 3 → F) :
    frameMat u₀ u₁ u₂ u₃ *ᵥ Pi.single 2 1 = det3 u₀ u₁ u₃ • u₂ := by
  ext r; simp [frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem det_frameMat (u₀ u₁ u₂ u₃ : Fin 3 → F) :
    (frameMat u₀ u₁ u₂ u₃).det =
      det3 u₃ u₁ u₂ * det3 u₀ u₃ u₂ * det3 u₀ u₁ u₃ * det3 u₀ u₁ u₂ := by
  simp [frameMat, det3, Matrix.det_fin_three]; ring

/-- Four vectors are in general position in `ℙ²` when all four triple determinants are nonzero. -/
def FourGenPos (u₀ u₁ u₂ u₃ : Fin 3 → F) : Prop :=
  det3 u₀ u₁ u₂ ≠ 0 ∧ det3 u₃ u₁ u₂ ≠ 0 ∧ det3 u₀ u₃ u₂ ≠ 0 ∧ det3 u₀ u₁ u₃ ≠ 0

/-- For `n ≥ 5`, if the first four points in each view are in general position and the 5th point
does not match the unique projective transformation determined by the first four, then no
homography can relate the two views. -/
theorem not_homographyRelated_of_five {n : ℕ} (hn : 5 ≤ n) {x y : Fin n → ImageLine F}
    (hx : FourGenPos (x ⟨0, by omega⟩).rep (x ⟨1, by omega⟩).rep
      (x ⟨2, by omega⟩).rep (x ⟨3, by omega⟩).rep)
    (hy : FourGenPos (y ⟨0, by omega⟩).rep (y ⟨1, by omega⟩).rep
      (y ⟨2, by omega⟩).rep (y ⟨3, by omega⟩).rep)
    (h5 : ((frameMat (y ⟨0, by omega⟩).rep (y ⟨1, by omega⟩).rep
            (y ⟨2, by omega⟩).rep (y ⟨3, by omega⟩).rep *
          (frameMat (x ⟨0, by omega⟩).rep (x ⟨1, by omega⟩).rep
            (x ⟨2, by omega⟩).rep (x ⟨3, by omega⟩).rep).adjugate) *ᵥ
          (x ⟨4, by omega⟩).rep) ⨯₃ (y ⟨4, by omega⟩).rep ≠ 0) :
    ¬ HomographyRelated x y := by
  rintro ⟨A, hA⟩
  let u₀ := (x ⟨0, by omega⟩).rep; let u₁ := (x ⟨1, by omega⟩).rep
  let u₂ := (x ⟨2, by omega⟩).rep; let u₃ := (x ⟨3, by omega⟩).rep
  let u₄ := (x ⟨4, by omega⟩).rep
  let v₀ := (y ⟨0, by omega⟩).rep; let v₁ := (y ⟨1, by omega⟩).rep
  let v₂ := (y ⟨2, by omega⟩).rep; let v₃ := (y ⟨3, by omega⟩).rep
  let v₄ := (y ⟨4, by omega⟩).rep
  let U := frameMat u₀ u₁ u₂ u₃
  let V := frameMat v₀ v₁ v₂ v₃
  have hUdet : U.det ≠ 0 := by
    rw [det_frameMat]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx.2.1 hx.2.2.1) hx.2.2.2) hx.1
  have hVdet : V.det ≠ 0 := by
    rw [det_frameMat]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy.2.1 hy.2.2.1) hy.2.2.2) hy.1
  have hscale (i : Fin n) : ∃ c : F, c ≠ 0 ∧ A.val *ᵥ (x i).rep = c • (y i).rep := by
    have hi := hA i
    rw [← (y i).mk_rep, Projectivization.mk_eq_mk_iff] at hi
    obtain ⟨a, ha⟩ := hi
    exact ⟨a.val, a.ne_zero, ha.symm⟩
  obtain ⟨c₀, hc₀, h0⟩ := hscale ⟨0, by omega⟩
  obtain ⟨c₁, hc₁, h1⟩ := hscale ⟨1, by omega⟩
  obtain ⟨c₂, hc₂, h2⟩ := hscale ⟨2, by omega⟩
  obtain ⟨c₃, hc₃, h3⟩ := hscale ⟨3, by omega⟩
  obtain ⟨c₄, hc₄, h4⟩ := hscale ⟨4, by omega⟩
  -- Compare `A * U` with `V`: columns 0, 1, 2 are scalar multiples of the columns of `V`,
  -- and their sum maps to a scalar multiple of the sum of columns of `V`.
  let μ₀ := c₀ * det3 u₃ u₁ u₂ / det3 v₃ v₁ v₂
  let μ₁ := c₁ * det3 u₀ u₃ u₂ / det3 v₀ v₃ v₂
  let μ₂ := c₂ * det3 u₀ u₁ u₃ / det3 v₀ v₁ v₃
  let μ₃ := c₃ * det3 u₀ u₁ u₂ / det3 v₀ v₁ v₂
  have hcol0 : (A.val * U) *ᵥ Pi.single 0 1 = μ₀ • (V *ᵥ Pi.single 0 1) := by
    rw [← Matrix.mulVec_mulVec, frameMat_mulVec_single_zero, Matrix.mulVec_smul, h0,
      frameMat_mulVec_single_zero, smul_smul, smul_smul]
    congr 1; simp only [μ₀]; rw [div_mul_cancel₀ _ hy.2.1]; ring
  have hcol1 : (A.val * U) *ᵥ Pi.single 1 1 = μ₁ • (V *ᵥ Pi.single 1 1) := by
    rw [← Matrix.mulVec_mulVec, frameMat_mulVec_single_one, Matrix.mulVec_smul, h1,
      frameMat_mulVec_single_one, smul_smul, smul_smul]
    congr 1; simp only [μ₁]; rw [div_mul_cancel₀ _ hy.2.2.1]; ring
  have hcol2 : (A.val * U) *ᵥ Pi.single 2 1 = μ₂ • (V *ᵥ Pi.single 2 1) := by
    rw [← Matrix.mulVec_mulVec, frameMat_mulVec_single_two, Matrix.mulVec_smul, h2,
      frameMat_mulVec_single_two, smul_smul, smul_smul]
    congr 1; simp only [μ₂]; rw [div_mul_cancel₀ _ hy.2.2.2]; ring
  have hsum : (A.val * U) *ᵥ ![1, 1, 1] = μ₃ • (V *ᵥ ![1, 1, 1]) := by
    rw [← Matrix.mulVec_mulVec, frameMat_mulVec_ones, Matrix.mulVec_smul, h3,
      frameMat_mulVec_ones, smul_smul, smul_smul]
    congr 1; simp only [μ₃]; rw [div_mul_cancel₀ _ hy.1]; ring
  have hones : (![1, 1, 1] : Fin 3 → F) = Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 := by
    ext k; fin_cases k <;> simp
  have hdiff : V *ᵥ ![μ₀ - μ₃, μ₁ - μ₃, μ₂ - μ₃] = 0 := by
    have hvec : ![μ₀ - μ₃, μ₁ - μ₃, μ₂ - μ₃] =
        (μ₀ - μ₃) • Pi.single 0 1 + (μ₁ - μ₃) • Pi.single 1 1 + (μ₂ - μ₃) • Pi.single 2 1 := by
      ext k; fin_cases k <;> simp
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, sub_smul, sub_smul, sub_smul]
    have hAU := hsum
    rw [hones, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      hcol0, hcol1, hcol2, smul_add, smul_add] at hAU
    ext k
    have := congrFun hAU k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this
  have hVinj : ∀ w : Fin 3 → F, V *ᵥ w = 0 → w = 0 := fun w hw => by
    have := congrArg (V.adjugate *ᵥ ·) hw
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left hVdet
  have hμ := hVinj _ hdiff
  have hμ0 : μ₀ = μ₃ := sub_eq_zero.1 (congrFun hμ 0)
  have hμ1 : μ₁ = μ₃ := sub_eq_zero.1 (congrFun hμ 1)
  have hμ2 : μ₂ = μ₃ := sub_eq_zero.1 (congrFun hμ 2)
  have hAUV : A.val * U = μ₃ • V := by
    ext r c
    fin_cases c
    · have := congrFun hcol0 r; rw [hμ0] at this; simpa [Matrix.mulVec_single] using this
    · have := congrFun hcol1 r; rw [hμ1] at this; simpa [Matrix.mulVec_single] using this
    · have := congrFun hcol2 r; rw [hμ2] at this; simpa [Matrix.mulVec_single] using this
  have hVUadj : μ₃ • (V * U.adjugate) = U.det • A.val := by
    rw [← Matrix.smul_mul, ← hAUV, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hμ3 : μ₃ ≠ 0 := by
    simp only [μ₃]
    exact div_ne_zero (mul_ne_zero hc₃ hx.1) hy.1
  apply h5
  have hscaled : μ₃ • (((V * U.adjugate) *ᵥ u₄) ⨯₃ v₄) = 0 := by
    have h1 : μ₃ • (((V * U.adjugate) *ᵥ u₄) ⨯₃ v₄) =
        ((μ₃ • (V * U.adjugate)) *ᵥ u₄) ⨯₃ v₄ := by
      simp only [Matrix.smul_mulVec, map_smul, LinearMap.smul_apply]
    rw [h1, hVUadj, Matrix.smul_mulVec, h4]
    ext k; fin_cases k <;> simp [v₄]
  exact (smul_eq_zero.1 hscaled).resolve_left hμ3

/-- The Zariski-open subset of `OrderedData F n (Fin 2)` (for `n ≥ 5`) whose first four points in
each view are in general position and whose fifth point violates the unique homography between the
first four. No point in this set is homography-related. -/
def homographyFreeSet {n : ℕ} (hn : 5 ≤ n) : Set (OrderedData F n (Fin 2)) :=
  {h | FourGenPos (h 0 ⟨0, by omega⟩).rep (h 0 ⟨1, by omega⟩).rep
        (h 0 ⟨2, by omega⟩).rep (h 0 ⟨3, by omega⟩).rep ∧
      FourGenPos (h 1 ⟨0, by omega⟩).rep (h 1 ⟨1, by omega⟩).rep
        (h 1 ⟨2, by omega⟩).rep (h 1 ⟨3, by omega⟩).rep ∧
      ((frameMat (h 1 ⟨0, by omega⟩).rep (h 1 ⟨1, by omega⟩).rep
          (h 1 ⟨2, by omega⟩).rep (h 1 ⟨3, by omega⟩).rep *
        (frameMat (h 0 ⟨0, by omega⟩).rep (h 0 ⟨1, by omega⟩).rep
          (h 0 ⟨2, by omega⟩).rep (h 0 ⟨3, by omega⟩).rep).adjugate) *ᵥ
        (h 0 ⟨4, by omega⟩).rep) ⨯₃ (h 1 ⟨4, by omega⟩).rep ≠ 0}

theorem not_homographyRelated_of_mem_homographyFreeSet {n : ℕ} (hn : 5 ≤ n)
    {h : OrderedData F n (Fin 2)} (hh : h ∈ homographyFreeSet hn) :
    ¬ HomographyRelated (h 0) (h 1) :=
  not_homographyRelated_of_five hn hh.1 hh.2.1 hh.2.2

theorem isOpen_homographyFreeSet {n : ℕ} (hn : 5 ≤ n) :
    IsOpen[(imageAtlas F n (Fin 2)).topology] (homographyFreeSet (F := F) hn) := by
  refine (imageAtlas F n (Fin 2)).isOpen_iff.2 fun q => ?_
  let := zariski F (ImageVar n (Fin 2))
  let vec (j : Fin 2) (i : Fin n) : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F :=
    homog (d := 2) (q j i) (fun k => X (j, i, k))
  have hvec (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
      eval y ∘ vec j i = homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
    rw [map_homog]; congr 1; funext k; simp
  have hrep_prop (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
      ∃ a : Fˣ, a.val • ((imageAtlas F n (Fin 2)).chart q y j i).rep = eval y ∘ vec j i := by
    rw [hvec]; exact imageAtlas_chart_rep q y j i
  let u₀ := vec 0 ⟨0, by omega⟩; let u₁ := vec 0 ⟨1, by omega⟩
  let u₂ := vec 0 ⟨2, by omega⟩; let u₃ := vec 0 ⟨3, by omega⟩; let u₄ := vec 0 ⟨4, by omega⟩
  let v₀ := vec 1 ⟨0, by omega⟩; let v₁ := vec 1 ⟨1, by omega⟩
  let v₂ := vec 1 ⟨2, by omega⟩; let v₃ := vec 1 ⟨3, by omega⟩; let v₄ := vec 1 ⟨4, by omega⟩
  let W : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F :=
    ((frameMat v₀ v₁ v₂ v₃ * (frameMat u₀ u₁ u₂ u₃).adjugate) *ᵥ u₄) ⨯₃ v₄
  have hdet_smul (a b c : Fˣ) (x y z : Fin 3 → F) :
      det3 (a.val • x) (b.val • y) (c.val • z) = (a.val * b.val * c.val) * det3 x y z := by
    simp [det3, Matrix.det_fin_three]; ring
  have hdet_ne_iff (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i₁ i₂ i₃ : Fin n) :
      det3 ((imageAtlas F n (Fin 2)).chart q y j i₁).rep
           ((imageAtlas F n (Fin 2)).chart q y j i₂).rep
           ((imageAtlas F n (Fin 2)).chart q y j i₃).rep ≠ 0 ↔
      eval y (det3 (vec j i₁) (vec j i₂) (vec j i₃)) ≠ 0 := by
    obtain ⟨a₁, ha₁⟩ := hrep_prop y j i₁
    obtain ⟨a₂, ha₂⟩ := hrep_prop y j i₂
    obtain ⟨a₃, ha₃⟩ := hrep_prop y j i₃
    rw [map_det3, ← ha₁, ← ha₂, ← ha₃, hdet_smul, mul_ne_zero_iff,
      and_iff_right (mul_ne_zero (mul_ne_zero a₁.ne_zero a₂.ne_zero) a₃.ne_zero)]
  have hframe_smul (a₀ a₁ a₂ a₃ : Fˣ) (x₀ x₁ x₂ x₃ : Fin 3 → F) :
      frameMat (a₀.val • x₀) (a₁.val • x₁) (a₂.val • x₂) (a₃.val • x₃) =
        (a₀.val * a₁.val * a₂.val * a₃.val) • frameMat x₀ x₁ x₂ x₃ := by
    ext r c
    fin_cases c <;> simp [frameMat, hdet_smul] <;> ring
  have hW_eval (y : ImageVar n (Fin 2) → F) :
      eval y ∘ W = ((frameMat (eval y ∘ v₀) (eval y ∘ v₁) (eval y ∘ v₂) (eval y ∘ v₃) *
        (frameMat (eval y ∘ u₀) (eval y ∘ u₁) (eval y ∘ u₂) (eval y ∘ u₃)).adjugate) *ᵥ
        (eval y ∘ u₄)) ⨯₃ (eval y ∘ v₄) := by
    have hmulVec (M : Matrix (Fin 3) (Fin 3) (MvPolynomial (ImageVar n (Fin 2)) F))
        (w : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F) :
        eval y ∘ (M *ᵥ w) = M.map (eval y) *ᵥ (eval y ∘ w) :=
      funext fun i => (eval y).map_mulVec M w i
    have hadj (M : Matrix (Fin 3) (Fin 3) (MvPolynomial (ImageVar n (Fin 2)) F)) :
        M.adjugate.map (eval y) = (M.map (eval y)).adjugate :=
      RingHom.map_adjugate (eval y) M
    rw [map_cross, hmulVec, Matrix.map_mul, hadj, map_frameMat, map_frameMat]
  have h5_iff (y : ImageVar n (Fin 2) → F) :
      (((frameMat ((imageAtlas F n (Fin 2)).chart q y 1 ⟨0, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 1 ⟨1, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 1 ⟨2, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 1 ⟨3, by omega⟩).rep *
          (frameMat ((imageAtlas F n (Fin 2)).chart q y 0 ⟨0, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 0 ⟨1, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 0 ⟨2, by omega⟩).rep
            ((imageAtlas F n (Fin 2)).chart q y 0 ⟨3, by omega⟩).rep).adjugate) *ᵥ
          ((imageAtlas F n (Fin 2)).chart q y 0 ⟨4, by omega⟩).rep) ⨯₃
        ((imageAtlas F n (Fin 2)).chart q y 1 ⟨4, by omega⟩).rep ≠ 0) ↔
      ∃ k : Fin 3, eval y (W k) ≠ 0 := by
    have hne_W : eval y ∘ W ≠ 0 ↔ ∃ k : Fin 3, eval y (W k) ≠ 0 := by
      simp [_root_.funext_iff]
    rw [← hne_W, hW_eval]
    obtain ⟨a₀, ha₀⟩ := hrep_prop y 0 ⟨0, by omega⟩
    obtain ⟨a₁, ha₁⟩ := hrep_prop y 0 ⟨1, by omega⟩
    obtain ⟨a₂, ha₂⟩ := hrep_prop y 0 ⟨2, by omega⟩
    obtain ⟨a₃, ha₃⟩ := hrep_prop y 0 ⟨3, by omega⟩
    obtain ⟨a₄, ha₄⟩ := hrep_prop y 0 ⟨4, by omega⟩
    obtain ⟨b₀, hb₀⟩ := hrep_prop y 1 ⟨0, by omega⟩
    obtain ⟨b₁, hb₁⟩ := hrep_prop y 1 ⟨1, by omega⟩
    obtain ⟨b₂, hb₂⟩ := hrep_prop y 1 ⟨2, by omega⟩
    obtain ⟨b₃, hb₃⟩ := hrep_prop y 1 ⟨3, by omega⟩
    obtain ⟨b₄, hb₄⟩ := hrep_prop y 1 ⟨4, by omega⟩
    rw [← ha₀, ← ha₁, ← ha₂, ← ha₃, ← ha₄, ← hb₀, ← hb₁, ← hb₂, ← hb₃, ← hb₄,
      hframe_smul, hframe_smul, Matrix.adjugate_smul, Fintype.card_fin]
    have hc : (b₀.val * b₁.val * b₂.val * b₃.val) *
        ((a₀.val * a₁.val * a₂.val * a₃.val) ^ (3 - 1)) * a₄.val * b₄.val ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) a₄.ne_zero) b₄.ne_zero
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero b₀.ne_zero b₁.ne_zero) b₂.ne_zero) b₃.ne_zero
      · exact pow_ne_zero _
          (mul_ne_zero (mul_ne_zero (mul_ne_zero a₀.ne_zero a₁.ne_zero) a₂.ne_zero) a₃.ne_zero)
    set U₀ := frameMat ((imageAtlas F n (Fin 2)).chart q y 0 ⟨0, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 0 ⟨1, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 0 ⟨2, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 0 ⟨3, by omega⟩).rep
    set V₀ := frameMat ((imageAtlas F n (Fin 2)).chart q y 1 ⟨0, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 1 ⟨1, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 1 ⟨2, by omega⟩).rep
      ((imageAtlas F n (Fin 2)).chart q y 1 ⟨3, by omega⟩).rep
    set x₄ := ((imageAtlas F n (Fin 2)).chart q y 0 ⟨4, by omega⟩).rep
    set y₄ := ((imageAtlas F n (Fin 2)).chart q y 1 ⟨4, by omega⟩).rep
    have hsm : (((b₀.val * b₁.val * b₂.val * b₃.val) • V₀ *
          ((a₀.val * a₁.val * a₂.val * a₃.val) ^ (3 - 1) • U₀.adjugate)) *ᵥ
          (a₄.val • x₄)) ⨯₃ (b₄.val • y₄) =
        ((b₀.val * b₁.val * b₂.val * b₃.val) *
          ((a₀.val * a₁.val * a₂.val * a₃.val) ^ (3 - 1)) * a₄.val * b₄.val) •
        (((V₀ * U₀.adjugate) *ᵥ x₄) ⨯₃ y₄) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
        map_smul, LinearMap.smul_apply, smul_smul, mul_assoc]
      congr 1; ring
    have hsm_iff : (((b₀.val * b₁.val * b₂.val * b₃.val) • V₀ *
          ((a₀.val * a₁.val * a₂.val * a₃.val) ^ (3 - 1) • U₀.adjugate)) *ᵥ
          (a₄.val • x₄)) ⨯₃ (b₄.val • y₄) ≠ 0 ↔ (((V₀ * U₀.adjugate) *ᵥ x₄) ⨯₃ y₄) ≠ 0 := by
      rw [hsm, smul_ne_zero_iff, and_iff_right hc]
    exact hsm_iff.symm
  have hpre : (imageAtlas F n (Fin 2)).chart q ⁻¹' homographyFreeSet hn =
      ({y | eval y (det3 u₀ u₁ u₂) ≠ 0} ∩ {y | eval y (det3 u₃ u₁ u₂) ≠ 0} ∩
        {y | eval y (det3 u₀ u₃ u₂) ≠ 0} ∩ {y | eval y (det3 u₀ u₁ u₃) ≠ 0}) ∩
      ({y | eval y (det3 v₀ v₁ v₂) ≠ 0} ∩ {y | eval y (det3 v₃ v₁ v₂) ≠ 0} ∩
        {y | eval y (det3 v₀ v₃ v₂) ≠ 0} ∩ {y | eval y (det3 v₀ v₁ v₃) ≠ 0}) ∩
      (⋃ k : Fin 3, {y | eval y (W k) ≠ 0}) := by
    ext y
    simp only [Set.mem_preimage, homographyFreeSet, FourGenPos, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iUnion, hdet_ne_iff, h5_iff]
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9⟩ =>
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩, h9⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩, h9⟩ =>
      ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9⟩⟩
  rw [hpre]
  exact ((((isOpen_ne_zero _).inter (isOpen_ne_zero _)).inter (isOpen_ne_zero _)).inter
      (isOpen_ne_zero _)).inter
    ((((isOpen_ne_zero _).inter (isOpen_ne_zero _)).inter (isOpen_ne_zero _)).inter
      (isOpen_ne_zero _)) |>.inter (isOpen_iUnion fun k => isOpen_ne_zero _)

/-- Over any infinite field and `n ≥ 5`, `homographyFreeSet` is nonempty. -/
theorem homographyFreeSet_nonempty [Infinite F] {n : ℕ} (hn : 5 ≤ n) :
    (homographyFreeSet (F := F) hn).Nonempty := by
  -- Pick `t ∈ F` with `t ≠ 0, 1`: standard frame + `(1, t, 0)` vs `(1, 0, t)`.
  obtain ⟨t, ht0, ht1⟩ : ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
    have hinf : (Set.univ \ ({0, (1 : F)} : Set F)).Infinite :=
      Set.infinite_univ.sdiff (Set.toFinite _)
    obtain ⟨t, -, ht⟩ := hinf.nonempty
    exact ⟨t, fun h => ht (by simp [h]), fun h => ht (by simp [h])⟩
  let mkP (v : Fin 3 → F) (hv : v ≠ 0) : ImageLine F := Projectivization.mk F v hv
  let p0 := mkP ![1, 0, 0] (by intro h; simpa using congrFun h 0)
  let p1 := mkP ![0, 1, 0] (by intro h; simpa using congrFun h 1)
  let p2 := mkP ![0, 0, 1] (by intro h; simpa using congrFun h 2)
  let p3 := mkP ![1, 1, 1] (by intro h; simpa using congrFun h 0)
  let p4 := mkP ![1, t, 0] (by intro h; simpa using congrFun h 0)
  let q4 := mkP ![1, 0, t] (by intro h; simpa using congrFun h 0)
  let x : Fin n → ImageLine F := fun i =>
    if i.1 = 0 then p0 else if i.1 = 1 then p1 else if i.1 = 2 then p2
    else if i.1 = 3 then p3 else p4
  let y : Fin n → ImageLine F := fun i =>
    if i.1 = 0 then p0 else if i.1 = 1 then p1 else if i.1 = 2 then p2
    else if i.1 = 3 then p3 else q4
  refine ⟨![x, y], ?_⟩
  have hrep (v : Fin 3 → F) (hv : v ≠ 0) : ∃ a : Fˣ, a.val • (mkP v hv).rep = v :=
    (Projectivization.mk_eq_mk_iff F _ _ _ _).1 (mkP v hv).mk_rep.symm
  obtain ⟨a0, ha0⟩ := hrep ![1, 0, 0] _
  obtain ⟨a1, ha1⟩ := hrep ![0, 1, 0] _
  obtain ⟨a2, ha2⟩ := hrep ![0, 0, 1] _
  obtain ⟨a3, ha3⟩ := hrep ![1, 1, 1] _
  obtain ⟨a4, ha4⟩ := hrep ![1, t, 0] _
  obtain ⟨b4, hb4⟩ := hrep ![1, 0, t] _
  have hdet_smul (a b c : Fˣ) (u v w : Fin 3 → F) :
      det3 (a.val • u) (b.val • v) (c.val • w) = (a.val * b.val * c.val) * det3 u v w := by
    simp [det3, Matrix.det_fin_three]; ring
  have hgp : FourGenPos p0.rep p1.rep p2.rep p3.rep := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have := congrArg ((a0.val * a1.val * a2.val) * ·) h0
      rw [← hdet_smul, ha0, ha1, ha2, mul_zero] at this
      simp [det3, Matrix.det_fin_three] at this
    · intro h0
      have := congrArg ((a3.val * a1.val * a2.val) * ·) h0
      rw [← hdet_smul, ha3, ha1, ha2, mul_zero] at this
      simp [det3, Matrix.det_fin_three] at this
    · intro h0
      have := congrArg ((a0.val * a3.val * a2.val) * ·) h0
      rw [← hdet_smul, ha0, ha3, ha2, mul_zero] at this
      simp [det3, Matrix.det_fin_three] at this
    · intro h0
      have := congrArg ((a0.val * a1.val * a3.val) * ·) h0
      rw [← hdet_smul, ha0, ha1, ha3, mul_zero] at this
      simp [det3, Matrix.det_fin_three] at this
  have hx0 : x ⟨0, by omega⟩ = p0 := by simp [x]
  have hx1 : x ⟨1, by omega⟩ = p1 := by simp [x]
  have hx2 : x ⟨2, by omega⟩ = p2 := by simp [x]
  have hx3 : x ⟨3, by omega⟩ = p3 := by simp [x]
  have hx4 : x ⟨4, by omega⟩ = p4 := by simp [x]
  have hy0 : y ⟨0, by omega⟩ = p0 := by simp [y]
  have hy1 : y ⟨1, by omega⟩ = p1 := by simp [y]
  have hy2 : y ⟨2, by omega⟩ = p2 := by simp [y]
  have hy3 : y ⟨3, by omega⟩ = p3 := by simp [y]
  have hy4 : y ⟨4, by omega⟩ = q4 := by simp [y]
  simp only [homographyFreeSet, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]
  refine ⟨hgp, hgp, ?_⟩
  -- `frameMat p0.rep p1.rep p2.rep p3.rep * adjugate = det • I`, so the cross product is proportional
  -- to `p4.rep ⨯₃ q4.rep ≠ 0`.
  let U := frameMat p0.rep p1.rep p2.rep p3.rep
  have hUdet : U.det ≠ 0 := by
    rw [det_frameMat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hgp.2.1 hgp.2.2.1) hgp.2.2.2) hgp.1
  rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, LinearMap.smul_apply,
    smul_ne_zero_iff]
  refine ⟨hUdet, fun h0 => ?_⟩
  have h1 : (a4.val * b4.val) • (p4.rep ⨯₃ q4.rep) = 0 := by rw [h0, smul_zero]
  have h2 : (a4.val • p4.rep) ⨯₃ (b4.val • q4.rep) = 0 := by
    simpa [map_smul, LinearMap.smul_apply, smul_smul] using h1
  rw [ha4, hb4] at h2
  have := congrFun h2 0
  simp [cross_apply] at this
  exact ht0 this

/-- **Lemma 3 (coincident centers excluded, two views)**: For `n ≥ 5`, over any infinite field,
a general ordered two-view datum cannot arise from coincident-center cameras. -/
theorem genericOn_distinct_centers_two [Infinite F] {n : ℕ} (hn : 5 ≤ n) :
    GenericOn (imageAtlas F n (Fin 2)).topology
      {h | ∀ s : Scene F n (Fin 2), s.ordered = h →
        (s.camera 0).center ≠ (s.camera 1).center}
      (orderedVariety F n (Fin 2)) := by
  rw [orderedVariety_two_eq_univ]
  refine ⟨homographyFreeSet hn, isOpen_homographyFreeSet hn,
    by simpa using homographyFreeSet_nonempty (F := F) hn, ?_⟩
  rintro h ⟨-, hh⟩ s rfl hcenter
  exact not_homographyRelated_of_mem_homographyFreeSet hn hh
    (homographyRelated_of_center_eq (s.valid 0) (s.valid 1) hcenter)

/-- Continuous projection extracting two views `(j₁, j₂)` with a line permutation `τ` in the
second view. -/
def projTwoViews {n : ℕ} {ι : Type*} (j₁ j₂ : ι) (τ : LinePerm n)
    (h : OrderedData F n ι) : OrderedData F n (Fin 2) :=
  ![h j₁, h j₂ ∘ τ]

theorem continuous_projTwoViews {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j₁ j₂ : ι) (τ : LinePerm n) :
    @Continuous _ _ (imageAtlas F n ι).topology (imageAtlas F n (Fin 2)).topology
      (projTwoViews (F := F) j₁ j₂ τ) := by
  let := (imageAtlas F n ι).topology
  let := (imageAtlas F n (Fin 2)).topology
  refine continuous_def.2 fun U hU => (imageAtlas F n ι).isOpen_iff.2 fun q => ?_
  let q' : Fin 2 → Fin n → Fin 3 := ![q j₁, q j₂ ∘ τ]
  have hUq' : IsOpen[zariski F (ImageVar n (Fin 2))] ((imageAtlas F n (Fin 2)).chart q' ⁻¹' U) :=
    (imageAtlas F n (Fin 2)).isOpen_iff.1 hU q'
  let φ : ImageVar n (Fin 2) → MvPolynomial (ImageVar n ι) F := fun k =>
    if k.1 = 0 then X (j₁, k.2.1, k.2.2) else X (j₂, τ k.2.1, k.2.2)
  have hpre : (imageAtlas F n ι).chart q ⁻¹' (projTwoViews j₁ j₂ τ ⁻¹' U) =
      Zariski.polyMap φ ⁻¹' ((imageAtlas F n (Fin 2)).chart q' ⁻¹' U) := by
    ext y
    simp only [Set.mem_preimage]
    have hchart : (imageAtlas F n (Fin 2)).chart q' (Zariski.polyMap φ y) =
        projTwoViews j₁ j₂ τ ((imageAtlas F n ι).chart q y) := by
      funext j i
      fin_cases j
      · change projChart (LinearEquiv.refl F (Fin 3 → F)) (q j₁ i)
            (fun k => eval y (X (j₁, i, k))) =
          projChart (LinearEquiv.refl F (Fin 3 → F)) (q j₁ i) (fun k => y (j₁, i, k))
        simp
      · change projChart (LinearEquiv.refl F (Fin 3 → F)) (q j₂ (τ i))
            (fun k => eval y (X (j₂, τ i, k))) =
          projChart (LinearEquiv.refl F (Fin 3 → F)) (q j₂ (τ i)) (fun k => y (j₂, τ i, k))
        simp
    rw [hchart]
  rw [hpre]
  obtain ⟨S, hS⟩ := isOpen_zariski_iff.1 hUq'
  refine isOpen_zariski_iff.2 ⟨(aeval φ) '' S, ?_⟩
  ext y
  simp only [Set.mem_preimage, hS, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]

/-- For any two distinct views `j₁ ≠ j₂` and any permutation `τ` of the lines, projecting `V_{n,m}`
to `(h j₁, h j₂ ∘ τ)` is dominant onto `(Hⁿ)²`. -/
theorem closure_projTwoViews_orderedImage [Infinite F] {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (τ : LinePerm n) :
    @closure _ (imageAtlas F n (Fin 2)).topology
      (projTwoViews j₁ j₂ τ '' orderedImage F n ι) = Set.univ := by
  let := (imageAtlas F n (Fin 2)).topology
  have hsub : twoViewLiftable (stdCam1 F) (stdCam2 F) ⊆
      projTwoViews j₁ j₂ τ '' orderedImage F n ι := by
    intro h hh
    let h' : OrderedData F n (Fin 2) := ![h 0, h 1 ∘ τ.symm]
    have hh' : h' ∈ twoViewLiftable (stdCam1 F) (stdCam2 F) :=
      ⟨hh.1, hh.2.1.comp τ.symm.injective, hh.2.2.1, fun i => hh.2.2.2 (τ.symm i)⟩
    obtain ⟨w, ⟨hv₁, hv₂, heq₁, heq₂⟩, -⟩ := existsUnique_world_of_twoViewLiftable hh'
    let s : Scene F n ι :=
      { world := w
        camera := fun j => if j = j₂ then stdCam2 F else stdCam1 F
        valid := fun j => by by_cases hj : j = j₂ <;> simp [hj, hv₁, hv₂] }
    refine ⟨s.ordered, ⟨s, rfl⟩, ?_⟩
    funext j i
    fin_cases j
    · change (s.valid j₁).ordered i = h 0 i
      have h1 : (s.valid j₁).ordered = hv₁.ordered := by
        funext k; simp only [Valid.ordered, s, hne, ↓reduceIte]
      rw [h1, heq₁]; rfl
    · change (s.valid j₂).ordered (τ i) = h 1 i
      have h2 : (s.valid j₂).ordered = hv₂.ordered := by
        funext k; simp only [Valid.ordered, s, ↓reduceIte]
      rw [h2, heq₂]
      simp [h']
  have hpre : PreirreducibleSpace (OrderedData F n (Fin 2)) :=
    ⟨(isIrreducible_orderedData n (Fin 2)).isPreirreducible⟩
  have hdense : closure (twoViewLiftable (n := n) (stdCam1 F) (stdCam2 F)) = Set.univ :=
    ((isOpen_twoViewLiftable (stdCam1 F) (stdCam2 F)).dense
      (twoViewLiftable_nonempty stdCam1_center_ne_stdCam2)).closure_eq
  exact Set.eq_univ_of_univ_subset (hdense ▸ closure_mono hsub)

/-- For `n ≥ 5`, over any infinite field, on `V_{n,m}` generically no pair of distinct views
`j₁ ≠ j₂` is homography-related under any permutation `τ`, hence every valid lift (even after
permuting lines) has pairwise distinct camera centers. -/
theorem genericOn_distinct_centers_all_pairs [Infinite F] {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    GenericOn (imageAtlas F n ι).topology
      {h | ∀ (j₁ j₂ : ι), j₁ ≠ j₂ → ∀ τ : LinePerm n, ¬ HomographyRelated (h j₁) (h j₂ ∘ τ)}
      (orderedVariety F n ι) := by
  let P : (ι × ι × LinePerm n) → Set (OrderedData F n ι) := fun k =>
    if k.1 = k.2.1 then Set.univ
    else {h | ¬ HomographyRelated (h k.1) (h k.2.1 ∘ k.2.2)}
  have hEach (k : ι × ι × LinePerm n) :
      GenericOn (imageAtlas F n ι).topology (P k) (orderedVariety F n ι) := by
    by_cases h : k.1 = k.2.1
    · simp only [P, h, ↓reduceIte]
      have hne : (orderedVariety F n ι).Nonempty :=
        @IsIrreducible.nonempty _ (imageAtlas F n ι).topology _ isIrreducible_orderedVariety
      exact (GenericOn.self hne).mono (Set.subset_univ _)
    · simp only [P, h, ↓reduceIte]
      have hdom : (Set.univ : Set (OrderedData F n (Fin 2))) ⊆
          @closure _ (imageAtlas F n (Fin 2)).topology
            (projTwoViews k.1 k.2.1 k.2.2 '' orderedVariety F n ι) := by
        rw [← closure_projTwoViews_orderedImage (F := F) (n := n) h k.2.2]
        exact @closure_mono _ (imageAtlas F n (Fin 2)).topology _ _
          (Set.image_mono subset_orderedVariety)
      have hgen2 : GenericOn (imageAtlas F n (Fin 2)).topology (homographyFreeSet hn) Set.univ :=
        ⟨homographyFreeSet hn, isOpen_homographyFreeSet hn,
          by simpa using homographyFreeSet_nonempty (F := F) hn, Set.inter_subset_right⟩
      refine (hgen2.preimage_of_dominant (continuous_projTwoViews k.1 k.2.1 k.2.2)
        (Set.subset_univ _) hdom).mono ?_
      rintro x ⟨-, hx⟩
      exact not_homographyRelated_of_mem_homographyFreeSet hn hx
  refine (GenericOn.iInter isIrreducible_orderedVariety hEach).mono ?_
  rintro h ⟨-, hh⟩ j₁ j₂ hne τ
  have := Set.mem_iInter.1 hh (j₁, j₂, τ)
  simpa [P, hne] using this

end Homography

/-! ### The 7-variable slice of pairs of distinct-center cameras -/

section TwoSlice

/-- Pivot indices for the 7-variable slice of pairs of distinct-center cameras:
`i₀ : Fin 3` is the normalized row of `b` (and zeroed row of `M`), and `(r₀, c₀) : Fin 2 × Fin 3`
is the normalized entry of the remaining two rows of `M`. -/
abbrev TwoPivot := Fin 3 × Fin 2 × Fin 3

/-- The 7 free coordinates of a slice chart: 2 entries of `b` and 5 entries of the remaining two
rows of `M`. -/
abbrev TwoSliceVar := Fin 2 ⊕ Fin 5

theorem card_twoSliceVar : Fintype.card TwoSliceVar = 7 := by decide

/-- First camera matrix `[I₃ | 0]` of the normalized slice. -/
def sliceMat1 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun i j => if j.1 = i.1 then 1 else 0

/-- First camera of the normalized slice, equal to `stdCam1 F`. -/
def sliceCam1 (F : Type*) [Field F] : Camera F := stdCam1 F

theorem sliceCam1_eq : sliceCam1 F = Camera.mk' (sliceMat1 F) (by
    rw [rank_eq_three_iff]
    refine ⟨Fin.castSucc, ?_⟩
    have : (sliceMat1 F).submatrix id Fin.castSucc = 1 := by
      ext i j; simp [sliceMat1, Matrix.one_apply, Fin.ext_iff, eq_comm]
    rw [this, Matrix.det_one]; exact one_ne_zero) := rfl

section SliceCoord

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Column `b` of the second camera in pivot `p`, with `b p.1 = 1` and two free entries. -/
def sliceB (p : TwoPivot) (z : TwoSliceVar → R) : Fin 3 → R :=
  homog (d := 2) p.1 (z ∘ Sum.inl)

/-- The two remaining rows of `M` in pivot `p`, with entry `(p.2.1, p.2.2)` equal to `1` and five
free entries. -/
def sliceM2 (p : TwoPivot) (z : TwoSliceVar → R) : Matrix (Fin 2) (Fin 3) R :=
  Matrix.of fun r c =>
    homog (d := 5) (finProdFinEquiv (p.2.1, p.2.2)) (z ∘ Sum.inr) (finProdFinEquiv (r, c))

/-- The left `3 × 3` block `M` of the second camera in pivot `p`, with row `p.1` equal to zero. -/
def sliceM (p : TwoPivot) (z : TwoSliceVar → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i c => Fin.insertNth (α := fun _ => Fin 3 → R) p.1 0 (fun r => sliceM2 p z r) i c

/-- The second camera matrix `[M | b]` in pivot `p`. -/
def sliceMat2 (p : TwoPivot) (z : TwoSliceVar → R) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun i => Fin.snoc (sliceM p z i) (sliceB p z i)

@[simp]
theorem sliceB_pivot (p : TwoPivot) (z : TwoSliceVar → R) : sliceB p z p.1 = 1 :=
  homog_same p.1 _

@[simp]
theorem sliceB_succAbove (p : TwoPivot) (z : TwoSliceVar → R) (k : Fin 2) :
    sliceB p z (p.1.succAbove k) = z (.inl k) :=
  homog_succAbove p.1 _ k

@[simp]
theorem sliceM_pivot (p : TwoPivot) (z : TwoSliceVar → R) (c : Fin 3) :
    sliceM p z p.1 c = 0 := by
  exact congrFun (Fin.insertNth_apply_same (α := fun _ => Fin 3 → R) p.1 0 (fun r => sliceM2 p z r)) c

@[simp]
theorem sliceM_succAbove (p : TwoPivot) (z : TwoSliceVar → R) (r : Fin 2) (c : Fin 3) :
    sliceM p z (p.1.succAbove r) c = sliceM2 p z r c := by
  exact congrFun
    (Fin.insertNth_apply_succAbove (α := fun _ => Fin 3 → R) p.1 0 (fun r => sliceM2 p z r) r) c

@[simp]
theorem sliceM2_pivot (p : TwoPivot) (z : TwoSliceVar → R) :
    sliceM2 p z p.2.1 p.2.2 = 1 := by
  simp [sliceM2]

@[simp]
theorem sliceMat2_castSucc (p : TwoPivot) (z : TwoSliceVar → R) (i c : Fin 3) :
    sliceMat2 p z i c.castSucc = sliceM p z i c := by
  simp [sliceMat2]

@[simp]
theorem sliceMat2_last (p : TwoPivot) (z : TwoSliceVar → R) (i : Fin 3) :
    sliceMat2 p z i 3 = sliceB p z i := by
  change Fin.snoc (α := fun _ => R) (sliceM p z i) (sliceB p z i) (Fin.last 3) = sliceB p z i
  exact Fin.snoc_last _ _

theorem map_sliceB (f : R →+* S) (p : TwoPivot) (z : TwoSliceVar → R) :
    f ∘ sliceB p z = sliceB p (f ∘ z) := by
  rw [sliceB, map_homog]; rfl

theorem map_sliceM2 (f : R →+* S) (p : TwoPivot) (z : TwoSliceVar → R) :
    (sliceM2 p z).map f = sliceM2 p (f ∘ z) := by
  ext r c
  change f (homog (d := 5) (finProdFinEquiv (p.2.1, p.2.2)) (z ∘ Sum.inr) (finProdFinEquiv (r, c))) = _
  rw [← Function.comp_apply (f := f), map_homog]; rfl

theorem map_sliceM (f : R →+* S) (p : TwoPivot) (z : TwoSliceVar → R) :
    (sliceM p z).map f = sliceM p (f ∘ z) := by
  ext i c
  revert i
  refine (Fin.forall_iff_succAbove p.1).2 ⟨?_, fun r => ?_⟩
  · simp [sliceM_pivot]
  · simp only [Matrix.map_apply, sliceM_succAbove]
    exact congrFun (congrFun (map_sliceM2 f p z) r) c

theorem map_sliceMat2 (f : R →+* S) (p : TwoPivot) (z : TwoSliceVar → R) :
    (sliceMat2 p z).map f = sliceMat2 p (f ∘ z) := by
  ext i j
  refine Fin.lastCases ?_ (fun c => ?_) j
  · change f (sliceMat2 p z i 3) = sliceMat2 p (f ∘ z) i 3
    rw [sliceMat2_last, sliceMat2_last]
    exact congrFun (map_sliceB f p z) i
  · rw [Matrix.map_apply, sliceMat2_castSucc, sliceMat2_castSucc]
    exact congrFun (congrFun (map_sliceM f p z) i) c

end SliceCoord

/-- The rank-3 open domain of the 7-variable slice for pivot `p`. -/
def twoSliceOpen (p : TwoPivot) : Set (TwoSliceVar → F) :=
  {z | (sliceMat2 p z).rank = 3}

theorem isOpen_twoSliceOpen (p : TwoPivot) :
    IsOpen[zariski F TwoSliceVar] (twoSliceOpen (F := F) p) := by
  let := zariski F TwoSliceVar
  have h : twoSliceOpen (F := F) p =
      ⋃ t : Fin 3 → Fin 4, {z | eval z (((sliceMat2 p X).submatrix id t).det) ≠ 0} := by
    ext z
    simp only [twoSliceOpen, Set.mem_ofPred_eq, rank_eq_three_iff, Set.mem_iUnion]
    refine exists_congr fun t => ?_
    rw [RingHom.map_det]
    have hsub : ((eval z).mapMatrix ((sliceMat2 p X).submatrix id t)) =
        (sliceMat2 p z).submatrix id t := by
      ext i j
      exact (congrFun (congrFun (map_sliceMat2 (eval z) p X) i) (t j)).trans (by
        rw [eval_comp_X]; rfl)
    rw [hsub]
  rw [h]
  exact isOpen_iUnion fun t => isOpen_ne_zero _

/-- The second camera in the 7-variable slice. -/
def sliceCam2 (p : TwoPivot) (z : TwoSliceVar → F) (hz : z ∈ twoSliceOpen p) : Camera F :=
  Camera.mk' (sliceMat2 p z) hz

/-- Every point of the slice yields two cameras with distinct centers. -/
theorem sliceCam1_center_ne_sliceCam2 (p : TwoPivot) (z : TwoSliceVar → F)
    (hz : z ∈ twoSliceOpen p) : (sliceCam1 F).center ≠ (sliceCam2 p z hz).center := by
  intro h
  have hmem : (Pi.single 3 (1 : F) : Fin 4 → F) ∈ (sliceCam1 F).center := by
    rw [sliceCam1, stdCam1, Camera.center_mk', LinearMap.mem_ker]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [h] at hmem
  have hz' : (sliceMat2 p z).rank = 3 := hz
  have hcam : sliceCam2 p z hz = Camera.mk' (sliceMat2 p z) hz' := rfl
  rw [hcam, Camera.center_mk', LinearMap.mem_ker] at hmem
  have hp := congrFun hmem p.1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.zero_apply, Pi.smul_apply,
    op_smul_eq_smul, one_smul, Matrix.col_apply] at hp
  have : sliceMat2 p z p.1 3 = 1 := by rw [sliceMat2_last, sliceB_pivot]
  exact one_ne_zero (this.symm.trans hp)

/-- The open domain `twoSliceOpen p` is nonempty over every field. -/
theorem twoSliceOpen_nonempty (p : TwoPivot) : (twoSliceOpen (F := F) p).Nonempty := by
  rcases p with ⟨i₀, r₀, c₀⟩
  let r₁ : Fin 2 := if r₀ = 0 then 1 else 0
  let c₁ : Fin 3 := if c₀ = 0 then 1 else 0
  have hr₁ : r₁ ≠ r₀ := by fin_cases r₀ <;> simp [r₁]
  have hc₁ : c₁ ≠ c₀ := by fin_cases c₀ <;> simp [c₁]
  let idx₁ : Fin 6 := finProdFinEquiv (r₁, c₁)
  let idx₀ : Fin 6 := finProdFinEquiv (r₀, c₀)
  have hidx : idx₁ ≠ idx₀ := fun h => hr₁ (congrArg Prod.fst (finProdFinEquiv.injective h))
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin 5, idx₀.succAbove k₁ = idx₁ :=
    Fin.exists_succAbove_eq hidx
  let z : TwoSliceVar → F := Sum.elim (fun _ => 0) (fun k => if k = k₁ then 1 else 0)
  refine ⟨z, ?_⟩
  rw [twoSliceOpen, Set.mem_ofPred_eq, rank_eq_three_iff]
  let t : Fin 3 → Fin 4 := ![c₀.castSucc, c₁.castSucc, 3]
  refine ⟨t, ?_⟩
  have hMpiv (c : Fin 3) : sliceM (i₀, r₀, c₀) z i₀ c = 0 := sliceM_pivot (i₀, r₀, c₀) z c
  have hBpiv : sliceB (i₀, r₀, c₀) z i₀ = 1 := sliceB_pivot (i₀, r₀, c₀) z
  have hMsa (r : Fin 2) (c : Fin 3) : sliceM (i₀, r₀, c₀) z (i₀.succAbove r) c =
      sliceM2 (i₀, r₀, c₀) z r c := sliceM_succAbove (i₀, r₀, c₀) z r c
  have hBsa (r : Fin 2) : sliceB (i₀, r₀, c₀) z (i₀.succAbove r) = z (.inl r) :=
    sliceB_succAbove (i₀, r₀, c₀) z r
  have hrow0 : ∀ j : Fin 3, (sliceMat2 (i₀, r₀, c₀) z).submatrix id t i₀ j =
      if j = 2 then 1 else 0 := by
    intro j
    fin_cases j <;>
      simp [Matrix.submatrix_apply, t, sliceMat2_castSucc, sliceMat2_last, hMpiv, hBpiv]
  have hM2_val (r : Fin 2) (c : Fin 3) :
      sliceM2 (i₀, r₀, c₀) z r c = if (r, c) = (r₀, c₀) ∨ (r, c) = (r₁, c₁) then 1 else 0 := by
    simp only [sliceM2, Matrix.of_apply]
    by_cases h0 : (r, c) = (r₀, c₀)
    · rw [h0, homog_same]; simp
    · have hne : finProdFinEquiv (r, c) ≠ idx₀ := fun h => h0 (finProdFinEquiv.injective h)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      change homog (d := 5) idx₀ (z ∘ Sum.inr) (finProdFinEquiv (r, c)) = _
      rw [← hk, homog_succAbove]
      simp only [Function.comp_apply, z, Sum.elim_inr, h0, false_or]
      by_cases h1 : (r, c) = (r₁, c₁)
      · have hk_eq : k = k₁ := Fin.succAbove_right_injective (hk.trans (by rw [h1]; exact hk₁.symm))
        simp [h1, hk_eq]
      · have hk_ne : k ≠ k₁ := fun heq => h1 (finProdFinEquiv.injective
          (hk.symm.trans (heq ▸ hk₁)))
        simp [h1, hk_ne]
  have hrow1 : ∀ j : Fin 3,
      (sliceMat2 (i₀, r₀, c₀) z).submatrix id t (i₀.succAbove r₀) j = if j = 0 then 1 else 0 := by
    intro j
    fin_cases j
    · simp [Matrix.submatrix_apply, t, sliceMat2_castSucc, hMsa, hM2_val]
    · simp [Matrix.submatrix_apply, t, sliceMat2_castSucc, hMsa, hM2_val, hc₁, hr₁.symm]
    · simp [Matrix.submatrix_apply, t, sliceMat2_last, hBsa, z]
  have hrow2 : ∀ j : Fin 3,
      (sliceMat2 (i₀, r₀, c₀) z).submatrix id t (i₀.succAbove r₁) j = if j = 1 then 1 else 0 := by
    intro j
    fin_cases j
    · simp [Matrix.submatrix_apply, t, sliceMat2_castSucc, hMsa, hM2_val, hr₁, hc₁.symm]
    · simp [Matrix.submatrix_apply, t, sliceMat2_castSucc, hMsa, hM2_val]
    · simp [Matrix.submatrix_apply, t, sliceMat2_last, hBsa, z]
  exact det_ne_zero_of_mulVec_injective fun v hv => by
    have hv0 := congrFun hv (i₀.succAbove r₀)
    have hv1 := congrFun hv (i₀.succAbove r₁)
    have hv2 := congrFun hv i₀
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow1, hrow2, hrow0,
      Pi.zero_apply] at hv0 hv1 hv2
    have h0 : v 0 = 0 := by simpa using hv0
    have h1 : v 1 = 0 := by simpa using hv1
    have h2 : v 2 = 0 := by simpa using hv2
    ext j; fin_cases j <;> simp [h0, h1, h2]

/-- **Every pair of cameras with distinct centers lies in the `PGL(4, F)`-orbit of the 7-variable
slice for some pivot `p : TwoPivot`.** -/
theorem exists_twoSlice_of_distinct_centers {c₁ c₂ : Camera F} (hdist : c₁.center ≠ c₂.center) :
    ∃ (p : TwoPivot) (z : TwoSliceVar → F) (hz : z ∈ twoSliceOpen p) (g : PGL(4, F)),
      g • c₁ = sliceCam1 F ∧ g • c₂ = sliceCam2 p z hz := by
  -- Step 1: Send `c₁` to `sliceCam1 F = [I₃ | 0]`.
  have hsurj : Function.Surjective c₁.matrix.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact c₁.rank_matrix)
  choose w hw using fun k : Fin 3 => hsurj (Pi.single k 1)
  obtain ⟨w₃, hw₃_ne, hw₃_span⟩ := exists_center_generator c₁
  have hw₃_ker : c₁.matrix *ᵥ w₃ = 0 := by
    have : w₃ ∈ c₁.center := hw₃_span.symm ▸ Submodule.subset_span (Set.mem_singleton w₃)
    exact this
  let H₁ : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i => ![w 0 i, w 1 i, w 2 i, w₃ i]
  have hH₁_mul : c₁.matrix * H₁ = sliceMat1 F := by
    ext r j
    fin_cases j
    · have h0 := congrFun (hw 0) r
      fin_cases r <;> simpa [H₁, sliceMat1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using h0
    · have h1 := congrFun (hw 1) r
      fin_cases r <;> simpa [H₁, sliceMat1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using h1
    · have h2 := congrFun (hw 2) r
      fin_cases r <;> simpa [H₁, sliceMat1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using h2
    · have h3 := congrFun hw₃_ker r
      fin_cases r <;> simpa [H₁, sliceMat1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using h3
  have hH₁_inj : ∀ v : Fin 4 → F, H₁ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hc : c₁.matrix *ᵥ (H₁ *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hH₁_mul] at hc
    have hv0 : v 0 = 0 := by
      have := congrFun hc 0
      simpa [sliceMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
    have hv1 : v 1 = 0 := by
      have := congrFun hc 1
      simpa [sliceMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
    have hv2 : v 2 = 0 := by
      have := congrFun hc 2
      simpa [sliceMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
    have hv3 : v 3 • w₃ = 0 := by
      ext i
      have := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H₁, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv0, hv1, hv2, mul_zero,
        zero_add, Pi.zero_apply] at this
      simpa [mul_comm] using this
    have hv3' : v 3 = 0 := (smul_eq_zero.1 hv3).resolve_right hw₃_ne
    ext j; fin_cases j <;> simp [hv0, hv1, hv2, hv3']
  have hH₁_det : H₁.det ≠ 0 := det_ne_zero_of_mulVec_injective hH₁_inj
  let G₁ : GL (Fin 4) F := (Matrix.GeneralLinearGroup.mkOfDetNeZero H₁ hH₁_det)⁻¹
  have hG₁_inv : (G₁⁻¹).val = H₁ := by simp [G₁]
  have hC₁ : G₁ • c₁ = sliceCam1 F := by
    rw [← c₁.mk'_matrix, Camera.smul_mk', sliceCam1_eq]
    refine (Camera.mk'_eq_iff _ _).2 ⟨1, ?_⟩
    rw [one_smul, hG₁_inv, hH₁_mul]
  -- Step 2: Examine `C₂' = c₂.matrix * H₁ = [M₀ | b₀]`. Since `c₁.center ≠ c₂.center`, `b₀ ≠ 0`.
  let C₂' : Matrix (Fin 3) (Fin 4) F := c₂.matrix * H₁
  have hC₂'_rank : C₂'.rank = 3 := by
    change (c₂.matrix * H₁).rank = 3
    rw [← hG₁_inv, rank_mul_inv, c₂.rank_matrix]
  have hb₀_ne : (fun i => C₂' i 3) ≠ 0 := by
    intro hb0
    apply hdist
    have hmem : w₃ ∈ c₂.center := by
      change c₂.matrix *ᵥ w₃ = 0
      ext i
      have hcol3 : C₂' i 3 = (c₂.matrix *ᵥ w₃) i := by
        simp [C₂', H₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [← hcol3, congrFun hb0 i]
    rw [hw₃_span]
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      ((finrank_span_singleton hw₃_ne).trans c₂.finrank_center.symm)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, C₂' i₀ 3 ≠ 0 := by
    by_contra! h; exact hb₀_ne (funext h)
  -- Step 3: Clear row `i₀` of `M₀` using the residual right action `H₂ = [[I₃, 0], [rᵀ, s]]`.
  let r : Fin 3 → F := fun c => -(C₂' i₀ c.castSucc) / C₂' i₀ 3
  let M' : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i c =>
    C₂' i c.castSucc + C₂' i 3 * r c
  have hM'_row : ∀ c : Fin 3, M' i₀ c = 0 := fun c => by
    simp only [M', Matrix.of_apply, r]
    field_simp [hi₀]; ring
  have hex_rc : ∃ (r₀ : Fin 2) (c₀ : Fin 3), M' (i₀.succAbove r₀) c₀ ≠ 0 := by
    by_contra! h0
    have hM'0 : M' = 0 := by
      ext i c
      revert i
      refine (Fin.forall_iff_succAbove i₀).2 ⟨hM'_row c, fun k => h0 k c⟩
    have hcol : ∀ i (c : Fin 3), C₂' i c.castSucc = -r c * C₂' i 3 := fun i c => by
      have := congrFun (congrFun hM'0 i) c
      simp only [M', Matrix.of_apply, Matrix.zero_apply] at this
      linear_combination this
    have hlt : C₂'.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hle : Submodule.span F (Set.range C₂'.col) ≤ Submodule.span F {C₂'.col 3} := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases (Submodule.subset_span rfl) (fun c => ?_) j
        have hce : C₂'.col c.castSucc = (-r c) • C₂'.col 3 := funext fun i => hcol i c
        rw [hce]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
    omega
  obtain ⟨r₀, c₀, hrc₀⟩ := hex_rc
  let lam : F := (M' (i₀.succAbove r₀) c₀)⁻¹
  have hlam : lam ≠ 0 := inv_ne_zero hrc₀
  let s : F := (lam * C₂' i₀ 3)⁻¹
  have hs : s ≠ 0 := inv_ne_zero (mul_ne_zero hlam hi₀)
  let H₂ : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![r 0, r 1, r 2, s]]
  have hH₂_det : H₂.det ≠ 0 := by
    have hdet : H₂.det = s := by
      rw [Matrix.det_succ_row_zero]
      simp [H₂, Matrix.det_fin_three, Fin.sum_univ_four]
    rw [hdet]; exact hs
  let G₂ : GL (Fin 4) F := (Matrix.GeneralLinearGroup.mkOfDetNeZero H₂ hH₂_det)⁻¹
  have hG₂_inv : (G₂⁻¹).val = H₂ := by simp [G₂]
  have h1_H₂ : sliceMat1 F * H₂ = sliceMat1 F := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sliceMat1, H₂, Matrix.mul_apply, Fin.sum_univ_four]
  have h2_H₂ : ∀ i (c : Fin 3), (C₂' * H₂) i c.castSucc = M' i c := fun i c => by
    fin_cases c <;>
      simp [M', H₂, Matrix.mul_apply, Fin.sum_univ_four]
  have h2_H₂_last : ∀ i, (C₂' * H₂) i 3 = s * C₂' i 3 := fun i => by
    simp [H₂, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
  let p : TwoPivot := (i₀, r₀, c₀)
  let z : TwoSliceVar → F :=
    Sum.elim
      (fun k => lam * s * C₂' (i₀.succAbove k) 3)
      (fun k =>
        let rc := finProdFinEquiv.symm ((finProdFinEquiv (r₀, c₀)).succAbove k)
        lam * M' (i₀.succAbove rc.1) rc.2)
  have hmat_eq : lam • (C₂' * H₂) = sliceMat2 p z := by
    ext i j
    refine Fin.lastCases ?_ (fun c => ?_) j
    · change lam * (C₂' * H₂) i 3 = sliceMat2 p z i 3
      rw [h2_H₂_last, sliceMat2_last]
      revert i
      refine (Fin.forall_iff_succAbove i₀).2 ⟨?_, fun k => ?_⟩
      · rw [sliceB_pivot]; simp only [s]; field_simp [hlam, hi₀]
      · rw [sliceB_succAbove]; simp [z, mul_assoc]
    · simp only [Matrix.smul_apply, smul_eq_mul, h2_H₂, sliceMat2_castSucc]
      revert i
      refine (Fin.forall_iff_succAbove i₀).2 ⟨?_, fun r' => ?_⟩
      · rw [hM'_row, mul_zero, sliceM_pivot]
      · rw [sliceM_succAbove]
        simp only [sliceM2, Matrix.of_apply]
        by_cases hrc : (r', c) = (r₀, c₀)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
          rw [homog_same]; simp [lam, hrc₀]
        · have hne : finProdFinEquiv (r', c) ≠ finProdFinEquiv (r₀, c₀) :=
            fun h => hrc (finProdFinEquiv.injective h)
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
          rw [← hk, homog_succAbove]
          simp only [Function.comp_apply, z, Sum.elim_inr, hk, Equiv.symm_apply_apply]
  have hz_rank : z ∈ twoSliceOpen p := by
    rw [twoSliceOpen, Set.mem_ofPred_eq, ← hmat_eq,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hlam),
      ← hG₂_inv, rank_mul_inv, hC₂'_rank]
  let g : PGL(4, F) := Matrix.ProjGenLinGroup.mk (G₂ * G₁)
  refine ⟨p, z, hz_rank, g, ?_, ?_⟩
  · rw [mk_smul_camera, mul_smul, hC₁, sliceCam1_eq, Camera.smul_mk']
    refine (Camera.mk'_eq_iff _ _).2 ⟨1, ?_⟩
    rw [one_smul, hG₂_inv, h1_H₂]
  · rw [mk_smul_camera, ← c₂.mk'_matrix, Camera.smul_mk', sliceCam2]
    refine (Camera.mk'_eq_iff _ _).2 ⟨Units.mk0 lam⁻¹ (inv_ne_zero hlam), ?_⟩
    rw [mul_inv_rev, Units.val_mul, ← Matrix.mul_assoc, hG₁_inv, hG₂_inv,
      Units.smul_def, Units.val_mk0, ← hmat_eq, inv_smul_smul₀ hlam]

/-- **Rigidity of the 7-variable slice**: within a fixed pivot `p`, two slice pairs are
`PGL(4, F)`-equivalent only if `g = 1` and `z = z'`. -/
theorem twoSlice_rigid (p : TwoPivot) {z z' : TwoSliceVar → F}
    (hz : z ∈ twoSliceOpen p) (hz' : z' ∈ twoSliceOpen p) {g : PGL(4, F)}
    (h1 : g • sliceCam1 F = sliceCam1 F)
    (h2 : g • sliceCam2 p z hz = sliceCam2 p z' hz') : g = 1 ∧ z = z' := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  have hrank1 : (sliceMat1 F).rank = 3 := by
    rw [rank_eq_three_iff]
    refine ⟨Fin.castSucc, ?_⟩
    have : (sliceMat1 F).submatrix id Fin.castSucc = 1 := by
      ext i j; simp [sliceMat1, Matrix.one_apply, Fin.ext_iff, eq_comm]
    rw [this, Matrix.det_one]; exact one_ne_zero
  have h1' : Camera.mk' (sliceMat1 F * (G⁻¹).val) ((rank_mul_inv G (sliceMat1 F)).trans hrank1) =
      Camera.mk' (sliceMat1 F) hrank1 := by
    rw [← Camera.smul_mk' G hrank1, ← sliceCam1_eq, ← mk_smul_camera, h1, sliceCam1_eq]
  have h2' : Camera.mk' (sliceMat2 p z * (G⁻¹).val) ((rank_mul_inv G (sliceMat2 p z)).trans hz) =
      Camera.mk' (sliceMat2 p z') hz' := by
    have hcm : Camera.mk' (sliceMat2 p z) hz = sliceCam2 p z hz := rfl
    rw [← Camera.smul_mk' G hz, hcm, ← mk_smul_camera, h2, sliceCam2]
  obtain ⟨a₁, ha₁⟩ := (Camera.mk'_eq_iff _ _).1 h1'
  obtain ⟨a₂, ha₂⟩ := (Camera.mk'_eq_iff _ _).1 h2'
  -- From `sliceMat1 F * G⁻¹ = a₁ • sliceMat1 F`, the first three rows of `G⁻¹` are `[a₁ I₃ | 0]`.
  let H : Matrix (Fin 4) (Fin 4) F := (G⁻¹).val
  have hH_top (i : Fin 3) (j : Fin 4) : H i.castSucc j = if j = i.castSucc then a₁.val else 0 := by
    have := congrFun (congrFun ha₁ i) j
    have hlhs : (sliceMat1 F * H) i j = H i.castSucc j := by
      fin_cases i <;> simp [sliceMat1, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hlhs] at this
    simpa [sliceMat1, Units.smul_def, Fin.ext_iff, eq_comm] using this.symm
  -- Compute `(sliceMat2 p z * H) i j` for `j = c.castSucc` and `j = 3`.
  have hmul_cast (i c : Fin 3) :
      (sliceMat2 p z * H) i c.castSucc = a₁.val * sliceM p z i c + sliceB p z i * H 3 c.castSucc := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : sliceMat2 p z i (Fin.last 3) * H (Fin.last 3) c.castSucc =
        sliceB p z i * H 3 c.castSucc := by
      change sliceMat2 p z i 3 * H 3 c.castSucc = _; rw [sliceMat2_last]
    have hsum : ∑ k : Fin 3, sliceMat2 p z i k.castSucc * H k.castSucc c.castSucc =
        a₁.val * sliceM p z i c := by
      simp [hH_top, sliceMat2_castSucc, mul_comm]
    rw [hsum, hlast]
  have hmul_last (i : Fin 3) : (sliceMat2 p z * H) i 3 = sliceB p z i * H 3 3 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    have h0 : H 0 3 = 0 := by simpa using hH_top 0 3
    have h1' : H 1 3 = 0 := by simpa using hH_top 1 3
    have h2' : H 2 3 = 0 := by simpa using hH_top 2 3
    have hs3 : sliceMat2 p z i 3 = sliceB p z i := sliceMat2_last p z i
    simp [h0, h1', h2', hs3]
  -- Row `p.1` of `M` is zero on both sides, so `H 3 c.castSucc = 0` for all `c : Fin 3`.
  have hH_bot_left (c : Fin 3) : H 3 c.castSucc = 0 := by
    have := congrFun (congrFun ha₂ p.1) c.castSucc
    change a₂.val * sliceMat2 p z' p.1 c.castSucc = (sliceMat2 p z * H) p.1 c.castSucc at this
    rw [sliceMat2_castSucc, sliceM_pivot, mul_zero, hmul_cast, sliceM_pivot, mul_zero, zero_add,
      sliceB_pivot, one_mul] at this
    exact this.symm
  -- Entry `(p.1.succAbove p.2.1, p.2.2.castSucc)` of `M` is `1` on both sides, so `a₂ = a₁`.
  have ha_eq : a₂.val = a₁.val := by
    have := congrFun (congrFun ha₂ (p.1.succAbove p.2.1)) p.2.2.castSucc
    change a₂.val * sliceMat2 p z' _ _ = (sliceMat2 p z * H) _ _ at this
    rw [sliceMat2_castSucc, sliceM_succAbove, sliceM2_pivot, mul_one, hmul_cast, sliceM_succAbove,
      sliceM2_pivot, mul_one, hH_bot_left, mul_zero, add_zero] at this
    exact this
  -- Entry `(p.1, 3)` is `1` on both sides, so `H 3 3 = a₂ = a₁`.
  have hH_bot_right : H 3 3 = a₁.val := by
    have := congrFun (congrFun ha₂ p.1) 3
    change a₂.val * sliceMat2 p z' p.1 3 = (sliceMat2 p z * H) p.1 3 at this
    rw [sliceMat2_last, sliceB_pivot, mul_one, hmul_last, sliceB_pivot, one_mul, ha_eq] at this
    exact this.symm
  -- Hence `H = a₁ • I₄`, so `G` is scalar and `mk G = 1`.
  have hH_eq : H = a₁.val • (1 : Matrix (Fin 4) (Fin 4) F) := by
    ext i j
    refine Fin.lastCases ?_ (fun r => ?_) i
    · refine Fin.lastCases ?_ (fun c => ?_) j
      · change H 3 3 = a₁.val * (1 : Matrix (Fin 4) (Fin 4) F) 3 3
        simp [hH_bot_right]
      · change H 3 c.castSucc = a₁.val * (1 : Matrix (Fin 4) (Fin 4) F) 3 c.castSucc
        have hne : (3 : Fin 4) ≠ c.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last c)
        simp [hH_bot_left, hne]
    · rw [hH_top r j]
      by_cases hij : j = r.castSucc <;> simp [hij, eq_comm]
  have hG : G = Matrix.GeneralLinearGroup.scalar (Fin 4) a₁⁻¹ := by
    apply inv_injective; apply Units.ext
    rw [show (G⁻¹).val = H from rfl, hH_eq, ← map_inv, inv_inv,
      Matrix.GeneralLinearGroup.coe_scalar]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hg1 : Matrix.ProjGenLinGroup.mk G = 1 := by
    rw [hG, Matrix.ProjGenLinGroup.mk_scalar]
  refine ⟨hg1, ?_⟩
  -- Finally read off `z = z'` from `a₂ • sliceMat2 p z' = sliceMat2 p z * (a₁ • I₄) = a₁ • sliceMat2 p z`.
  have hmat : sliceMat2 p z' = sliceMat2 p z := by
    have hsm : a₁.val • sliceMat2 p z' = a₁.val • sliceMat2 p z := by
      calc a₁.val • sliceMat2 p z' = a₂.val • sliceMat2 p z' := by rw [ha_eq]
      _ = sliceMat2 p z * H := ha₂
      _ = a₁.val • sliceMat2 p z := by rw [hH_eq, Matrix.mul_smul, Matrix.mul_one]
    exact smul_right_injective (Matrix (Fin 3) (Fin 4) F) a₁.ne_zero hsm
  funext k
  rcases k with k | k
  · have := congrFun (congrFun hmat (p.1.succAbove k)) 3
    simpa [sliceMat2_last, sliceB_succAbove] using this.symm
  · let rc := (finProdFinEquiv (m := 2) (n := 3)).symm
      ((finProdFinEquiv (m := 2) (n := 3) (p.2.1, p.2.2)).succAbove k)
    have := congrFun (congrFun hmat (p.1.succAbove rc.1)) rc.2.castSucc
    simp only [sliceMat2_castSucc, sliceM_succAbove, sliceM2, Matrix.of_apply, Prod.mk.eta, rc,
      Equiv.apply_symm_apply, homog_succAbove, Function.comp_apply] at this
    exact this.symm

/-- Every scene whose views `j₁, j₂` have distinct centers can be moved by `PGL(4, F)` into a
7-variable slice. -/
theorem exists_twoSlice_scene {n : ℕ} {ι : Type*} {s : Scene F n ι} {j₁ j₂ : ι}
    (hdist : (s.camera j₁).center ≠ (s.camera j₂).center) :
    ∃ (p : TwoPivot) (z : TwoSliceVar → F) (hz : z ∈ twoSliceOpen p) (g : PGL(4, F)),
      (g • s).camera j₁ = sliceCam1 F ∧ (g • s).camera j₂ = sliceCam2 p z hz :=
  exists_twoSlice_of_distinct_centers hdist

/-- In `matAtlas F`, `sliceCam2 p z hz` lies in the chart with pivot `finProdFinEquiv (p.1, 3)`
with polynomial coordinates in `z`. -/
theorem sliceCam2_mem_range_matAtlas (p : TwoPivot) (z : TwoSliceVar → F)
    (hz : z ∈ twoSliceOpen p) :
    (sliceCam2 p z hz).point =
      (matAtlas F).chart (finProdFinEquiv (p.1, (3 : Fin 4)))
        (fun k => (matEquiv F).symm (sliceMat2 p z)
          ((finProdFinEquiv (p.1, (3 : Fin 4))).succAbove k)) := by
  change Projectivization.mk F (sliceMat2 p z) _ =
    projChart (matEquiv F) (finProdFinEquiv (p.1, (3 : Fin 4))) _
  have h1 : (matEquiv F).symm (sliceMat2 p z) (finProdFinEquiv (p.1, (3 : Fin 4))) = 1 := by
    simp [matEquiv]
  have h2 := projChart_div (matEquiv F)
    (v := (matEquiv F).symm (sliceMat2 p z))
    (by rw [(matEquiv F).apply_symm_apply]; exact Camera.ne_zero_of_rank hz)
    (r := finProdFinEquiv (p.1, (3 : Fin 4))) (by rw [h1]; exact one_ne_zero)
  simpa [h1, (matEquiv F).apply_symm_apply] using h2.symm

end TwoSlice

/-! ### Coplanar back-projection strata (`t ≤ 2`) and 7-dimensional two-view fiber -/

section TwoFiber

/-! #### Chart coordinates of a line inside one or two planes -/

/-- The frame of `lineChart p_w a_w` lies inside the hyperplane `a ⬝ᵥ v = 0`. -/
def lineInPlane (a : Fin 4 → F) (p_w : Equiv.Perm (Fin 4)) (a_w : Fin 2 × Fin 2 → F) : Prop :=
  a ⬝ᵥ lineU p_w a_w = 0 ∧ a ⬝ᵥ lineV p_w a_w = 0

theorem lineChart_le_ker_iff (a : Fin 4 → F) (p_w : Equiv.Perm (Fin 4))
    (a_w : Fin 2 × Fin 2 → F) :
    (lineChart p_w a_w).space ≤ LinearMap.ker (dotProductBilin F F a) ↔
      lineInPlane a p_w a_w := by
  rw [← lineChart_isBasis p_w a_w, Submodule.span_le]
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · rintro ⟨hu, hv⟩ x (rfl | rfl)
    exacts [hu, hv]

private theorem dot_lineU_eq (a : Fin 4 → F) (p_w : Equiv.Perm (Fin 4))
    (a_w : Fin 2 × Fin 2 → F) :
    a ⬝ᵥ lineU p_w a_w =
      a (p_w 0) + a (p_w 2) * a_w (0, 0) + a (p_w 3) * a_w (1, 0) := by
  rw [dotProduct, ← Equiv.sum_comp p_w, Fin.sum_univ_four]
  simp only [lineU, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem dot_lineV_eq (a : Fin 4 → F) (p_w : Equiv.Perm (Fin 4))
    (a_w : Fin 2 × Fin 2 → F) :
    a ⬝ᵥ lineV p_w a_w =
      a (p_w 1) + a (p_w 2) * a_w (0, 1) + a (p_w 3) * a_w (1, 1) := by
  rw [dotProduct, ← Equiv.sum_comp p_w, Fin.sum_univ_four]
  simp only [lineV, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- A line inside a hyperplane `a ⬝ᵥ v = 0` (`a ≠ 0`) forces `a (p_w 2) ≠ 0 ∨ a (p_w 3) ≠ 0`,
and its four chart coordinates are affine-linear in two free parameters. -/
theorem lineInPlane_pivot_ne_zero {a : Fin 4 → F} (ha : a ≠ 0)
    {p_w : Equiv.Perm (Fin 4)} {a_w : Fin 2 × Fin 2 → F} (h : lineInPlane a p_w a_w) :
    a (p_w 2) ≠ 0 ∨ a (p_w 3) ≠ 0 := by
  by_contra h0
  push Not at h0
  have hu := h.1; rw [dot_lineU_eq, h0.1, h0.2] at hu
  have hv := h.2; rw [dot_lineV_eq, h0.1, h0.2] at hv
  apply ha
  funext i
  obtain ⟨j, rfl⟩ := p_w.surjective i
  fin_cases j
  · simpa using hu
  · simpa using hv
  · exact h0.1
  · exact h0.2

/-- **2×2 Cramer's rule for a line at the intersection of two distinct planes**:
if `a ≠ 0`, `c ≠ 0`, `ker(a ⬝ᵥ ·) ≠ ker(c ⬝ᵥ ·)` and `lineChart p_w a_w` lies in both, then the
determinant `Δ = a(p_w 2) c(p_w 3) - a(p_w 3) c(p_w 2)` is nonzero and all four coordinates of
`a_w` are rational functions of `(a, c)` with denominator `Δ`. -/
theorem lineInPlane_cramer {a c : Fin 4 → F} (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (hne : LinearMap.ker (dotProductBilin F F a) ≠ LinearMap.ker (dotProductBilin F F c))
    {p_w : Equiv.Perm (Fin 4)} {a_w : Fin 2 × Fin 2 → F}
    (ha : lineInPlane a p_w a_w) (hc : lineInPlane c p_w a_w) :
    let Δ := a (p_w 2) * c (p_w 3) - a (p_w 3) * c (p_w 2)
    Δ ≠ 0 ∧
      a_w (0, 0) = (a (p_w 3) * c (p_w 0) - a (p_w 0) * c (p_w 3)) / Δ ∧
      a_w (1, 0) = (a (p_w 0) * c (p_w 2) - a (p_w 2) * c (p_w 0)) / Δ ∧
      a_w (0, 1) = (a (p_w 3) * c (p_w 1) - a (p_w 1) * c (p_w 3)) / Δ ∧
      a_w (1, 1) = (a (p_w 1) * c (p_w 2) - a (p_w 2) * c (p_w 1)) / Δ := by
  intro Δ
  have hΔ : Δ ≠ 0 := by
    intro h0
    obtain ⟨t₂, t₃, ht_ne, ht_a, ht_c⟩ : ∃ t₂ t₃ : F, (t₂ ≠ 0 ∨ t₃ ≠ 0) ∧
        a (p_w 2) * t₂ + a (p_w 3) * t₃ = 0 ∧ c (p_w 2) * t₂ + c (p_w 3) * t₃ = 0 := by
      by_cases ha23 : a (p_w 2) ≠ 0 ∨ a (p_w 3) ≠ 0
      · refine ⟨a (p_w 3), -a (p_w 2), ?_, by ring, by linear_combination -h0⟩
        rcases ha23 with h2 | h3
        · exact .inr (neg_ne_zero.2 h2)
        · exact .inl h3
      · push Not at ha23
        by_cases hc23 : c (p_w 2) ≠ 0 ∨ c (p_w 3) ≠ 0
        · refine ⟨c (p_w 3), -c (p_w 2), ?_, by simp [ha23.1, ha23.2], by ring⟩
          rcases hc23 with h2 | h3
          · exact .inr (neg_ne_zero.2 h2)
          · exact .inl h3
        · push Not at hc23
          exact ⟨1, 0, .inl one_ne_zero, by simp [ha23.1, ha23.2], by simp [hc23.1, hc23.2]⟩
    let w : Fin 4 → F := fun i => ![0, 0, t₂, t₃] (p_w.symm i)
    have hw_ne : w ≠ 0 := fun hw0 => by
      have h2 : w (p_w 2) = 0 := congrFun hw0 (p_w 2)
      have h3 : w (p_w 3) = 0 := congrFun hw0 (p_w 3)
      simp only [w, Equiv.symm_apply_apply, Matrix.cons_val] at h2 h3
      exact ht_ne.elim (fun h => h h2) (fun h => h h3)
    have hwa : a ⬝ᵥ w = 0 := by
      rw [dotProduct, ← Equiv.sum_comp p_w, Fin.sum_univ_four]
      simp only [w, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_add]
      exact ht_a
    have hwc : c ⬝ᵥ w = 0 := by
      rw [dotProduct, ← Equiv.sum_comp p_w, Fin.sum_univ_four]
      simp only [w, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_add]
      exact ht_c
    have hker_dim (v : Fin 4 → F) (hv : v ≠ 0) :
        finrank F (LinearMap.ker (dotProductBilin F F v)) = 3 :=
      finrank_ker_dotProductBilin hv
    let Ka := LinearMap.ker (dotProductBilin F F a)
    let Kc := LinearMap.ker (dotProductBilin F F c)
    have hlt : Ka < Ka ⊔ Kc := lt_of_le_of_ne le_sup_left fun heq => by
      have hle_ca : Kc ≤ Ka := heq ▸ (le_sup_right : Kc ≤ Ka ⊔ Kc)
      exact hne (Submodule.eq_of_le_of_finrank_eq hle_ca
        ((hker_dim c hc0).trans (hker_dim a ha0).symm)).symm
    have hsup : Ka ⊔ Kc = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hgt : 3 < finrank F (Ka ⊔ Kc : Submodule F (Fin 4 → F)) :=
        (hker_dim a ha0) ▸ Submodule.finrank_lt_finrank_of_lt hlt
      have hle : finrank F (Ka ⊔ Kc : Submodule F (Fin 4 → F)) ≤ 4 :=
        (Submodule.finrank_le _).trans (by rw [finrank_fin_fun])
      rw [finrank_fin_fun]; omega
    have hinf_dim : finrank F (Ka ⊓ Kc : Submodule F (Fin 4 → F)) = 2 := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq Ka Kc
      rw [hsup, finrank_top, finrank_fin_fun, hker_dim a ha0, hker_dim c hc0] at hd
      omega
    have hle : (lineChart p_w a_w).space ≤ Ka ⊓ Kc :=
      le_inf ((lineChart_le_ker_iff a p_w a_w).2 ha) ((lineChart_le_ker_iff c p_w a_w).2 hc)
    have heq_sub : (lineChart p_w a_w).space = Ka ⊓ Kc :=
      Submodule.eq_of_le_of_finrank_eq hle ((lineChart p_w a_w).finrank_eq.trans hinf_dim.symm)
    have hw_mem : w ∈ (lineChart p_w a_w).space := by
      rw [heq_sub]; exact ⟨hwa, hwc⟩
    rw [← lineChart_isBasis p_w a_w] at hw_mem
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hw_mem
    have h0' := congrFun hαβ (p_w 0)
    have h1' := congrFun hαβ (p_w 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineU_zero, lineV_zero, lineU_one,
      lineV_one, mul_one, mul_zero, add_zero, zero_add, w, Equiv.symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    rw [h0', h1', zero_smul, zero_smul, add_zero] at hαβ
    exact hw_ne hαβ.symm
  have hau := ha.1; rw [dot_lineU_eq] at hau
  have hcu := hc.1; rw [dot_lineU_eq] at hcu
  have hav := ha.2; rw [dot_lineV_eq] at hav
  have hcv := hc.2; rw [dot_lineV_eq] at hcv
  refine ⟨hΔ, ?_, ?_, ?_, ?_⟩ <;> (rw [eq_div_iff hΔ]; first
    | linear_combination c (p_w 3) * hau - a (p_w 3) * hcu
    | linear_combination a (p_w 2) * hcu - c (p_w 2) * hau
    | linear_combination c (p_w 3) * hav - a (p_w 3) * hcv
    | linear_combination a (p_w 2) * hcv - c (p_w 2) * hav)

/-- Conversely, when `Δ ≠ 0`, the four Cramer coordinates satisfy `lineInPlane a` and
`lineInPlane c`. -/
theorem lineInPlane_of_cramer {a c : Fin 4 → F} {p_w : Equiv.Perm (Fin 4)}
    (hΔ : a (p_w 2) * c (p_w 3) - a (p_w 3) * c (p_w 2) ≠ 0) :
    let Δ := a (p_w 2) * c (p_w 3) - a (p_w 3) * c (p_w 2)
    let a_w : Fin 2 × Fin 2 → F := fun k =>
      match k with
      | (0, 0) => (a (p_w 3) * c (p_w 0) - a (p_w 0) * c (p_w 3)) / Δ
      | (1, 0) => (a (p_w 0) * c (p_w 2) - a (p_w 2) * c (p_w 0)) / Δ
      | (0, 1) => (a (p_w 3) * c (p_w 1) - a (p_w 1) * c (p_w 3)) / Δ
      | (1, 1) => (a (p_w 1) * c (p_w 2) - a (p_w 2) * c (p_w 1)) / Δ
    lineInPlane a p_w a_w ∧ lineInPlane c p_w a_w := by
  intro Δ a_w
  have hΔ' : Δ ≠ 0 := hΔ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [dot_lineU_eq]; simp only [a_w]; field_simp [hΔ']; dsimp only [Δ]; ring
  · rw [dot_lineV_eq]; simp only [a_w]; field_simp [hΔ']; dsimp only [Δ]; ring
  · rw [dot_lineU_eq]; simp only [a_w]; field_simp [hΔ']; dsimp only [Δ]; ring
  · rw [dot_lineV_eq]; simp only [a_w]; field_simp [hΔ']; dsimp only [Δ]; ring

/-! #### General two-view data and the 7-dimensional reconstruction fiber -/

/-- General ordered two-view data (`n ≥ 5`): pairwise distinct in each view, every triple of lines
in view 2 linearly independent, and homography-free (so no coincident-center lift exists). -/
def GeneralTwoViewData {n : ℕ} (hn : 5 ≤ n) : Set (OrderedData F n (Fin 2)) :=
  {h | Function.Injective (h 0) ∧ Function.Injective (h 1) ∧
    (∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      det3 (h 1 i₁).rep (h 1 i₂).rep (h 1 i₃).rep ≠ 0) ∧
    h ∈ homographyFreeSet hn}

theorem isOpen_generalTwoViewData {n : ℕ} (hn : 5 ≤ n) :
    IsOpen[(imageAtlas F n (Fin 2)).topology] (GeneralTwoViewData (F := F) hn) := by
  let := (imageAtlas F n (Fin 2)).topology
  have h1 : IsOpen {h : OrderedData F n (Fin 2) |
      Function.Injective (h 0) ∧ Function.Injective (h 1) ∧
      ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        det3 (h 1 i₁).rep (h 1 i₂).rep (h 1 i₃).rep ≠ 0} := by
    refine (imageAtlas F n (Fin 2)).isOpen_iff.2 fun q => ?_
    let := zariski F (ImageVar n (Fin 2))
    let vec (j : Fin 2) (i : Fin n) : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F :=
      homog (d := 2) (q j i) (fun k => X (j, i, k))
    have hvec (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
        eval y ∘ vec j i = homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
      rw [map_homog]; congr 1; funext k; simp
    have hrep_prop (y : ImageVar n (Fin 2) → F) (j : Fin 2) (i : Fin n) :
        ∃ a : Fˣ, a.val • ((imageAtlas F n (Fin 2)).chart q y j i).rep = eval y ∘ vec j i := by
      rw [hvec]; exact imageAtlas_chart_rep q y j i
    have hne_cross (j : Fin 2) (i₁ i₂ : Fin n) :
        IsOpen {y : ImageVar n (Fin 2) → F | eval y ∘ (vec j i₁ ⨯₃ vec j i₂) ≠ 0} := by
      have : {y : ImageVar n (Fin 2) → F | eval y ∘ (vec j i₁ ⨯₃ vec j i₂) ≠ 0} =
          ⋃ k : Fin 3, {y | eval y ((vec j i₁ ⨯₃ vec j i₂) k) ≠ 0} := by
        ext y; simp [_root_.funext_iff]
      rw [this]; exact isOpen_iUnion fun k => isOpen_ne_zero _
    have hinj_iff (y : ImageVar n (Fin 2) → F) (j : Fin 2) :
        Function.Injective ((imageAtlas F n (Fin 2)).chart q y j) ↔
          ∀ i₁ i₂, i₁ ≠ i₂ → eval y ∘ (vec j i₁ ⨯₃ vec j i₂) ≠ 0 := by
      constructor
      · intro hinj i₁ i₂ hne
        rw [map_cross]
        obtain ⟨a₁, ha₁⟩ := hrep_prop y j i₁
        obtain ⟨a₂, ha₂⟩ := hrep_prop y j i₂
        rw [← ha₁, ← ha₂]
        have hli : LinearIndependent F
            ![((imageAtlas F n (Fin 2)).chart q y j i₁).rep,
              ((imageAtlas F n (Fin 2)).chart q y j i₂).rep] := by
          rw [← Projectivization.independent_mk_iff_LinearIndependent
              (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _),
            Projectivization.mk_rep, Projectivization.mk_rep,
            Projectivization.independent_pair_iff_ne]
          exact hinj.ne hne
        have hcr := crossProduct_ne_zero_iff_linearIndependent.2 hli
        intro h0
        have : (a₁.val * a₂.val) • (((imageAtlas F n (Fin 2)).chart q y j i₁).rep ⨯₃
            ((imageAtlas F n (Fin 2)).chart q y j i₂).rep) = 0 := by
          simpa [map_smul, smul_smul] using h0
        exact hcr ((smul_eq_zero.1 this).resolve_left (mul_ne_zero a₁.ne_zero a₂.ne_zero))
      · intro hcr i₁ i₂ heq
        by_contra hne
        obtain ⟨a₁, ha₁⟩ := hrep_prop y j i₁
        obtain ⟨a₂, ha₂⟩ := hrep_prop y j i₂
        have h0 := hcr i₁ i₂ hne
        rw [map_cross, ← ha₁, ← ha₂, heq] at h0
        apply h0; ext k; fin_cases k <;> simp
    have hdet_iff (y : ImageVar n (Fin 2) → F) (i₁ i₂ i₃ : Fin n) :
        det3 ((imageAtlas F n (Fin 2)).chart q y 1 i₁).rep
             ((imageAtlas F n (Fin 2)).chart q y 1 i₂).rep
             ((imageAtlas F n (Fin 2)).chart q y 1 i₃).rep ≠ 0 ↔
        eval y (det3 (vec 1 i₁) (vec 1 i₂) (vec 1 i₃)) ≠ 0 := by
      obtain ⟨a₁, ha₁⟩ := hrep_prop y 1 i₁
      obtain ⟨a₂, ha₂⟩ := hrep_prop y 1 i₂
      obtain ⟨a₃, ha₃⟩ := hrep_prop y 1 i₃
      have hsm : det3 (a₁.val • ((imageAtlas F n (Fin 2)).chart q y 1 i₁).rep)
          (a₂.val • ((imageAtlas F n (Fin 2)).chart q y 1 i₂).rep)
          (a₃.val • ((imageAtlas F n (Fin 2)).chart q y 1 i₃).rep) =
          (a₁.val * a₂.val * a₃.val) *
          det3 ((imageAtlas F n (Fin 2)).chart q y 1 i₁).rep
               ((imageAtlas F n (Fin 2)).chart q y 1 i₂).rep
               ((imageAtlas F n (Fin 2)).chart q y 1 i₃).rep := by
        simp [det3, Matrix.det_fin_three]; ring
      rw [map_det3, ← ha₁, ← ha₂, ← ha₃, hsm, mul_ne_zero_iff,
        and_iff_right (mul_ne_zero (mul_ne_zero a₁.ne_zero a₂.ne_zero) a₃.ne_zero)]
    have hpre : (imageAtlas F n (Fin 2)).chart q ⁻¹' {h : OrderedData F n (Fin 2) |
          Function.Injective (h 0) ∧ Function.Injective (h 1) ∧
          ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
            det3 (h 1 i₁).rep (h 1 i₂).rep (h 1 i₃).rep ≠ 0} =
        (⋂ i₁, ⋂ i₂, ⋂ _ : i₁ ≠ i₂, {y | eval y ∘ (vec 0 i₁ ⨯₃ vec 0 i₂) ≠ 0}) ∩
        (⋂ i₁, ⋂ i₂, ⋂ _ : i₁ ≠ i₂, {y | eval y ∘ (vec 1 i₁ ⨯₃ vec 1 i₂) ≠ 0}) ∩
        (⋂ i₁, ⋂ i₂, ⋂ i₃, ⋂ _ : i₁ ≠ i₂, ⋂ _ : i₁ ≠ i₃, ⋂ _ : i₂ ≠ i₃,
          {y | eval y (det3 (vec 1 i₁) (vec 1 i₂) (vec 1 i₃)) ≠ 0}) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        hinj_iff, hdet_iff]
      tauto
    rw [hpre]
    exact ((isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
        isOpen_iInter_of_finite fun _ => hne_cross 0 i₁ i₂).inter
      (isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
        isOpen_iInter_of_finite fun _ => hne_cross 1 i₁ i₂)).inter
      (isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
        isOpen_iInter_of_finite fun i₃ => isOpen_iInter_of_finite fun _ =>
          isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_ne_zero _)
  have heq : GeneralTwoViewData (F := F) hn =
      {h : OrderedData F n (Fin 2) |
        Function.Injective (h 0) ∧ Function.Injective (h 1) ∧
        ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          det3 (h 1 i₁).rep (h 1 i₂).rep (h 1 i₃).rep ≠ 0} ∩ homographyFreeSet hn := by
    ext h; simp [GeneralTwoViewData, and_assoc]
  rw [heq]
  exact h1.inter (isOpen_homographyFreeSet hn)

/-- Over an infinite field, `GeneralTwoViewData` is nonempty for `n ≥ 5`. -/
theorem generalTwoViewData_nonempty [Infinite F] {n : ℕ} (hn : 5 ≤ n) :
    (GeneralTwoViewData (F := F) hn).Nonempty := by
  -- Use irreducibility of `(Hⁿ)²` to intersect: `twoViewLiftable`, `homographyFreeSet`, and
  -- for each distinct triple `(i₁, i₂, i₃)` the open condition `det3 (h 1 i₁) (h 1 i₂) (h 1 i₃) ≠ 0`.
  have hirr := isIrreducible_orderedData (F := F) n (Fin 2)
  have h1 : GenericOn (imageAtlas F n (Fin 2)).topology
      (twoViewLiftable (stdCam1 F) (stdCam2 F)) Set.univ :=
    GenericOn.of_isOpen (isOpen_twoViewLiftable _ _)
      (by simpa using twoViewLiftable_nonempty (n := n) stdCam1_center_ne_stdCam2)
  have h2 : GenericOn (imageAtlas F n (Fin 2)).topology (homographyFreeSet hn) Set.univ :=
    GenericOn.of_isOpen (isOpen_homographyFreeSet hn)
      (by simpa using homographyFreeSet_nonempty (F := F) hn)
  let T (k : Fin n × Fin n × Fin n) : Set (OrderedData F n (Fin 2)) :=
    if k.1 ≠ k.2.1 ∧ k.1 ≠ k.2.2 ∧ k.2.1 ≠ k.2.2 then
      {h | det3 (h 1 k.1).rep (h 1 k.2.1).rep (h 1 k.2.2).rep ≠ 0}
    else Set.univ
  have hT (k : Fin n × Fin n × Fin n) :
      GenericOn (imageAtlas F n (Fin 2)).topology (T k) Set.univ := by
    dsimp only [T]
    split_ifs with hk
    · have hopen : IsOpen[(imageAtlas F n (Fin 2)).topology]
          {h : OrderedData F n (Fin 2) | det3 (h 1 k.1).rep (h 1 k.2.1).rep (h 1 k.2.2).rep ≠ 0} := by
        refine (imageAtlas F n (Fin 2)).isOpen_iff.2 fun q => ?_
        let vec (i : Fin n) : Fin 3 → MvPolynomial (ImageVar n (Fin 2)) F :=
          homog (d := 2) (q 1 i) (fun r => X (1, i, r))
        convert isOpen_ne_zero (det3 (vec k.1) (vec k.2.1) (vec k.2.2)) using 1
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hrep (i : Fin n) : ∃ a : Fˣ,
            a.val • ((imageAtlas F n (Fin 2)).chart q y 1 i).rep = eval y ∘ vec i := by
          have : eval y ∘ vec i = homog (d := 2) (q 1 i) (fun r => y (1, i, r)) := by
            rw [map_homog]; congr 1; funext r; simp
          rw [this]; exact imageAtlas_chart_rep q y 1 i
        obtain ⟨a₁, ha₁⟩ := hrep k.1
        obtain ⟨a₂, ha₂⟩ := hrep k.2.1
        obtain ⟨a₃, ha₃⟩ := hrep k.2.2
        have hsm : det3 (a₁.val • ((imageAtlas F n (Fin 2)).chart q y 1 k.1).rep)
            (a₂.val • ((imageAtlas F n (Fin 2)).chart q y 1 k.2.1).rep)
            (a₃.val • ((imageAtlas F n (Fin 2)).chart q y 1 k.2.2).rep) =
            (a₁.val * a₂.val * a₃.val) *
            det3 ((imageAtlas F n (Fin 2)).chart q y 1 k.1).rep
                 ((imageAtlas F n (Fin 2)).chart q y 1 k.2.1).rep
                 ((imageAtlas F n (Fin 2)).chart q y 1 k.2.2).rep := by
          simp [det3, Matrix.det_fin_three]; ring
        rw [map_det3, ← ha₁, ← ha₂, ← ha₃, hsm, mul_ne_zero_iff,
          and_iff_right (mul_ne_zero (mul_ne_zero a₁.ne_zero a₂.ne_zero) a₃.ne_zero)]
      have hne : {h : OrderedData F n (Fin 2) |
          det3 (h 1 k.1).rep (h 1 k.2.1).rep (h 1 k.2.2).rep ≠ 0}.Nonempty := by
        let e0 : ImageLine F := Projectivization.mk F ![1, 0, 0] (by intro h; simpa using congrFun h 0)
        let e1 : ImageLine F := Projectivization.mk F ![0, 1, 0] (by intro h; simpa using congrFun h 1)
        let e2 : ImageLine F := Projectivization.mk F ![0, 0, 1] (by intro h; simpa using congrFun h 2)
        let f : Fin n → ImageLine F := fun i =>
          if i = k.1 then e0 else if i = k.2.1 then e1 else e2
        refine ⟨![f, f], ?_⟩
        have hf1 : f k.1 = e0 := by simp [f]
        have hf2 : f k.2.1 = e1 := by simp [f, hk.1.symm]
        have hf3 : f k.2.2 = e2 := by simp [f, hk.2.1.symm, hk.2.2.symm]
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero, hf1, hf2, hf3]
        obtain ⟨a₁, ha₁⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 e0.mk_rep.symm
        obtain ⟨a₂, ha₂⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 e1.mk_rep.symm
        obtain ⟨a₃, ha₃⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 e2.mk_rep.symm
        intro h0
        have hsm : det3 (a₁.val • e0.rep) (a₂.val • e1.rep) (a₃.val • e2.rep) =
            (a₁.val * a₂.val * a₃.val) * det3 e0.rep e1.rep e2.rep := by
          simp [det3, Matrix.det_fin_three]; ring
        have ha1' : a₁.val • e0.rep = ![1, 0, 0] := ha₁
        have ha2' : a₂.val • e1.rep = ![0, 1, 0] := ha₂
        have ha3' : a₃.val • e2.rep = ![0, 0, 1] := ha₃
        rw [ha1', ha2', ha3', h0, mul_zero] at hsm
        simp [det3, Matrix.det_fin_three] at hsm
      exact GenericOn.of_isOpen hopen ⟨hne.some, trivial, hne.some_mem⟩
    · exact (GenericOn.self (@IsIrreducible.nonempty _ (imageAtlas F n (Fin 2)).topology _ hirr)).mono
        (Set.subset_univ _)
  have hgen := (h1.inter hirr h2).inter hirr (GenericOn.iInter hirr hT)
  obtain ⟨h, -, ⟨h_lift, h_hf⟩, h_T⟩ := hgen.nonempty
  refine ⟨h, h_lift.1, h_lift.2.1, fun i₁ i₂ i₃ h12 h13 h23 => ?_, h_hf⟩
  have := Set.mem_iInter.1 h_T (i₁, i₂, i₃)
  simpa [T, h12, h13, h23] using this

/-- The reconstruction fiber of `(x, y)` in slice pivot `p` and world chart `c_w`, as a subset of
the affine space `TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) → F`. -/
def twoSliceFiber {n : ℕ} (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4))
    (x y : Fin n → ImageLine F) :
    Set (TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) → F) :=
  {za | ∃ (hz : za ∘ Sum.inl ∈ twoSliceOpen p)
      (hv₁ : Valid (sliceCam1 F) (fun i => lineChart (c_w i) fun k => za (.inr (i, k))))
      (hv₂ : Valid (sliceCam2 p (za ∘ Sum.inl) hz)
        (fun i => lineChart (c_w i) fun k => za (.inr (i, k)))),
      hv₁.ordered = x ∧ hv₂.ordered = y}

/-- The stratum of `twoSliceFiber p c_w x y` where the exact set of indices whose two
back-projection planes coincide is `S : Finset (Fin n)`. -/
def twoSliceStratum {n : ℕ} (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4))
    (x y : Fin n → ImageLine F) (S : Finset (Fin n)) :
    Set (TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) → F) :=
  {za ∈ twoSliceFiber p c_w x y |
    ∀ hz : za ∘ Sum.inl ∈ twoSliceOpen p,
      ∀ i : Fin n, backproj (sliceCam1 F) (x i) = backproj (sliceCam2 p (za ∘ Sum.inl) hz) (y i) ↔
        i ∈ S}

/-- Normal vector of `backproj (sliceCam1 F) x` is `(x.rep, 0) ∈ F⁴`. -/
private theorem backproj_sliceCam1_eq (x : ImageLine F) :
    backproj (sliceCam1 F) x =
      LinearMap.ker (dotProductBilin F F (Fin.snoc x.rep 0)) := by
  nth_rw 1 [← x.mk_rep]
  rw [sliceCam1_eq, backproj_mk _ x.rep_ne_zero]
  congr 2
  ext i
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last]
    simp [sliceMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [Fin.snoc_castSucc]
    fin_cases c <;> simp [sliceMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Normal vector of `backproj (sliceCam2 p z hz) y` is `(Mᵀ y.rep, y.rep ⬝ᵥ b) ∈ F⁴`. -/
private theorem backproj_sliceCam2_eq (p : TwoPivot) (z : TwoSliceVar → F)
    (hz : z ∈ twoSliceOpen p) (y : ImageLine F) :
    backproj (sliceCam2 p z hz) y =
      LinearMap.ker (dotProductBilin F F ((sliceMat2 p z)ᵀ *ᵥ y.rep)) := by
  nth_rw 1 [← y.mk_rep]
  rw [sliceCam2, backproj_mk hz y.rep_ne_zero]

/-- Characterization of when the two back-projection planes coincide in the slice:
`y.rep ⬝ᵥ sliceB p z = 0` and `(sliceM p z)ᵀ *ᵥ y.rep` is proportional to `x.rep`. -/
private theorem backproj_slice_eq_iff (p : TwoPivot) (z : TwoSliceVar → F)
    (hz : z ∈ twoSliceOpen p) (x y : ImageLine F) :
    backproj (sliceCam1 F) x = backproj (sliceCam2 p z hz) y ↔
      y.rep ⬝ᵥ sliceB p z = 0 ∧ ∃ μ : F, (sliceM p z)ᵀ *ᵥ y.rep = μ • x.rep := by
  rw [backproj_sliceCam1_eq, backproj_sliceCam2_eq]
  have hsnoc3 (a : Fin 3 → F) (b : F) : Fin.snoc (α := fun _ => F) a b 3 = b := by
    change Fin.snoc (α := fun _ => F) a b (Fin.last 3) = b
    exact Fin.snoc_last (α := fun _ => F) b a
  have hnorm2 : (sliceMat2 p z)ᵀ *ᵥ y.rep =
      Fin.snoc (α := fun _ => F) ((sliceM p z)ᵀ *ᵥ y.rep) (y.rep ⬝ᵥ sliceB p z) := by
    ext i
    refine Fin.lastCases ?_ (fun c => ?_) i
    · rw [Fin.snoc_last]
      change ((sliceMat2 p z)ᵀ *ᵥ y.rep) 3 = y.rep ⬝ᵥ sliceB p z
      simp [Matrix.mulVec, dotProduct, mul_comm]
    · rw [Fin.snoc_castSucc]
      simp [Matrix.mulVec, dotProduct]
  have hsnoc_dot (a c : Fin 3 → F) (b d : F) :
      Fin.snoc (α := fun _ => F) a b ⬝ᵥ Fin.snoc (α := fun _ => F) c d = a ⬝ᵥ c + b * d := by
    simp [dotProduct, Fin.sum_univ_castSucc, hsnoc3]
  rw [hnorm2]
  constructor
  · intro heq
    -- Evaluating on `e₃` gives `y.rep ⬝ᵥ sliceB p z = 0`.
    have he3 : (Pi.single (Fin.last 3) (1 : F) : Fin 4 → F) ∈
        LinearMap.ker (dotProductBilin F F (Fin.snoc (α := fun _ => F) x.rep 0)) := by
      change Fin.snoc (α := fun _ => F) x.rep 0 ⬝ᵥ Pi.single (Fin.last 3) 1 = 0
      simp [dotProduct_single, hsnoc3]
    rw [heq] at he3
    have hdot : y.rep ⬝ᵥ sliceB p z = 0 := by
      change Fin.snoc (α := fun _ => F) ((sliceM p z)ᵀ *ᵥ y.rep) (y.rep ⬝ᵥ sliceB p z) ⬝ᵥ
        Pi.single (Fin.last 3) 1 = 0 at he3
      simpa [dotProduct_single, hsnoc3] using he3
    refine ⟨hdot, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, x.rep k ≠ 0 := by
      by_contra! h0; exact x.rep_ne_zero (funext h0)
    refine ⟨((sliceM p z)ᵀ *ᵥ y.rep) k / x.rep k, ?_⟩
    ext c
    let w3 : Fin 3 → F := x.rep k • Pi.single c 1 - x.rep c • Pi.single k 1
    let v : Fin 4 → F := Fin.snoc (α := fun _ => F) w3 0
    have hv : v ∈ LinearMap.ker (dotProductBilin F F (Fin.snoc (α := fun _ => F) x.rep 0)) := by
      change Fin.snoc (α := fun _ => F) x.rep 0 ⬝ᵥ Fin.snoc (α := fun _ => F) w3 0 = 0
      rw [hsnoc_dot, mul_zero, add_zero]
      simp [w3, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm]
    rw [heq] at hv
    change Fin.snoc (α := fun _ => F) ((sliceM p z)ᵀ *ᵥ y.rep) (y.rep ⬝ᵥ sliceB p z) ⬝ᵥ
      Fin.snoc (α := fun _ => F) w3 0 = 0 at hv
    rw [hsnoc_dot, mul_zero, add_zero] at hv
    simp only [w3, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
      sub_eq_zero] at hv
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    linear_combination hv
  · rintro ⟨hdot, μ, hμ⟩
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      have h0 : (sliceMat2 p z)ᵀ *ᵥ y.rep = 0 := by
        rw [hnorm2, hdot, hμ, zero_smul]
        ext i; refine Fin.lastCases (by simp [hsnoc3]) (fun c => by simp) i
      exact transpose_mulVec_ne_zero hz y.rep_ne_zero h0
    ext v
    simp only [LinearMap.mem_ker]
    change Fin.snoc (α := fun _ => F) x.rep 0 ⬝ᵥ v = 0 ↔
      Fin.snoc (α := fun _ => F) ((sliceM p z)ᵀ *ᵥ y.rep) (y.rep ⬝ᵥ sliceB p z) ⬝ᵥ v = 0
    have hsnoc : Fin.snoc (α := fun _ => F) ((sliceM p z)ᵀ *ᵥ y.rep) (y.rep ⬝ᵥ sliceB p z) =
        μ • Fin.snoc (α := fun _ => F) x.rep 0 := by
      rw [hdot, hμ]
      ext i; refine Fin.lastCases (by simp [hsnoc3]) (fun c => by simp) i
    rw [hsnoc, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hμ0]

/-- When every triple of lines in view 2 is linearly independent, at most 2 lines can have
coinciding back-projection planes: strata with `S.card > 2` are empty. -/
theorem twoSliceStratum_empty_of_card_gt_two {n : ℕ} (p : TwoPivot)
    (c_w : Fin n → Equiv.Perm (Fin 4)) {x y : Fin n → ImageLine F}
    (htriple : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      det3 (y i₁).rep (y i₂).rep (y i₃).rep ≠ 0)
    {S : Finset (Fin n)} (hcard : 2 < S.card) :
    twoSliceStratum p c_w x y S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro za ⟨⟨hz, -, -, -, -⟩, hS⟩
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 hcard
  let b := sliceB p (za ∘ Sum.inl)
  have hb0 : b ≠ 0 := fun h => one_ne_zero
    ((sliceB_pivot p (za ∘ Sum.inl)).symm.trans (congrFun h p.1))
  have hd1 : (y i₁).rep ⬝ᵥ b = 0 := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 hi₁)).1
  have hd2 : (y i₂).rep ⬝ᵥ b = 0 := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₂).2 hi₂)).1
  have hd3 : (y i₃).rep ⬝ᵥ b = 0 := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₃).2 hi₃)).1
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of ![(y i₁).rep, (y i₂).rep, (y i₃).rep]
  have hMb : M *ᵥ b = 0 := by
    ext r
    fin_cases r
    · simpa [M, Matrix.mulVec] using hd1
    · simpa [M, Matrix.mulVec] using hd2
    · simpa [M, Matrix.mulVec] using hd3
  have hdet := htriple i₁ i₂ i₃ h12 h13 h23
  have h0 := congrArg (M.adjugate *ᵥ ·) hMb
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h0
  exact hb0 ((smul_eq_zero.1 h0).resolve_left hdet)

private theorem dot_sliceB_eq (p : TwoPivot) (z : TwoSliceVar → F) (v : Fin 3 → F) :
    v ⬝ᵥ sliceB p z =
      v p.1 + v (p.1.succAbove 0) * z (.inl 0) + v (p.1.succAbove 1) * z (.inl 1) := by
  rw [dotProduct, Fin.sum_univ_succAbove _ p.1, sliceB_pivot, mul_one, Fin.sum_univ_two,
    sliceB_succAbove, sliceB_succAbove]
  ring

private theorem transpose_sliceM_mulVec_eq (p : TwoPivot) (z : TwoSliceVar → F)
    (v : Fin 3 → F) (c : Fin 3) :
    ((sliceM p z)ᵀ *ᵥ v) c =
      v (p.1.succAbove 0) * sliceM2 p z 0 c + v (p.1.succAbove 1) * sliceM2 p z 1 c := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fin.sum_univ_succAbove _ p.1, sliceM_pivot, zero_mul, zero_add, Fin.sum_univ_two]
  simp [sliceM_succAbove, mul_comm]

/-- Helper: camera-coordinate polynomial parametrization of the coplanar stratum of size `t ≤ 2`
using `7 - 3 * t` free parameters. -/
private theorem exists_cam_param_of_stratum {n : ℕ} (p : TwoPivot)
    (c_w : Fin n → Equiv.Perm (Fin 4)) {x y : Fin n → ImageLine F}
    (hy_inj : Function.Injective y) {S : Finset (Fin n)} (hcard : S.card ≤ 2) :
    ∃ φ : TwoSliceVar → MvPolynomial (Fin (7 - 3 * S.card)) F,
      ∀ za ∈ twoSliceStratum p c_w x y S,
        za ∘ Sum.inl ∈ Set.range (Zariski.polyMap φ) := by
  classical
  -- Helper: extract `z (.inr k)` from any `2 × 3` matrix `M'` with `M' p.2.1 p.2.2 = 1`.
  let mkZ (b2 : Fin 2 → MvPolynomial (Fin (7 - 3 * S.card)) F)
      (M2 : Fin 2 → Fin 3 → MvPolynomial (Fin (7 - 3 * S.card)) F) :
      TwoSliceVar → MvPolynomial (Fin (7 - 3 * S.card)) F :=
    Sum.elim b2 fun k =>
      let rc := (finProdFinEquiv (m := 2) (n := 3)).symm
        ((finProdFinEquiv (m := 2) (n := 3) (p.2.1, p.2.2)).succAbove k)
      M2 rc.1 rc.2
  have hmkZ_eq (b2 : Fin 2 → MvPolynomial (Fin (7 - 3 * S.card)) F)
      (M2 : Fin 2 → Fin 3 → MvPolynomial (Fin (7 - 3 * S.card)) F)
      (t : Fin (7 - 3 * S.card) → F) (z : TwoSliceVar → F)
      (hb : ∀ k : Fin 2, eval t (b2 k) = z (.inl k))
      (hM : ∀ (r : Fin 2) (c : Fin 3), eval t (M2 r c) = sliceM2 p z r c) :
      Zariski.polyMap (mkZ b2 M2) t = z := by
    funext v
    rcases v with k | k
    · exact hb k
    · simp only [Zariski.polyMap, mkZ, Sum.elim_inr]
      rw [hM]
      simp only [sliceM2, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply, homog_succAbove,
        Function.comp_apply]
  -- Split by `S.card = 0, 1, 2`.
  rcases Nat.le_iff_lt_or_eq.1 hcard with hlt2 | hcard2
  · rcases Nat.le_iff_lt_or_eq.1 (Nat.lt_succ_iff.1 hlt2) with hlt1 | hcard1
    · -- Case `S.card = 0`: `7 - 0 = 7` free variables, identity parametrization.
      have hcard0 : S.card = 0 := Nat.lt_one_iff.1 hlt1
      have h7 : 7 - 3 * S.card = 7 := by omega
      let e : TwoSliceVar ≃ Fin (7 - 3 * S.card) :=
        (Fintype.equivFinOfCardEq (by rw [card_twoSliceVar, h7]))
      refine ⟨fun v => X (e v), fun za _ => ⟨fun j => za (.inl (e.symm j)), ?_⟩⟩
      funext v; simp [Zariski.polyMap]
    · -- Case `S.card = 1`: `7 - 3 = 4` free variables (`1` for `b`, `3` for `M2`).
      obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.1 hcard1
      have h4 : 7 - 3 * ({i₁} : Finset (Fin n)).card = 4 := by simp
      let e4 : Fin 4 ≃ Fin (7 - 3 * ({i₁} : Finset (Fin n)).card) := finCongr h4.symm
      let X4 (j : Fin 4) : MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F := X (e4 j)
      let v := (y i₁).rep
      let u := (x i₁).rep
      let α : Fin 2 → F := fun r => v (p.1.succAbove r)
      by_cases hα : α 0 = 0 ∧ α 1 = 0
      · -- Then `v ⬝ᵥ b = v p.1 = 0` contradicts `v ≠ 0`, so stratum is empty.
        refine ⟨fun _ => 0, fun za hza => False.elim ?_⟩
        obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
        have hdot := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))).1
        rw [dot_sliceB_eq] at hdot
        have hv_p1 : v p.1 = 0 := by simpa [v, α, hα.1, hα.2] using hdot
        apply (y i₁).rep_ne_zero
        funext j
        revert j
        exact (Fin.forall_iff_succAbove p.1).2
          ⟨hv_p1, fun r => by fin_cases r <;> [exact hα.1; exact hα.2]⟩
      · -- Pick `s : Fin 2` with `α s ≠ 0` and let `s' = 1 - s`.
        have hα_ex : ∃ s : Fin 2, α s ≠ 0 := by
          by_contra! h0; exact hα ⟨h0 0, h0 1⟩
        obtain ⟨s, hαs⟩ := hα_ex
        let s' : Fin 2 := if s = 0 then 1 else 0
        have hss' : s' ≠ s := by fin_cases s <;> simp [s']
        -- `b` has 1 free variable (`X4 0`): `b (p.1.succAbove s)` solved from `v ⬝ᵥ b = 0`.
        let b2 : Fin 2 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F := fun r =>
          if r = s then C (-(v p.1) / α s) - C (α s' / α s) * X4 0 else X4 0
        have hb2_eval (z : TwoSliceVar → F) (hdot : v ⬝ᵥ sliceB p z = 0)
            (t4 : Fin 4 → F) (ht0 : t4 0 = z (.inl s')) (r : Fin 2) :
            eval (t4 ∘ e4.symm) (b2 r) = z (.inl r) := by
          rw [dot_sliceB_eq] at hdot
          have hdot' : v p.1 + α s * z (.inl s) + α s' * z (.inl s') = 0 := by
            fin_cases s <;> simp [s', α, v] at hdot ⊢ <;> linear_combination hdot
          by_cases hrs : r = s
          · subst hrs
            simp only [b2, ↓reduceIte, map_sub, map_mul, eval_C, X4, eval_X,
              Function.comp_apply, Equiv.symm_apply_apply, ht0]
            field_simp [hαs]; linear_combination -hdot'
          · have hrs' : r = s' := by fin_cases s <;> fin_cases r <;> simp_all [s']
            subst hrs'; simp [b2, hss', X4, ht0]
        have hlin_of (z : TwoSliceVar → F) (μ : F) (hμ : (sliceM p z)ᵀ *ᵥ v = μ • u) (c : Fin 3) :
            α s * sliceM2 p z s c + α s' * sliceM2 p z s' c = μ * u c := by
          have hc := congrFun hμ c
          rw [transpose_sliceM_mulVec_eq] at hc
          simp only [Pi.smul_apply, smul_eq_mul] at hc
          fin_cases s <;> simp [s', α, u, v] at hc ⊢ <;> linear_combination hc
        -- Check the three subcases for `M2` (each uses `X4 1, X4 2, X4 3`):
        -- `M2 s c = (α s)⁻¹ * (μ * u c - α s' * M2 s' c)` with `M2 p.2.1 p.2.2 = 1`.
        by_cases hp2 : p.2.1 = s'
        · -- Subcase 1: `p.2.1 = s'`, so `M2 s' p.2.2 = 1`, other 2 entries of `M2 s'` are `X4 1, X4 2`, `μ = X4 3`.
          let rowS' : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
            homog (d := 2) p.2.2 ![X4 1, X4 2]
          let rowS : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
            fun c => C (α s)⁻¹ * (X4 3 * C (u c) - C (α s') * rowS' c)
          let M2 (r : Fin 2) (c : Fin 3) := if r = s then rowS c else rowS' c
          refine ⟨mkZ b2 M2, fun za hza => ?_⟩
          obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
          obtain ⟨hdot, μ, hμ⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
          let z := za ∘ Sum.inl
          let t4 : Fin 4 → F :=
            ![z (.inl s'), sliceM2 p z s' (p.2.2.succAbove 0),
              sliceM2 p z s' (p.2.2.succAbove 1), μ]
          refine ⟨t4 ∘ e4.symm, hmkZ_eq b2 M2 _ z (hb2_eval z hdot t4 rfl) (fun r c => ?_)⟩
          have hrowS' (c : Fin 3) : eval (t4 ∘ e4.symm) (rowS' c) = sliceM2 p z s' c := by
            revert c
            refine (Fin.forall_iff_succAbove p.2.2).2 ⟨?_, fun k => ?_⟩
            · simp [rowS', ← hp2]
            · fin_cases k <;> simp [rowS', X4, t4]
          by_cases hrs : r = s
          · rw [hrs]
            simp only [M2, ↓reduceIte, rowS, map_mul, map_sub, eval_C, X4, eval_X,
              Function.comp_apply, Equiv.symm_apply_apply, hrowS', t4]
            change (α s)⁻¹ * (μ * u c - α s' * sliceM2 p z s' c) = sliceM2 p z s c
            field_simp [hαs]; linear_combination -(hlin_of z μ hμ c)
          · have hrs' : r = s' := by fin_cases s <;> fin_cases r <;> simp_all [s']
            subst hrs'; simp [M2, hss', hrowS']
        · -- Subcase 2: `p.2.1 = s`, so `μ * u p.2.2 - α s' * M2 s' p.2.2 = α s`.
          have hp2s : p.2.1 = s := by
            generalize hp21 : p.2.1 = r_p at hp2 ⊢
            fin_cases s <;> fin_cases r_p <;> simp_all [s']
          have hpiv (z : TwoSliceVar → F) : sliceM2 p z s p.2.2 = 1 :=
            hp2s ▸ sliceM2_pivot p z
          by_cases hu : u p.2.2 ≠ 0
          · -- Solve for `μ` from `M2 s'` (3 free variables `X4 1, X4 2, X4 3`).
            let rowS' : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
              ![X4 1, X4 2, X4 3]
            let μP : MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
              C (u p.2.2)⁻¹ * (C (α s) + C (α s') * rowS' p.2.2)
            let rowS : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
              fun c => C (α s)⁻¹ * (μP * C (u c) - C (α s') * rowS' c)
            let M2 (r : Fin 2) (c : Fin 3) := if r = s then rowS c else rowS' c
            refine ⟨mkZ b2 M2, fun za hza => ?_⟩
            obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
            obtain ⟨hdot, μ, hμ⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
            let z := za ∘ Sum.inl
            let t4 : Fin 4 → F := ![z (.inl s'), sliceM2 p z s' 0, sliceM2 p z s' 1, sliceM2 p z s' 2]
            refine ⟨t4 ∘ e4.symm, hmkZ_eq b2 M2 _ z (hb2_eval z hdot t4 rfl) (fun r c => ?_)⟩
            have hrowS' (c : Fin 3) : eval (t4 ∘ e4.symm) (rowS' c) = sliceM2 p z s' c := by
              fin_cases c <;> simp [rowS', X4, t4]
            have hμ_val : eval (t4 ∘ e4.symm) μP = μ := by
              have hc0 := hlin_of z μ hμ p.2.2
              rw [hpiv z, mul_one] at hc0
              simp only [μP, map_mul, map_add, eval_C, hrowS']
              field_simp [hu]; linear_combination hc0
            by_cases hrs : r = s
            · rcases hrs with rfl
              simp only [M2, ↓reduceIte, rowS, map_mul, map_sub, eval_C, hμ_val, hrowS']
              field_simp [hαs]; linear_combination -(hlin_of z μ hμ c)
            · have hrs' : r = s' := by fin_cases s <;> fin_cases r <;> simp_all [s']
              subst hrs'; simp [M2, hss', hrowS']
          · push Not at hu
            by_cases hαs' : α s' ≠ 0
            · -- Solve for `M2 s' p.2.2 = -α s / α s'`; remaining 2 entries of `M2 s'` are `X4 1, X4 2`, `μ = X4 3`.
              let rowS' : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
                Fin.insertNth (α := fun _ => _) p.2.2 (C (-(α s) / α s')) ![X4 1, X4 2]
              let rowS : Fin 3 → MvPolynomial (Fin (7 - 3 * ({i₁} : Finset (Fin n)).card)) F :=
                fun c => C (α s)⁻¹ * (X4 3 * C (u c) - C (α s') * rowS' c)
              let M2 (r : Fin 2) (c : Fin 3) := if r = s then rowS c else rowS' c
              refine ⟨mkZ b2 M2, fun za hza => ?_⟩
              obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
              obtain ⟨hdot, μ, hμ⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
              let z := za ∘ Sum.inl
              let t4 : Fin 4 → F :=
                ![z (.inl s'), sliceM2 p z s' (p.2.2.succAbove 0),
                  sliceM2 p z s' (p.2.2.succAbove 1), μ]
              refine ⟨t4 ∘ e4.symm, hmkZ_eq b2 M2 _ z (hb2_eval z hdot t4 rfl) (fun r c => ?_)⟩
              have hrowS' (c : Fin 3) : eval (t4 ∘ e4.symm) (rowS' c) = sliceM2 p z s' c := by
                revert c
                refine (Fin.forall_iff_succAbove p.2.2).2 ⟨?_, fun k => ?_⟩
                · have hc0 := hlin_of z μ hμ p.2.2
                  rw [hpiv z, mul_one, hu, mul_zero] at hc0
                  simp only [rowS', Fin.insertNth_apply_same, eval_C]
                  field_simp [hαs']; linear_combination -(hc0)
                · fin_cases k <;> simp [rowS', X4, t4]
              by_cases hrs : r = s
              · rw [hrs]
                simp only [M2, ↓reduceIte, rowS, map_mul, map_sub, eval_C, X4, eval_X,
                  Function.comp_apply, Equiv.symm_apply_apply, hrowS', t4]
                change (α s)⁻¹ * (μ * u c - α s' * sliceM2 p z s' c) = sliceM2 p z s c
                field_simp [hαs]; linear_combination -(hlin_of z μ hμ c)
              · have hrs' : r = s' := by fin_cases s <;> fin_cases r <;> simp_all [s']
                subst hrs'; simp [M2, hss', hrowS']
            · -- Both `u p.2.2 = 0` and `α s' = 0`: `α s * 1 + 0 = 0` contradicts `α s ≠ 0`, stratum empty.
              push Not at hαs'
              refine ⟨fun _ => 0, fun za hza => False.elim ?_⟩
              obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
              obtain ⟨-, μ, hμ⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
              have hlin := hlin_of (za ∘ Sum.inl) μ hμ p.2.2
              rw [hpiv (za ∘ Sum.inl), mul_one, hαs', zero_mul, add_zero, hu, mul_zero] at hlin
              exact hαs hlin
  · -- Case `S.card = 2`: `7 - 6 = 1` free variable (`0` for `b`, `1` for `M2`).
    obtain ⟨i₁, i₂, h12, rfl⟩ := Finset.card_eq_two.1 hcard2
    have h1 : 7 - 3 * ({i₁, i₂} : Finset (Fin n)).card = 1 := by
      rw [Finset.card_pair h12]
    let e1 : Fin 1 ≃ Fin (7 - 3 * ({i₁, i₂} : Finset (Fin n)).card) := finCongr h1.symm
    let X1 : MvPolynomial (Fin (7 - 3 * ({i₁, i₂} : Finset (Fin n)).card)) F := X (e1 0)
    let v₁ := (y i₁).rep; let v₂ := (y i₂).rep
    let u₁ := (x i₁).rep; let u₂ := (x i₂).rep
    let A : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of ![fun r => v₁ (p.1.succAbove r), fun r => v₂ (p.1.succAbove r)]
    by_cases hAdet : A.det = 0
    · -- Stratum is empty because `v₁, v₂` are linearly independent and both orthogonal to `b` (`b p.1 = 1`).
      refine ⟨fun _ => 0, fun za hza => False.elim ?_⟩
      obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
      have hdot1 := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))).1
      have hdot2 := ((backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₂).2 (by simp))).1
      -- Pick nonzero `(c₁, c₂)` with `c₁ • A 0 + c₂ • A 1 = 0`.
      obtain ⟨c₁, c₂, hc_ne, hc0, hc1⟩ : ∃ c₁ c₂ : F, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
          c₁ * A 0 0 + c₂ * A 1 0 = 0 ∧ c₁ * A 0 1 + c₂ * A 1 1 = 0 := by
        rw [Matrix.det_fin_two] at hAdet
        by_cases h00 : A 0 0 ≠ 0
        · exact ⟨A 1 0, -A 0 0, .inr (neg_ne_zero.2 h00), by ring, by linear_combination -hAdet⟩
        · push Not at h00
          by_cases h01 : A 0 1 ≠ 0
          · exact ⟨A 1 1, -A 0 1, .inr (neg_ne_zero.2 h01),
              by linear_combination hAdet, by ring⟩
          · push Not at h01
            exact ⟨1, 0, .inl one_ne_zero, by simp [h00], by simp [h01]⟩
      let w : Fin 3 → F := c₁ • v₁ + c₂ • v₂
      have hw_succ (r : Fin 2) : w (p.1.succAbove r) = 0 := by
        fin_cases r
        · simpa [w, A] using hc0
        · simpa [w, A] using hc1
      have hw_dot : w ⬝ᵥ sliceB p (za ∘ Sum.inl) = 0 := by
        simp only [w, v₁, v₂, add_dotProduct, smul_dotProduct, smul_eq_mul, hdot1, hdot2, mul_zero,
          add_zero]
      have hw_p1 : w p.1 = 0 := by
        rw [dot_sliceB_eq] at hw_dot
        simpa [hw_succ 0, hw_succ 1] using hw_dot
      have hw0 : w = 0 := by
        funext j
        revert j
        exact (Fin.forall_iff_succAbove p.1).2 ⟨hw_p1, hw_succ⟩
      have hcomb : c₁ • v₁ + c₂ • v₂ = 0 := hw0
      apply hy_inj.ne h12
      rw [← (y i₁).mk_rep, ← (y i₂).mk_rep, Projectivization.mk_eq_mk_iff]
      rcases hc_ne with hc1 | hc2
      · have hc2' : c₂ ≠ 0 := by
          intro h0; rw [h0, zero_smul, add_zero] at hcomb
          exact (y i₁).rep_ne_zero ((smul_eq_zero.1 hcomb).resolve_left hc1)
        refine ⟨Units.mk0 (-c₁⁻¹ * c₂) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hc1)) hc2'), ?_⟩
        ext j
        have hj := congrFun hcomb j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        change (-c₁⁻¹ * c₂) * v₂ j = v₁ j
        field_simp [hc1]; linear_combination -hj
      · have hc1' : c₁ ≠ 0 := by
          intro h0; rw [h0, zero_smul, zero_add] at hcomb
          exact (y i₂).rep_ne_zero ((smul_eq_zero.1 hcomb).resolve_left hc2)
        refine ⟨Units.mk0 (-c₁⁻¹ * c₂) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hc1')) hc2), ?_⟩
        ext j
        have hj := congrFun hcomb j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        change (-c₁⁻¹ * c₂) * v₂ j = v₁ j
        field_simp [hc1']; linear_combination -hj
    · -- `A.det ≠ 0`: `b` is uniquely determined, and `M2 = A⁻¹ * ![μ₁ • u₁, μ₂ • u₂]`.
      let Ainv : Matrix (Fin 2) (Fin 2) F := (A.det)⁻¹ • A.adjugate
      have hAinv_mul : Ainv * A = 1 := by
        simp only [Ainv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hAdet,
          one_smul]
      let b_fix : Fin 2 → F := Ainv *ᵥ (-![v₁ p.1, v₂ p.1])
      let d₁ (r : Fin 2) (c : Fin 3) : F := Ainv r 0 * u₁ c
      let d₂ (r : Fin 2) (c : Fin 3) : F := Ainv r 1 * u₂ c
      have hb_of (z : TwoSliceVar → F) (hdot1 : v₁ ⬝ᵥ sliceB p z = 0)
          (hdot2 : v₂ ⬝ᵥ sliceB p z = 0) (k : Fin 2) : b_fix k = z (.inl k) := by
        rw [dot_sliceB_eq] at hdot1 hdot2
        have hAb : A *ᵥ (z ∘ Sum.inl) = -![v₁ p.1, v₂ p.1] := by
          ext r; fin_cases r
          · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
              Pi.neg_apply, Function.comp_apply]
            change v₁ (p.1.succAbove 0) * z (.inl 0) + v₁ (p.1.succAbove 1) * z (.inl 1) = -v₁ p.1
            linear_combination hdot1
          · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
              Pi.neg_apply, Function.comp_apply]
            change v₂ (p.1.succAbove 0) * z (.inl 0) + v₂ (p.1.succAbove 1) * z (.inl 1) = -v₂ p.1
            linear_combination hdot2
        have hb_eq := congrArg (Ainv *ᵥ ·) hAb
        rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec] at hb_eq
        simpa [b_fix] using congrFun hb_eq.symm k
      have hM_of (z : TwoSliceVar → F) (μ₁ μ₂ : F)
          (hμ₁ : (sliceM p z)ᵀ *ᵥ v₁ = μ₁ • u₁) (hμ₂ : (sliceM p z)ᵀ *ᵥ v₂ = μ₂ • u₂)
          (r' : Fin 2) (c' : Fin 3) :
          sliceM2 p z r' c' = d₁ r' c' * μ₁ + d₂ r' c' * μ₂ := by
        have hAM : A *ᵥ (fun r => sliceM2 p z r c') = ![μ₁ * u₁ c', μ₂ * u₂ c'] := by
          ext r; fin_cases r
          · have hc := congrFun hμ₁ c'
            rw [transpose_sliceM_mulVec_eq] at hc
            simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₁, v₁] using hc
          · have hc := congrFun hμ₂ c'
            rw [transpose_sliceM_mulVec_eq] at hc
            simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₂, v₂] using hc
        have := congrFun (congrArg (Ainv *ᵥ ·) hAM) r'
        rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec] at this
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d₁, d₂, mul_assoc, mul_left_comm,
          mul_comm] using this
      by_cases hd1 : d₁ p.2.1 p.2.2 ≠ 0
      · -- Solve for `μ₁ = (1 - d₂ p.2.1 p.2.2 * μ₂) / d₁ p.2.1 p.2.2`; `μ₂ = X1`.
        let μ₁P : MvPolynomial (Fin (7 - 3 * ({i₁, i₂} : Finset (Fin n)).card)) F :=
          C (d₁ p.2.1 p.2.2)⁻¹ * (1 - C (d₂ p.2.1 p.2.2) * X1)
        let M2 (r : Fin 2) (c : Fin 3) := C (d₁ r c) * μ₁P + C (d₂ r c) * X1
        refine ⟨mkZ (fun k => C (b_fix k)) M2, fun za hza => ?_⟩
        obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
        obtain ⟨hdot1, μ₁, hμ₁⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
        obtain ⟨hdot2, μ₂, hμ₂⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₂).2 (by simp))
        let z := za ∘ Sum.inl
        refine ⟨fun _ => μ₂, hmkZ_eq (fun k => C (b_fix k)) M2 _ z
          (fun k => by simp [hb_of z hdot1 hdot2 k]) (fun r c => ?_)⟩
        have hnorm := hM_of z μ₁ μ₂ hμ₁ hμ₂ p.2.1 p.2.2
        rw [sliceM2_pivot] at hnorm
        have hμ1_eval : eval (fun _ => μ₂) μ₁P = μ₁ := by
          simp only [μ₁P, map_mul, map_sub, map_one, eval_C, X1, eval_X]
          field_simp [hd1]; linear_combination hnorm
        simp only [M2, map_add, map_mul, eval_C, X1, eval_X, hμ1_eval]
        exact (hM_of z μ₁ μ₂ hμ₁ hμ₂ r c).symm
      · push Not at hd1
        by_cases hd2 : d₂ p.2.1 p.2.2 ≠ 0
        · -- `μ₂ = (d₂ p.2.1 p.2.2)⁻¹` is fixed; `μ₁ = X1`.
          let M2 (r : Fin 2) (c : Fin 3) := C (d₁ r c) * X1 + C (d₂ r c * (d₂ p.2.1 p.2.2)⁻¹)
          refine ⟨mkZ (fun k => C (b_fix k)) M2, fun za hza => ?_⟩
          obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
          obtain ⟨hdot1, μ₁, hμ₁⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
          obtain ⟨hdot2, μ₂, hμ₂⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₂).2 (by simp))
          let z := za ∘ Sum.inl
          refine ⟨fun _ => μ₁, hmkZ_eq (fun k => C (b_fix k)) M2 _ z
            (fun k => by simp [hb_of z hdot1 hdot2 k]) (fun r c => ?_)⟩
          have hnorm := hM_of z μ₁ μ₂ hμ₁ hμ₂ p.2.1 p.2.2
          rw [sliceM2_pivot, hd1, zero_mul, zero_add] at hnorm
          have hμ2 : μ₂ = (d₂ p.2.1 p.2.2)⁻¹ := by
            field_simp [hd2]; linear_combination -hnorm
          simp only [M2, map_add, map_mul, eval_C, X1, eval_X, ← hμ2]
          exact (hM_of z μ₁ μ₂ hμ₁ hμ₂ r c).symm
        · -- Both `d₁ p.2.1 p.2.2 = 0` and `d₂ p.2.1 p.2.2 = 0`: `1 = 0`, stratum empty.
          push Not at hd2
          refine ⟨fun _ => 0, fun za hza => False.elim ?_⟩
          obtain ⟨⟨hz, -, -, -, -⟩, hS⟩ := hza
          obtain ⟨-, μ₁, hμ₁⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₁).2 (by simp))
          obtain ⟨-, μ₂, hμ₂⟩ := (backproj_slice_eq_iff p _ hz _ _).1 ((hS hz i₂).2 (by simp))
          have h0 := hM_of (za ∘ Sum.inl) μ₁ μ₂ hμ₁ hμ₂ p.2.1 p.2.2
          rw [sliceM2_pivot, hd1, hd2, zero_mul, zero_mul, add_zero] at h0
          exact one_ne_zero h0

/-- **Stratum dimension bound (`t ≤ 2`)**: the stratum of `twoSliceFiber p c_w x y` where exactly
the `t = S.card ≤ 2` lines in `S` have coinciding back-projection planes has dimension at most
`7 - t`. -/
theorem zdim_twoSliceStratum_le {n : ℕ} (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4))
    {x y : Fin n → ImageLine F} (hy_inj : Function.Injective y)
    {S : Finset (Fin n)} (hcard : S.card ≤ 2) :
    Zariski.zdim (twoSliceStratum p c_w x y S) ≤ 7 - S.card := by
  classical
  rcases (twoSliceStratum p c_w x y S).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Zariski.zdim_empty]; exact Nat.zero_le _
  obtain ⟨φ_cam, hφ_cam⟩ := exists_cam_param_of_stratum p c_w hy_inj hcard
  -- Parameter space: `Fin (7 - 3 * S.card)` for camera, `S × Fin 2` for lines in `S`.
  let Param := Fin (7 - 3 * S.card) ⊕ (S × Fin 2)
  have hcard_param : Nat.card Param = 7 - S.card := by
    rw [Nat.card_eq_fintype_card]
    simp only [Param, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    omega
  -- For each `i : Fin n`, define the plane normals `a_i` (constant) and `c_i` (polynomial in Param).
  let a_vec (i : Fin n) : Fin 4 → F := Fin.snoc (x i).rep 0
  have ha_ne (i : Fin n) : a_vec i ≠ 0 := fun h => (x i).rep_ne_zero <| funext fun k => by
    have := congrFun h k.castSucc; simpa [a_vec] using this
  let φ_lift : TwoSliceVar → MvPolynomial Param F := fun v => rename Sum.inl (φ_cam v)
  let c_poly (i : Fin n) : Fin 4 → MvPolynomial Param F :=
    (sliceMat2 p φ_lift)ᵀ *ᵥ (fun k => C ((y i).rep k))
  let Δ_poly (i : Fin n) : MvPolynomial Param F :=
    C (a_vec i (c_w i 2)) * c_poly i (c_w i 3) - C (a_vec i (c_w i 3)) * c_poly i (c_w i 2)
  -- Build numerator and denominator polynomials for `num, den : (TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2))) → MvPolynomial Param F`.
  let num : TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) → MvPolynomial Param F :=
    Sum.elim φ_lift fun ik =>
      let i := ik.1; let k := ik.2
      if hi : i ∈ S then
        if a_vec i (c_w i 2) ≠ 0 then
          match k with
          | (0, 0) => C (-(a_vec i (c_w i 0)) / a_vec i (c_w i 2)) -
              C (a_vec i (c_w i 3) / a_vec i (c_w i 2)) * X (.inr (⟨i, hi⟩, 0))
          | (1, 0) => X (.inr (⟨i, hi⟩, 0))
          | (0, 1) => C (-(a_vec i (c_w i 1)) / a_vec i (c_w i 2)) -
              C (a_vec i (c_w i 3) / a_vec i (c_w i 2)) * X (.inr (⟨i, hi⟩, 1))
          | (1, 1) => X (.inr (⟨i, hi⟩, 1))
        else
          match k with
          | (0, 0) => X (.inr (⟨i, hi⟩, 0))
          | (1, 0) => C (-(a_vec i (c_w i 0)) / a_vec i (c_w i 3)) -
              C (a_vec i (c_w i 2) / a_vec i (c_w i 3)) * X (.inr (⟨i, hi⟩, 0))
          | (0, 1) => X (.inr (⟨i, hi⟩, 1))
          | (1, 1) => C (-(a_vec i (c_w i 1)) / a_vec i (c_w i 3)) -
              C (a_vec i (c_w i 2) / a_vec i (c_w i 3)) * X (.inr (⟨i, hi⟩, 1))
      else
        match k with
        | (0, 0) => C (a_vec i (c_w i 3)) * c_poly i (c_w i 0) - C (a_vec i (c_w i 0)) * c_poly i (c_w i 3)
        | (1, 0) => C (a_vec i (c_w i 0)) * c_poly i (c_w i 2) - C (a_vec i (c_w i 2)) * c_poly i (c_w i 0)
        | (0, 1) => C (a_vec i (c_w i 3)) * c_poly i (c_w i 1) - C (a_vec i (c_w i 1)) * c_poly i (c_w i 3)
        | (1, 1) => C (a_vec i (c_w i 1)) * c_poly i (c_w i 2) - C (a_vec i (c_w i 2)) * c_poly i (c_w i 1)
  let den : TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) → MvPolynomial Param F :=
    Sum.elim (fun _ => 1) fun ik => if ik.1 ∈ S then 1 else Δ_poly ik.1
  let Dom : Set (Param → F) := {u | ∀ i, i ∉ S → eval u (Δ_poly i) ≠ 0}
  have hden : ∀ u ∈ Dom, ∀ v, eval u (den v) ≠ 0 := by
    rintro u hu (v | ⟨i, k⟩)
    · simp [den]
    · by_cases hi : i ∈ S
      · simp [den, hi]
      · simp only [den, Sum.elim_inr, hi, ↓reduceIte]
        exact hu i hi
  have hsub : twoSliceStratum p c_w x y S ⊆ Zariski.ratMap num den '' Dom := by
    intro za hza
    obtain ⟨t, ht⟩ := hφ_cam za hza
    obtain ⟨⟨hz, hv₁, hv₂, ho₁, ho₂⟩, hS⟩ := hza
    let u : Param → F := Sum.elim t fun sj =>
      let i := sj.1.1
      if a_vec i (c_w i 2) ≠ 0 then
        if sj.2 = 0 then za (.inr (i, (1, 0))) else za (.inr (i, (1, 1)))
      else
        if sj.2 = 0 then za (.inr (i, (0, 0))) else za (.inr (i, (0, 1)))
    have hφ_eval (v : TwoSliceVar) : eval u (φ_lift v) = za (.inl v) := by
      simp only [φ_lift, eval_rename]
      have : u ∘ Sum.inl = t := funext fun _ => rfl
      rw [this]
      exact congrFun ht v
    have hc_eval (i : Fin n) (r : Fin 4) :
        eval u (c_poly i r) = ((sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep) r := by
      have hM : (sliceMat2 p φ_lift).map (eval u) = sliceMat2 p (za ∘ Sum.inl) := by
        rw [map_sliceMat2]; congr 1; funext v; exact hφ_eval v
      simp only [c_poly, Matrix.mulVec, dotProduct, map_sum, map_mul, eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hM j) r
      simpa [Matrix.transpose_apply] using congrArg (· * (y i).rep j) this
    have hΔ_eval (i : Fin n) :
        eval u (Δ_poly i) =
          a_vec i (c_w i 2) * ((sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep) (c_w i 3) -
          a_vec i (c_w i 3) * ((sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep) (c_w i 2) := by
      simp only [Δ_poly, map_sub, map_mul, eval_C, hc_eval]
    have hline_a (i : Fin n) : lineInPlane (a_vec i) (c_w i) (fun k => za (.inr (i, k))) := by
      rw [← lineChart_le_ker_iff, ← backproj_sliceCam1_eq (x i),
        ← imageLine_eq_iff_le_backproj (hv₁.visible i)]
      exact congrFun ho₁ i
    have hline_c (i : Fin n) :
        lineInPlane ((sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep) (c_w i)
          (fun k => za (.inr (i, k))) := by
      rw [← lineChart_le_ker_iff, ← backproj_sliceCam2_eq p _ hz (y i),
        ← imageLine_eq_iff_le_backproj (hv₂.visible i)]
      exact congrFun ho₂ i
    have hc_ne (i : Fin n) : (sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep ≠ 0 :=
      transpose_mulVec_ne_zero hz (y i).rep_ne_zero
    have hker_ne (i : Fin n) (hi : i ∉ S) :
        LinearMap.ker (dotProductBilin F F (a_vec i)) ≠
        LinearMap.ker (dotProductBilin F F ((sliceMat2 p (za ∘ Sum.inl))ᵀ *ᵥ (y i).rep)) := by
      rw [← backproj_sliceCam1_eq, ← backproj_sliceCam2_eq p _ hz]
      exact fun h => hi ((hS hz i).1 h)
    refine ⟨u, fun i hi => ?_, ?_⟩
    · rw [hΔ_eval]
      exact (lineInPlane_cramer (ha_ne i) (hc_ne i) (hker_ne i hi) (hline_a i) (hline_c i)).1
    · funext v
      rcases v with v | ⟨i, k⟩
      · simp only [Zariski.ratMap, num, den, Sum.elim_inl, map_one, div_one]
        exact hφ_eval v
      · by_cases hi : i ∈ S
        · simp only [Zariski.ratMap, num, den, Sum.elim_inr, hi, ↓reduceIte, ↓reduceDIte, map_one,
            div_one]
          have hu_eq := (hline_a i).1; rw [dot_lineU_eq] at hu_eq
          have hv_eq := (hline_a i).2; rw [dot_lineV_eq] at hv_eq
          have hk_cases : k = (0, 0) ∨ k = (0, 1) ∨ k = (1, 0) ∨ k = (1, 1) := by
            rcases k with ⟨k1, k2⟩; fin_cases k1 <;> fin_cases k2 <;> simp
          split_ifs with h2
          · have hu0 : u (.inr (⟨i, hi⟩, 0)) = za (.inr (i, (1, 0))) := by simp [u, h2]
            have hu1 : u (.inr (⟨i, hi⟩, 1)) = za (.inr (i, (1, 1))) := by simp [u, h2]
            rcases hk_cases with rfl | rfl | rfl | rfl
            · simp only [map_sub, map_mul, eval_C, eval_X, hu0]
              field_simp [h2]; linear_combination -hu_eq
            · simp only [map_sub, map_mul, eval_C, eval_X, hu1]
              field_simp [h2]; linear_combination -hv_eq
            · simp [hu0]
            · simp [hu1]
          · have h3 : a_vec i (c_w i 3) ≠ 0 :=
              (lineInPlane_pivot_ne_zero (ha_ne i) (hline_a i)).resolve_left h2
            rcases hk_cases with rfl | rfl | rfl | rfl
            · simp [u, h2]
            · simp [u, h2]
            · simp only [map_sub, map_mul, eval_C, eval_X, u, Sum.elim_inr, h2, ↓reduceIte]
              field_simp [h3]; linear_combination -hu_eq
            · simp only [map_sub, map_mul, eval_C, eval_X, u, Sum.elim_inr, h2, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide]
              field_simp [h3]; linear_combination -hv_eq
        · have hcram := lineInPlane_cramer (ha_ne i) (hc_ne i) (hker_ne i hi) (hline_a i) (hline_c i)
          simp only [Zariski.ratMap, num, den, Sum.elim_inr, hi, ↓reduceIte, ↓reduceDIte]
          rw [hΔ_eval]
          rcases k with ⟨k1, k2⟩
          fin_cases k1 <;> fin_cases k2 <;>
            simp only [map_sub, map_mul, eval_C, hc_eval]
          · exact hcram.2.1.symm
          · exact hcram.2.2.2.1.symm
          · exact hcram.2.2.1.symm
          · exact hcram.2.2.2.2.symm
  exact (Zariski.zdim_le_of_subset_image hden hsub).trans
    ((Zariski.zdim_le_card Dom).trans_eq hcard_param)

/-- **Upper bound on the two-view fiber dimension**: for general `(x, y)` (every triple in view 2
linearly independent), every slice fiber `twoSliceFiber p c_w x y` has dimension at most `7`. -/
theorem zdim_twoSliceFiber_le {n : ℕ} (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4))
    {x y : Fin n → ImageLine F} (hy_inj : Function.Injective y)
    (htriple : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      det3 (y i₁).rep (y i₂).rep (y i₃).rep ≠ 0) :
    Zariski.zdim (twoSliceFiber p c_w x y) ≤ 7 := by
  classical
  have hcov : twoSliceFiber p c_w x y ⊆
      ⋃ S : Finset (Fin n), twoSliceStratum p c_w x y S := by
    intro za hza
    have hz : za ∘ Sum.inl ∈ twoSliceOpen p := hza.choose
    let S : Finset (Fin n) := Finset.univ.filter fun i =>
      backproj (sliceCam1 F) (x i) = backproj (sliceCam2 p (za ∘ Sum.inl) hz) (y i)
    refine Set.mem_iUnion.2 ⟨S, hza, fun hz' i => ?_⟩
    simp [S]
  refine Zariski.zdim_le_of_subset_iUnion hcov fun S => ?_
  by_cases hcard : S.card ≤ 2
  · exact (zdim_twoSliceStratum_le p c_w hy_inj hcard).trans (Nat.sub_le 7 S.card)
  · rw [twoSliceStratum_empty_of_card_gt_two p c_w htriple (Nat.lt_of_not_ge hcard),
      Zariski.zdim_empty]
    exact Nat.zero_le 7

/-- **Exact dimension 7 of the two-view fiber**: over an infinite field, if `(x, y)` has
pairwise distinct lines in each view and linearly independent triples in view 2, and admits a
transverse (`t = 0`) lift in `(p, c_w)`, then `twoSliceFiber p c_w x y` has dimension exactly `7`. -/
theorem zdim_twoSliceFiber_eq_seven [Infinite F] {n : ℕ} (p : TwoPivot)
    (c_w : Fin n → Equiv.Perm (Fin 4)) {x y : Fin n → ImageLine F}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (htriple : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      det3 (y i₁).rep (y i₂).rep (y i₃).rep ≠ 0)
    (hne : (twoSliceStratum p c_w x y ∅).Nonempty) :
    Zariski.zdim (twoSliceFiber p c_w x y) = 7 := by
  classical
  refine le_antisymm (zdim_twoSliceFiber_le p c_w hy_inj htriple) ?_
  obtain ⟨za₀, ⟨hz₀, hv₁₀, hv₂₀, ho₁₀, ho₂₀⟩, hS₀⟩ := hne
  let z₀ := za₀ ∘ Sum.inl
  -- Build the polynomial normal vectors `c_i(z)` and determinants `Δ_i(z)` in `MvPolynomial TwoSliceVar F`.
  let a_vec (i : Fin n) : Fin 4 → F := Fin.snoc (x i).rep 0
  have ha_ne (i : Fin n) : a_vec i ≠ 0 := fun h => (x i).rep_ne_zero <| funext fun k => by
    have := congrFun h k.castSucc; simpa [a_vec] using this
  let c_poly (i : Fin n) : Fin 4 → MvPolynomial TwoSliceVar F :=
    (sliceMat2 p X)ᵀ *ᵥ (fun k => C ((y i).rep k))
  let Δ_poly (i : Fin n) : MvPolynomial TwoSliceVar F :=
    C (a_vec i (c_w i 2)) * c_poly i (c_w i 3) - C (a_vec i (c_w i 3)) * c_poly i (c_w i 2)
  let num_w (i : Fin n) (k : Fin 2 × Fin 2) : MvPolynomial TwoSliceVar F :=
    match k with
    | (0, 0) => C (a_vec i (c_w i 3)) * c_poly i (c_w i 0) - C (a_vec i (c_w i 0)) * c_poly i (c_w i 3)
    | (1, 0) => C (a_vec i (c_w i 0)) * c_poly i (c_w i 2) - C (a_vec i (c_w i 2)) * c_poly i (c_w i 0)
    | (0, 1) => C (a_vec i (c_w i 3)) * c_poly i (c_w i 1) - C (a_vec i (c_w i 1)) * c_poly i (c_w i 3)
    | (1, 1) => C (a_vec i (c_w i 1)) * c_poly i (c_w i 2) - C (a_vec i (c_w i 2)) * c_poly i (c_w i 1)
  have hc_eval (z : TwoSliceVar → F) (i : Fin n) (r : Fin 4) :
      eval z (c_poly i r) = ((sliceMat2 p z)ᵀ *ᵥ (y i).rep) r := by
    have hM : (sliceMat2 p X).map (eval z) = sliceMat2 p z := by
      rw [map_sliceMat2, eval_comp_X]
    simp only [c_poly, Matrix.mulVec, dotProduct, map_sum, map_mul, eval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hM j) r
    simpa [Matrix.transpose_apply] using congrArg (· * (y i).rep j) this
  have hΔ_eval (z : TwoSliceVar → F) (i : Fin n) :
      eval z (Δ_poly i) =
        a_vec i (c_w i 2) * ((sliceMat2 p z)ᵀ *ᵥ (y i).rep) (c_w i 3) -
        a_vec i (c_w i 3) * ((sliceMat2 p z)ᵀ *ᵥ (y i).rep) (c_w i 2) := by
    simp only [Δ_poly, map_sub, map_mul, eval_C, hc_eval]
  -- At `z₀`, every `Δ_i(z₀) ≠ 0` and `za₀ (.inr (i, k))` equals `eval z₀ (num_w i k) / eval z₀ (Δ_poly i)`.
  have hΔ₀ (i : Fin n) : eval z₀ (Δ_poly i) ≠ 0 ∧
      ∀ k, za₀ (.inr (i, k)) = eval z₀ (num_w i k) / eval z₀ (Δ_poly i) := by
    have hline_a : lineInPlane (a_vec i) (c_w i) (fun k => za₀ (.inr (i, k))) := by
      rw [← lineChart_le_ker_iff, ← backproj_sliceCam1_eq (x i),
        ← imageLine_eq_iff_le_backproj (hv₁₀.visible i)]
      exact congrFun ho₁₀ i
    have hline_c : lineInPlane ((sliceMat2 p z₀)ᵀ *ᵥ (y i).rep) (c_w i)
        (fun k => za₀ (.inr (i, k))) := by
      rw [← lineChart_le_ker_iff, ← backproj_sliceCam2_eq p _ hz₀ (y i),
        ← imageLine_eq_iff_le_backproj (hv₂₀.visible i)]
      exact congrFun ho₂₀ i
    have hker_ne : LinearMap.ker (dotProductBilin F F (a_vec i)) ≠
        LinearMap.ker (dotProductBilin F F ((sliceMat2 p z₀)ᵀ *ᵥ (y i).rep)) := by
      rw [← backproj_sliceCam1_eq, ← backproj_sliceCam2_eq p _ hz₀]
      intro h; exact Finset.notMem_empty i ((hS₀ hz₀ i).1 h)
    have hcram := lineInPlane_cramer (ha_ne i) (transpose_mulVec_ne_zero hz₀ (y i).rep_ne_zero)
      hker_ne hline_a hline_c
    rw [hΔ_eval]
    refine ⟨hcram.1, fun ⟨k1, k2⟩ => ?_⟩
    fin_cases k1 <;> fin_cases k2 <;> simp only [num_w, map_sub, map_mul, eval_C, hc_eval]
    · exact hcram.2.1
    · exact hcram.2.2.2.1
    · exact hcram.2.2.1
    · exact hcram.2.2.2.2
  -- Cleared-denominator frame vectors `Δ_i • lineU` and `Δ_i • lineV` as polynomials in `z`.
  let uP (i : Fin n) : Fin 4 → MvPolynomial TwoSliceVar F := fun r =>
    ![Δ_poly i, 0, num_w i (0, 0), num_w i (1, 0)] ((c_w i).symm r)
  let vP (i : Fin n) : Fin 4 → MvPolynomial TwoSliceVar F := fun r =>
    ![0, Δ_poly i, num_w i (0, 1), num_w i (1, 1)] ((c_w i).symm r)
  have huP_eval (z : TwoSliceVar → F) (i : Fin n) (hΔ : eval z (Δ_poly i) ≠ 0) :
      eval z ∘ uP i = eval z (Δ_poly i) •
        lineU (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i)) := by
    funext r
    simp only [Function.comp_apply, uP, Pi.smul_apply, smul_eq_mul, lineU]
    generalize (c_w i).symm r = j
    fin_cases j <;> simp [mul_div_cancel₀ _ hΔ]
  have hvP_eval (z : TwoSliceVar → F) (i : Fin n) (hΔ : eval z (Δ_poly i) ≠ 0) :
      eval z ∘ vP i = eval z (Δ_poly i) •
        lineV (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i)) := by
    funext r
    simp only [Function.comp_apply, vP, Pi.smul_apply, smul_eq_mul, lineV]
    generalize (c_w i).symm r = j
    fin_cases j <;> simp [mul_div_cancel₀ _ hΔ]
  -- Pick one nonzero 3×3 minor of `sliceMat2 p z₀`, and one nonzero coordinate of each `imageVec` at `z₀`.
  obtain ⟨t₀, ht₀⟩ := (rank_eq_three_iff (sliceMat2 p z₀)).1 hz₀
  let detP : MvPolynomial TwoSliceVar F := ((sliceMat2 p X).submatrix id t₀).det
  have hdet_eval (z : TwoSliceVar → F) :
      eval z detP = ((sliceMat2 p z).submatrix id t₀).det := by
    dsimp only [detP]
    rw [RingHom.map_det]
    congr 1; ext i j
    exact (congrFun (congrFun (map_sliceMat2 (eval z) p X) i) (t₀ j)).trans
      (by rw [eval_comp_X]; rfl)
  have hdet₀ : eval z₀ detP ≠ 0 := by rw [hdet_eval]; exact ht₀
  let img1P (i : Fin n) : Fin 3 → MvPolynomial TwoSliceVar F :=
    ((sliceMat1 (MvPolynomial TwoSliceVar F)) *ᵥ uP i) ⨯₃
      ((sliceMat1 (MvPolynomial TwoSliceVar F)) *ᵥ vP i)
  let img2P (i : Fin n) : Fin 3 → MvPolynomial TwoSliceVar F :=
    (sliceMat2 p X *ᵥ uP i) ⨯₃ (sliceMat2 p X *ᵥ vP i)
  have himg1_eval (z : TwoSliceVar → F) (i : Fin n) (hΔ : eval z (Δ_poly i) ≠ 0) :
      eval z ∘ img1P i = (eval z (Δ_poly i) ^ 2) •
        imageVec (sliceMat1 F)
          (lineU (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i)))
          (lineV (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i))) := by
    have hM : (sliceMat1 (MvPolynomial TwoSliceVar F)).map (eval z) = sliceMat1 F := by
      ext r c; simp [sliceMat1]
    have hmv (w : Fin 4 → MvPolynomial TwoSliceVar F) :
        eval z ∘ (sliceMat1 (MvPolynomial TwoSliceVar F) *ᵥ w) = sliceMat1 F *ᵥ (eval z ∘ w) := by
      funext r
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ =>
        congrArg (· * eval z (w j)) (congrFun (congrFun hM r) j)
    rw [map_cross, hmv, hmv, huP_eval z i hΔ, hvP_eval z i hΔ, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_two]
    rfl
  have himg2_eval (z : TwoSliceVar → F) (i : Fin n) (hΔ : eval z (Δ_poly i) ≠ 0) :
      eval z ∘ img2P i = (eval z (Δ_poly i) ^ 2) •
        imageVec (sliceMat2 p z)
          (lineU (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i)))
          (lineV (c_w i) (fun k => eval z (num_w i k) / eval z (Δ_poly i))) := by
    have hM : (sliceMat2 p X).map (eval z) = sliceMat2 p z := by
      rw [map_sliceMat2, eval_comp_X]
    have hmv (w : Fin 4 → MvPolynomial TwoSliceVar F) :
        eval z ∘ (sliceMat2 p X *ᵥ w) = sliceMat2 p z *ᵥ (eval z ∘ w) := by
      funext r
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ =>
        congrArg (· * eval z (w j)) (congrFun (congrFun hM r) j)
    rw [map_cross, hmv, hmv, huP_eval z i hΔ, hvP_eval z i hΔ, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_two]
    rfl
  have hex1 (i : Fin n) : ∃ r : Fin 3, eval z₀ (img1P i r) ≠ 0 := by
    have hvis := (visible_mk'_iff _ (lineChart_isBasis (c_w i) _)).1 (hv₁₀.visible i)
    have heq : (fun k => za₀ (.inr (i, k))) =
        (fun k => eval z₀ (num_w i k) / eval z₀ (Δ_poly i)) := funext (hΔ₀ i).2
    rw [heq] at hvis
    have hne' : eval z₀ ∘ img1P i ≠ 0 := by
      rw [himg1_eval z₀ i (hΔ₀ i).1, smul_ne_zero_iff]
      exact ⟨pow_ne_zero 2 (hΔ₀ i).1, hvis⟩
    by_contra! h0; exact hne' (funext h0)
  have hex2 (i : Fin n) : ∃ r : Fin 3, eval z₀ (img2P i r) ≠ 0 := by
    have hvis := (visible_mk'_iff hz₀ (lineChart_isBasis (c_w i) _)).1 (hv₂₀.visible i)
    have heq : (fun k => za₀ (.inr (i, k))) =
        (fun k => eval z₀ (num_w i k) / eval z₀ (Δ_poly i)) := funext (hΔ₀ i).2
    rw [heq] at hvis
    have hne' : eval z₀ ∘ img2P i ≠ 0 := by
      rw [himg2_eval z₀ i (hΔ₀ i).1, smul_ne_zero_iff]
      exact ⟨pow_ne_zero 2 (hΔ₀ i).1, hvis⟩
    by_contra! h0; exact hne' (funext h0)
  choose r₁ hr₁ using hex1
  choose r₂ hr₂ using hex2
  let H : MvPolynomial TwoSliceVar F :=
    detP * (∏ i : Fin n, Δ_poly i) * (∏ i : Fin n, img1P i (r₁ i)) * ∏ i : Fin n, img2P i (r₂ i)
  have hH₀ : eval z₀ H ≠ 0 := by
    simp only [H, map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hdet₀
      (Finset.prod_ne_zero_iff.2 fun i _ => (hΔ₀ i).1))
      (Finset.prod_ne_zero_iff.2 fun i _ => hr₁ i))
      (Finset.prod_ne_zero_iff.2 fun i _ => hr₂ i)
  have hsub : {z : TwoSliceVar → F | eval z H ≠ 0} ⊆
      Zariski.polyMap (fun v : TwoSliceVar => X (.inl v)) '' twoSliceFiber p c_w x y := by
    intro z hzH
    simp only [H, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      true_implies] at hzH
    obtain ⟨⟨⟨hdetz, hΔz⟩, h1z⟩, h2z⟩ := hzH
    have hz_open : z ∈ twoSliceOpen p := by
      rw [twoSliceOpen, Set.mem_ofPred_eq, rank_eq_three_iff]
      exact ⟨t₀, hdet_eval z ▸ hdetz⟩
    let a_z : Fin n × (Fin 2 × Fin 2) → F := fun ik =>
      eval z (num_w ik.1 ik.2) / eval z (Δ_poly ik.1)
    let w_z : World F n := fun i => lineChart (c_w i) (fun k => a_z (i, k))
    have hvis1 (i : Fin n) : Visible (sliceCam1 F) (w_z i) := by
      rw [sliceCam1_eq, visible_mk'_iff _ (lineChart_isBasis (c_w i) _)]
      intro h0
      have h1 := himg1_eval z i (hΔz i)
      rw [show (fun k => eval z (num_w i k) / eval z (Δ_poly i)) = (fun k => a_z (i, k)) from rfl,
        h0, smul_zero] at h1
      exact h1z i (congrFun h1 (r₁ i))
    have hvis2 (i : Fin n) : Visible (sliceCam2 p z hz_open) (w_z i) := by
      rw [sliceCam2, visible_mk'_iff hz_open (lineChart_isBasis (c_w i) _)]
      intro h0
      have h2 := himg2_eval z i (hΔz i)
      rw [show (fun k => eval z (num_w i k) / eval z (Δ_poly i)) = (fun k => a_z (i, k)) from rfl,
        h0, smul_zero] at h2
      exact h2z i (congrFun h2 (r₂ i))
    have hplanes (i : Fin n) :
        lineInPlane (a_vec i) (c_w i) (fun k => a_z (i, k)) ∧
        lineInPlane ((sliceMat2 p z)ᵀ *ᵥ (y i).rep) (c_w i) (fun k => a_z (i, k)) := by
      have hΔ' := hΔz i
      rw [hΔ_eval] at hΔ'
      have := lineInPlane_of_cramer (p_w := c_w i) hΔ'
      convert this using 2 <;> funext ⟨k1, k2⟩ <;> fin_cases k1 <;> fin_cases k2 <;>
        simp [a_z, num_w, hΔ_eval, hc_eval]
    have himg1_eq (i : Fin n) : imageLine (sliceCam1 F) (w_z i) (hvis1 i) = x i := by
      rw [imageLine_eq_iff_le_backproj, backproj_sliceCam1_eq, lineChart_le_ker_iff]
      exact (hplanes i).1
    have himg2_eq (i : Fin n) : imageLine (sliceCam2 p z hz_open) (w_z i) (hvis2 i) = y i := by
      rw [imageLine_eq_iff_le_backproj, backproj_sliceCam2_eq, lineChart_le_ker_iff]
      exact (hplanes i).2
    have hv₁ : Valid (sliceCam1 F) w_z := ⟨hvis1, fun i j hij =>
      hx_inj ((himg1_eq i).symm.trans (hij.trans (himg1_eq j)))⟩
    have hv₂ : Valid (sliceCam2 p z hz_open) w_z := ⟨hvis2, fun i j hij =>
      hy_inj ((himg2_eq i).symm.trans (hij.trans (himg2_eq j)))⟩
    refine ⟨Sum.elim z a_z, ⟨hz_open, hv₁, hv₂, funext himg1_eq, funext himg2_eq⟩, ?_⟩
    funext v; simp [Zariski.polyMap]
  have hgen : Zariski.GenericIn {z : TwoSliceVar → F | eval z H ≠ 0} Set.univ :=
    ⟨H, Zariski.notMem_vanishingIdeal.2 ⟨z₀, trivial, hH₀⟩, fun _ _ h => h⟩
  have hdim_open : Zariski.zdim {z : TwoSliceVar → F | eval z H ≠ 0} = 7 := by
    have := hgen.zdim_inter Zariski.isIrred_univ
    rw [Set.inter_univ, Zariski.zdim_univ, Nat.card_eq_fintype_card, card_twoSliceVar] at this
    exact this
  rw [← hdim_open]
  exact (Zariski.zdim_mono hsub).trans (Zariski.zdim_image_polyMap_le _ _)

/-- **Lemma 3 (7-dimensional family of two-view reconstructions modulo projectivity)**:
Over any infinite field `F` and for `n ≥ 5` (in particular `n ≥ 6`), there is a nonempty Zariski
open set `O ⊆ OrderedData F n (Fin 2)` such that for every `h ∈ O`:
1. Every valid lift `s : Scene F n (Fin 2)` of `h` has distinct camera centers (hence trivial
   `PGL(4, F)`-stabilizer) and is `PGL(4, F)`-equivalent to a point in `twoSliceFiber p c_w (h 0) (h 1)`
   for some pivot `p` and world chart `c_w`.
2. For every pivot `p` and world chart `c_w`, every coplanar stratum `S` has dimension `≤ 7 - S.card`
   (and is empty for `2 < S.card`), and `zdim (twoSliceFiber p c_w (h 0) (h 1)) ≤ 7`.
3. There exist `p` and `c_w` with `zdim (twoSliceFiber p c_w (h 0) (h 1)) = 7`. -/
theorem exists_open_twoView_reconstructions_dim_seven [Infinite F] {n : ℕ} (hn : 5 ≤ n) :
    ∃ O, IsOpen[(imageAtlas F n (Fin 2)).topology] O ∧ O.Nonempty ∧
      ∀ h ∈ O,
        (∀ s : Scene F n (Fin 2), s.ordered = h →
          (s.camera 0).center ≠ (s.camera 1).center ∧
          (∀ g : PGL(4, F), g • s = s → g = 1) ∧
          ∃ (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4)) (g : PGL(4, F)),
            ∃ za ∈ twoSliceFiber p c_w (h 0) (h 1),
              (g • s).camera 0 = sliceCam1 F ∧
              ∃ hz : za ∘ Sum.inl ∈ twoSliceOpen p,
                (g • s).camera 1 = sliceCam2 p (za ∘ Sum.inl) hz ∧
                (g • s).world = fun i => lineChart (c_w i) fun k => za (.inr (i, k))) ∧
        (∀ (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4)),
          (∀ S : Finset (Fin n), 2 < S.card → twoSliceStratum p c_w (h 0) (h 1) S = ∅) ∧
          (∀ S : Finset (Fin n), S.card ≤ 2 →
            Zariski.zdim (twoSliceStratum p c_w (h 0) (h 1) S) ≤ 7 - S.card) ∧
          Zariski.zdim (twoSliceFiber p c_w (h 0) (h 1)) ≤ 7) ∧
        (∃ (p : TwoPivot) (c_w : Fin n → Equiv.Perm (Fin 4)),
          Zariski.zdim (twoSliceFiber p c_w (h 0) (h 1)) = 7) := by
  let p₀ : TwoPivot := (0, 0, 0)
  obtain ⟨z₀, hz₀⟩ := twoSliceOpen_nonempty (F := F) p₀
  let O := GeneralTwoViewData (F := F) hn ∩ twoViewLiftable (sliceCam1 F) (sliceCam2 p₀ z₀ hz₀)
  have hO_open : IsOpen[(imageAtlas F n (Fin 2)).topology] O :=
    @IsOpen.inter _ (imageAtlas F n (Fin 2)).topology _ _
      (isOpen_generalTwoViewData hn) (isOpen_twoViewLiftable _ _)
  have hO_ne : O.Nonempty := by
    let := (imageAtlas F n (Fin 2)).topology
    have hirr := isIrreducible_orderedData (F := F) n (Fin 2)
    obtain ⟨h, -, h1, h2⟩ := hirr.isPreirreducible _ _ (isOpen_generalTwoViewData hn)
      (isOpen_twoViewLiftable (sliceCam1 F) (sliceCam2 p₀ z₀ hz₀))
      (by simpa using generalTwoViewData_nonempty (F := F) hn)
      (by simpa using twoViewLiftable_nonempty (n := n) (sliceCam1_center_ne_sliceCam2 p₀ z₀ hz₀))
    exact ⟨h, h1, h2⟩
  refine ⟨O, hO_open, hO_ne, fun h ⟨⟨hx_inj, hy_inj, htriple, hhf⟩, hlift⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    have hdist : (s.camera 0).center ≠ (s.camera 1).center := fun heq =>
      not_homographyRelated_of_mem_homographyFreeSet hn hhf
        (by rw [← hs]; exact homographyRelated_of_center_eq (s.valid 0) (s.valid 1) heq)
    refine ⟨hdist, fun g hg => eq_one_of_smul_scene_eq hdist hg, ?_⟩
    obtain ⟨p, z, hz, g, hg1, hg2⟩ := exists_twoSlice_of_distinct_centers hdist
    obtain ⟨c_w, a_w, ha_w⟩ := ((lineAtlas F).pi (Fin n)).cover (g • s).world
    have hw_eq : (g • s).world = fun i => lineChart (c_w i) fun k => a_w (i, k) := ha_w.symm
    have hv₁ : Valid (sliceCam1 F) (fun i => lineChart (c_w i) fun k => a_w (i, k)) := by
      rw [← hw_eq, ← hg1]; exact (g • s).valid 0
    have hv₂ : Valid (sliceCam2 p z hz) (fun i => lineChart (c_w i) fun k => a_w (i, k)) := by
      rw [← hw_eq, ← hg2]; exact (g • s).valid 1
    have ho₁ : hv₁.ordered = h 0 := by
      have h0 : (g • s).ordered 0 = h 0 := by rw [Scene.ordered_smul, hs]
      rw [← h0]; funext i
      change imageLine (sliceCam1 F) _ (hv₁.visible i) =
        imageLine ((g • s).camera 0) ((g • s).world i) (((g • s).valid 0).visible i)
      congr 1; exact hg1.symm; exact congrFun hw_eq.symm i
    have ho₂ : hv₂.ordered = h 1 := by
      have h1 : (g • s).ordered 1 = h 1 := by rw [Scene.ordered_smul, hs]
      rw [← h1]; funext i
      change imageLine (sliceCam2 p z hz) _ (hv₂.visible i) =
        imageLine ((g • s).camera 1) ((g • s).world i) (((g • s).valid 1).visible i)
      congr 1; exact hg2.symm; exact congrFun hw_eq.symm i
    refine ⟨p, c_w, g, Sum.elim z a_w, ⟨hz, hv₁, hv₂, ho₁, ho₂⟩, hg1, hz, hg2, hw_eq⟩
  · intro p c_w
    exact ⟨fun S hS => twoSliceStratum_empty_of_card_gt_two p c_w htriple hS,
      fun S hS => zdim_twoSliceStratum_le p c_w hy_inj hS,
      zdim_twoSliceFiber_le p c_w hy_inj htriple⟩
  · obtain ⟨w, ⟨hv₁, hv₂, heq₁, heq₂⟩, -⟩ := existsUnique_world_of_twoViewLiftable hlift
    obtain ⟨c_w, a_w, ha_w⟩ := ((lineAtlas F).pi (Fin n)).cover w
    have hw_eq : w = fun i => lineChart (c_w i) fun k => a_w (i, k) := ha_w.symm
    subst hw_eq
    refine ⟨p₀, c_w, zdim_twoSliceFiber_eq_seven p₀ c_w hx_inj hy_inj htriple ?_⟩
    refine ⟨Sum.elim z₀ a_w, ⟨hz₀, hv₁, hv₂, heq₁, heq₂⟩, fun hz' i => ?_⟩
    simp only [Finset.notMem_empty, iff_false]
    exact backproj_ne_of_not_center_le (hlift.2.2.1 i)

end TwoFiber

end Unlabeled
