module
public import Unlabeled.Incidence
public import Unlabeled.Modular
import Mathlib.Tactic.FinCases

@[expose] public section
namespace Unlabeled.SixInput
open scoped Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Lines := Fin 6 → Fin 2 → Fin 4 → ℤ
abbrev Cam := Matrix (Fin 3) (Fin 4) ℤ

def LINES : Lines :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 1, 0], ![0, 1, 0, 1]],
    ![![1, 0, 1, 4], ![0, 1, -1, 4]],
    ![![1, 0, -1, 4], ![0, 1, -4, -2]],
    ![![1, 0, 3, -4], ![0, 1, -2, 2]]]

def DUAL : Lines :=
  ![![![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![1, 0, -1, 0], ![0, 1, 0, -1]],
    ![![1, -1, -1, 0], ![4, 4, 0, -1]],
    ![![1, 4, 1, 0], ![4, -2, 0, -1]],
    ![![3, -2, -1, 0], ![4, -2, 0, 1]]]

def A : Fin 9 → Cam :=
  ![Matrix.of ![![1, -3, 0, 0], ![14, 0, -3, 0], ![-20, 0, 0, -3]],
    Matrix.of ![![2, -1, 0, 0], ![4, 0, -1, 0], ![0, 0, 0, -1]],
    Matrix.of ![![22, 22, 0, 0], ![-19, 0, 22, 0], ![20, 0, 0, 22]],
    Matrix.of ![![1, -2, 0, 0], ![1, 0, -2, 0], ![0, 0, 0, -2]],
    Matrix.of ![![2, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]],
    Matrix.of ![![4, -5, 0, 0], ![6, 0, -5, 0], ![-4, 0, 0, -5]],
    Matrix.of ![![14, -5, 0, 0], ![8, 0, -5, 0], ![15, 0, 0, -5]],
    Matrix.of ![![0, 1, 0, 0], ![-2, 0, 1, 0], ![2, 0, 0, 1]],
    Matrix.of ![![2, 0, 0, 0], ![0, 1, 2, 0], ![0, -10, 0, 2]]]

def B : Fin 9 → Cam :=
  ![Matrix.of ![![0, 0, 407, 0], ![33, 360, 154, -1092], ![-396, -1212, -220, 1560]],
    Matrix.of ![![0, 0, 56, -80], ![-5, 12, 7, -132], ![-48, -16, 0, 0]],
    Matrix.of ![![0, 0, 418, 1364], ![-7, 12, -1102, -3534], ![12, -8, 1160, 3720]],
    Matrix.of ![![0, 0, 1, 2], ![-28, 48, -77, 78], ![48, -32, 0, 0]],
    Matrix.of ![![0, 0, 8, -64], ![-6, 11, 0, 0], ![26, 5, 28, -48]],
    Matrix.of ![![0, 0, 220, -220], ![117, -127, 105, -180], ![-386, -84, -70, 120]],
    Matrix.of ![![0, 0, 5920, -11840], ![211, -1317, 640, -7680], ![-4863, -439, 1200, -14400]],
    Matrix.of ![![0, 0, 48, 16], ![13, -3, 8, -96], ![-66, -106, -8, 96]],
    Matrix.of ![![0, 0, 20, -60], ![-23, 54, -15, -10], ![54, 68, 150, 100]]]


def C : Cam := Matrix.of ![![2, 3, 4, 5], ![-1, 7, 9, -5], ![8, 7, 3, 4]]

def h (L : Lines) (M : Cam) (i : Fin 6) := lineVec M (L i)

def jac (L : Lines) (D : Fin 9 → Cam) : Matrix (Fin 108) (Fin 156) ℤ :=
  (incidence (fun j => h L (D j)) D L (fun _ => rawCamera) rawWorld).submatrix
    (rowEquiv 9 6).symm (rawColEquiv 9 6).symm

def JA := jac LINES A
def JB := jac DUAL B

theorem orthogonal : ∀ i s t, LINES i s ⬝ᵥ DUAL i t = 0 := by
  simp only [dotProduct, Fin.sum_univ_four]
  decide +kernel

/-- Two independent columns in each integral basis matrix. -/
def pairCols (i : Fin 6) : Fin 2 → Fin 4 :=
  if i = 1 then ![2,3] else ![0,1]

theorem minorLines : ∀ i, ((Matrix.of (LINES i)).submatrix id (pairCols i)).det ≠ 0 := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply]
  decide +kernel

theorem minorDual : ∀ i, ((Matrix.of (DUAL i)).submatrix id
    (if i = 1 then ![0,1] else ![2,3])).det ≠ 0 := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply]
  decide +kernel

abbrev Good (L : Lines) (M : Cam) :=
  (∀ i, ∃ a, h L M i a ≠ 0) ∧
  (∀ i j, i ≠ j → ∃ a, (h L M i ⨯₃ h L M j) a ≠ 0)

private theorem fast (L : Lines) (M : Cam) (i : Fin 6) :
    h L M i = (fun a => M a 0 * L i 0 0 + M a 1 * L i 0 1 +
      M a 2 * L i 0 2 + M a 3 * L i 0 3) ⨯₃
      (fun a => M a 0 * L i 1 0 + M a 1 * L i 1 1 +
      M a 2 * L i 1 2 + M a 3 * L i 1 3) := by
  unfold h lineVec Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four]

theorem goodA : ∀ v, Good LINES (A v) := by
  simp only [Good, fast, cross_apply]
  decide +kernel

theorem goodB : ∀ v, Good DUAL (B v) := by
  simp only [Good, fast, cross_apply]
  decide +kernel

theorem goodC : Good LINES C := by
  simp only [Good, fast, cross_apply]
  decide +kernel

theorem proportional : ∀ v i a, (h LINES (A v) i ⨯₃ h DUAL (B v) i) a = 0 := by
  simp only [fast, cross_apply]
  decide +kernel

def colsA (v : Fin 9) : Fin 3 → Fin 4 :=
  if v = 8 then ![0,1,2] else ![1,2,3]

theorem minorA : ∀ v, ((A v).submatrix id (colsA v)).det ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

theorem minorB : ∀ v, ((B v).submatrix id ![0,1,2]).det ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

theorem minorC : (C.submatrix id ![0,1,2]).det ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

variable (F : Type*) [Field F] [CharZero F]
def mat (M : Cam) := M.map (Int.castRingHom F)
def x (L : Lines) (i : Fin 6) (s : Fin 2) (b : Fin 4) : F := L i s b
def y (L : Lines) (M : Cam) (i : Fin 6) : Fin 3 → F := fun a => h L M i a

theorem full (M : Cam) (c : Fin 3 → Fin 4) (d : (M.submatrix id c).det ≠ 0) :
    (mat F M).rank = 3 := by
  have hd : ((mat F M).submatrix id c).det ≠ 0 := by
    change ((Int.castRingHom F).mapMatrix (M.submatrix id c)).det ≠ 0
    rw [← (Int.castRingHom F).map_det]
    exact Int.cast_ne_zero.mpr d
  exact le_antisymm (by simpa using Matrix.rank_le_card_height (mat F M))
    (by simpa using Modular.card_le_rank_of_minor (mat F M) id c hd)

variable {L : Lines} {M : Cam}
theorem ynz (g : Good L M) (i : Fin 6) : y F L M i ≠ 0 := by
  obtain ⟨a, ha⟩ := g.1 i
  exact fun e => ha (Int.cast_eq_zero.mp (congrFun e a : (h L M i a : F) = 0))

omit [CharZero F] in
theorem y_eq (L : Lines) (M : Cam) (i : Fin 6) :
    y F L M i = imageVec (mat F M) (x F L i 0) (x F L i 1) :=
  funext (map_lineVec (Int.castRingHom F) M (L i))

theorem independent (g : Good L M) (i : Fin 6) :
    LinearIndependent F ![x F L i 0, x F L i 1] := by
  have hn := ynz F g i
  rw [y_eq, imageVec, crossProduct_ne_zero_iff_linearIndependent] at hn
  apply LinearIndependent.of_comp (mat F M).mulVecLin
  rw [show (mat F M).mulVecLin ∘ ![x F L i 0, x F L i 1] =
      ![mat F M *ᵥ x F L i 0, mat F M *ᵥ x F L i 1] by
        funext s; fin_cases s <;> rfl]
  exact hn

omit [CharZero F] in
theorem castCross (u v : Fin 3 → ℤ) (a : Fin 3) :
    ((u ⨯₃ v) a : F) = ((fun b => (u b : F)) ⨯₃ (fun b => (v b : F))) a := by
  fin_cases a <;> simp [cross_apply]

def world (g : Good L M) : World F 6 :=
  fun i => Line.ofBasis _ _ (independent F g i)

variable {N : Cam}
theorem visible (g : Good L M) (g' : Good L N) (r : (mat F N).rank = 3) (i : Fin 6) :
    Visible (Camera.mk' _ r) (world F g i) := by
  apply (visible_mk'_iff r (Line.ofBasis_isBasis _ _ (independent F g i))).2
  rw [← y_eq]
  exact ynz F g' i

theorem projected (g : Good L M) (g' : Good L N) (r : (mat F N).rank = 3) (i : Fin 6) :
    imageLine (Camera.mk' _ r) (world F g i) (visible F g g' r i) =
      Projectivization.mk F (y F L N i) (ynz F g' i) := by
  refine (imageLine_mk r (Line.ofBasis_isBasis _ _ (independent F g i)) (visible F g g' r i)).trans ?_
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, y_eq]⟩

theorem valid (g : Good L M) (g' : Good L N) (r : (mat F N).rank = 3) :
    Valid (Camera.mk' _ r) (world F g) := by
  refine ⟨visible F g g' r, ?_⟩
  intro i j e
  dsimp only at e
  rw [projected F g g' r, projected F g g' r, Projectivization.mk_eq_mk_iff'] at e
  obtain ⟨t, ht⟩ := e
  by_contra hij
  obtain ⟨a, ha⟩ := g'.2 i j hij
  apply ha
  apply (Int.cast_eq_zero (α := F)).mp
  rw [castCross]
  change (y F L N i ⨯₃ y F L N j) a = 0
  rw [← ht, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  rfl

theorem rankA (v : Fin 9) : (mat F (A v)).rank = 3 := full F _ _ (minorA v)
theorem rankB (v : Fin 9) : (mat F (B v)).rank = 3 := full F _ _ (minorB v)
theorem rankC : (mat F C).rank = 3 := full F _ _ minorC

theorem validA (v : Fin 9) : Valid (Camera.mk' _ (rankA F v)) (world F goodC) :=
  valid F goodC (goodA v) _
theorem validB (v : Fin 9) : Valid (Camera.mk' _ (rankB F v)) (world F (goodB 0)) :=
  valid F (goodB 0) (goodB v) _
theorem validC : Valid (Camera.mk' _ (rankC F)) (world F goodC) :=
  valid F goodC goodC _

theorem ordered_eq (v : Fin 9) : (validA F v).ordered = (validB F v).ordered := by
  funext i
  unfold Valid.ordered
  rw [projected F goodC (goodA v) (rankA F v),
    projected F (goodB 0) (goodB v) (rankB F v), eq_comm, Projectivization.mk_eq_mk_iff']
  have hz : y F LINES (A v) i ⨯₃ y F DUAL (B v) i = 0 := by
    funext a
    exact (castCross F (h LINES (A v) i) (h DUAL (B v) i) a).symm.trans
      (Int.cast_eq_zero.mpr (proportional v i a))
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' (ynz F (goodA v) i)).mpr hn)) hz

end Unlabeled.SixInput
