module

public import Unlabeled.Incidence
public import Mathlib.Algebra.MvPolynomial.Eval
import Unlabeled.Charts
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.FinCases

/-! One-view incidence and simultaneous nonvanishing (§9.5). -/

@[expose] public noncomputable section
namespace Unlabeled.DecoderKernel
open Matrix Module MvPolynomial
open scoped LinearAlgebra.Projectivization

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 4) R
abbrev Frame (F : Type*) (n : ℕ) := Fin n → Fin 2 → Fin 4 → F

variable {F : Type*} [Field F] {n d : ℕ} {w : World F n}
    (x : Frame F n) (y : Fin n → ImageLine F) (S : Finset (Fin n))

theorem exists_frame (w : World F n) :
    ∃ x : Frame F n, ∀ i, (w i).IsBasis (x i 0) (x i 1) := by
  choose u v h using fun i => (w i).exists_isBasis
  exact ⟨fun i => ![u i, v i], h⟩

def equations : Mat F →ₗ[F] ({i // i ∉ S} × Fin 2 → F) where
  toFun D q := (y q.1.val).rep ⬝ᵥ (D *ᵥ x q.1.val q.2)
  map_add' A B := by
    funext q
    simp only [add_mulVec, dotProduct_add, Pi.add_apply]
  map_smul' a A := by
    funext q
    simp only [smul_mulVec, dotProduct_smul, Pi.smul_apply, RingHom.id_apply]

def kernel := LinearMap.ker (equations x y S)

theorem mem_kernel {D : Mat F} : D ∈ kernel x y S ↔
    ∀ i ∉ S, ∀ s, (y i).rep ⬝ᵥ (D *ᵥ x i s) = 0 := by
  rw [kernel, LinearMap.mem_ker]
  exact ⟨fun h i hi s => congrFun h (⟨i,hi⟩,s),
    fun h => funext fun q => h q.1.val q.1.property q.2⟩

theorem ordered_iff (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    {D : Mat F} {hr : D.rank = 3} (hv : Valid (Camera.mk' D hr) w)
    (i : Fin n) (a : Fin 3 → F) (ha : a ≠ 0) :
    hv.ordered i = Projectivization.mk F a ha ↔ ∀ s, a ⬝ᵥ (D *ᵥ x i s) = 0 := by
  unfold Valid.ordered
  rw [imageLine_mk hr (hb i)]
  constructor
  · intro he s
    obtain ⟨r,hrx⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 he.symm
    rw [← hrx, smul_dotProduct, dotProduct_comm]
    fin_cases s
    · exact (congrArg (r • ·) (dot_self_cross (D *ᵥ x i 0) (D *ᵥ x i 1))).trans (smul_zero _)
    · exact (congrArg (r • ·) (dot_cross_self (D *ᵥ x i 0) (D *ᵥ x i 1))).trans (smul_zero _)
  · intro he
    by_contra hh
    have hh := (Projectivization.independent_pair_iff_ne _ _).2 hh
    rw [
      Projectivization.independent_mk_iff_LinearIndependent,
      ← crossProduct_ne_zero_iff_linearIndependent] at hh
    exact hh (by rw [imageVec, cross_cross_eq_smul_sub_smul, dotProduct_comm _ a,
      dotProduct_comm _ a, he, he, zero_smul, zero_smul, sub_zero])

theorem kernel_iff (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    {D : Mat F} {hr : D.rank = 3} (hv : Valid (Camera.mk' D hr) w) :
    D ∈ kernel x y S ↔ ∀ i ∉ S, hv.ordered i = y i := by
  rw [mem_kernel]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  exact ((ordered_iff x hb hv i _ (y i).rep_ne_zero).symm.trans
    (congrArg (hv.ordered i = ·) (y i).mk_rep).to_iff)

def basis := Module.finBasis F (kernel x y S)

variable {K : Submodule F (Mat F)} (b : Basis (Fin d) F K) (z : Fin d → F)

def matrixAt : Mat F := (b.equivFun.symm z).val

theorem exists_coordinates {D : Mat F} (h : D ∈ K) : ∃ z, matrixAt b z = D := by
  exact ⟨b.equivFun ⟨D,h⟩, congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨D,h⟩)⟩

def polyCamera : Mat (MvPolynomial (Fin d) F) :=
  Matrix.of fun a j => ∑ i, X i * MvPolynomial.C ((b i).val a j)

theorem eval_camera : (polyCamera b).map (eval z) = matrixAt b z := by
  ext a j
  simp [polyCamera, matrixAt, Basis.equivFun_symm_apply, Matrix.sum_apply]

def polyImage (i : Fin n) :=
  lineVec (polyCamera b) (fun s a => MvPolynomial.C (x i s a))

theorem eval_image (i : Fin n) :
    eval z ∘ polyImage x b i = lineVec (matrixAt b z) (x i) := by
  funext a
  simp only [Function.comp_apply, polyImage, map_lineVec, eval_camera, eval_C]

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Condition (n : ℕ) := Unit ⊕ (Fin n ⊕ Pair n)

def Component : Condition n → Type
  | .inl _ => Fin 3 → Fin 4
  | .inr _ => Fin 3

instance (i : Condition n) : Fintype (Component i) := by
  cases i <;> unfold Component <;> infer_instance

/-- Only the linear equations omit S. All lines and all unordered pairs occur here. -/
def tests : ∀ i : Condition n, Component i → MvPolynomial (Fin d) F
  | .inl _, t => ((polyCamera b).submatrix id t).det
  | .inr (.inl i), a => polyImage x b i a
  | .inr (.inr p), a => (polyImage x b p.val.1 ⨯₃ polyImage x b p.val.2) a

theorem tests_iff (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    (∀ i, ∃ j, eval z (tests x b i j) ≠ 0) ↔
    ∃ hr : (matrixAt b z).rank = 3, Valid (Camera.mk' (matrixAt b z) hr) w := by
  have minor (t : Fin 3 → Fin 4) :
      eval z (tests x b (.inl ()) t) = ((matrixAt b z).submatrix id t).det := by
    change eval z ((polyCamera b).submatrix id t).det = _
    rw [RingHom.map_det, ← eval_camera]
    rfl
  have single (i : Fin n) :
      (∃ a, eval z (tests x b (.inr (.inl i)) a) ≠ 0) ↔
      lineVec (matrixAt b z) (x i) ≠ 0 := by
    rw [← eval_image x b z i, Function.ne_iff]
    rfl
  have pair (p : Pair n) :
      (∃ a, eval z (tests x b (.inr (.inr p)) a) ≠ 0) ↔
      lineVec (matrixAt b z) (x p.val.1) ⨯₃ lineVec (matrixAt b z) (x p.val.2) ≠ 0 := by
    rw [← eval_image x b z, ← eval_image x b z, ← map_cross, Function.ne_iff]
    rfl
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h (.inl ())
    have hr := (rank_eq_three_iff (matrixAt b z)).2 ⟨t, (minor t).symm.trans_ne ht⟩
    refine ⟨hr, (valid_mk'_iff hr hb).2 ⟨fun i => (single i).1 (h _), ?_⟩⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact (pair ⟨(i,j),hl⟩).1 (h _)
    · rw [← cross_anticomm, neg_ne_zero]
      exact (pair ⟨(j,i),hl⟩).1 (h _)
  · rintro ⟨hr,hv⟩
    obtain ⟨hs,hp⟩ := (valid_mk'_iff hr hb).1 hv
    rintro (⟨⟩ | (i | p))
    · obtain ⟨t,ht⟩ := (rank_eq_three_iff _).1 hr
      exact ⟨t,(minor t).trans_ne ht⟩
    · exact (single i).2 (hs i)
    · exact (pair p).2 (hp _ _ p.property.ne)

theorem exists_iff (b : Basis (Fin d) F (kernel x y S))
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    (∃ z, ∀ i, ∃ j, eval z (tests x b i j) ≠ 0) ↔
    ∃ c : Camera F, ∃ hv : Valid c w, ∀ i ∉ S, hv.ordered i = y i := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hr,hv⟩ := (tests_iff x b z hb).1 hz
    exact ⟨_,hv,(kernel_iff x y S hb hv).1 (b.equivFun.symm z).property⟩
  · rintro ⟨c,hv,he⟩
    induction c using Camera.ind with
    | h D hr =>
      obtain ⟨z,hz⟩ := exists_coordinates b ((kernel_iff x y S hb hv).2 he)
      refine ⟨z,(tests_iff x b z hb).2 ?_⟩
      rw [hz]
      exact ⟨hr,hv⟩

end Unlabeled.DecoderKernel
