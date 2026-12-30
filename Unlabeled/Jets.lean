module

public import Unlabeled.IncidenceDiff
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conormal spaces and their derivatives (§5, seven and eight lines)

The coordinate and differential part of the two tests in the lemma on conormal spaces. There are
`n = 5 + t` lines and any finite number of views. No numerical input is used here, and the ranks
that the certificates provide appear as hypotheses.

* `Normalizable.exists_normWorld`, `normWorld_unique`, `exists_swap`: worlds satisfying an explicit
  genericity condition have a normalized representative, unique up to the order of two eigenvalues.
* `HasSpaceDeriv`: the derivative `S → E / S` of a varying subspace, defined by differentiating
  local sections. `IsRowFrame.exists_deriv` computes it in a frame of row vectors, and
  `IsMatrixOf` records its matrix on the columns that span the kernel of the frame.
* `conormalN`, `conormalP`: the spaces `N_j` and `P_j`. The projection to view `j` is injective when
  the map omitting view `j` has surjective differential (`conormal_projection_injective`), and `P_j`
  depends only on the image of the differential (`conormalP_eq_of_range_eq`).
* `testA`, `testB`: the matrices of the two tests. In (A) the change of the cross products is
  included, in (B) the images are held fixed, as in equation (6).
-/

@[expose] public section

open Module
open scoped Matrix Topology MatrixGroups

namespace Unlabeled.Jets

/-! ### Normalized worlds -/

section Normalization

variable {F : Type*} [Field F] {t : ℕ}

/-- The rows of `[I | G]`. -/
def graphRows (G : Matrix (Fin 2) (Fin 2) F) : Fin 2 → Fin 4 → F :=
  ![![1, 0, G 0 0, G 0 1], ![0, 1, G 1 0, G 1 1]]

theorem graphRows_independent (G : Matrix (Fin 2) (Fin 2) F) :
    LinearIndependent F ![graphRows G 0, graphRows G 1] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [graphRows] at h0 h1
  exact ⟨h0, h1⟩

/-- The row space of `[I | G]`. -/
def graphLine (G : Matrix (Fin 2) (Fin 2) F) : Line F :=
  Line.ofBasis _ _ (graphRows_independent G)

theorem mem_graphLine {G : Matrix (Fin 2) (Fin 2) F} {x : Fin 4 → F} :
    x ∈ (graphLine G).space ↔
      x 2 = x 0 * G 0 0 + x 1 * G 1 0 ∧ x 3 = x 0 * G 0 1 + x 1 * G 1 1 := by
  change x ∈ Submodule.span F {_, _} ↔ _
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [graphRows]
  · rintro ⟨h2, h3⟩
    refine ⟨x 0, x 1, ?_⟩
    ext i
    fin_cases i <;> simp [graphRows, h2, h3]

/-- The plane of the first two coordinates. -/
def firstLine : Line F := Line.ofBasis ![1, 0, 0, 0] ![0, 1, 0, 0] (by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩)

/-- The plane of the last two coordinates. -/
def secondLine : Line F := Line.ofBasis ![0, 0, 1, 0] ![0, 0, 0, 1] (by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrFun h 2
  have h1 := congrFun h 3
  simp at h0 h1
  exact ⟨h0, h1⟩)

theorem mem_firstLine {x : Fin 4 → F} :
    x ∈ (firstLine : Line F).space ↔ x 2 = 0 ∧ x 3 = 0 := by
  change x ∈ Submodule.span F {_, _} ↔ _
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h2, h3⟩
    refine ⟨x 0, x 1, ?_⟩
    ext i
    fin_cases i <;> simp [h2, h3]

theorem mem_secondLine {x : Fin 4 → F} :
    x ∈ (secondLine : Line F).space ↔ x 0 = 0 ∧ x 1 = 0 := by
  change x ∈ Submodule.span F {_, _} ↔ _
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h2, h3⟩
    refine ⟨x 2, x 3, ?_⟩
    ext i
    fin_cases i <;> simp [h2, h3]

theorem normLines_independent (w : NormVar t → F) (i : Fin (5 + t)) :
    LinearIndependent F ![normLines w i 0, normLines w i 1] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  induction i using Fin.addCases with
  | left i => fin_cases i <;> simp_all [normLines]
  | right q => simp_all [normLines]

/-- The world with bases `normLines w`. -/
def normWorld (w : NormVar t → F) : World F (5 + t) := fun i =>
  Line.ofBasis _ _ (normLines_independent w i)

theorem normWorld_isBasis (w : NormVar t → F) (i : Fin (5 + t)) :
    (normWorld w i).IsBasis (normLines w i 0) (normLines w i 1) := rfl

/-- The graph of the fourth line. -/
def fourth (w : NormVar t → F) : Matrix (Fin 2) (Fin 2) F :=
  !![w (.inl 0), 0; 0, w (.inl 1)]

/-- The graph of the fifth line. -/
def fifth (w : NormVar t → F) : Matrix (Fin 2) (Fin 2) F :=
  !![w (.inr (.inl 0)), w (.inr (.inl 1)); 1, w (.inr (.inl 2))]

/-- The graphs of the remaining lines. -/
def later (w : NormVar t → F) (q : Fin t) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun s a => w (.inr (.inr (q, s, a)))

theorem normWorld_zero (w : NormVar t → F) : normWorld w (Fin.castAdd t 0) = firstLine := by
  apply Line.ext
  simp [normWorld, firstLine, Line.ofBasis, normLines]

theorem normWorld_one (w : NormVar t → F) : normWorld w (Fin.castAdd t 1) = secondLine := by
  apply Line.ext
  simp [normWorld, secondLine, Line.ofBasis, normLines]

theorem normWorld_two (w : NormVar t → F) : normWorld w (Fin.castAdd t 2) = graphLine 1 := by
  apply Line.ext
  simp [normWorld, graphLine, graphRows, Line.ofBasis, normLines]

theorem normWorld_three (w : NormVar t → F) :
    normWorld w (Fin.castAdd t 3) = graphLine (fourth w) := by
  apply Line.ext
  simp [normWorld, graphLine, graphRows, Line.ofBasis, normLines, fourth]

theorem normWorld_four (w : NormVar t → F) :
    normWorld w (Fin.castAdd t 4) = graphLine (fifth w) := by
  apply Line.ext
  simp [normWorld, graphLine, graphRows, Line.ofBasis, normLines, fifth]

theorem normWorld_later (w : NormVar t → F) (q : Fin t) :
    normWorld w (Fin.natAdd 5 q) = graphLine (later w q) := by
  apply Line.ext
  simp [normWorld, graphLine, graphRows, Line.ofBasis, normLines, later]

/-- A projectivity carries a line to `L'` once it carries a basis into `L'`. -/
theorem smul_line_eq {g : GL (Fin 4) F} {L L' : Line F} {u v : Fin 4 → F} (h : L.IsBasis u v)
    (hu : g.val *ᵥ u ∈ L'.space) (hv : g.val *ᵥ v ∈ L'.space) : g • L = L' := by
  apply Line.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← h.smul g, Submodule.span_le]
    rintro x (rfl | rfl)
    exacts [hu, hv]
  · rw [(g • L).finrank_eq, L'.finrank_eq]

theorem mem_of_smul_line_eq {g : GL (Fin 4) F} {L L' : Line F} (h : g • L = L') {x : Fin 4 → F}
    (hx : x ∈ L.space) : g.val *ᵥ x ∈ L'.space := by
  rw [← h, Line.smul_space]
  exact Submodule.mem_map_of_mem hx

/-- `X` acts on the first two and `Y` on the last two coordinates of row vectors. -/
def blocks (X Y : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 4) (Fin 4) F :=
  !![X 0 0, X 1 0, 0, 0; X 0 1, X 1 1, 0, 0; 0, 0, Y 0 0, Y 1 0; 0, 0, Y 0 1, Y 1 1]

theorem det_blocks (X Y : Matrix (Fin 2) (Fin 2) F) : (blocks X Y).det = X.det * Y.det := by
  simp [blocks, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The projectivity of two invertible blocks. -/
noncomputable def blockGL (X Y : Matrix (Fin 2) (Fin 2) F) (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    GL (Fin 4) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (blocks X Y) (by
    rw [det_blocks]; exact mul_ne_zero hX hY)

variable (X Y : Matrix (Fin 2) (Fin 2) F) (hX : X.det ≠ 0) (hY : Y.det ≠ 0)

theorem blocks_mulVec (x : Fin 4 → F) :
    blocks X Y *ᵥ x = ![x 0 * X 0 0 + x 1 * X 1 0, x 0 * X 0 1 + x 1 * X 1 1,
      x 2 * Y 0 0 + x 3 * Y 1 0, x 2 * Y 0 1 + x 3 * Y 1 1] := by
  ext i
  fin_cases i <;> simp [blocks, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem blockGL_val : (blockGL X Y hX hY).val = blocks X Y := rfl

theorem blockGL_first : blockGL X Y hX hY • (firstLine : Line F) = firstLine := by
  apply smul_line_eq (Line.ofBasis_isBasis _ _ _) <;>
    rw [blockGL_val, blocks_mulVec, mem_firstLine] <;> simp

theorem blockGL_second : blockGL X Y hX hY • (secondLine : Line F) = secondLine := by
  apply smul_line_eq (Line.ofBasis_isBasis _ _ _) <;>
    rw [blockGL_val, blocks_mulVec, mem_secondLine] <;> simp

/-- The block projectivity sends the graph `G` to `X⁻¹ G Y`. -/
theorem blockGL_graph {G G' : Matrix (Fin 2) (Fin 2) F} (h : X * G' = G * Y) :
    blockGL X Y hX hY • graphLine G = graphLine G' := by
  have e := fun i j => congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  apply smul_line_eq (Line.ofBasis_isBasis _ _ _) <;>
    rw [blockGL_val, blocks_mulVec, mem_graphLine] <;> simp [graphRows, e]

/-! #### Uniqueness up to the order of the two eigenvalues -/

/-- The normalized variables for the other order of the eigenvalues of the fourth graph. -/
def swapVar (w : NormVar t → F) : NormVar t → F :=
  Sum.elim ![w (.inl 1), w (.inl 0)]
    (Sum.elim ![w (.inr (.inl 2)), w (.inr (.inl 1)), w (.inr (.inl 0))] fun p =>
      (!![later w p.1 1 1, w (.inr (.inl 1)) * later w p.1 1 0;
        later w p.1 0 1 / w (.inr (.inl 1)), later w p.1 0 0] : Matrix _ _ F) p.2.1 p.2.2)

/-- Both orders occur. They are exchanged by a projectivity when the upper right entry of the
fifth graph is nonzero. -/
theorem exists_swap (w : NormVar t → F) (hb : w (.inr (.inl 1)) ≠ 0) :
    ∃ g : GL (Fin 4) F, g • normWorld w = normWorld (swapVar w) := by
  let X : Matrix (Fin 2) (Fin 2) F := !![0, w (.inr (.inl 1)); 1, 0]
  have hX : X.det ≠ 0 := by simpa [X, Matrix.det_fin_two] using hb
  refine ⟨blockGL X X hX hX, funext fun i => ?_⟩
  change blockGL X X hX hX • normWorld w i = _
  induction i using Fin.addCases with
  | left i =>
    fin_cases i
    · change _ • normWorld w (Fin.castAdd t 0) = normWorld _ (Fin.castAdd t 0)
      rw [normWorld_zero, normWorld_zero, blockGL_first]
    · change _ • normWorld w (Fin.castAdd t 1) = normWorld _ (Fin.castAdd t 1)
      rw [normWorld_one, normWorld_one, blockGL_second]
    · change _ • normWorld w (Fin.castAdd t 2) = normWorld _ (Fin.castAdd t 2)
      rw [normWorld_two, normWorld_two]
      exact blockGL_graph _ _ _ _ (by rw [Matrix.mul_one, Matrix.one_mul])
    · change _ • normWorld w (Fin.castAdd t 3) = normWorld _ (Fin.castAdd t 3)
      rw [normWorld_three, normWorld_three]
      apply blockGL_graph
      ext a b
      fin_cases a <;> fin_cases b <;> simp [X, fourth, swapVar, Matrix.mul_apply, mul_comm]
    · change _ • normWorld w (Fin.castAdd t 4) = normWorld _ (Fin.castAdd t 4)
      rw [normWorld_four, normWorld_four]
      apply blockGL_graph
      ext a b
      fin_cases a <;> fin_cases b <;> simp [X, fifth, swapVar, Matrix.mul_apply, mul_comm]
  | right q =>
    rw [normWorld_later, normWorld_later]
    apply blockGL_graph
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [X, later, swapVar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> field_simp <;> ring

theorem normVar_ext {w w' : NormVar t → F} (h4 : fourth w = fourth w') (h5 : fifth w = fifth w')
    (hl : ∀ q, later w q = later w' q) : w = w' := by
  have e4 := fun i j => congrFun (congrFun h4 i) j
  have e5 := fun i j => congrFun (congrFun h5 i) j
  funext k
  rcases k with k | k | ⟨q, a, b⟩
  · fin_cases k
    · simpa [fourth] using e4 0 0
    · simpa [fourth] using e4 1 1
  · fin_cases k
    · simpa [fifth] using e5 0 0
    · simpa [fifth] using e5 0 1
    · simpa [fifth] using e5 1 1
  · exact congrFun (congrFun (hl q) a) b

/-- The normalization is unique up to the order of the eigenvalues, and the normalizing
projectivity is unique up to scalars for each order. -/
theorem normWorld_unique (g : GL (Fin 4) F) (w w' : NormVar t → F)
    (hd : w (.inl 0) ≠ w (.inl 1)) (hb : w (.inr (.inl 1)) ≠ 0)
    (h : g • normWorld w = normWorld w') :
    (w' = w ∧ ∃ a : F, g.val = a • (1 : Matrix (Fin 4) (Fin 4) F)) ∨ w' = swapVar w := by
  have hm (i : Fin (5 + t)) : g • normWorld w i = normWorld w' i := congrFun h i
  have m0 := hm (Fin.castAdd t 0)
  have m1 := hm (Fin.castAdd t 1)
  have m2 := hm (Fin.castAdd t 2)
  have m3 := hm (Fin.castAdd t 3)
  have m4 := hm (Fin.castAdd t 4)
  have ml := fun q => hm (Fin.natAdd 5 q)
  simp only [normWorld_zero, normWorld_one, normWorld_two, normWorld_three, normWorld_four,
    normWorld_later] at m0 m1 m2 m3 m4 ml
  have ex (x : Fin 4 → F) (i : Fin 4) : (g.val *ᵥ x) i =
      g.val i 0 * x 0 + g.val i 1 * x 1 + g.val i 2 * x 2 + g.val i 3 * x 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have a0 := mem_of_smul_line_eq m0 (x := ![1, 0, 0, 0]) (by rw [mem_firstLine]; simp)
  have a1 := mem_of_smul_line_eq m0 (x := ![0, 1, 0, 0]) (by rw [mem_firstLine]; simp)
  have b0 := mem_of_smul_line_eq m1 (x := ![0, 0, 1, 0]) (by rw [mem_secondLine]; simp)
  have b1 := mem_of_smul_line_eq m1 (x := ![0, 0, 0, 1]) (by rw [mem_secondLine]; simp)
  have gr {G G' : Matrix (Fin 2) (Fin 2) F} (e : g • graphLine G = graphLine G') (s : Fin 2) :=
    mem_graphLine.1 (mem_of_smul_line_eq e (x := graphRows G s) (by
      rw [mem_graphLine]; fin_cases s <;> simp [graphRows]))
  have c0 := gr m2 0
  have c1 := gr m2 1
  have d0 := gr m3 0
  have d1 := gr m3 1
  have f0 := gr m4 0
  have f1 := gr m4 1
  have l0 := fun q => gr (ml q) 0
  have l1 := fun q => gr (ml q) 1
  clear gr
  rw [mem_firstLine] at a0 a1
  rw [mem_secondLine] at b0 b1
  simp only [ex] at a0 a1 b0 b1 c0 c1 d0 d1 f0 f1 l0 l1
  simp at a0 a1 b0 b1
  obtain ⟨z20, z30⟩ := a0
  obtain ⟨z21, z31⟩ := a1
  obtain ⟨z02, z12⟩ := b0
  obtain ⟨z03, z13⟩ := b1
  simp [graphRows, z20, z30, z21, z31, z02, z12, z03, z13] at c0 c1
  obtain ⟨e22, e32⟩ := c0
  obtain ⟨e23, e33⟩ := c1
  simp [graphRows, fourth, fifth, z20, z30, z21, z31, z02, z12, z03, z13, e22, e32, e23, e33]
    at d0 d1 f0 f1 l0 l1
  have inj := mulVecLin_injective g
  have n0 : ¬ (g.val 0 0 = 0 ∧ g.val 1 0 = 0) := by
    rintro ⟨p, q⟩
    have : (![1, 0, 0, 0] : Fin 4 → F) = 0 := inj (by
      ext i; rw [Matrix.mulVecLin_apply, ex, map_zero]; fin_cases i <;> simp [p, q, z20, z30])
    simpa using congrFun this 0
  have n1 : ¬ (g.val 0 1 = 0 ∧ g.val 1 1 = 0) := by
    rintro ⟨p, q⟩
    have : (![0, 1, 0, 0] : Fin 4 → F) = 0 := inj (by
      ext i; rw [Matrix.mulVecLin_apply, ex, map_zero]; fin_cases i <;> simp [p, q, z21, z31])
    simpa using congrFun this 1
  by_cases h00 : g.val 0 0 = 0
  · have h10 : g.val 1 0 ≠ 0 := fun e => n0 ⟨h00, e⟩
    have k1 : w (.inl 0) = w' (.inl 1) := d0.2.resolve_right h10
    have h11 : g.val 1 1 = 0 := d1.2.resolve_left fun e => hd (k1.trans e.symm)
    have h01 : g.val 0 1 ≠ 0 := fun e => n1 ⟨e, h11⟩
    have k2 : w (.inl 1) = w' (.inl 0) := d1.1.resolve_right h01
    simp only [h00, h11, zero_mul, add_zero, zero_add] at f0 f1 l0 l1
    right
    apply normVar_ext
    · ext a b; fin_cases a <;> fin_cases b <;> simp [fourth, swapVar, k1, k2]
    · have r0 := mul_left_cancel₀ h01 f1.1
      have r1 : w' (.inr (.inl 1)) = w (.inr (.inl 1)) :=
        mul_left_cancel₀ h01 (f1.2.symm.trans f0.1.symm)
      have r2 := mul_left_cancel₀ h10 f0.2
      ext a b; fin_cases a <;> fin_cases b <;> simp [fifth, swapVar, r0, r1, r2]
    · intro q
      have r0 := mul_left_cancel₀ h01 (l1 q).1
      have r3 := mul_left_cancel₀ h10 (l0 q).2
      have r1 : w (.inr (.inl 1)) * later w q 1 0 = later w' q 0 1 := by
        apply mul_left_cancel₀ h01
        rw [← mul_assoc, f0.1, (l1 q).2]
      have r2 : later w q 0 1 / w (.inr (.inl 1)) = later w' q 1 0 := by
        rw [div_eq_iff hb]
        apply mul_left_cancel₀ h01
        rw [(l0 q).1, ← f0.1]; ring
      ext a b
      fin_cases a <;> fin_cases b
      · exact r0.symm
      · exact r1.symm
      · exact r2.symm
      · exact r3.symm
  · have k1 : w (.inl 0) = w' (.inl 0) := d0.1.resolve_right h00
    have h01 : g.val 0 1 = 0 := d1.1.resolve_left fun e => hd (k1.trans e.symm)
    have h11 : g.val 1 1 ≠ 0 := fun e => n1 ⟨h01, e⟩
    have k2 : w (.inl 1) = w' (.inl 1) := d1.2.resolve_right h11
    have h10 : g.val 1 0 = 0 := d0.2.resolve_left fun e => hd (e.trans k2.symm)
    simp only [h01, h10, zero_mul, add_zero, zero_add] at f0 f1 l0 l1
    have e : g.val 1 1 = g.val 0 0 := f1.1.symm
    rw [e] at f0 f1 l0 l1
    left
    refine ⟨(normVar_ext ?_ ?_ fun q => ?_).symm, g.val 0 0, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;> simp [fourth, k1, k2]
    · have r0 := mul_left_cancel₀ h00 f0.1
      have r1 := mul_left_cancel₀ h00 f0.2
      have r2 := mul_left_cancel₀ h00 f1.2
      ext a b; fin_cases a <;> fin_cases b <;> simp [fifth, r0, r1, r2]
    · ext a b
      fin_cases a <;> fin_cases b
      · exact mul_left_cancel₀ h00 (l0 q).1
      · exact mul_left_cancel₀ h00 (l0 q).2
      · exact mul_left_cancel₀ h00 (l1 q).1
      · exact mul_left_cancel₀ h00 (l1 q).2
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [h01, h10, e, z20, z30, z21, z31, z02, z12, z03, z13, e22, e32, e23, e33]


/-! #### Existence -/

/-- A line that misses the last coordinate plane is a graph over the first. -/
theorem exists_graph {L : Line F} (h : Disjoint L.space (secondLine : Line F).space) :
    ∃ G, L = graphLine G := by
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  have hu : u ∈ L.space := hb ▸ Submodule.subset_span (by simp)
  have hv : v ∈ L.space := hb ▸ Submodule.subset_span (by simp)
  have li := LinearIndependent.pair_iff.1 hb.linearIndependent
  have hD : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h0
    have z (a b : F) (h1 : a * u 0 + b * v 0 = 0) (h2 : a * u 1 + b * v 1 = 0) :
        a = 0 ∧ b = 0 := by
      apply li
      have hm : a • u + b • v ∈ L.space := L.space.add_mem (L.space.smul_mem _ hu)
        (L.space.smul_mem _ hv)
      exact Submodule.disjoint_def.1 h _ hm (mem_secondLine.2 ⟨by simpa using h1, by simpa using h2⟩)
    have c0 := z (v 0) (-u 0) (by ring) (by linear_combination -h0)
    have c1 := z (v 1) (-u 1) (by linear_combination h0) (by ring)
    have := z 1 0 (by simpa using c0.2) (by simpa using c1.2)
    exact one_ne_zero this.1
  obtain ⟨D, hDd⟩ : ∃ D, D = u 0 * v 1 - u 1 * v 0 := ⟨_, rfl⟩
  rw [← hDd] at hD
  refine ⟨!![(v 1 * u 2 - u 1 * v 2) / D, (v 1 * u 3 - u 1 * v 3) / D;
    (u 0 * v 2 - v 0 * u 2) / D, (u 0 * v 3 - v 0 * u 3) / D], ?_⟩
  apply Line.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← hb, Submodule.span_le]
    rintro x (rfl | rfl) <;>
    · change _ ∈ (graphLine _).space
      rw [mem_graphLine]
      constructor <;> simp <;> field_simp <;> rw [hDd] <;> ring
  · rw [L.finrank_eq, (graphLine _).finrank_eq]

/-- The second graph is invertible when it also misses the first coordinate plane. -/
theorem det_ne_zero_of_disjoint {G : Matrix (Fin 2) (Fin 2) F}
    (h : Disjoint (graphLine G).space (firstLine : Line F).space) : G.det ≠ 0 := by
  intro h0
  obtain ⟨a, ha, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e0 e1
  have := Submodule.disjoint_def.1 h ![a 0, a 1, 0, 0]
    (mem_graphLine.2 ⟨by simpa using e0.symm, by simpa using e1.symm⟩)
    (mem_firstLine.2 ⟨by simp, by simp⟩)
  apply ha
  ext i
  fin_cases i
  · simpa using congrFun this 0
  · simpa using congrFun this 1

theorem disjoint_smul (g : GL (Fin 4) F) {L L' : Line F} (h : Disjoint L.space L'.space) :
    Disjoint (g • L).space (g • L').space := by
  rw [Line.smul_space, Line.smul_space]
  exact Submodule.disjoint_map (mulVecLin_injective g) h

/-- Two complementary lines can be moved to the coordinate planes. -/
theorem exists_coordinates {L L' : Line F} (h : Disjoint L.space L'.space) :
    ∃ g : GL (Fin 4) F, g • L = firstLine ∧ g • L' = secondLine := by
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  obtain ⟨u', v', hb'⟩ := L'.exists_isBasis
  have li := LinearIndependent.pair_iff.1 hb.linearIndependent
  have li' := LinearIndependent.pair_iff.1 hb'.linearIndependent
  let Q : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i => ![u i, v i, u' i, v' i]
  have hQ (x : Fin 4 → F) : Q *ᵥ x = (x 0 • u + x 1 • v) + (x 2 • u' + x 3 • v') := by
    ext i
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hdet : Q.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hQ] at h1
    have m1 : x 0 • u + x 1 • v ∈ L.space := hb ▸ Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
    have m2 : x 2 • u' + x 3 • v' ∈ L'.space := hb' ▸ Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
    have m3 : x 0 • u + x 1 • v ∈ L'.space := by
      rw [eq_neg_of_add_eq_zero_left h1]; exact L'.space.neg_mem m2
    have z := Submodule.disjoint_def.1 h _ m1 m3
    rw [z, zero_add] at h1
    obtain ⟨x0, x1⟩ := li _ _ z
    obtain ⟨x2, x3⟩ := li' _ _ h1
    apply hx
    ext i
    fin_cases i <;> simp [x0, x1, x2, x3]
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hdet
  have e (x y : Fin 4 → F) (hxy : Q *ᵥ x = y) : (g⁻¹).val *ᵥ y = x := by
    have : (g⁻¹).val * Q = 1 := by
      change (g⁻¹).val * g.val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← hxy, Matrix.mulVec_mulVec, this, Matrix.one_mulVec]
  refine ⟨g⁻¹, smul_line_eq hb ?_ ?_, smul_line_eq hb' ?_ ?_⟩
  · rw [e ![1, 0, 0, 0] u (by rw [hQ]; simp), mem_firstLine]; simp
  · rw [e ![0, 1, 0, 0] v (by rw [hQ]; simp), mem_firstLine]; simp
  · rw [e ![0, 0, 1, 0] u' (by rw [hQ]; simp), mem_secondLine]; simp
  · rw [e ![0, 0, 0, 1] v' (by rw [hQ]; simp), mem_secondLine]; simp

/-- Two complementary lines, a third complementary to both, and transversality of the others to
the second line give graph coordinates with the third graph equal to the identity. -/
theorem exists_graphs {n : ℕ} (L : World F n) (i₀ i₁ i₂ : Fin n) (h20 : i₂ ≠ i₁)
    (h02 : Disjoint (L i₂).space (L i₀).space) (h01 : i₀ ≠ i₁)
    (h1 : ∀ i, i ≠ i₁ → Disjoint (L i).space (L i₁).space) :
    ∃ (g : GL (Fin 4) F) (G : Fin n → Matrix (Fin 2) (Fin 2) F),
      g • L i₀ = firstLine ∧ g • L i₁ = secondLine ∧ g • L i₂ = graphLine 1 ∧
      ∀ i, i ≠ i₁ → g • L i = graphLine (G i) := by
  obtain ⟨g, g0, g1⟩ := exists_coordinates (h1 i₀ h01)
  have hG : ∀ i, ∃ G, i ≠ i₁ → g • L i = graphLine G := fun i => by
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨G, e⟩ := exists_graph (g1 ▸ disjoint_smul g (h1 i hi))
      exact ⟨G, fun _ => e⟩
  choose G eG using hG
  have hd : (G i₂).det ≠ 0 :=
    det_ne_zero_of_disjoint (by rw [← eG i₂ h20, ← g0]; exact disjoint_smul g h02)
  have hi : (G i₂)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hd
  have h1' : (1 : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero
  refine ⟨blockGL 1 (G i₂)⁻¹ h1' hi * g, fun i => G i * (G i₂)⁻¹, ?_, ?_, ?_, fun i h => ?_⟩
  · rw [mul_smul, g0, blockGL_first]
  · rw [mul_smul, g1, blockGL_second]
  · rw [mul_smul, eG i₂ h20]
    exact blockGL_graph _ _ _ _ (by
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)])
  · rw [mul_smul, eG i h]
    exact blockGL_graph _ _ _ _ (Matrix.one_mul _)

/-- Simultaneous normalization of two graphs. The first becomes diagonal with distinct eigenvalues,
the second gets lower left entry one. -/
theorem exists_conjugation [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2) (Fin 2) F)
    (hA : (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) ≠ 0) (hAB : (A * B - B * A).det ≠ 0) :
    ∃ (X : Matrix (Fin 2) (Fin 2) F) (l m a b d : F), X.det ≠ 0 ∧ l ≠ m ∧ b ≠ 0 ∧
      X * !![l, 0; 0, m] = A * X ∧ X * !![a, b; 1, d] = B * X := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))
    (n := 2) (by norm_num)
  have hr0 : r ≠ 0 := by rintro rfl; apply hA; rw [← hr]; ring
  let l := (A 0 0 + A 1 1 + r) / 2
  let m := (A 0 0 + A 1 1 - r) / 2
  have hlm : l ≠ m := by
    intro h
    apply hr0
    have : l - m = r := by simp only [l, m]; field_simp; ring
    rw [← this, h, sub_self]
  have eig (c : F) (hc : c = l ∨ c = m) : ∃ v : Fin 2 → F, v ≠ 0 ∧ A *ᵥ v = c • v := by
    have : (A - c • (1 : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases hc with rfl | rfl <;> simp [l, m] <;> field_simp <;> linear_combination hr
    obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at e
    exact sub_eq_zero.1 e
  obtain ⟨v, hv, ev⟩ := eig l (.inl rfl)
  obtain ⟨w, hw, ew⟩ := eig m (.inr rfl)
  let Z : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i => ![v i, w i]
  have hZ (c : Fin 2 → F) : Z *ᵥ c = c 0 • v + c 1 • w := by
    ext i
    simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hD : Z.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hZ] at e
    have e' := congrArg (A *ᵥ ·) e
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ev, ew, Matrix.mulVec_zero] at e'
    have e1 : (c 0 * (l - m)) • v = 0 := by
      have : (c 0 * (l - m)) • v = (c 0 • l • v + c 1 • m • w) - m • (c 0 • v + c 1 • w) := by
        ext i; simp; ring
      rw [this, e, e', smul_zero, sub_zero]
    have c0 : c 0 = 0 :=
      (mul_eq_zero.1 ((smul_eq_zero.1 e1).resolve_right hv)).resolve_right (sub_ne_zero.2 hlm)
    rw [c0, zero_smul, zero_add] at e
    have c1 := (smul_eq_zero.1 e).resolve_right hw
    apply hc
    ext i
    fin_cases i
    exacts [c0, c1]
  have uZ := isUnit_iff_ne_zero.2 hD
  let D : Matrix (Fin 2) (Fin 2) F := !![l, 0; 0, m]
  have eD : Z * D = A * Z := by
    ext i j
    fin_cases j
    · have := congrFun ev i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at this
      simp [Z, D, Matrix.mul_apply, Fin.sum_univ_two, this, mul_comm]
    · have := congrFun ew i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at this
      simp [Z, D, Matrix.mul_apply, Fin.sum_univ_two, this, mul_comm]
  let C := Z⁻¹ * (B * Z)
  have eC : Z * C = B * Z := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uZ, Matrix.one_mul]
  have comm : Z * (D * C - C * D) = (A * B - B * A) * Z := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, eD, ← Matrix.mul_assoc Z C D, eC, Matrix.mul_assoc A,
      eC, Matrix.mul_assoc B, eD, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hc : (D * C - C * D).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det comm
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at this
    exact mul_ne_zero hAB hD this.symm
  have hc' : (D * C - C * D).det = (l - m) ^ 2 * (C 0 1 * C 1 0) := by
    have d0 : D 0 0 = l := rfl
    have d1 : D 0 1 = 0 := rfl
    have d2 : D 1 0 = 0 := rfl
    have d3 : D 1 1 = m := rfl
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, d0, d1,
      d2, d3]
    ring
  rw [hc'] at hc
  have hbc := right_ne_zero_of_mul hc
  have c10 := right_ne_zero_of_mul hbc
  refine ⟨Z * !![1, 0; 0, C 1 0], l, m, C 0 0, C 0 1 * C 1 0, C 1 1, ?_, hlm, hbc, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hD (by simpa [Matrix.det_fin_two] using c10)
  · change _ * D = _
    rw [← Matrix.mul_assoc, ← eD, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [← Matrix.mul_assoc, ← eC, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The genericity condition for the normalized chart. In graph coordinates the discriminant of the
fourth graph and the determinant of its commutator with the fifth are nonzero. Both are unchanged
by simultaneous conjugation, the remaining freedom of the coordinates. -/
def Normalizable (L : World F (5 + t)) : Prop :=
  ∃ (g : GL (Fin 4) F) (G : Fin (5 + t) → Matrix (Fin 2) (Fin 2) F),
    g • L (Fin.castAdd t 0) = firstLine ∧ g • L (Fin.castAdd t 1) = secondLine ∧
    g • L (Fin.castAdd t 2) = graphLine 1 ∧
    (∀ i, i ≠ Fin.castAdd t 1 → g • L i = graphLine (G i)) ∧
    (G (Fin.castAdd t 3) 0 0 - G (Fin.castAdd t 3) 1 1) ^ 2 +
      4 * (G (Fin.castAdd t 3) 0 1 * G (Fin.castAdd t 3) 1 0) ≠ 0 ∧
    (G (Fin.castAdd t 3) * G (Fin.castAdd t 4) - G (Fin.castAdd t 4) * G (Fin.castAdd t 3)).det ≠ 0

/-- Every world satisfying the genericity condition has a normalized representative, with distinct
eigenvalues and both off-diagonal entries of the fifth graph nonzero. -/
theorem Normalizable.exists_normWorld [IsAlgClosed F] (h2 : (2 : F) ≠ 0) {L : World F (5 + t)}
    (h : Normalizable L) : ∃ (g : GL (Fin 4) F) (w : NormVar t → F),
      w (.inl 0) ≠ w (.inl 1) ∧ w (.inr (.inl 1)) ≠ 0 ∧ g • L = normWorld w := by
  obtain ⟨g, G, g0, g1, g2, gG, hA, hAB⟩ := h
  obtain ⟨X, l, m, a, b, d, hX, hlm, hb, e4, e5⟩ := exists_conjugation h2 _ _ hA hAB
  let w : NormVar t → F := Sum.elim ![l, m] (Sum.elim ![a, b, d] fun p =>
    (X⁻¹ * (G (Fin.natAdd 5 p.1) * X)) p.2.1 p.2.2)
  refine ⟨blockGL X X hX hX * g, w, hlm, hb, funext fun i => ?_⟩
  change (blockGL X X hX hX * g) • L i = _
  rw [mul_smul]
  induction i using Fin.addCases with
  | left i =>
    fin_cases i
    · change _ • g • L (Fin.castAdd t 0) = normWorld _ (Fin.castAdd t 0)
      rw [normWorld_zero, g0, blockGL_first]
    · change _ • g • L (Fin.castAdd t 1) = normWorld _ (Fin.castAdd t 1)
      rw [normWorld_one, g1, blockGL_second]
    · change _ • g • L (Fin.castAdd t 2) = normWorld _ (Fin.castAdd t 2)
      rw [normWorld_two, g2]
      exact blockGL_graph _ _ _ _ (by rw [Matrix.mul_one, Matrix.one_mul])
    · change _ • g • L (Fin.castAdd t 3) = normWorld _ (Fin.castAdd t 3)
      rw [normWorld_three, gG _ (by simp [Fin.ext_iff])]
      exact blockGL_graph _ _ _ _ e4
    · change _ • g • L (Fin.castAdd t 4) = normWorld _ (Fin.castAdd t 4)
      rw [normWorld_four, gG _ (by simp [Fin.ext_iff])]
      exact blockGL_graph _ _ _ _ e5
  | right q =>
    rw [normWorld_later, gG _ (by simp [Fin.ext_iff]; omega)]
    apply blockGL_graph
    change X * (X⁻¹ * (G (Fin.natAdd 5 q) * X)) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul]

theorem graphLine_zero : graphLine (0 : Matrix (Fin 2) (Fin 2) F) = firstLine := by
  apply Line.ext
  ext x
  rw [mem_graphLine, mem_firstLine]
  simp

/-- The graphs of the lines of a normalized world other than the second. -/
def normGraph (w : NormVar t → F) : Fin (5 + t) → Matrix (Fin 2) (Fin 2) F :=
  Fin.addCases ![0, 0, 1, fourth w, fifth w] (later w)

theorem normGraph_left (w : NormVar t → F) (i : Fin 5) :
    normGraph w (Fin.castAdd t i) = (![0, 0, 1, fourth w, fifth w] : Fin 5 → _) i :=
  Fin.addCases_left i

theorem normGraph_right (w : NormVar t → F) (q : Fin t) :
    normGraph w (Fin.natAdd 5 q) = later w q := Fin.addCases_right q

/-- The condition is satisfied on the normalized chart itself, for distinct eigenvalues and a
nonzero upper right entry of the fifth graph. -/
theorem normWorld_normalizable (w : NormVar t → F) (hd : w (.inl 0) ≠ w (.inl 1))
    (hb : w (.inr (.inl 1)) ≠ 0) : Normalizable (normWorld w) := by
  refine ⟨1, normGraph w, ?_, ?_, ?_, fun i hi => ?_,
    ?_, ?_⟩
  · rw [one_smul, normWorld_zero]
  · rw [one_smul, normWorld_one]
  · rw [one_smul, normWorld_two]
  · rw [one_smul]
    induction i using Fin.addCases with
    | left i =>
      rw [normGraph_left]
      fin_cases i
      · exact (normWorld_zero w).trans graphLine_zero.symm
      · exact absurd rfl hi
      · exact normWorld_two w
      · exact normWorld_three w
      · exact normWorld_four w
    | right q => rw [normGraph_right, normWorld_later]
  · rw [normGraph_left]
    simpa [fourth] using sub_ne_zero.2 hd
  · rw [normGraph_left, normGraph_left]
    have : (fourth w * fifth w - fifth w * fourth w).det =
        (w (.inl 0) - w (.inl 1)) ^ 2 * w (.inr (.inl 1)) := by
      rw [Matrix.det_fin_two]
      simp [fourth, fifth]
      ring
    change (fourth w * fifth w - fifth w * fourth w).det ≠ 0
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hd)) hb

/-- A camera matrix with nonzero last entry has a unique normalized representative. -/
theorem exists_normCamera {C : Matrix (Fin 3) (Fin 4) F} (h : C 2 3 ≠ 0) :
    ∃! z : Fin 11 → F, C = C 2 3 • normCamera z := by
  refine ⟨fun g => (![C 0 0, C 0 1, C 0 2, C 0 3, C 1 0, C 1 1, C 1 2, C 1 3, C 2 0, C 2 1,
    C 2 2] : Fin 11 → F) g / C 2 3, ?_, fun z hz => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [normCamera, mul_div_cancel₀, h]
  · have e := fun a b => congrFun (congrFun hz a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    funext g
    rw [eq_div_iff h, mul_comm]
    fin_cases g
    · exact (e 0 0).symm
    · exact (e 0 1).symm
    · exact (e 0 2).symm
    · exact (e 0 3).symm
    · exact (e 1 0).symm
    · exact (e 1 1).symm
    · exact (e 1 2).symm
    · exact (e 1 3).symm
    · exact (e 2 0).symm
    · exact (e 2 1).symm
    · exact (e 2 2).symm

/-- The normalized world has `4n - 15` variables. -/
theorem card_normVar (t : ℕ) : Fintype.card (NormVar t) = 4 * (5 + t) - 15 := by
  simp; omega

/-- With `m` normalized cameras there are `4n - 15 + 11m` variables. -/
theorem card_normIndex (m t : ℕ) :
    Fintype.card (NormIndex (Fin m) t) = 4 * (5 + t) - 15 + 11 * m := by
  rw [Fintype.card_sum, card_normVar, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

end Normalization

/-! ### Varying row spaces -/

section Frames

variable {K : Type*} [NontriviallyNormedField K] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] [NormedAddCommGroup E'] [NormedSpace K E'] {ρ β φ σ : Type*}

/-- Entrywise differentiability of a family of matrices. -/
def EntryDiff (F : E → Matrix ρ β K) (x : E) : Prop :=
  ∀ i j, DifferentiableAt K (fun y => F y i j) x

/-- The entrywise derivative in the direction `v`. -/
noncomputable def jet (F : E → Matrix ρ β K) (x v : E) : Matrix ρ β K :=
  Matrix.of fun i j => fderiv K (fun y => F y i j) x v

/-- The entrywise derivative of a family of vectors. -/
noncomputable def vecJet (f : E → β → K) (x v : E) : β → K :=
  fun i => fderiv K (fun y => f y i) x v

theorem jet_add (F : E → Matrix ρ β K) (x v w : E) : jet F x (v + w) = jet F x v + jet F x w := by
  ext i j; simp [jet]

theorem jet_smul (F : E → Matrix ρ β K) (x : E) (a : K) (v : E) :
    jet F x (a • v) = a • jet F x v := by
  ext i j; simp [jet]

theorem jet_const (A : Matrix ρ β K) (x v : E) : jet (fun _ => A) x v = 0 := by
  ext i j; simp [jet]

theorem EntryDiff.const (A : Matrix ρ β K) (x : E) : EntryDiff (fun _ => A) x :=
  fun _ _ => differentiableAt_const _

theorem jet_congr {F G : E → Matrix ρ β K} {x : E} (h : ∀ᶠ y in 𝓝 x, F y = G y) (v : E) :
    jet F x v = jet G x v := by
  ext i j
  have : (fun y => F y i j) =ᶠ[𝓝 x] fun y => G y i j := h.mono fun y hy => by simp only [hy]
  simp only [jet, Matrix.of_apply, this.fderiv_eq]

theorem EntryDiff.comp {F : E → Matrix ρ β K} {τ : E' → E} {x : E'} (hF : EntryDiff F (τ x))
    (hτ : DifferentiableAt K τ x) : EntryDiff (F ∘ τ) x :=
  fun i j => (hF i j).comp x hτ

theorem jet_comp {F : E → Matrix ρ β K} {τ : E' → E} {x : E'} (hF : EntryDiff F (τ x))
    (hτ : DifferentiableAt K τ x) (v : E') :
    jet (F ∘ τ) x v = jet F (τ x) (fderiv K τ x v) := by
  ext i j
  have := fderiv_comp (𝕜 := K) x (hF i j) hτ
  exact congrArg (fun L => L v) this

theorem vecJet_eq [Fintype β] {f : E → β → K} {x : E} (h : DifferentiableAt K f x) (v : E) :
    vecJet f x v = fderiv K f x v := by
  ext i
  simp only [vecJet, fderiv_apply h]
  rfl

theorem dotJet [Fintype β] {f g : E → β → K} {x : E} (hf : DifferentiableAt K f x)
    (hg : DifferentiableAt K g x) (v : E) :
    fderiv K (fun y => f y ⬝ᵥ g y) x v = vecJet f x v ⬝ᵥ g x + f x ⬝ᵥ vecJet g x v := by
  have hf := differentiableAt_pi.1 hf
  have hg := differentiableAt_pi.1 hg
  unfold dotProduct
  rw [fderiv_fun_sum (A := fun a y => f y a * g y a) (fun a _ => (hf a).mul (hg a)),
    sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_mul (hf a) (hg a)]
  simp [vecJet, mul_comm, add_comm]

theorem dotDiff [Fintype β] {f g : E → β → K} {x : E} (hf : DifferentiableAt K f x)
    (hg : DifferentiableAt K g x) : DifferentiableAt K (fun y => f y ⬝ᵥ g y) x := by
  have hf := differentiableAt_pi.1 hf
  have hg := differentiableAt_pi.1 hg
  unfold dotProduct
  exact DifferentiableAt.fun_sum fun a _ => (hf a).mul (hg a)

theorem EntryDiff.row {F : E → Matrix ρ β K} [Fintype β] {x : E} (h : EntryDiff F x) (i : ρ) :
    DifferentiableAt K (fun y => F y i) x := differentiableAt_pi.2 (h i)

theorem EntryDiff.col {F : E → Matrix ρ β K} [Fintype ρ] {x : E} (h : EntryDiff F x) (j : β) :
    DifferentiableAt K (fun y i => F y i j) x := differentiableAt_pi.2 fun i => h i j

theorem EntryDiff.mul [Fintype β] {F : E → Matrix ρ β K} {G : E → Matrix β φ K} {x : E}
    (hF : EntryDiff F x) (hG : EntryDiff G x) : EntryDiff (fun y => F y * G y) x :=
  fun i j => dotDiff (hF.row i) (hG.col j)

theorem jet_mul [Fintype β] {F : E → Matrix ρ β K} {G : E → Matrix β φ K} {x : E}
    (hF : EntryDiff F x) (hG : EntryDiff G x) (v : E) :
    jet (fun y => F y * G y) x v = jet F x v * G x + F x * jet G x v := by
  ext i j
  exact dotJet (hF.row i) (hG.col j) v

theorem EntryDiff.vecMul [Fintype ρ] [Fintype β] {f : E → ρ → K} {F : E → Matrix ρ β K} {x : E}
    (hf : DifferentiableAt K f x) (hF : EntryDiff F x) :
    DifferentiableAt K (fun y => f y ᵥ* F y) x :=
  differentiableAt_pi.2 fun j => dotDiff hf (hF.col j)

theorem jet_vecMul [Fintype ρ] [Fintype β] {f : E → ρ → K} {F : E → Matrix ρ β K} {x : E}
    (hf : DifferentiableAt K f x) (hF : EntryDiff F x) (v : E) :
    fderiv K (fun y => f y ᵥ* F y) x v = fderiv K f x v ᵥ* F x + f x ᵥ* jet F x v := by
  rw [← vecJet_eq (EntryDiff.vecMul hf hF), ← vecJet_eq hf]
  ext j
  exact dotJet hf (hF.col j) v

theorem EntryDiff.det [Fintype ρ] [DecidableEq ρ] {F : E → Matrix ρ ρ K} {x : E}
    (h : EntryDiff F x) : DifferentiableAt K (fun y => (F y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun s _ => (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (h (s i) i).hasFDerivAt).differentiableAt

theorem EntryDiff.inv [Fintype ρ] [DecidableEq ρ] {F : E → Matrix ρ ρ K} {x : E}
    (h : EntryDiff F x) (h0 : (F x).det ≠ 0) : EntryDiff (fun y => (F y)⁻¹) x := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (h.det.inv h0).mul (EntryDiff.det fun a b => ?_)
  by_cases hj : a = j
  · subst hj; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hj]; exact h a b

theorem EntryDiff.eventually_det [Fintype ρ] [DecidableEq ρ] {F : E → Matrix ρ ρ K} {x : E}
    (h : EntryDiff F x) (h0 : (F x).det ≠ 0) : ∀ᶠ y in 𝓝 x, IsUnit (F y).det :=
  (h.det.continuousAt.eventually_ne h0).mono fun _ hy => isUnit_iff_ne_zero.2 hy

/-- The row space of a matrix. -/
def rowSpace [Fintype ρ] (F : Matrix ρ β K) : Submodule K (β → K) :=
  LinearMap.range F.vecMulLinear

theorem mem_rowSpace [Fintype ρ] {F : Matrix ρ β K} {w : β → K} :
    w ∈ rowSpace F ↔ ∃ a, a ᵥ* F = w := Iff.rfl

/-- A right inverse of a matrix with independent rows. -/
theorem exists_right_inverse [Fintype ρ] [DecidableEq ρ] [Fintype β] {F : Matrix ρ β K}
    (h : Function.Injective fun a => a ᵥ* F) : ∃ R : Matrix β ρ K, F * R = 1 := by
  classical
  obtain ⟨L, hL⟩ := F.vecMulLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  refine ⟨Matrix.of fun j i => L (Pi.single j 1) i, ?_⟩
  have key (w : β → K) : w ᵥ* (Matrix.of fun j i => L (Pi.single j 1) i) = L w := by
    conv => rhs; rw [← Finset.univ_sum_single w]
    rw [map_sum]
    ext i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (w j) : β → K) = w j • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
    rfl
  apply Matrix.ext_of_single_vecMul
  intro i
  rw [← Matrix.vecMul_vecMul, key, Matrix.vecMul_one]
  exact LinearMap.congr_fun hL _

/-- `δ` is the derivative of the family of subspaces `W` at `x`, obtained by differentiating local
sections modulo `W x`. Every element of `W x` extends to a local section, so `δ` is unique. -/
structure HasSpaceDeriv [Fintype β] (W : E → Submodule K (β → K)) (x : E)
    (δ : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x) : Prop where
  section_eq : ∀ s : E → β → K, DifferentiableAt K s x → (∀ᶠ y in 𝓝 x, s y ∈ W y) →
    ∀ (h : s x ∈ W x) (v : E), δ v ⟨s x, h⟩ = (W x).mkQ (fderiv K s x v)
  extend : ∀ w ∈ W x, ∃ s : E → β → K, DifferentiableAt K s x ∧ (∀ᶠ y in 𝓝 x, s y ∈ W y) ∧ s x = w

theorem HasSpaceDeriv.unique [Fintype β] {W : E → Submodule K (β → K)} {x : E}
    {δ δ' : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x} (h : HasSpaceDeriv W x δ)
    (h' : HasSpaceDeriv W x δ') : δ = δ' := by
  ext1 v
  apply LinearMap.ext
  rintro ⟨w, hw⟩
  obtain ⟨s, hs, hW, rfl⟩ := h.extend w hw
  rw [h.section_eq s hs hW, h'.section_eq s hs hW]

/-- If the family stays in a fixed subspace `N` along the line in direction `v`, so do the images of
the derivative in that direction. -/
theorem HasSpaceDeriv.range_le [Fintype β] {W : E → Submodule K (β → K)} {x : E}
    {δ : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x} [CompleteSpace K] (h : HasSpaceDeriv W x δ)
    {N : Submodule K (β → K)} {v : E} (hN : ∀ᶠ c in 𝓝 (0 : K), W (x + c • v) ≤ N) :
    LinearMap.range (δ v) ≤ N.map (W x).mkQ := by
  rintro _ ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨s, hs, hW, rfl⟩ := h.extend w hw
  rw [h.section_eq s hs hW]
  refine Submodule.mem_map_of_mem ?_
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).1 ?_
  intro f hf
  let φ : (β → K) →L[K] K := LinearMap.toContinuousLinearMap f
  have hc : Filter.Tendsto (fun c : K => x + c • v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun c : K => x + c • v := by fun_prop
    simpa using this.tendsto 0
  have hq : (fun c : K => φ (s (x + c • v))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hN, hc.eventually hW] with c h1 h2
    exact (Submodule.mem_dualAnnihilator (W := N) f).1 hf _ (h1 h2)
  have h0 : HasFDerivAt (fun w => φ w) φ (s x) := φ.hasFDerivAt
  have h1 : HasDerivAt (fun c : K => φ (s (x + c • v))) (φ (fderiv K s x v)) 0 :=
    (h0.comp x hs.hasFDerivAt).hasLineDerivAt v
  exact h1.unique ((hasDerivAt_const (0 : K) (0 : K)).congr_of_eventuallyEq hq)

/-- `F` is a differentiable frame of the family `W` near `x`, with rows as basis vectors. -/
structure IsRowFrame [Fintype ρ] (W : E → Submodule K (β → K)) (F : E → Matrix ρ β K) (x : E) :
    Prop where
  diff : EntryDiff F x
  indep : Function.Injective fun a => a ᵥ* F x
  eq : ∀ᶠ y in 𝓝 x, W y = rowSpace (F y)

theorem IsRowFrame.comp [Fintype ρ] {W : E → Submodule K (β → K)} {F : E → Matrix ρ β K}
    {τ : E' → E} {x : E'} (h : IsRowFrame W F (τ x)) (hτ : DifferentiableAt K τ x) :
    IsRowFrame (W ∘ τ) (F ∘ τ) x :=
  ⟨h.diff.comp hτ, h.indep, hτ.continuousAt.eventually h.eq⟩

/-- The derivative computed in a frame with right inverse `R` at the base point. -/
noncomputable def frameDeriv [Fintype ρ] [Fintype β] (W : E → Submodule K (β → K))
    (F : E → Matrix ρ β K) (x : E) (R : Matrix β ρ K) : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x where
  toFun v := (W x).mkQ ∘ₗ (R * jet F x v).vecMulLinear ∘ₗ (W x).subtype
  map_add' v w := by
    ext a; simp [jet_add, Matrix.mul_add]
  map_smul' a v := by
    ext b; simp [jet_smul]

theorem IsRowFrame.exists_deriv [Fintype ρ] [Fintype β] {W : E → Submodule K (β → K)}
    {F : E → Matrix ρ β K} {x : E} (h : IsRowFrame W F x) :
    ∃ δ, HasSpaceDeriv W x δ ∧ ∀ v (a : ρ → K) (ha : a ᵥ* F x ∈ W x),
      δ v ⟨a ᵥ* F x, ha⟩ = (W x).mkQ (a ᵥ* jet F x v) := by
  classical
  obtain ⟨R, hR⟩ := exists_right_inverse h.indep
  have hx : W x = rowSpace (F x) := h.eq.self_of_nhds
  have form : ∀ v (a : ρ → K) (ha : a ᵥ* F x ∈ W x),
      frameDeriv W F x R v ⟨a ᵥ* F x, ha⟩ = (W x).mkQ (a ᵥ* jet F x v) := by
    intro v a ha
    change (W x).mkQ ((a ᵥ* F x) ᵥ* (R * jet F x v)) = _
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul a, hR, Matrix.vecMul_one]
  refine ⟨frameDeriv W F x R, ⟨fun s hs hW hsx v => ?_, fun w hw => ?_⟩, form⟩
  · have hFR : EntryDiff (fun y => F y * R) x := h.diff.mul (.const R x)
    have h1 : (F x * R).det ≠ 0 := by rw [hR, Matrix.det_one]; exact one_ne_zero
    let a : E → ρ → K := fun y => s y ᵥ* (R * (F y * R)⁻¹)
    have ha : DifferentiableAt K a x :=
      EntryDiff.vecMul hs ((EntryDiff.const R x).mul (hFR.inv h1))
    have hsa : s =ᶠ[𝓝 x] fun y => a y ᵥ* F y := by
      filter_upwards [hW, h.eq, hFR.eventually_det h1] with y hy hy' hu
      rw [hy'] at hy
      obtain ⟨b, hb⟩ := mem_rowSpace.1 hy
      have : a y = b := by
        change s y ᵥ* _ = b
        rw [← hb, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
          Matrix.vecMul_one]
      rw [this, hb]
    have hsx' : s x = a x ᵥ* F x := hsa.self_of_nhds
    have e : (⟨s x, hsx⟩ : W x) = ⟨a x ᵥ* F x, hsx' ▸ hsx⟩ := Subtype.ext hsx'
    rw [e, form, hsa.fderiv_eq, jet_vecMul ha h.diff, map_add]
    have : (W x).mkQ (fderiv K a x v ᵥ* F x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (hx ▸ ⟨_, rfl⟩)
    rw [this, zero_add]
  · rw [hx] at hw
    obtain ⟨a, rfl⟩ := mem_rowSpace.1 hw
    exact ⟨fun y => a ᵥ* F y, EntryDiff.vecMul (differentiableAt_const a) h.diff,
      h.eq.mono fun y hy => hy ▸ ⟨a, rfl⟩, rfl⟩

/-- In any frame the derivative is `a F ↦ a Ḟ` modulo the row space. -/
theorem HasSpaceDeriv.frame_eq [Fintype ρ] [Fintype β] {W : E → Submodule K (β → K)}
    {F : E → Matrix ρ β K} {x : E} {δ : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x}
    (h : HasSpaceDeriv W x δ) (hF : IsRowFrame W F x) (v : E) (a : ρ → K)
    (ha : a ᵥ* F x ∈ W x) : δ v ⟨a ᵥ* F x, ha⟩ = (W x).mkQ (a ᵥ* jet F x v) := by
  obtain ⟨δ', h', e⟩ := hF.exists_deriv
  rw [h.unique h', e]

/-- Chain rule for families with a differentiable frame. -/
theorem HasSpaceDeriv.comp [Fintype ρ] [Fintype β] {W : E → Submodule K (β → K)}
    {F : E → Matrix ρ β K} {τ : E' → E} {x : E'} {δ : E →ₗ[K] W (τ x) →ₗ[K] (β → K) ⧸ W (τ x)}
    (h : HasSpaceDeriv W (τ x) δ) (hF : IsRowFrame W F (τ x)) (hτ : DifferentiableAt K τ x) :
    HasSpaceDeriv (W ∘ τ) x (δ ∘ₗ (fderiv K τ x).toLinearMap) := by
  obtain ⟨δ', h', e⟩ := (hF.comp hτ).exists_deriv
  convert h' using 1
  ext1 v
  apply LinearMap.ext
  rintro ⟨w, hw⟩
  obtain ⟨a, rfl⟩ := mem_rowSpace.1 (hF.eq.self_of_nhds ▸ hw : w ∈ rowSpace (F (τ x)))
  refine Eq.trans ?_ (e v a hw).symm
  rw [jet_comp hF.diff hτ]
  exact h.frame_eq hF _ a hw

end Frames

/-! ### Restriction to the kernel of a frame and left kernels -/

section Kernels

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] {ρ β φ σ q : Type*} [Fintype ρ] [Fintype β]

/-- The linear forms, written as row vectors, that vanish on the columns of `M`. -/
def annih (M : Matrix β q K) : Submodule K (β → K) := LinearMap.ker M.vecMulLinear

theorem mem_annih {M : Matrix β q K} {w : β → K} : w ∈ annih M ↔ w ᵥ* M = 0 := Iff.rfl

/-- `annih M` is the annihilator of the column space in the linear dual, with no conjugation. -/
theorem mem_annih_iff_dual [Fintype q] [DecidableEq β] {M : Matrix β q K} {w : β → K} :
    w ∈ annih M ↔ dotProductEquiv K β w ∈ (LinearMap.range M.mulVecLin).dualAnnihilator := by
  classical
  rw [mem_annih, Submodule.mem_dualAnnihilator]
  constructor
  · rintro h _ ⟨v, rfl⟩
    change w ⬝ᵥ M *ᵥ v = 0
    rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    ext j
    have := h _ ⟨Pi.single j 1, rfl⟩
    change w ⬝ᵥ M *ᵥ Pi.single j 1 = 0 at this
    rwa [Matrix.dotProduct_mulVec, dotProduct_single_one] at this

theorem finrank_annih [Fintype q] (M : Matrix β q K) :
    finrank K (annih M) + M.rank = Fintype.card β := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  rw [finrank_fintype_fun_eq_card] at h
  have e : finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  rw [e] at h
  rw [annih]; omega

omit [Fintype β] in
theorem finrank_rowSpace {F : Matrix ρ β K} (h : Function.Injective fun a => a ᵥ* F) :
    finrank K (rowSpace F) = Fintype.card ρ := by
  rw [rowSpace, LinearMap.finrank_range_of_inj (f := F.vecMulLinear) h, finrank_fintype_fun_eq_card]

variable {W : Submodule K (β → K)} {k : Matrix β φ K}

/-- Restriction to the columns of `k`, as a map on the quotient by their annihilator `W`. -/
noncomputable def restrict (k : Matrix β φ K) (h : W = annih k) : (β → K) ⧸ W →ₗ[K] (φ → K) :=
  W.liftQ k.vecMulLinear h.le

theorem restrict_mkQ (h : W = annih k) (w : β → K) : restrict k h (W.mkQ w) = w ᵥ* k := rfl

/-- Nothing is lost in the quotient. -/
theorem restrict_injective (h : W = annih k) : Function.Injective (restrict k h) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ h.ge

/-- If the columns of `k` span the kernel of the frame `F`, its rows span the annihilator. -/
theorem rowSpace_eq_annih [Fintype φ] {F : Matrix ρ β K} (h0 : F * k = 0)
    (h : ∀ v, F *ᵥ v = 0 → ∃ c, k *ᵥ c = v) : rowSpace F = annih k := by
  classical
  have hle : rowSpace F ≤ annih k := by
    rintro _ ⟨a, rfl⟩
    change (a ᵥ* F) ᵥ* k = 0
    rw [Matrix.vecMul_vecMul, h0, Matrix.vecMul_zero]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := finrank_annih k
  have h2 := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  have h3 : LinearMap.ker F.mulVecLin = LinearMap.range k.mulVecLin := by
    ext v
    constructor
    · exact h v
    · rintro ⟨c, rfl⟩
      change F *ᵥ k *ᵥ c = 0
      rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  rw [h3, finrank_fintype_fun_eq_card] at h2
  have e : finrank K (rowSpace F) = finrank K (LinearMap.range F.mulVecLin) := by
    rw [rowSpace, ← Matrix.mulVecLin_transpose]
    exact Matrix.rank_transpose F
  have e' : k.rank = finrank K (LinearMap.range k.mulVecLin) := rfl
  omega

/-- A differentiable frame of the left kernel through any frame `H` at the base point. Its
derivative is determined on the columns of `A x`. -/
theorem exists_annih_frame [Fintype q] {A : E → Matrix β q K} {x : E} (hA : EntryDiff A x)
    (hi : Function.Injective fun v => A x *ᵥ v) (H : Matrix ρ β K)
    (hH : Function.Injective fun a => a ᵥ* H) (hs : rowSpace H = annih (A x)) :
    ∃ F : E → Matrix ρ β K, F x = H ∧ IsRowFrame (fun y => annih (A y)) F x ∧
      (∀ᶠ y in 𝓝 x, F y * A y = 0) ∧ ∀ v, jet F x v * A x = -(H * jet A x v) := by
  classical
  obtain ⟨Lt, hLt⟩ := exists_right_inverse (F := (A x)ᵀ) (by
    simpa only [Matrix.vecMul_transpose] using hi)
  obtain ⟨R, hR⟩ := exists_right_inverse hH
  let L := Ltᵀ
  have hL : L * A x = 1 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, hLt,
      Matrix.transpose_one]
  have hHA : H * A x = 0 := by
    apply Matrix.ext_of_single_vecMul
    intro i
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_zero]
    exact (hs ▸ ⟨_, rfl⟩ : Pi.single i 1 ᵥ* H ∈ annih (A x))
  have hLA : EntryDiff (fun y => L * A y) x := (EntryDiff.const L x).mul hA
  have d1 : (L * A x).det ≠ 0 := by rw [hL, Matrix.det_one]; exact one_ne_zero
  let F : E → Matrix ρ β K := fun y => H - H * (A y * ((L * A y)⁻¹ * L))
  have hFx : F x = H := by
    change H - H * (A x * _) = H
    rw [← Matrix.mul_assoc, hHA, Matrix.zero_mul, sub_zero]
  have hF : EntryDiff F x := by
    have := (EntryDiff.const H x).mul (hA.mul ((hLA.inv d1).mul (.const L x)))
    exact fun i j => (differentiableAt_const _).sub (this i j)
  have hFA : ∀ᶠ y in 𝓝 x, F y * A y = 0 := by
    filter_upwards [hLA.eventually_det d1] with y hy
    change (H - H * (A y * ((L * A y)⁻¹ * L))) * A y = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hy, Matrix.mul_one, sub_self]
  have hFR : EntryDiff (fun y => F y * R) x := hF.mul (.const R x)
  have d2 : (F x * R).det ≠ 0 := by rw [hFx, hR, Matrix.det_one]; exact one_ne_zero
  have cards : Fintype.card ρ + Fintype.card q = Fintype.card β := by
    rw [← finrank_annih (A x), ← hs, finrank_rowSpace hH]
    congr 1
    exact ((LinearMap.finrank_range_of_inj (f := (A x).mulVecLin) hi).trans
      (finrank_fintype_fun_eq_card K)).symm
  refine ⟨F, hFx, ⟨hF, by rw [hFx]; exact hH, ?_⟩, hFA, fun v => ?_⟩
  · filter_upwards [hFA, hLA.eventually_det d1, hFR.eventually_det d2] with y h0 h1 h2
    have iF : Function.Injective fun a => a ᵥ* F y := by
      intro a b hab
      have := congrArg (fun w => w ᵥ* (R * (F y * R)⁻¹)) hab
      simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2,
        Matrix.vecMul_one] using this
    have iA : Function.Injective fun c => A y *ᵥ c := by
      intro a b hab
      have := congrArg (fun w => ((L * A y)⁻¹ * L) *ᵥ w) hab
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1,
        Matrix.one_mulVec] using this
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨a, rfl⟩
      change (a ᵥ* F y) ᵥ* A y = 0
      rw [Matrix.vecMul_vecMul, h0, Matrix.vecMul_zero]
    · have r := finrank_annih (A y)
      have r' : (A y).rank = Fintype.card q :=
        (LinearMap.finrank_range_of_inj (f := (A y).mulVecLin) iA).trans
          (finrank_fintype_fun_eq_card K)
      rw [finrank_rowSpace iF]; omega
  · have := jet_congr hFA v
    rw [jet_mul hF hA, jet_const, hFx] at this
    exact eq_neg_of_add_eq_zero_left this

/-- The matrix of the derivative of a varying space in a frame `F` and on the columns of `k`. -/
theorem HasSpaceDeriv.restrict_eq {W : E → Submodule K (β → K)} {F : E → Matrix ρ β K} {x : E}
    {δ : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x} (h : HasSpaceDeriv W x δ) (hF : IsRowFrame W F x)
    (hk : W x = annih k) (v : E) (a : ρ → K) (ha : a ᵥ* F x ∈ W x) :
    restrict k hk (δ v ⟨a ᵥ* F x, ha⟩) = a ᵥ* (jet F x v * k) := by
  rw [h.frame_eq hF, restrict_mkQ, Matrix.vecMul_vecMul]

/-- For a family of annihilators, `δ` sends `w` to `-w Ȧ` on the columns of `A x`. This needs no
choice of a frame. -/
theorem HasSpaceDeriv.annih_eq {A : E → Matrix β q K} {x : E} (hA : EntryDiff A x)
    {δ : E →ₗ[K] annih (A x) →ₗ[K] (β → K) ⧸ annih (A x)}
    (h : HasSpaceDeriv (fun y => annih (A y)) x δ) (v : E) (w : annih (A x)) :
    restrict (A x) rfl (δ v w) = -(w.1 ᵥ* jet A x v) := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨s, hs, hW, rfl⟩ := h.extend w hw
  rw [h.section_eq s hs hW hw, restrict_mkQ]
  ext j
  have e : (fun y => s y ⬝ᵥ fun i => A y i j) =ᶠ[𝓝 x] fun _ => 0 :=
    hW.mono fun y hy => congrFun hy j
  have := dotJet hs (hA.col j) v
  rw [e.fderiv_eq, fderiv_fun_const, vecJet_eq hs] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-! #### Ranks of the derivative -/

/-- A nonzero minor of evaluations bounds a dimension from below. -/
theorem card_le_of_det {V : Type*} [AddCommGroup V] [Module K V] {S : Submodule K V}
    [FiniteDimensional K S] {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → V)
    (hf : ∀ i, f i ∈ S) (l : κ → V →ₗ[K] K) (h : (Matrix.of fun i j => l j (f i)).det ≠ 0) :
    Fintype.card κ ≤ finrank K S := by
  have li : LinearIndependent K (fun i => (⟨f i, hf i⟩ : S)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, g i • f i = 0 := by
      simpa using congrArg Subtype.val hg
    have : g ᵥ* (Matrix.of fun i j => l j (f i)) = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct] using congrArg (l j) hg'
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h this)
  exact li.fintype_card_le_finrank

/-- `M` is the matrix of a homomorphism `W → V / W`, in the frame `F₀` of `W` and on the columns of
`k`, whose annihilator is `W`. -/
def IsMatrixOf (D : W →ₗ[K] (β → K) ⧸ W) (F₀ : Matrix ρ β K) (k : Matrix β φ K)
    (M : Matrix ρ φ K) : Prop :=
  W = rowSpace F₀ ∧ ∃ hk : W = annih k, ∀ (a : ρ → K) (ha : a ᵥ* F₀ ∈ W),
    restrict k hk (D ⟨a ᵥ* F₀, ha⟩) = a ᵥ* M

theorem HasSpaceDeriv.isMatrixOf {W : E → Submodule K (β → K)} {F : E → Matrix ρ β K} {x : E}
    {δ : E →ₗ[K] W x →ₗ[K] (β → K) ⧸ W x} (h : HasSpaceDeriv W x δ) (hF : IsRowFrame W F x)
    (hk : W x = annih k) (v : E) : IsMatrixOf (δ v) (F x) k (jet F x v * k) :=
  ⟨hF.eq.self_of_nhds, hk, h.restrict_eq hF hk v⟩

/-- The rank of a homomorphism is the rank of its matrix. -/
theorem IsMatrixOf.rank_eq [Fintype φ] {D : W →ₗ[K] (β → K) ⧸ W} {F₀ : Matrix ρ β K}
    {M : Matrix ρ φ K} (h : IsMatrixOf D F₀ k M) : finrank K (LinearMap.range D) = M.rank := by
  classical
  obtain ⟨hx, hk, hM⟩ := h
  have e : (LinearMap.range D).map (restrict k hk) = LinearMap.range M.vecMulLinear := by
    ext w
    constructor
    · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := mem_rowSpace.1 (hx ▸ hu : u ∈ rowSpace F₀)
      exact ⟨a, (hM a hu).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨⟨a ᵥ* F₀, hx ▸ ⟨a, rfl⟩⟩, rfl⟩, hM a _⟩
  rw [(Submodule.equivMapOfInjective _ (restrict_injective hk) _).finrank_eq, e,
    ← Matrix.mulVecLin_transpose]
  exact Matrix.rank_transpose _

section Minors

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {δ : E →ₗ[K] W →ₗ[K] (β → K) ⧸ W}
  {F₀ : Matrix ρ β K}

/-- A nonzero minor of the flattened matrices, one row for each direction, bounds the rank of
`v ↦ δ v` into the homomorphisms. -/
theorem card_le_rank_deriv {M : κ → Matrix ρ φ K} (d : κ → E)
    (hM : ∀ i, IsMatrixOf (δ (d i)) F₀ k (M i)) (e : κ → ρ × φ)
    (hdet : (Matrix.of fun i j => M i (e j).1 (e j).2).det ≠ 0) :
    Fintype.card κ ≤ finrank K (LinearMap.range δ) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨hx, hk, -⟩ := hM i₀
  have ha (a : ρ → K) : a ᵥ* F₀ ∈ W := hx ▸ ⟨a, rfl⟩
  refine card_le_of_det (fun i => δ (d i)) (fun i => ⟨_, rfl⟩)
    (fun j => LinearMap.proj (e j).2 ∘ₗ restrict k hk ∘ₗ
      LinearMap.applyₗ (⟨Pi.single (e j).1 1 ᵥ* F₀, ha _⟩ : W)) ?_
  convert hdet using 3
  ext i j
  obtain ⟨-, _, h⟩ := hM i
  change restrict k hk (δ (d i) ⟨_, ha _⟩) (e j).2 = _
  rw [h, Matrix.single_one_vecMul]
  rfl

/-- A nonzero minor of the stacked matrices bounds the dimension of the sum of the images. -/
theorem card_le_sum_images {M : κ → Matrix ρ φ K} (d : κ → E)
    (hM : ∀ i, IsMatrixOf (δ (d i)) F₀ k (M i)) (s : κ → ρ) (e : κ → φ)
    (hdet : (Matrix.of fun i j => M i (s i) (e j)).det ≠ 0) :
    Fintype.card κ ≤ finrank K (⨆ v, LinearMap.range (δ v) : Submodule K ((β → K) ⧸ W)) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨hx, hk, -⟩ := hM i₀
  have ha (a : ρ → K) : a ᵥ* F₀ ∈ W := hx ▸ ⟨a, rfl⟩
  refine card_le_of_det (fun i => δ (d i) ⟨Pi.single (s i) 1 ᵥ* F₀, ha _⟩)
    (fun i => le_iSup (fun v => LinearMap.range (δ v)) (d i) ⟨_, rfl⟩)
    (fun j => LinearMap.proj (e j) ∘ₗ restrict k hk) ?_
  convert hdet using 3
  ext i j
  obtain ⟨-, _, h⟩ := hM i
  change restrict k hk (δ (d i) ⟨_, ha _⟩) (e j) = _
  rw [h, Matrix.single_one_vecMul]
  rfl

end Minors

end Kernels

/-! ### Explicit derivatives of the incidence matrix -/

section Explicit

variable {R : Type*} [CommRing R] {ι ν γ κ : Type*}

/-- The derivative of `C x₀ × C x₁`, for variations `C'`, `x'` of the camera and the line. -/
def lineVecJet (C C' : Matrix (Fin 3) (Fin 4) R) (x x' : Fin 2 → Fin 4 → R) : Fin 3 → R :=
  (C' *ᵥ x 0 + C *ᵥ x' 0) ⨯₃ (C *ᵥ x 1) + (C *ᵥ x 0) ⨯₃ (C' *ᵥ x 1 + C *ᵥ x' 1)

/-- The derivative of the incidence matrix with the cross products as representatives. The first
term is the change of the representatives. -/
def incidenceJet [DecidableEq ι] (C C' : ι → Matrix (Fin 3) (Fin 4) R)
    (x x' : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) : Matrix (IncRow ι ν) (IncCol ι γ κ) R :=
  incidence (fun j i => lineVecJet (C j) (C' j) (x i) (x' i)) C x dC dx +
    incidence (fun j i => lineVec (C j) (x i)) C' x' dC dx

/-- The derivative of the image part of one view. -/
def imageBlockJet [DecidableEq ν] (r : ν → Fin 3) (C C' : Matrix (Fin 3) (Fin 4) R)
    (x x' : ν → Fin 2 → Fin 4 → R) : Matrix (ν × Fin 2) (ν × Fin 2) R :=
  imageBlock r C' x + imageBlock r C x'

variable {t : ℕ}

/-- The variation of camera `j` in the normalized direction `v`. -/
def dirCam (v : NormIndex ι t → R) (j : ι) : Matrix (Fin 3) (Fin 4) R :=
  ∑ g, v (.inl (j, g)) • normCameraDir g

/-- The variation of the lines in the normalized direction `v`. -/
def dirLines (v : NormIndex ι t → R) (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) : R :=
  ∑ k, v (.inr k) * normWorldDir k i s b

end Explicit

section Analytic

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] {ρ β : Type*} [Fintype β]

theorem mulVecDiff [Fintype ρ] {M : E → Matrix ρ β K} {f : E → β → K} {x : E} (hM : EntryDiff M x)
    (hf : DifferentiableAt K f x) : DifferentiableAt K (fun y => M y *ᵥ f y) x :=
  differentiableAt_pi.2 fun i => dotDiff (hM.row i) hf

theorem mulVecJet {M : E → Matrix ρ β K} {f : E → β → K} {x : E} (hM : EntryDiff M x)
    (hf : DifferentiableAt K f x) (v : E) :
    vecJet (fun y => M y *ᵥ f y) x v = jet M x v *ᵥ f x + M x *ᵥ vecJet f x v :=
  funext fun i => dotJet (hM.row i) hf v

private theorem minorDiff {a b c d : E → K} {x : E} (ha : DifferentiableAt K a x)
    (hb : DifferentiableAt K b x) (hc : DifferentiableAt K c x) (hd : DifferentiableAt K d x) :
    DifferentiableAt K (fun y => a y * b y - c y * d y) x := (ha.mul hb).sub (hc.mul hd)

private theorem minorJet {a b c d : E → K} {x : E} (ha : DifferentiableAt K a x)
    (hb : DifferentiableAt K b x) (hc : DifferentiableAt K c x) (hd : DifferentiableAt K d x)
    (v : E) : fderiv K (fun y => a y * b y - c y * d y) x v =
      (fderiv K a x v * b x - fderiv K c x v * d x) +
        (a x * fderiv K b x v - c x * fderiv K d x v) := by
  rw [fderiv_fun_sub (ha.fun_mul hb) (hc.fun_mul hd), fderiv_fun_mul ha hb, fderiv_fun_mul hc hd]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

theorem crossDiff {f g : E → Fin 3 → K} {x : E} (hf : DifferentiableAt K f x)
    (hg : DifferentiableAt K g x) : DifferentiableAt K (fun y => f y ⨯₃ g y) x := by
  have hf := differentiableAt_pi.1 hf
  have hg := differentiableAt_pi.1 hg
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [cross_apply] <;> exact minorDiff (hf _) (hg _) (hf _) (hg _)

theorem crossJet {f g : E → Fin 3 → K} {x : E} (hf : DifferentiableAt K f x)
    (hg : DifferentiableAt K g x) (v : E) :
    vecJet (fun y => f y ⨯₃ g y) x v = vecJet f x v ⨯₃ g x + f x ⨯₃ vecJet g x v := by
  have hf := differentiableAt_pi.1 hf
  have hg := differentiableAt_pi.1 hg
  ext i
  simp only [vecJet, cross_apply, Pi.add_apply]
  fin_cases i <;> exact minorJet (hf _) (hg _) (hf _) (hg _) v

omit [Fintype β] in
theorem vecJet_const (f : β → K) (x v : E) : vecJet (fun _ => f) x v = 0 := by
  ext i; simp [vecJet]

end Analytic

/-! ### Conormal spaces in the normalized chart -/

section Conormal

variable {K : Type*} [NontriviallyNormedField K] {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

section Lift

variable [CompleteSpace K] (u v : NormIndex ι t → K)

omit [CompleteSpace K] in
theorem normVariation_cam (j : ι) : camOf (normVariation *ᵥ v) j = dirCam v j := by
  have h := congrArg (fun z => camOf z j) (normLift_add (0 : NormIndex ι t → K) v)
  have h' := normCamera_add (0 : Fin 11 → K) (fun g => v (.inl (j, g)))
  ext a b
  have e := congrFun (congrFun h a) b
  have e' := congrFun (congrFun h' a) b
  change normCamera (0 + fun g => v (.inl (j, g))) a b =
    normCamera (0 : Fin 11 → K) a b + camOf (normVariation *ᵥ v) j a b at e
  rw [e'] at e
  exact (add_left_cancel e).symm

omit [CompleteSpace K] in
theorem normVariation_lines (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) :
    linesOf (normVariation *ᵥ v : RawIndex ι (Fin (5 + t)) → K) i s b = dirLines v i s b := by
  have e := congrFun (normLift_add (0 : NormIndex ι t → K) v) (.inr (i, s, b))
  have e' := normLines_add (0 : NormVar t → K) (fun k => v (.inr k)) i s b
  change normLines (0 + fun k => v (.inr k)) i s b =
    normLines (0 : NormVar t → K) i s b + linesOf (normVariation *ᵥ v) i s b at e
  rw [e'] at e
  exact (add_left_cancel e).symm

theorem liftDiff (q : RawIndex ι (Fin (5 + t))) :
    DifferentiableAt K (fun y => normLift y q) u :=
  differentiableAt_pi.1 (normLift_deriv u).differentiableAt q

theorem liftJet (q : RawIndex ι (Fin (5 + t))) :
    fderiv K (fun y => normLift y q) u v = (normVariation *ᵥ v) q := by
  have h := fderiv_apply (normLift_deriv u).differentiableAt q
  rw [(normLift_deriv u).fderiv] at h
  exact congrArg (fun L : (NormIndex ι t → K) →L[K] K => L v) h

theorem camDiff (j : ι) : EntryDiff (fun y => camOf (normLift y) j) u :=
  fun a b => liftDiff u (.inl (j, a, b))

theorem camJet (j : ι) : jet (fun y => camOf (normLift y) j) u v = dirCam v j := by
  rw [← normVariation_cam]
  ext a b
  exact liftJet u v (.inl (j, a, b))

theorem linesDiff (i : Fin (5 + t)) (s : Fin 2) :
    DifferentiableAt K (fun y => linesOf (normLift (ι := ι) y) i s) u :=
  differentiableAt_pi.2 fun b => liftDiff u (.inr (i, s, b))

theorem linesJet (i : Fin (5 + t)) (s : Fin 2) :
    vecJet (fun y => linesOf (normLift (ι := ι) y) i s) u v = dirLines v i s := by
  ext b
  rw [← normVariation_lines]
  exact liftJet u v (.inr (i, s, b))

theorem repDiff (j : ι) (i : Fin (5 + t)) :
    DifferentiableAt K (fun y => rawImage (normLift y) j i) u :=
  crossDiff (mulVecDiff (camDiff u j) (linesDiff u i 0)) (mulVecDiff (camDiff u j) (linesDiff u i 1))

theorem repJet (j : ι) (i : Fin (5 + t)) :
    vecJet (fun y => rawImage (normLift y) j i) u v =
      lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) i) (dirLines v i) := by
  have h := crossJet (mulVecDiff (camDiff u j) (linesDiff u i 0))
    (mulVecDiff (camDiff u j) (linesDiff u i 1)) v
  rw [mulVecJet (camDiff u j) (linesDiff u i 0), mulVecJet (camDiff u j) (linesDiff u i 1),
    camJet, linesJet, linesJet] at h
  exact h

end Lift

/-- The incidence matrix in the normalized variables, with the cross products as representatives. -/
def rawJ (u : NormIndex ι t → K) : Matrix (IncRow ι (Fin (5 + t))) (NormIndex ι t) K :=
  incidence (rawImage (normLift u)) (camOf (normLift u)) (linesOf (normLift u))
    (fun _ => normCameraDir) normWorldDir

/-- The camera part of view `j`. -/
def rawT (j : ι) (u : NormIndex ι t → K) : Matrix (Fin (5 + t) × Fin 2) (Fin 11) K :=
  cameraBlock (rawImage (normLift u) j) (linesOf (normLift u)) normCameraDir

/-- The image part of view `j`. -/
def rawU (r : ι → Fin (5 + t) → Fin 3) (j : ι) (u : NormIndex ι t → K) :
    Matrix (Fin (5 + t) × Fin 2) (Fin (5 + t) × Fin 2) K :=
  imageBlock (r j) (camOf (normLift u) j) (linesOf (normLift u))

section Jets

variable [CompleteSpace K] (u v : NormIndex ι t → K)

omit [DecidableEq ι] [CompleteSpace K] in
private theorem pairDiff {f : (NormIndex ι t → K) → Fin 3 → K}
    {M : (NormIndex ι t → K) → Matrix (Fin 3) (Fin 4) K} {x : (NormIndex ι t → K) → Fin 4 → K}
    (hf : DifferentiableAt K f u) (hM : EntryDiff M u) (hx : DifferentiableAt K x u) :
    DifferentiableAt K (fun y => f y ⬝ᵥ (M y *ᵥ x y)) u := dotDiff hf (mulVecDiff hM hx)

omit [DecidableEq ι] [CompleteSpace K] in
private theorem pairJet {f : (NormIndex ι t → K) → Fin 3 → K}
    {M : (NormIndex ι t → K) → Matrix (Fin 3) (Fin 4) K} {x : (NormIndex ι t → K) → Fin 4 → K}
    (hf : DifferentiableAt K f u) (hM : EntryDiff M u) (hx : DifferentiableAt K x u) :
    fderiv K (fun y => f y ⬝ᵥ (M y *ᵥ x y)) u v =
      vecJet f u v ⬝ᵥ (M u *ᵥ x u) + f u ⬝ᵥ (jet M u v *ᵥ x u + M u *ᵥ vecJet x u v) := by
  rw [dotJet hf (mulVecDiff hM hx), mulVecJet hM hx]

theorem rawT_diff (j : ι) : EntryDiff (rawT (K := K) (t := t) j) u := fun p g =>
  pairDiff u (repDiff u j p.1) (.const (normCameraDir g) u) (linesDiff u p.1 p.2)

theorem rawT_jet (j : ι) : jet (rawT j) u v =
    cameraBlock (fun i => lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) i)
      (dirLines v i)) (linesOf (normLift u)) normCameraDir +
    cameraBlock (rawImage (normLift u) j) (dirLines v) normCameraDir := by
  ext p g
  refine (pairJet u v (repDiff u j p.1) (.const (normCameraDir g) u)
    (linesDiff u p.1 p.2)).trans ?_
  rw [repJet, jet_const, linesJet, Matrix.zero_mulVec, zero_add]
  rfl

theorem rawJ_diff : EntryDiff (rawJ (K := K) (ι := ι) (t := t)) u := by
  rintro ⟨j, p⟩ (⟨j', g⟩ | k)
  · by_cases h : j = j'
    · subst h
      simp only [rawJ, incidence_camera_self]
      exact rawT_diff u j p g
    · simp only [rawJ, incidence_camera_of_ne _ _ _ _ _ h]
      exact differentiableAt_const _
  · exact pairDiff u (repDiff u j p.1) (camDiff u j)
      (differentiableAt_const (normWorldDir k p.1 p.2))

/-- The derivative of the incidence matrix, including the change of the cross products. -/
theorem rawJ_jet : jet rawJ u v =
    incidenceJet (camOf (normLift u)) (dirCam v) (linesOf (normLift u)) (dirLines v)
      (fun _ => normCameraDir) normWorldDir := by
  ext ⟨j, p⟩ q
  rcases q with ⟨j', g⟩ | k
  · by_cases h : j = j'
    · subst h
      have e := congrFun (congrFun (rawT_jet u v j) p) g
      simp only [jet, rawJ, incidenceJet, Matrix.of_apply, Matrix.add_apply,
        incidence_camera_self] at e ⊢
      exact e
    · simp only [jet, rawJ, incidenceJet, Matrix.of_apply, Matrix.add_apply,
        incidence_camera_of_ne _ _ _ _ _ h, fderiv_fun_const, add_zero]
      rfl
  · refine (pairJet u v (repDiff u j p.1) (camDiff u j)
      (differentiableAt_const (normWorldDir k p.1 p.2))).trans ?_
    rw [repJet, camJet, vecJet_const, Matrix.mulVec_zero, add_zero]
    rfl

variable (r : ι → Fin (5 + t) → Fin 3)

theorem rawU_diff (j : ι) : EntryDiff (rawU (K := K) r j) u := by
  intro p q
  by_cases h : p.1 = q.1
  · simp only [rawU, imageBlock, Matrix.of_apply, h, ite_true]
    exact differentiableAt_pi.1 (mulVecDiff (camDiff u j) (linesDiff u q.1 p.2)) _
  · simp only [rawU, imageBlock, Matrix.of_apply, h, ite_false]
    exact differentiableAt_const _

theorem rawU_jet (j : ι) : jet (rawU r j) u v =
    imageBlockJet (r j) (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u))
      (dirLines v) := by
  ext p q
  by_cases h : p.1 = q.1
  · simp only [jet, rawU, imageBlockJet, imageBlock, Matrix.of_apply, Matrix.add_apply, h, ite_true]
    have e := congrFun (mulVecJet (camDiff u j) (linesDiff u q.1 p.2) v) ((r j q.1).succAbove q.2)
    rw [camJet, linesJet] at e
    exact e
  · simp [jet, rawU, imageBlockJet, imageBlock, h]

end Jets

end Conormal

section Spaces

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {t : ℕ} (r : ι → Fin (5 + t) → Fin 3) (α : ι → Fin (5 + t) → K)

/-- The matrix of the differential of the imaging map in the normalized variables, with the fixed
image coordinates `r` equal to `α`. -/
noncomputable def diffMat (u : NormIndex ι t → K) :
    Matrix (IncRow ι (Fin (5 + t))) (NormIndex ι t) K :=
  derivMatrix (fderiv K (imaging r α ∘ normLift) u)

/-- The coordinates `r` of all images are nonzero, so the image charts apply. -/
def InChart (u : NormIndex ι t → K) : Prop :=
  ∀ j i, rawImage (normLift u) j i (r j i) ≠ 0

/-- The conormal space of the image, the annihilator of the image of the differential. -/
noncomputable def conormal (u : NormIndex ι t → K) :
    Submodule K (IncRow ι (Fin (5 + t)) → K) := annih (diffMat r α u)

/-- The conormal space `N_j` of the differential in camera `j` alone, in the coordinates of
view `j`. -/
noncomputable def conormalN (j : ι) (u : NormIndex ι t → K) :
    Submodule K (Fin (5 + t) × Fin 2 → K) :=
  annih (Matrix.of fun q g => diffMat r α u (j, q) (.inl (j, g)))

/-- The projection `P_j` of the conormal space to view `j`. -/
noncomputable def conormalP (j : ι) (u : NormIndex ι t → K) :
    Submodule K (Fin (5 + t) × Fin 2 → K) :=
  (conormal r α u).map (LinearMap.funLeft K K (Prod.mk j))

/-- The image part of view `j` with row `(i, s)` divided by the scale of the image chart. On the
whole of a family with view `j` fixed it is constant. -/
def scaledU (j : ι) (u : NormIndex ι t → K) :
    Matrix (Fin (5 + t) × Fin 2) (Fin (5 + t) × Fin 2) K :=
  Matrix.of fun p q => rawImage (normLift u) j p.1 (r j p.1) / α j p.1 * rawU r j u p q

variable {r α} {u : NormIndex ι t → K}

omit [CompleteSpace K] in
theorem InChart.eventually [CompleteSpace K] (h : InChart r u) : ∀ᶠ y in 𝓝 u, InChart r y := by
  simp only [InChart, Filter.eventually_all]
  exact fun j i => (differentiableAt_pi.1 (repDiff u j i) (r j i)).continuousAt.eventually_ne (h j i)

omit [CompleteSpace K] [Fintype ι] [DecidableEq ι] in
theorem isUnit_rawU (h : InChart r u) (j : ι) : IsUnit (rawU r j u).det := by
  rw [rawU, det_imageBlock, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (h j i)

omit [CompleteSpace K] [Fintype ι] [DecidableEq ι] in
theorem isUnit_scaledU (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι) :
    IsUnit (scaledU r α j u).det := by
  have e : scaledU r α j u =
      Matrix.diagonal (fun p : Fin (5 + t) × Fin 2 =>
        rawImage (normLift u) j p.1 (r j p.1) / α j p.1) * rawU r j u := by
    ext p q; rw [Matrix.diagonal_mul]; rfl
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ =>
    div_ne_zero (h j p.1) (hα j p.1))).mul (isUnit_rawU h j)

/-- Equation `U df = -J`, for one view and with the cross products as representatives. -/
theorem scaledU_mul (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι) :
    scaledU r α j u * (diffMat r α u).submatrix (Prod.mk j) id =
      -(rawJ u).submatrix (Prod.mk j) id := by
  ext p c
  have e := congrFun (congrFun (normImaging_matrix r α u h) (j, p)) c
  have hs := incidence_scale r α (normLift u) (fun _ => normCameraDir) normWorldDir j p.1 p.2 c
  rw [Matrix.neg_apply] at e
  rw [show ((j, p) : IncRow ι (Fin (5 + t))) = (j, p.1, p.2) from rfl, hs] at e
  have e' : ∑ q, rawU r j u p q * diffMat r α u (j, q) c =
      -(α j p.1 / rawImage (normLift u) j p.1 (r j p.1) * rawJ u (j, p) c) := by
    refine Eq.trans ?_ e
    refine Eq.trans ?_ ((Matrix.mul_apply).trans (Fintype.sum_prod_type _)).symm
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp only [imageMatrix, Matrix.of_apply, ite_true]
      rfl
    · intro j' _ hj
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [imageMatrix, hj.symm]
    · simp
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.submatrix_apply]
  simp only [scaledU, Matrix.of_apply, mul_assoc]
  rw [← Finset.mul_sum]
  refine (congrArg _ e').trans ?_
  have h1 := h j p.1
  have h2 := hα j p.1
  simp only [id]
  field_simp

/-- The derivative of view `j` in the variables of another camera is zero. -/
theorem diffMat_of_ne (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) {j j' : ι} (hj : j ≠ j')
    (q : Fin (5 + t) × Fin 2) (g : Fin 11) : diffMat r α u (j, q) (.inl (j', g)) = 0 := by
  have e := congrArg (fun M => (scaledU r α j u)⁻¹ * M) (scaledU_mul h hα j)
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_scaledU h hα j),
    Matrix.one_mul] at e
  refine (congrFun (congrFun e q) (.inl (j', g))).trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.neg_apply, Matrix.submatrix_apply]
  change _ * -(rawJ u (j, p) (.inl (j', g))) = 0
  rw [rawJ, incidence_camera_of_ne _ _ _ _ _ hj, neg_zero, mul_zero]

omit [CompleteSpace K] [DecidableEq ι] in
theorem vecMul_views {γ : Type*} (M : Matrix (IncRow ι (Fin (5 + t))) γ K)
    (ξ : IncRow ι (Fin (5 + t)) → K) :
    ξ ᵥ* M = ∑ j, (fun q => ξ (j, q)) ᵥ* M.submatrix (Prod.mk j) id := by
  ext c
  rw [Finset.sum_apply]
  exact Fintype.sum_prod_type _

/-- Conormal vectors are the vectors `ζ_j U_j` for `ζ` in the left kernel of the incidence
matrix. -/
theorem mem_conormal_iff (h : InChart r u) (hα : ∀ j i, α j i ≠ 0)
    (ζ : IncRow ι (Fin (5 + t)) → K) :
    (fun p => ((fun q => ζ (p.1, q)) ᵥ* scaledU r α p.1 u) p.2) ∈ conormal r α u ↔
      ζ ∈ annih (rawJ u) := by
  rw [conormal, mem_annih, mem_annih, vecMul_views, vecMul_views (rawJ u)]
  have e : ∀ j, (fun q => ζ (j, q)) ᵥ* scaledU r α j u ᵥ* (diffMat r α u).submatrix (Prod.mk j) id =
      -((fun q => ζ (j, q)) ᵥ* (rawJ u).submatrix (Prod.mk j) id) := fun j => by
    rw [Matrix.vecMul_vecMul, scaledU_mul h hα, Matrix.vecMul_neg]
  simp only [e, Finset.sum_neg_distrib, neg_eq_zero]

/-- `P_j` in terms of the left kernel of the incidence matrix. -/
theorem mem_conormalP (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    {w : Fin (5 + t) × Fin 2 → K} : w ∈ conormalP r α j u ↔
      ∃ ζ ∈ annih (rawJ u), (fun q => ζ (j, q)) ᵥ* scaledU r α j u = w := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    let ζ : IncRow ι (Fin (5 + t)) → K := fun p =>
      ((fun q => ξ (p.1, q)) ᵥ* (scaledU r α p.1 u)⁻¹) p.2
    have e : ∀ j', (fun q => ζ (j', q)) ᵥ* scaledU r α j' u = fun q => ξ (j', q) := fun j' => by
      change ((fun q => ξ (j', q)) ᵥ* (scaledU r α j' u)⁻¹) ᵥ* _ = _
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_scaledU h hα j'),
        Matrix.vecMul_one]
    have e' : (fun p : IncRow ι (Fin (5 + t)) =>
        ((fun q => ζ (p.1, q)) ᵥ* scaledU r α p.1 u) p.2) = ξ :=
      funext fun p => congrFun (e p.1) p.2
    exact ⟨ζ, (mem_conormal_iff h hα ζ).1 (by rw [e']; exact hξ), e j⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨_, (mem_conormal_iff h hα ζ).2 hζ, rfl⟩

/-- `N_j` in terms of the left kernel of the camera block. -/
theorem mem_conormalN (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (ζ : Fin (5 + t) × Fin 2 → K) :
    ζ ᵥ* scaledU r α j u ∈ conormalN r α j u ↔ ζ ∈ annih (rawT j u) := by
  have e : scaledU r α j u * (Matrix.of fun q g => diffMat r α u (j, q) (.inl (j, g))) =
      -rawT j u := by
    ext p g
    have h0 := congrFun (congrFun (scaledU_mul h hα j) p) (.inl (j, g))
    rw [Matrix.mul_apply] at h0 ⊢
    refine h0.trans ?_
    rw [Matrix.neg_apply, Matrix.neg_apply, Matrix.submatrix_apply, rawJ]
    simp only [id, incidence_camera_self]
    rfl
  rw [conormalN, mem_annih, mem_annih, Matrix.vecMul_vecMul, e, Matrix.vecMul_neg, neg_eq_zero]

/-- The projected conormal space lies in the conormal space of the single camera. -/
theorem conormalP_le (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι) :
    conormalP r α j u ≤ conormalN r α j u := by
  rintro _ ⟨ξ, hξ, rfl⟩
  ext g
  have e := congrFun (mem_annih.1 hξ) (.inl (j, g))
  rw [vecMul_views, Finset.sum_apply, Finset.sum_eq_single j] at e
  · exact e
  · intro j' _ hj
    refine Finset.sum_eq_zero fun q _ => ?_
    change _ * diffMat r α u (j', q) (.inl (j, g)) = 0
    rw [diffMat_of_ne h hα hj, mul_zero]
  · simp

/-- The ranks of the differential and of the incidence matrix agree. -/
theorem rank_diffMat (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) :
    (diffMat r α u).rank = (rawJ u).rank := by
  have e1 := finrank_annih (diffMat r α u)
  have e2 := finrank_annih (rawJ u)
  let Φ : (IncRow ι (Fin (5 + t)) → K) →ₗ[K] (IncRow ι (Fin (5 + t)) → K) :=
    { toFun := fun ζ p => ((fun q => ζ (p.1, q)) ᵥ* scaledU r α p.1 u) p.2
      map_add' := fun a b => by
        funext p
        exact congrFun (Matrix.add_vecMul (scaledU r α p.1 u) (fun q => a (p.1, q))
          (fun q => b (p.1, q))) p.2
      map_smul' := fun a b => by
        funext p
        exact congrFun (Matrix.smul_vecMul a (fun q => b (p.1, q)) (scaledU r α p.1 u)) p.2 }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ζ hζ
    funext ⟨j, p⟩
    have : (fun q => ζ (j, q)) ᵥ* scaledU r α j u = 0 := by
      funext q; exact congrFun hζ (j, q)
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (isUnit_scaledU h hα j).ne_zero this) p
  have e3 : annih (rawJ u) = (annih (diffMat r α u)).comap Φ := by
    ext ζ; exact (mem_conormal_iff h hα ζ).symm
  have e4 : finrank K (annih (rawJ u)) = finrank K (annih (diffMat r α u)) := by
    rw [e3, (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq,
      Submodule.map_comap_eq_of_surjective (LinearMap.injective_iff_surjective.1 hΦ)]
  omega

omit [CompleteSpace K] in
theorem rank_diffMat_eq_finrank_range :
    (diffMat r α u).rank =
      finrank K (LinearMap.range (fderiv K (imaging r α ∘ normLift) u).toLinearMap) := by
  rw [Matrix.rank]
  have e : (diffMat r α u).mulVecLin = (fderiv K (imaging r α ∘ normLift) u).toLinearMap :=
    LinearMap.ext fun v => derivMatrix_mulVec (fderiv K (imaging r α ∘ normLift) u) v
  rw [e]

/-- `N_j` has dimension `2n` minus the rank of the camera block, so `2n - 11` for rank `11`. -/
theorem finrank_conormalN (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι) :
    finrank K (conormalN r α j u) + (rawT j u).rank = 2 * (5 + t) := by
  have e2 := finrank_annih (rawT j u)
  have hu := isUnit_scaledU (α := α) h hα j
  have hΦ : Function.Injective (scaledU r α j u).vecMulLinear := fun a b hab => by
    have := congrArg (fun w => w ᵥ* (scaledU r α j u)⁻¹) hab
    simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu,
      Matrix.vecMul_one] using this
  have e3 : annih (rawT j u) = (conormalN r α j u).comap (scaledU r α j u).vecMulLinear := by
    ext ζ; exact (mem_conormalN h hα j ζ).symm
  have e4 : finrank K (annih (rawT j u)) = finrank K (conormalN r α j u) := by
    rw [e3, (Submodule.equivMapOfInjective _ hΦ _).finrank_eq,
      Submodule.map_comap_eq_of_surjective (LinearMap.injective_iff_surjective.1 hΦ)]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at e2
  omega

omit [CompleteSpace K] in
/-- If the incidence matrix has independent columns, every single camera has rank `11`. -/
theorem rank_rawT_of_full (h : Function.Injective fun v => rawJ u *ᵥ v) (j : ι) :
    (rawT j u).rank = 11 := by
  have hi : Function.Injective fun v => rawT j u *ᵥ v := by
    refine fun a b hab => ?_
    let e : (Fin 11 → K) → NormIndex ι t → K := fun a =>
      Sum.elim (fun p => if p.1 = j then a p.2 else 0) 0
    have key (a : Fin 11 → K) (p : IncRow ι (Fin (5 + t))) :
        (rawJ u *ᵥ e a) p = if p.1 = j then (rawT j u *ᵥ a) p.2 else 0 := by
      obtain ⟨j', p⟩ := p
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, e,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      by_cases hj : j' = j
      · subst hj
        simp only [ite_true]
        exact Finset.sum_congr rfl fun g _ => congrArg (· * a g) (incidence_camera_self ..)
      · simp only [hj, ite_false]
        exact Finset.sum_eq_zero fun g _ => by
          simp only [rawJ, ite_true, incidence_camera_of_ne _ _ _ _ _ hj, zero_mul]
    have he : e a = e b := h (by
      funext p
      change (rawJ u *ᵥ e a) p = (rawJ u *ᵥ e b) p
      rw [key, key, show rawT j u *ᵥ a = rawT j u *ᵥ b from hab])
    funext g
    simpa [e] using congrFun he (.inl (j, g))
  exact (LinearMap.finrank_range_of_inj (f := (rawT j u).mulVecLin) hi).trans
    ((finrank_fintype_fun_eq_card K).trans (Fintype.card_fin 11))

/-! #### Omitting a view -/

/-- The variables of the views selected by `e`. -/
def selectVar {κ : Type*} (e : κ → ι) (u : NormIndex ι t → K) : NormIndex κ t → K :=
  Sum.elim (fun p => u (.inl (e p.1, p.2))) fun k => u (.inr k)

omit [CompleteSpace K] [Fintype ι] [DecidableEq ι] in
/-- The map of the selected views is a selection of the coordinates of the whole map. -/
theorem imaging_select {κ : Type*} (e : κ → ι) (u : NormIndex ι t → K)
    (p : IncRow κ (Fin (5 + t))) :
    (imaging (r ∘ e) (α ∘ e) ∘ normLift) (selectVar e u) p =
      (imaging r α ∘ normLift) u (e p.1, p.2) := rfl

/-- If the map that omits view `j` has surjective differential, the conormal space of the whole map
projects injectively to view `j`. -/
theorem conormal_projection_injective (h : InChart r u) (j : ι)
    (hs : Function.Surjective (fderiv K (imaging (fun l : {l // l ≠ j} => r l)
      (fun l => α l) ∘ normLift) (selectVar Subtype.val u))) :
    ∀ ξ ∈ conormal r α u, (∀ q, ξ (j, q) = 0) → ξ = 0 := by
  classical
  let e : {l // l ≠ j} → ι := Subtype.val
  let f := imaging r α ∘ normLift
  let f' := imaging (r ∘ e) (α ∘ e) ∘ normLift (t := t)
  let S : (NormIndex ι t → K) →ₗ[K] NormIndex {l // l ≠ j} t → K :=
    { toFun := selectVar e
      map_add' := fun a b => by funext p; rcases p with p | p <;> rfl
      map_smul' := fun a b => by funext p; rcases p with p | p <;> rfl }
  let S' := LinearMap.toContinuousLinearMap S
  have hf : DifferentiableAt K f u :=
    (imaging_diff r α _ h).comp u (normLift_deriv u).differentiableAt
  have hf' : DifferentiableAt K f' (selectVar e u) :=
    (imaging_diff (r ∘ e) (α ∘ e) (normLift (selectVar e u)) fun l i => h l i).comp _
      (normLift_deriv _).differentiableAt
  intro ξ hξ h0
  have hdot : ∀ v, ξ ⬝ᵥ fderiv K f u v = 0 := fun v => by
    rw [← derivMatrix_mulVec, Matrix.dotProduct_mulVec]
    exact (congrArg (· ⬝ᵥ v) (mem_annih.1 hξ)).trans (zero_dotProduct v)
  have hchain : ∀ v l q, fderiv K f' (selectVar e u) (selectVar e v) (l, q) =
      fderiv K f u v (e l, q) := fun v l q => by
    have hS : HasFDerivAt (selectVar e) S' u := S'.hasFDerivAt
    have c := (hf'.hasFDerivAt.comp u hS).fderiv
    have c1 := fderiv_apply (hf'.comp u hS.differentiableAt) (l, q)
    have c2 := fderiv_apply hf (e l, q)
    have c3 := congrArg (fun L : (NormIndex ι t → K) →L[K] K => L v) (c1.symm.trans c2)
    rw [c] at c3
    exact c3
  have hz : ∀ w : IncRow {l // l ≠ j} (Fin (5 + t)) → K,
      (∑ p, ξ (e p.1, p.2) * w p) = 0 := fun w => by
    obtain ⟨v', rfl⟩ := hs w
    let v : NormIndex ι t → K := Sum.elim
      (fun p => if hp : p.1 ≠ j then v' (.inl (⟨p.1, hp⟩, p.2)) else 0) fun k => v' (.inr k)
    have hv : selectVar e v = v' := by
      funext p
      rcases p with ⟨⟨l, hl⟩, g⟩ | k
      · simp [selectVar, v, e, hl]
      · rfl
    rw [← hdot v, ← hv]
    change ∑ p : IncRow {l // l ≠ j} (Fin (5 + t)),
      ξ (e p.1, p.2) * fderiv K f' (selectVar e u) (selectVar e v) p = _
    rw [Fintype.sum_prod_type, dotProduct, Fintype.sum_prod_type]
    simp only [hchain]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ j)
      (fun l => ∑ q, ξ (l, q) * fderiv K f u v (l, q))]
    rw [show (∑ l : {l // ¬ l ≠ j}, ∑ q, ξ (l.1, q) * fderiv K f u v (l.1, q)) = 0 from
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun q _ => by
        rw [not_not.1 l.2, h0, zero_mul], add_zero]
  funext ⟨l, q⟩
  by_cases hl : l = j
  · rw [hl]; exact h0 q
  · have := hz (Pi.single (⟨l, hl⟩, q) 1)
    simpa [Pi.single_apply] using this

/-- `P_j` has the dimension of the whole conormal space, `2nm` minus the rank. -/
theorem finrank_conormalP (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (hi : ∀ ξ ∈ conormal r α u, (∀ q, ξ (j, q) = 0) → ξ = 0) :
    finrank K (conormalP r α j u) + (rawJ u).rank = Fintype.card ι * (2 * (5 + t)) := by
  have e := finrank_annih (diffMat r α u)
  let f := (LinearMap.funLeft K K (Prod.mk j)).domRestrict (conormal r α u)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨ξ, hξ⟩ h0
    exact Subtype.ext (hi ξ hξ fun q => congrFun h0 q)
  have e' : finrank K (conormalP r α j u) = finrank K (conormal r α u) := by
    rw [conormalP, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hf
  rw [rank_diffMat h hα, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at e
  rw [e', mul_comm 2]
  exact e

omit [CompleteSpace K] in
/-- `P_j` depends only on the image of the differential. This is the form in which it is intrinsic
to a smooth image: two maps whose differentials have the same image have the same `P_j`. -/
theorem conormalP_eq_of_range_eq {r' : ι → Fin (5 + t) → Fin 3} {α' : ι → Fin (5 + t) → K}
    {u' : NormIndex ι t → K}
    (he : LinearMap.range (fderiv K (imaging r α ∘ normLift) u).toLinearMap =
      LinearMap.range (fderiv K (imaging r' α' ∘ normLift) u').toLinearMap) (j : ι) :
    conormalP r α j u = conormalP r' α' j u' := by
  classical
  have key (r : ι → Fin (5 + t) → Fin 3) (α : ι → Fin (5 + t) → K) (u : NormIndex ι t → K) :
      LinearMap.range (diffMat r α u).mulVecLin =
        LinearMap.range (fderiv K (imaging r α ∘ normLift) u).toLinearMap := by
    congr 1
    exact LinearMap.ext fun v => derivMatrix_mulVec (fderiv K (imaging r α ∘ normLift) u) v
  rw [conormalP, conormalP]
  congr 1
  ext ξ
  rw [conormal, conormal, mem_annih_iff_dual, mem_annih_iff_dual, key, key, he]

omit [CompleteSpace K] in
/-- A local reparametrization with surjective differential keeps the image of the differential. -/
theorem range_fderiv_comp {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup E'] [NormedSpace K E'] [NormedAddCommGroup G] [NormedSpace K G]
    {f : E → G} {g : E' → G} {τ : E → E'} {x : E} (he : f =ᶠ[𝓝 x] g ∘ τ)
    (hg : DifferentiableAt K g (τ x)) (hτ : DifferentiableAt K τ x)
    (hs : Function.Surjective (fderiv K τ x)) :
    LinearMap.range (fderiv K f x).toLinearMap = LinearMap.range (fderiv K g (τ x)).toLinearMap := by
  rw [he.fderiv_eq, fderiv_comp x hg hτ]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)

/-- The tangents of the fiber are the kernel of the incidence matrix. -/
theorem fderiv_eq_zero_iff (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (v : NormIndex ι t → K) :
    fderiv K (imaging r α ∘ normLift) u v = 0 ↔ rawJ u *ᵥ v = 0 := by
  have e (j : ι) : scaledU r α j u *ᵥ (fun q => (diffMat r α u *ᵥ v) (j, q)) =
      -(fun q => (rawJ u *ᵥ v) (j, q)) := by
    have := congrArg (fun M => M *ᵥ v) (scaledU_mul h hα j)
    simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec] at this
    exact this
  rw [← derivMatrix_mulVec]
  change diffMat r α u *ᵥ v = 0 ↔ _
  constructor
  · intro h0
    funext ⟨j, q⟩
    have e' := (e j).symm
    rw [h0, show (fun q => (0 : IncRow ι (Fin (5 + t)) → K) (j, q)) = 0 from rfl,
      Matrix.mulVec_zero, neg_eq_zero] at e'
    exact congrFun e' q
  · intro h0
    funext ⟨j, q⟩
    have e' := e j
    rw [h0, show (fun q => (0 : IncRow ι (Fin (5 + t)) → K) (j, q)) = 0 from rfl, neg_zero] at e'
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_scaledU h hα j).ne_zero e') q

/-- Full row rank of the incidence matrix gives a surjective differential. Applied to the views
other than `j` this is the hypothesis of `conormal_projection_injective`. -/
theorem surjective_of_rank (h : InChart r u) (hα : ∀ j i, α j i ≠ 0)
    (hr : (rawJ u).rank = Fintype.card (IncRow ι (Fin (5 + t)))) :
    Function.Surjective (fderiv K (imaging r α ∘ normLift) u) := by
  have e := (rank_diffMat_eq_finrank_range (r := r) (α := α) (u := u)).symm.trans
    ((rank_diffMat h hα).trans (hr.trans (finrank_fintype_fun_eq_card K).symm))
  exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq e)

end Spaces

/-! ### The two differential tests as matrices -/

section Tests

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {t : ℕ} {r : ι → Fin (5 + t) → Fin 3} {α : ι → Fin (5 + t) → K}
  {u : NormIndex ι t → K} {ρ φ : Type*} [Fintype ρ]

theorem scaleDiff (j : ι) (i : Fin (5 + t)) :
    DifferentiableAt K (fun y => rawImage (normLift y) j i (r j i) / α j i) u := by
  simp only [div_eq_mul_inv]
  exact (differentiableAt_pi.1 (repDiff u j i) (r j i)).mul_const _

theorem scaledU_diff (j : ι) : EntryDiff (scaledU r α j) u := fun p q =>
  (scaleDiff j p.1).mul (rawU_diff u r j p q)

/-- The derivative of the scaled image part. The first term comes from the image chart. -/
theorem scaledU_jet (v : NormIndex ι t → K) (j : ι) : jet (scaledU r α j) u v =
    Matrix.diagonal (fun p : Fin (5 + t) × Fin 2 =>
      lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) p.1) (dirLines v p.1)
        (r j p.1) / α j p.1) * rawU r j u +
    Matrix.diagonal (fun p : Fin (5 + t) × Fin 2 =>
      rawImage (normLift u) j p.1 (r j p.1) / α j p.1) *
        imageBlockJet (r j) (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u))
          (dirLines v) := by
  ext p q
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← rawU_jet, ← repJet]
  have h1 := scaleDiff (r := r) (α := α) (u := u) j p.1
  have h2 := rawU_diff u r j p q
  change fderiv K (fun y => rawImage (normLift y) j p.1 (r j p.1) / α j p.1 * rawU r j y p q) u v = _
  rw [fderiv_fun_mul h1 h2]
  have h3 : fderiv K (fun y => rawImage (normLift y) j p.1 (r j p.1) / α j p.1) u v =
      fderiv K (fun y => rawImage (normLift y) j p.1 (r j p.1)) u v / α j p.1 := by
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const (differentiableAt_pi.1 (repDiff u j p.1) (r j p.1))]
    simp [mul_comm]
  simp only [add_apply, smul_apply, smul_eq_mul, h3]
  simp only [jet, vecJet, Matrix.of_apply]
  ring

omit [Fintype ι] [CompleteSpace K] in
/-- The variation of the variables of camera `m` alone. -/
def camDir (m : ι) : (Fin 11 → K) →ₗ[K] NormIndex ι t → K where
  toFun a := Sum.elim (fun p => if p.1 = m then a p.2 else 0) 0
  map_add' a b := by
    funext p
    rcases p with p | p <;> simp [apply_ite₂ (· + ·)]
  map_smul' a b := by funext p; rcases p with p | p <;> simp

omit [Fintype ι] [CompleteSpace K] in
theorem dirCam_camDir {j m : ι} (h : j ≠ m) (a : Fin 11 → K) :
    dirCam (camDir (t := t) m a) j = 0 := by
  simp [dirCam, camDir, h]

omit [Fintype ι] [CompleteSpace K] in
theorem dirLines_camDir (m : ι) (a : Fin 11 → K) : dirLines (camDir (t := t) m a) = 0 := by
  funext i s b; simp [dirLines, camDir]

theorem scaledU_jet_camDir {j m : ι} (h : j ≠ m) (a : Fin 11 → K) :
    jet (scaledU r α j) u (camDir m a) = 0 := by
  rw [scaledU_jet, dirCam_camDir h, dirLines_camDir]
  have e1 : ∀ i, lineVecJet (camOf (normLift u) j) 0 (linesOf (normLift u) i) 0 = 0 :=
    fun i => by simp [lineVecJet]
  have e2 : imageBlockJet (r j) (camOf (normLift u) j) 0 (linesOf (normLift u))
      (0 : Fin (5 + t) → Fin 2 → Fin 4 → K) = 0 := by
    ext p q; simp [imageBlockJet, imageBlock]
  simp [e1, e2]

/-- A differentiable frame of `P_j`, with its derivative on the kernel of the frame. The matrix
`Hd` is any solution of the differentiated kernel equation, so in particular the one that keeps the
normalization `H E = 1`. -/
theorem exists_frame_P (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (hJ : Function.Injective fun v => rawJ u *ᵥ v)
    (hi : ∀ ξ ∈ conormal r α u, (∀ q, ξ (j, q) = 0) → ξ = 0)
    (H : Matrix ρ (IncRow ι (Fin (5 + t))) K) (hH : Function.Injective fun a => a ᵥ* H)
    (hs : rowSpace H = annih (rawJ u)) :
    ∃ F : (NormIndex ι t → K) → Matrix ρ (Fin (5 + t) × Fin 2) K,
      F u = H.submatrix id (Prod.mk j) * scaledU r α j u ∧ IsRowFrame (conormalP r α j) F u ∧
      ∀ (v : NormIndex ι t → K) (Hd : Matrix ρ (IncRow ι (Fin (5 + t))) K),
        Hd * rawJ u = -(H * jet rawJ u v) → jet (scaledU r α j) u v = 0 →
        ∀ k : Matrix (Fin (5 + t) × Fin 2) φ K, H.submatrix id (Prod.mk j) * k = 0 →
          jet F u v * ((scaledU r α j u)⁻¹ * k) = Hd.submatrix id (Prod.mk j) * k := by
  obtain ⟨F₀, e₀, hF₀, -, hj⟩ := exists_annih_frame (rawJ_diff u) hJ H hH hs
  have hG := isUnit_scaledU (α := α) h hα j
  have d₀ : EntryDiff (fun y => (F₀ y).submatrix id (Prod.mk j)) u := fun a b => hF₀.diff a (j, b)
  refine ⟨fun y => (F₀ y).submatrix id (Prod.mk j) * scaledU r α j y, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · change (F₀ u).submatrix id (Prod.mk j) * _ = _
    rw [e₀]
  · exact d₀.mul (scaledU_diff j)
  · intro a b hab
    apply hH
    have hz : (a - b) ᵥ* H.submatrix id (Prod.mk j) = 0 := by
      apply Matrix.eq_zero_of_vecMul_eq_zero hG.ne_zero
      rw [Matrix.vecMul_vecMul, Matrix.sub_vecMul, sub_eq_zero, ← e₀]
      exact hab
    have hm : (a - b) ᵥ* H ∈ annih (rawJ u) := hs ▸ ⟨a - b, rfl⟩
    have := hi _ ((mem_conormal_iff h hα _).2 hm) fun q => by
      change ((a - b) ᵥ* H.submatrix id (Prod.mk j) ᵥ* scaledU r α j u) q = 0
      rw [hz, Matrix.zero_vecMul]; rfl
    have hz' : (a - b) ᵥ* H = 0 := by
      funext ⟨l, q⟩
      have hl : (fun q => ((a - b) ᵥ* H) (l, q)) ᵥ* scaledU r α l u = 0 := by
        funext q; exact congrFun this (l, q)
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (isUnit_scaledU h hα l).ne_zero hl) q
    rwa [Matrix.sub_vecMul, sub_eq_zero] at hz'
  · filter_upwards [h.eventually, hF₀.eq] with y hy hy'
    ext w
    rw [mem_conormalP hy hα, hy']
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (Matrix.vecMul_vecMul _ _ _).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, Matrix.vecMul_vecMul _ _ _⟩
  · intro v Hd hd h0 k hk
    rw [jet_mul d₀ (scaledU_diff j), h0, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
      ← Matrix.mul_assoc (scaledU r α j u), Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    ext i c
    have hr : (fun p => (jet F₀ u v - Hd) i p) ∈ annih (rawJ u) := by
      rw [mem_annih]
      have : (jet F₀ u v - Hd) * rawJ u = 0 := by rw [Matrix.sub_mul, hj, hd, sub_self]
      exact congrFun this i
    rw [← hs] at hr
    obtain ⟨a, ha⟩ := hr
    have : a ᵥ* (H.submatrix id (Prod.mk j) * k) = 0 := by rw [hk, Matrix.vecMul_zero]
    rw [← Matrix.vecMul_vecMul] at this
    refine Eq.trans ?_ (congrFun this c)
    refine congrArg (fun w : Fin (5 + t) × Fin 2 → K => (w ᵥ* k) c) ?_
    funext q
    exact (congrFun ha (j, q)).symm

/-- Test (A). When camera `m` alone varies, the derivative of `P_j` for `j ≠ m` has the matrix
`Ṙ k`, where `R` is the part in view `j` of a left kernel frame `H` of the incidence matrix and `k`
a basis of the kernel of `R`. The derivative of the incidence matrix includes the change of the cross
products representing the moving image, and no correction for the image chart is left. -/
theorem testA (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (hJ : Function.Injective fun v => rawJ u *ᵥ v)
    (hi : ∀ ξ ∈ conormal r α u, (∀ q, ξ (j, q) = 0) → ξ = 0)
    (H : Matrix ρ (IncRow ι (Fin (5 + t))) K) (hH : Function.Injective fun a => a ᵥ* H)
    (hs : rowSpace H = annih (rawJ u)) [Fintype φ] (k : Matrix (Fin (5 + t) × Fin 2) φ K)
    (hk0 : H.submatrix id (Prod.mk j) * k = 0)
    (hk : ∀ w, H.submatrix id (Prod.mk j) *ᵥ w = 0 → ∃ c, k *ᵥ c = w) :
    ∃ δ, HasSpaceDeriv (conormalP r α j) u δ ∧ ∀ (m : ι), j ≠ m → ∀ (a : Fin 11 → K)
      (Hd : Matrix ρ (IncRow ι (Fin (5 + t))) K),
      Hd * rawJ u = -(H * incidenceJet (camOf (normLift u)) (dirCam (camDir (t := t) m a))
        (linesOf (normLift u)) 0 (fun _ => normCameraDir) normWorldDir) →
      IsMatrixOf (δ (camDir m a)) (H.submatrix id (Prod.mk j) * scaledU r α j u)
        ((scaledU r α j u)⁻¹ * k) (Hd.submatrix id (Prod.mk j) * k) := by
  obtain ⟨F, e, hF, hd⟩ := exists_frame_P (φ := φ) h hα j hJ hi H hH hs
  obtain ⟨δ, hδ, -⟩ := hF.exists_deriv
  have hG := isUnit_scaledU (α := α) h hα j
  have hW₀ : conormalP r α j u = rowSpace (F u) := hF.eq.self_of_nhds
  have hW : conormalP r α j u = annih ((scaledU r α j u)⁻¹ * k) := by
    rw [hW₀, e]
    apply rowSpace_eq_annih
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (scaledU r α j u), Matrix.mul_nonsing_inv _ hG,
        Matrix.one_mul, hk0]
    · intro w hw
      rw [← Matrix.mulVec_mulVec] at hw
      obtain ⟨c, hc⟩ := hk _ hw
      refine ⟨c, ?_⟩
      rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG,
        Matrix.one_mulVec]
  refine ⟨δ, hδ, fun m hm a Hd hHd => ?_⟩
  have hx := hδ.isMatrixOf hF hW (camDir m a)
  rwa [e, hd (camDir m a) Hd (by rw [rawJ_jet, dirLines_camDir]; exact hHd)
    (scaledU_jet_camDir hm a) k hk0] at hx

/-! #### Fixed images -/

omit [CompleteSpace K] in
theorem cross_jet_left (a b a' b' : Fin 3 → K) :
    (a' ⨯₃ b + a ⨯₃ b') ⬝ᵥ a = -((a ⨯₃ b) ⬝ᵥ a') := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

omit [CompleteSpace K] in
theorem cross_jet_right (a b a' b' : Fin 3 → K) :
    (a' ⨯₃ b + a ⨯₃ b') ⬝ᵥ b = -((a ⨯₃ b) ⬝ᵥ b') := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

omit [CompleteSpace K] in
/-- Along a tangent of the fiber the cross product of each line changes by a multiple of itself.
The multiple may depend on the line. -/
theorem lineVecJet_of_ker (h : InChart r u) {v : NormIndex ι t → K} (hv : rawJ u *ᵥ v = 0) (j : ι)
    (i : Fin (5 + t)) :
    lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) i) (dirLines v i) =
      (lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) i) (dirLines v i)
        (r j i) / rawImage (normLift u) j i (r j i)) • rawImage (normLift u) j i := by
  set C := camOf (normLift u) j
  set x := linesOf (normLift u) i
  set C' := dirCam v j
  set x' := dirLines v i
  set w := rawImage (normLift u) j i
  have hw : w (r j i) ≠ 0 := h j i
  have eq (s : Fin 2) : w ⬝ᵥ (C' *ᵥ x s + C *ᵥ x' s) = 0 := by
    have e := congrFun hv (j, i, s)
    rw [rawJ, incidence_mulVec] at e
    rw [dotProduct_add]
    refine Eq.trans ?_ e
    congr 3
    funext b
    rw [Finset.sum_apply]
    rfl
  have o (s : Fin 2) : lineVecJet C C' x x' ⬝ᵥ (C *ᵥ x s) = 0 := by
    have key : ∀ s, lineVecJet C C' x x' ⬝ᵥ (C *ᵥ x s) = -(w ⬝ᵥ (C' *ᵥ x s + C *ᵥ x' s)) := by
      rw [Fin.forall_fin_two]
      exact ⟨cross_jet_left _ _ _ _, cross_jet_right _ _ _ _⟩
    rw [key, eq, neg_zero]
  have o' (s : Fin 2) : w ⬝ᵥ (C *ᵥ x s) = 0 := lineVec_dotProduct C x s
  set y := lineVecJet C C' x x' - (lineVecJet C C' x x' (r j i) / w (r j i)) • w with hy
  have hyr : y (r j i) = 0 := by
    rw [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hyo (s : Fin 2) : (C *ᵥ x s) ⬝ᵥ y = 0 := by
    rw [dotProduct_comm, hy, sub_dotProduct, smul_dotProduct, o, o', smul_zero, sub_zero]
  have hdet : (Matrix.of fun s q => (C *ᵥ x s) ((r j i).succAbove q) :
      Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [det_imageBlock_line]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hw
  have h0 : (fun q => y ((r j i).succAbove q)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext s
    have := hyo s
    rw [dotProduct, Fin.sum_univ_succAbove _ (r j i), hyr, mul_zero, zero_add] at this
    exact this
  have hy0 : y = 0 := by
    funext a
    revert a
    rw [Fin.forall_iff_succAbove (r j i)]
    exact ⟨hyr, fun q => congrFun h0 q⟩
  exact sub_eq_zero.1 hy0

/-- The matrix `M(v) = Z (U̇ U⁻¹ T - Ṫ)` of test (B). In `Ṫ` the images are held fixed. -/
noncomputable def pencil (r : ι → Fin (5 + t) → Fin 3) (j : ι) (u : NormIndex ι t → K)
    (Z : Matrix ρ (Fin (5 + t) × Fin 2) K) (v : NormIndex ι t → K) : Matrix ρ (Fin 11) K :=
  Z * (imageBlockJet (r j) (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u))
      (dirLines v) * (rawU r j u)⁻¹ * rawT j u -
    cameraBlock (rawImage (normLift u) j) (dirLines v) normCameraDir)

/-- Matrices with a block for each line commute with scalars depending on the line. -/
theorem diagonal_comm {R ν : Type*} [CommRing R] [Fintype ν] [DecidableEq ν] (c : ν → R)
    (X : Matrix (ν × Fin 2) (ν × Fin 2) R) (hX : ∀ p q, p.1 ≠ q.1 → X p q = 0) :
    Matrix.diagonal (fun p : ν × Fin 2 => c p.1) * X =
      X * Matrix.diagonal (fun p : ν × Fin 2 => c p.1) := by
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : p.1 = q.1
  · rw [h, mul_comm]
  · rw [hX p q h, mul_zero, zero_mul]

/-- Test (B). In a direction that keeps all ordered images of the family fixed, the derivative of
`N_j` has the matrix `M(v)`, in the frame `Z U` for a left kernel frame `Z` of the camera block `T`
and on the columns of `U⁻¹ T`. -/
theorem testB (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (hT : Function.Injective fun v => rawT j u *ᵥ v)
    (Z : Matrix ρ (Fin (5 + t) × Fin 2) K) (hZ : Function.Injective fun a => a ᵥ* Z)
    (hs : rowSpace Z = annih (rawT j u)) :
    ∃ δ, HasSpaceDeriv (conormalN r α j) u δ ∧ ∀ v, rawJ u *ᵥ v = 0 →
      IsMatrixOf (δ v) (Z * scaledU r α j u) ((scaledU r α j u)⁻¹ * rawT j u) (pencil r j u Z v) := by
  have hG := isUnit_scaledU (α := α) h hα j
  let A : (NormIndex ι t → K) → Matrix (Fin (5 + t) × Fin 2) (Fin 11) K :=
    fun y => (scaledU r α j y)⁻¹ * rawT j y
  have dG : EntryDiff (scaledU r α j) u := scaledU_diff j
  have dA : EntryDiff A u := (dG.inv hG.ne_zero).mul (rawT_diff u j)
  have hN : ∀ y, InChart r y → conormalN r α j y = annih (A y) := fun y hy => by
    have hGy := isUnit_scaledU (α := α) hy hα j
    ext w
    have := mem_conormalN hy hα j (w ᵥ* (scaledU r α j y)⁻¹)
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hGy, Matrix.vecMul_one] at this
    rw [this, mem_annih, mem_annih, Matrix.vecMul_vecMul]
  have iA : Function.Injective fun v => A u *ᵥ v := fun a b hab => hT (by
    have := congrArg (fun w => scaledU r α j u *ᵥ w) hab
    simpa only [A, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG,
      Matrix.one_mul] using this)
  have iZ : Function.Injective fun a => a ᵥ* (Z * scaledU r α j u) := fun a b hab => hZ (by
    have := congrArg (fun w => w ᵥ* (scaledU r α j u)⁻¹) hab
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG,
      Matrix.mul_one] using this)
  have sZ : rowSpace (Z * scaledU r α j u) = annih (A u) := by
    ext w
    rw [← hN u h]
    constructor
    · rintro ⟨a, rfl⟩
      change a ᵥ* (Z * scaledU r α j u) ∈ _
      rw [← Matrix.vecMul_vecMul, mem_conormalN h hα, ← hs]
      exact ⟨a, rfl⟩
    · intro hw
      have := mem_conormalN h hα j (w ᵥ* (scaledU r α j u)⁻¹)
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one, ← hs] at this
      obtain ⟨a, ha⟩ := this.1 hw
      refine ⟨a, ?_⟩
      change a ᵥ* (Z * scaledU r α j u) = w
      rw [← Matrix.vecMul_vecMul, show a ᵥ* Z = _ from ha, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
  obtain ⟨F, e, hF, -, hj⟩ := exists_annih_frame dA iA _ iZ sZ
  have hF' : IsRowFrame (conormalN r α j) F u :=
    ⟨hF.diff, hF.indep, by
      filter_upwards [h.eventually, hF.eq] with y hy hy'
      rw [hN y hy]; exact hy'⟩
  obtain ⟨δ, hδ, -⟩ := hF'.exists_deriv
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have hx := hδ.isMatrixOf hF' (hN u h) v
  rw [e, hj] at hx
  have goal : -(Z * scaledU r α j u * jet A u v) = pencil r j u Z v := by
    have hGA : ∀ᶠ y in 𝓝 u, scaledU r α j y * A y = rawT j y := by
      filter_upwards [h.eventually] with y hy
      change _ * (_ * _) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_scaledU hy hα j), Matrix.one_mul]
    have e1 := jet_congr hGA v
    rw [jet_mul dG dA] at e1
    let c : Fin (5 + t) → K := fun i => rawImage (normLift u) j i (r j i) / α j i
    let κ : Fin (5 + t) → K := fun i =>
      lineVecJet (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u) i) (dirLines v i)
        (r j i) / rawImage (normLift u) j i (r j i)
    let Dc := Matrix.diagonal fun p : Fin (5 + t) × Fin 2 => c p.1
    let Dk := Matrix.diagonal fun p : Fin (5 + t) × Fin 2 => κ p.1
    let V := imageBlockJet (r j) (camOf (normLift u) j) (dirCam v j) (linesOf (normLift u))
      (dirLines v)
    have eG : scaledU r α j u = Dc * rawU r j u := by
      ext p q; rw [Matrix.diagonal_mul]; rfl
    have eT : jet (rawT j) u v = Dk * rawT j u +
        cameraBlock (rawImage (normLift u) j) (dirLines v) normCameraDir := by
      rw [rawT_jet]
      congr 1
      ext p g
      rw [Matrix.diagonal_mul]
      exact (congrArg (fun w : Fin 3 → K => w ⬝ᵥ (normCameraDir g *ᵥ linesOf (normLift u) p.1 p.2))
        (lineVecJet_of_ker h hv j p.1)).trans (smul_dotProduct _ _ _)
    have eG' : jet (scaledU r α j) u v = Dk * scaledU r α j u + Dc * V := by
      rw [scaledU_jet, eG, ← Matrix.mul_assoc]
      congr 2
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext p
      have h1 := h j p.1
      have h2 := hα j p.1
      simp only [c, κ]
      field_simp
    have cU : Dc * rawU r j u = rawU r j u * Dc := diagonal_comm c _ fun p q hpq => by
      simp [rawU, imageBlock, hpq]
    have cV : Dc * V = V * Dc := diagonal_comm c _ fun p q hpq => by
      simp [V, imageBlockJet, imageBlock, hpq]
    have eI : Dc * (scaledU r α j u)⁻¹ = (rawU r j u)⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      rw [← Matrix.mul_assoc, ← cU, ← eG, Matrix.mul_nonsing_inv _ hG]
    have e2 : jet (scaledU r α j) u v * A u =
        Dk * rawT j u + V * (rawU r j u)⁻¹ * rawT j u := by
      change _ * ((scaledU r α j u)⁻¹ * rawT j u) = _
      rw [eG', Matrix.add_mul, cV, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc Dk, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.mul_assoc V, eI]
    rw [e2, eT] at e1
    have e3 : scaledU r α j u * jet A u v =
        cameraBlock (rawImage (normLift u) j) (dirLines v) normCameraDir -
          V * (rawU r j u)⁻¹ * rawT j u := by
      rw [eq_sub_iff_add_eq]
      apply add_left_cancel (a := Dk * rawT j u)
      rw [← e1]; abel
    rw [Matrix.mul_assoc, e3, ← Matrix.mul_neg, neg_sub]
    rfl
  rwa [goal] at hx

/-- The rank of the variation of `N_j` along the fiber is the rank of `M(v)`. -/
theorem rank_testB (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) (j : ι)
    (hT : Function.Injective fun v => rawT j u *ᵥ v)
    (Z : Matrix ρ (Fin (5 + t) × Fin 2) K) (hZ : Function.Injective fun a => a ᵥ* Z)
    (hs : rowSpace Z = annih (rawT j u))
    {δ : (NormIndex ι t → K) →ₗ[K] conormalN r α j u →ₗ[K] _ ⧸ conormalN r α j u}
    (hδ : HasSpaceDeriv (conormalN r α j) u δ) {v : NormIndex ι t → K} (hv : rawJ u *ᵥ v = 0) :
    finrank K (LinearMap.range (δ v)) = (pencil r j u Z v).rank := by
  obtain ⟨δ', h', hM⟩ := testB h hα j hT Z hZ hs
  rw [hδ.unique h']
  exact (hM v hv).rank_eq

/-! #### Images inside the conormal space of the fixed camera -/

omit [Fintype ι] [DecidableEq ι] [CompleteSpace K] in
theorem rawT_congr {u y : NormIndex ι t → K} {j : ι} (hc : ∀ g, y (.inl (j, g)) = u (.inl (j, g)))
    (hw : ∀ k, y (.inr k) = u (.inr k)) :
    rawT j y = rawT j u ∧ scaledU r α j y = scaledU r α j u := by
  have e1 : camOf (normLift y) j = camOf (normLift u) j :=
    congrArg normCamera (funext hc)
  have e2 : linesOf (normLift y) = linesOf (normLift u) := by
    have : (fun k => y (.inr k)) = fun k => u (.inr k) := funext hw
    funext i s b
    exact congrArg (fun w => normLines w i s b) this
  have e3 : rawImage (normLift y) j = rawImage (normLift u) j := by
    funext i; simp only [rawImage, e1, e2]
  constructor
  · simp only [rawT, e3, e2]
  · simp only [scaledU, rawU, rawImage, e1, e2]

/-- `N_j` does not change when the cameras of the other views move. -/
theorem conormalN_congr {y : NormIndex ι t → K} (h : InChart r u) (hy : InChart r y)
    (hα : ∀ j i, α j i ≠ 0) {j : ι} (hc : ∀ g, y (.inl (j, g)) = u (.inl (j, g)))
    (hw : ∀ k, y (.inr k) = u (.inr k)) : conormalN r α j y = conormalN r α j u := by
  obtain ⟨eT, eG⟩ := rawT_congr (r := r) (α := α) hc hw
  ext w
  have hG := isUnit_scaledU (α := α) h hα j
  have h1 := mem_conormalN h hα j (w ᵥ* (scaledU r α j u)⁻¹)
  have h2 := mem_conormalN hy hα j (w ᵥ* (scaledU r α j u)⁻¹)
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one] at h1
  rw [eG, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one, eT] at h2
  exact h2.trans h1.symm

/-- In test (A) all images lie in the constant quotient `N_j / P_j`. -/
theorem range_testA_le (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) {j m : ι} (hm : j ≠ m)
    {δ : (NormIndex ι t → K) →ₗ[K] conormalP r α j u →ₗ[K] _ ⧸ conormalP r α j u}
    (hδ : HasSpaceDeriv (conormalP r α j) u δ) (a : Fin 11 → K) :
    LinearMap.range (δ (camDir m a)) ≤
      (conormalN r α j u).map (conormalP r α j u).mkQ := by
  refine hδ.range_le ?_
  have hc : Filter.Tendsto (fun s : K => u + s • camDir m a) (𝓝 0) (𝓝 u) := by
    have : Continuous fun s : K => u + s • camDir (t := t) m a := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hc.eventually h.eventually] with s hs
  refine (conormalP_le hs hα j).trans (conormalN_congr h hs hα ?_ ?_).le
  · intro g; simp [camDir, hm]
  · intro k; simp [camDir]

/-- If the sum of the images has at least the dimension of `N_j / P_j`, it is all of it. -/
theorem sum_testA_eq (h : InChart r u) (hα : ∀ j i, α j i ≠ 0) {j m : ι} (hm : j ≠ m)
    {δ : (NormIndex ι t → K) →ₗ[K] conormalP r α j u →ₗ[K] _ ⧸ conormalP r α j u}
    (hδ : HasSpaceDeriv (conormalP r α j) u δ)
    (hd : finrank K (conormalN r α j u) ≤ finrank K (conormalP r α j u) +
      finrank K (⨆ a, LinearMap.range ((δ ∘ₗ camDir m) a) :
        Submodule K ((Fin (5 + t) × Fin 2 → K) ⧸ conormalP r α j u))) :
    ⨆ a, LinearMap.range ((δ ∘ₗ camDir m) a) =
      (conormalN r α j u).map (conormalP r α j u).mkQ := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact iSup_le fun a => range_testA_le h hα hm hδ a
  · have e := LinearMap.finrank_range_add_finrank_ker
      ((conormalP r α j u).mkQ.domRestrict (conormalN r α j u))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe (conormalP_le h hα j)).finrank_eq] at e
    omega

end Tests

end Unlabeled.Jets
