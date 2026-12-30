module

public import Unlabeled.SixInput
public import Unlabeled.Elimination
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# The extra view for six lines (Proposition prop:six and Appendix app:cert)

The extra camera `C` sees the lines `LINES` in six image lines `h LINES C k`. For a permutation
`π` the twelve equations `h (π i) ⬝ D (DUAL i s) = 0` in the entries of a camera `D` have the
matrix `extra π`. All 720 determinants are nonzero modulo `1000003`, hence in characteristic zero,
so no camera on the world `DUAL` has the same unordered image.

* `cameraMatrix h x` is the `12 × 12` matrix of the incidence equations for one camera, with rows
  in the order `2 i + s` and columns in the order `4 a + b`.
* `pairs` lists the 30 pairs of first two values and `group` the 24 words of each pair.
  `mem_group_iff`, `existsUnique_group` and `mem_words_iff` say that the groups cover the
  permutations of `Fin 6` without repetition.
* `det_extra_ne_zero` is the statement for all permutations.
* `not_explains_of_det` passes from determinants to worlds. A projective change and a renaming of
  the world are absorbed in the camera (`Valid.absorb`), and a camera with the given image would be
  a nonzero kernel vector.

One order of the rows serves all permutations. The pivot rows and their inverses are computed by
`witness`, about which nothing is proved. They are checked by `Elimination.rowCheck`.
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization MatrixGroups

namespace Unlabeled

/-! ### Absorbing a change of the world in the camera -/

/-- A view of `g • (w ∘ σ)` is a view of `w` by the camera `g⁻¹ • c`, with the lines renamed. -/
theorem Valid.absorb {F : Type*} [Field F] {n : ℕ} {c : Camera F} {w : World F n} {g : PGL(4, F)}
    {σ : LinePerm n} (hv : Valid c (g • (w ∘ σ))) :
    ∃ h : Valid (g⁻¹ • c) w, (∀ i, h.ordered (σ i) = hv.ordered i) ∧
      h.observation = hv.observation := by
  have key : ∀ (w' : World F n) (v : Valid (g⁻¹ • c) w'), w' = w ∘ σ →
      v.ordered = hv.ordered → v.observation = hv.observation →
      ∃ h : Valid (g⁻¹ • c) w, (∀ i, h.ordered (σ i) = hv.ordered i) ∧
        h.observation = hv.observation := by
    rintro w' v rfl ho hO
    have e : (w ∘ σ) ∘ σ.symm = w := funext fun i => congrArg w (σ.apply_symm_apply i)
    have key' : ∀ (w'' : World F n) (u : Valid (g⁻¹ • c) w''), w'' = w →
        (∀ i, u.ordered (σ i) = v.ordered i) → u.observation = v.observation →
        ∃ h : Valid (g⁻¹ • c) w, (∀ i, h.ordered (σ i) = hv.ordered i) ∧
          h.observation = hv.observation := by
      rintro w'' u rfl h1 h2
      exact ⟨u, fun i => (h1 i).trans (congrFun ho i), h2.trans hO⟩
    refine key' _ (v.select σ.symm.toEmbedding) e (fun i => ?_) (v.observation_rename σ.symm)
    change v.ordered (σ.symm (σ i)) = _
    rw [σ.symm_apply_apply]
  exact key _ (hv.smul g⁻¹) (inv_smul_smul g _) (hv.ordered_smul g⁻¹) (hv.observation_smul g⁻¹)

namespace SixPerm

open SixInput Elimination
open Modular (certPrime)

/-! ### The equations of one camera -/

section Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix of the equations `h i ⬝ D (x i s) = 0` in the entries of `D`. Row `2 i + s` and
column `4 a + b` contain `h i a * x i s b`. -/
def cameraMatrix (h : Fin 6 → Fin 3 → R) (x : Fin 6 → Fin 2 → Fin 4 → R) :
    Matrix (Fin 12) (Fin 12) R :=
  (cameraBlock h x rawCamera).submatrix (finProdFinEquiv (m := 6) (n := 2)).symm
    (finProdFinEquiv (m := 3) (n := 4)).symm

/-- The entries of a camera in row order. -/
def cameraVec (D : Matrix (Fin 3) (Fin 4) R) (j : Fin 12) : R :=
  D ((finProdFinEquiv (m := 3) (n := 4)).symm j).1 ((finProdFinEquiv (m := 3) (n := 4)).symm j).2

theorem cameraMatrix_apply (h : Fin 6 → Fin 3 → R) (x : Fin 6 → Fin 2 → Fin 4 → R)
    (k j : Fin 12) : cameraMatrix h x k j =
      h ((finProdFinEquiv (m := 6) (n := 2)).symm k).1
          ((finProdFinEquiv (m := 3) (n := 4)).symm j).1 *
        x ((finProdFinEquiv (m := 6) (n := 2)).symm k).1
          ((finProdFinEquiv (m := 6) (n := 2)).symm k).2
          ((finProdFinEquiv (m := 3) (n := 4)).symm j).2 :=
  cameraBlock_raw ..

theorem cameraMatrix_mulVec (h : Fin 6 → Fin 3 → R) (x : Fin 6 → Fin 2 → Fin 4 → R)
    (D : Matrix (Fin 3) (Fin 4) R) (i : Fin 6) (s : Fin 2) :
    (cameraMatrix h x *ᵥ cameraVec D) (finProdFinEquiv (m := 6) (n := 2) (i, s)) =
      h i ⬝ᵥ (D *ᵥ x i s) := by
  have e := Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 4))
    (fun j => cameraMatrix h x (finProdFinEquiv (m := 6) (n := 2) (i, s)) j * cameraVec D j)
  refine e.symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [cameraMatrix_apply, cameraVec, Equiv.symm_apply_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- With nonzero determinant the zero matrix is the only solution of the equations. -/
theorem eq_zero_of_det [IsDomain R] {h : Fin 6 → Fin 3 → R} {x : Fin 6 → Fin 2 → Fin 4 → R}
    (hd : (cameraMatrix h x).det ≠ 0) {D : Matrix (Fin 3) (Fin 4) R}
    (hD : ∀ i s, h i ⬝ᵥ (D *ᵥ x i s) = 0) : D = 0 := by
  have h0 : cameraMatrix h x *ᵥ cameraVec D = 0 := by
    funext k
    obtain ⟨⟨i, s⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 2)).surjective k
    exact (cameraMatrix_mulVec h x D i s).trans (hD i s)
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hd h0
  ext a b
  simpa [cameraVec] using congrFun hv (finProdFinEquiv (m := 3) (n := 4) (a, b))

/-- The determinant vanishes exactly when the equations have a nonzero solution. -/
theorem det_eq_zero_iff [IsDomain R] (h : Fin 6 → Fin 3 → R) (x : Fin 6 → Fin 2 → Fin 4 → R) :
    (cameraMatrix h x).det = 0 ↔
      ∃ D : Matrix (Fin 3) (Fin 4) R, D ≠ 0 ∧ ∀ i s, h i ⬝ᵥ (D *ᵥ x i s) = 0 := by
  constructor
  · intro hd
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    let D : Matrix (Fin 3) (Fin 4) R :=
      Matrix.of fun a b => v (finProdFinEquiv (m := 3) (n := 4) (a, b))
    have e : cameraVec D = v := funext fun j =>
      congrArg v ((finProdFinEquiv (m := 3) (n := 4)).apply_symm_apply j)
    refine ⟨D, fun hD => hv ?_, fun i s => ?_⟩
    · rw [← e, hD]; rfl
    · rw [← cameraMatrix_mulVec, e, h0]; rfl
  · rintro ⟨D, hD, h0⟩
    by_contra hd
    exact hD (eq_zero_of_det hd h0)

theorem map_cameraMatrix (f : R →+* S) (h : Fin 6 → Fin 3 → R) (x : Fin 6 → Fin 2 → Fin 4 → R) :
    (cameraMatrix h x).map f =
      cameraMatrix (fun i a => f (h i a)) fun i s b => f (x i s b) := by
  ext k j
  simp only [Matrix.map_apply, cameraMatrix_apply, map_mul]

end Matrix

/-! ### From determinants to worlds -/

section Worlds

variable {F : Type*} [Field F]

/-- No camera on the world `w` gives the unordered image of a valid view `h0` when the twelve
equations are independent for every matching. The vectors `y` represent the ordered image of `h0`
and `x` contains bases of the lines of `w`. -/
theorem observation_ne_of_det {c0 : Camera F} {w0 w : World F 6} (h0 : Valid c0 w0)
    {y : Fin 6 → Fin 3 → F} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, h0.ordered i = Projectivization.mk F (y i) (hy0 i))
    {x : Fin 6 → Fin 2 → Fin 4 → F} (hx : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hd : ∀ π : LinePerm 6, (cameraMatrix (fun i => y (π i)) x).det ≠ 0)
    {c : Camera F} (hv : Valid c w) : hv.observation ≠ h0.observation := by
  intro he
  obtain ⟨π, hπ, -⟩ := (h0.observation_eq_iff hv).1 he
  induction c using Camera.ind with
  | h D hD =>
  refine Camera.ne_zero_of_rank hD (eq_zero_of_det (hd π) fun i s => ?_)
  have e := (hy (π i)).symm.trans ((hπ i).symm.trans (imageLine_mk hD (hx i) (hv.visible i)))
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 e
  rw [← ht, smul_dotProduct]
  change t • (lineVec D (x i) ⬝ᵥ _) = 0
  rw [lineVec_dotProduct, smul_zero]

/-- The same for every world equivalent to `w` under a projective change and a renaming. -/
theorem not_explains_of_det {c0 : Camera F} {w0 w : World F 6} (h0 : Valid c0 w0)
    {y : Fin 6 → Fin 3 → F} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, h0.ordered i = Projectivization.mk F (y i) (hy0 i))
    {x : Fin 6 → Fin 2 → Fin 4 → F} (hx : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hd : ∀ π : LinePerm 6, (cameraMatrix (fun i => y (π i)) x).det ≠ 0) :
    ¬ (World.toClass w).Explains h0.observation := by
  rintro ⟨w', c, hv, hw, he⟩
  obtain ⟨g, σ, rfl⟩ := World.toClass_eq_iff.1 hw.symm
  obtain ⟨h, -, hO⟩ := hv.absorb
  exact observation_ne_of_det h0 hy0 hy hx hd h (hO.trans he)

theorem toClass_ne_of_det {c0 : Camera F} {w0 w : World F 6} (h0 : Valid c0 w0)
    {y : Fin 6 → Fin 3 → F} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, h0.ordered i = Projectivization.mk F (y i) (hy0 i))
    {x : Fin 6 → Fin 2 → Fin 4 → F} (hx : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hd : ∀ π : LinePerm 6, (cameraMatrix (fun i => y (π i)) x).det ≠ 0) :
    World.toClass w0 ≠ World.toClass w := fun he =>
  not_explains_of_det h0 hy0 hy hx hd (he ▸ ⟨w0, c0, h0, rfl, rfl⟩)

end Worlds

/-! ### The permutations in thirty groups -/

/-- The values of a permutation. -/
def word (π : LinePerm 6) : List ℕ := List.ofFn fun i => (π i : ℕ)

/-- The possible first two values. -/
def pairs : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun a => ((List.range 6).erase a).map fun b => (a, b)

/-- The words with given first two values. -/
def group (p : ℕ × ℕ) : List (List ℕ) :=
  (((List.range 6).erase p.1).erase p.2).permutations'.map fun l => p.1 :: p.2 :: l

/-- All words, group by group. -/
def words : List (List ℕ) := pairs.flatMap group

theorem length_pairs : pairs.length = 30 := by decide +kernel

theorem nodup_pairs : pairs.Nodup := by decide +kernel

theorem length_group : ∀ p ∈ pairs, (group p).length = 24 := by decide +kernel

theorem length_words : words.length = 720 := by decide +kernel

theorem word_injective : Function.Injective word := by
  intro π ρ h
  have := List.ofFn_injective h
  exact Equiv.ext fun i => Fin.ext (congrFun this i)

theorem word_getD (π : LinePerm 6) (i : Fin 6) : (word π).getD i 0 = π i := by
  simp only [word, List.getD, List.getElem?_ofFn, i.2, dite_eq_left, Option.getD_some]

theorem word_eq (π : LinePerm 6) :
    word π = (π 0 : ℕ) :: (π 1 : ℕ) :: [(π 2 : ℕ), (π 3 : ℕ), (π 4 : ℕ), (π 5 : ℕ)] := by
  simp [word, List.ofFn_succ]

theorem word_perm (π : LinePerm 6) : (word π).Perm (List.range 6) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 fun i j h => π.injective (Fin.ext h))
    List.nodup_range).2 fun a => ?_
  change a ∈ List.ofFn (fun i => (π i : ℕ)) ↔ _
  rw [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact (π i).2
  · intro ha; exact ⟨π.symm ⟨a, ha⟩, by simp⟩

theorem mem_pairs (π : LinePerm 6) : ((π 0 : ℕ), (π 1 : ℕ)) ∈ pairs := by
  have h : (π 1 : ℕ) ≠ π 0 := fun h => by simpa using π.injective (Fin.ext h)
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨π 0, (π 0).2, π 1, (List.mem_erase_of_ne h).2 (List.mem_range.2 (π 1).2), rfl⟩

/-- A permutation is in the group of its first two values and in no other. -/
theorem mem_group_iff (π : LinePerm 6) (p : ℕ × ℕ) :
    word π ∈ group p ↔ p = ((π 0 : ℕ), (π 1 : ℕ)) := by
  rw [group, List.mem_map]
  constructor
  · rintro ⟨l, -, h⟩
    rw [word_eq] at h
    injection h with h1 h2
    injection h2 with h2 _
    exact Prod.ext h1 h2
  · rintro rfl
    refine ⟨_, List.mem_permutations'.2 ?_, (word_eq π).symm⟩
    have h := word_perm π
    rw [word_eq] at h
    exact (List.cons_perm_iff_perm_erase.1 (List.cons_perm_iff_perm_erase.1 h).2).2

/-- Every permutation occurs in exactly one of the thirty groups. -/
theorem existsUnique_group (π : LinePerm 6) : ∃! p, p ∈ pairs ∧ word π ∈ group p :=
  ⟨_, ⟨mem_pairs π, (mem_group_iff π _).2 rfl⟩, fun p hp => (mem_group_iff π p).1 hp.2⟩

theorem word_mem_words (π : LinePerm 6) : word π ∈ words :=
  List.mem_flatMap.2 ⟨_, mem_pairs π, (mem_group_iff π _).2 rfl⟩

private theorem card_image_word :
    (Finset.univ.image word).card = 720 := by
  rw [Finset.card_image_of_injective _ word_injective, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rfl

private theorem image_word : Finset.univ.image word = words.toFinset := by
  refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) ?_
  · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hl
    exact List.mem_toFinset.2 (word_mem_words π)
  · rw [card_image_word, ← length_words]
    exact List.toFinset_card_le _

/-- The words are exactly the permutations. -/
theorem mem_words_iff (l : List ℕ) : l ∈ words ↔ ∃ π, word π = l := by
  rw [← List.mem_toFinset, ← image_word]
  simp

/-- No permutation is listed twice. -/
theorem nodup_words : words.Nodup := by
  have h : words.toFinset.card = words.length := by
    rw [← image_word, card_image_word, length_words]
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 h

/-! ### The check for one permutation -/

/-- The matrix of the extra view for the matching `π`. -/
def extra (π : LinePerm 6) : Matrix (Fin 12) (Fin 12) ℤ :=
  cameraMatrix (fun i => h LINES C (π i)) DUAL

/-- The order of the rows in the elimination. The rows of the first two lines are exchanged. -/
def rowOrder : Equiv.Perm (Fin 12) := order [(0, 2), (1, 3)]

theorem sign_rowOrder : Equiv.Perm.sign rowOrder = 1 := by
  rw [rowOrder, sign_order _ (by decide +kernel)]
  exact neg_one_sq

/-- The six image lines modulo `1000003`, packed in the positions 0, 4, 8. -/
def packedImages : List ℕ :=
  [669834105338706146608743681702441434686355567597912593355183758889531136923090938288274602997204589448157316181344772,
    39399563272010302754567878799657404901023824326630677810261157724344248688284575101451145083208547963686072902812382003251,
    39400075498090855882797638427178706768003290363241193861061564075965151909637384052481674266407087434192048243744050249794,
    39388570112281508694867652947469464832772207079374217950640800112821853719590242796675823963677436575608155186818879324514,
    39361461532018389293169604967880566026474312218756137723333250167901112699434707867514130532238803056877262666465196114709,
    39398026593768643369878599917093499300085426216799129657834830996960895341412454459454089383245490814365877744257831272883]

/-- The twelve basis vectors of `DUAL` modulo `1000003` in the order `rowOrder`, packed. -/
def packedBases : List ℕ :=
  [1,
    281474976710656,
    79228162514264337593543950336,
    22300745198530623141535718272648361505980416,
    79228320970589366122219137423900673,
    22300789800021020202782001344084907084178404671488,
    79228320970589647597758798033321985,
    22300789800021020202782001344084907928603334803460,
    79228162514265463493450792961,
    22300789800021020202782001344366382060889060671492,
    79228320970589647597477323056611331,
    22300745198530623141535999747906547138691076]

/-- Row `i` of the elimination for the word `l`, as a product of two packed vectors. -/
def packedRow (l : List ℕ) (i : ℕ) : ℕ :=
  packedImages.getD (l.getD ([1, 1, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5].getD i 0) 0) 0 *
    packedBases.getD i 0

/-- The power with exponent `1000001 = 101 * 9901`, the candidate for the inverse. The check
confirms each inverse, so nothing is proved here. -/
def inverse (a : ℕ) : ℕ := (a ^ 101 % certPrime) ^ 9901 % certPrime

/-- The reduced pivot rows with the inverses of the pivots. This is a witness only. -/
def witness : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, v :: vs =>
    (redRow certPrime radix (n + 1) v, inverse (redRow certPrime radix (n + 1) v % radix)) ::
      witness n (vs.map fun w =>
        (w + (certPrime - w % radix * inverse (redRow certPrime radix (n + 1) v % radix) %
          certPrime) * redRow certPrime radix (n + 1) v) / radix)

/-- The check of all twelve rows for one word. -/
def check (l : List ℕ) : Bool :=
  (List.range 12).all fun i =>
    rowCheck certPrime radix i 12 (witness 12 ((List.range 12).map (packedRow l))) (packedRow l i)

private theorem digits : ∀ (k : Fin 6) (i j : Fin 12),
    dig radix (packedImages.getD k 0 * packedBases.getD i 0) j ≤ certPrime * certPrime ∧
      ((dig radix (packedImages.getD k 0 * packedBases.getD i 0) j : ℤ) -
        h LINES C k ((finProdFinEquiv (m := 3) (n := 4)).symm j).1 *
          DUAL ((finProdFinEquiv (m := 6) (n := 2)).symm (rowOrder i)).1
            ((finProdFinEquiv (m := 6) (n := 2)).symm (rowOrder i)).2
            ((finProdFinEquiv (m := 3) (n := 4)).symm j).2) % (certPrime : ℤ) = 0 := by
  decide +kernel

private theorem line_rowOrder : ∀ i : Fin 12, [1, 1, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5].getD i 0 =
    (((finProdFinEquiv (m := 6) (n := 2)).symm (rowOrder i)).1 : ℕ) := by
  decide +kernel

private theorem packedRow_word (π : LinePerm 6) (i : Fin 12) :
    packedRow (word π) i = packedImages.getD
      (π ((finProdFinEquiv (m := 6) (n := 2)).symm (rowOrder i)).1) 0 *
        packedBases.getD i 0 := by
  rw [packedRow, line_rowOrder, word_getD]

/-- Soundness of the check. The determinant is the product of the pivots. -/
theorem det_of_check (π : LinePerm 6) (hc : check (word π) = true) :
    ((extra π).map (Int.cast : ℤ → ZMod certPrime)).det =
        pivotProduct certPrime radix 12
          (witness 12 ((List.range 12).map (packedRow (word π)))) ∧
      IsUnit ((extra π).map (Int.cast : ℤ → ZMod certPrime)).det := by
  have e : ((extra π).map (Int.cast : ℤ → ZMod certPrime)).submatrix rowOrder
      (1 : Equiv.Perm (Fin 12)) = packedMatrix certPrime radix 12 (packedRow (word π)) := by
    ext i j
    have hd := (digits (π ((finProdFinEquiv (m := 6) (n := 2)).symm (rowOrder i)).1) i j).2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ certPrime).2 (Int.dvd_of_emod_eq_zero hd)
    rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast] at hz
    simp only [packedMatrix, Matrix.of_apply, packedRow_word, hz]
    exact congrArg (Int.cast : ℤ → ZMod certPrime) (cameraMatrix_apply _ _ (rowOrder i) j)
  have hs := det_packedMatrix (p := certPrime) (B := radix) (by norm_num) 12
    (certPrime * certPrime) (packedRow (word π)) _ (by norm_num) (by norm_num)
    (fun i hi j hj => by
      have := packedRow_word π ⟨i, hi⟩
      simp only at this
      rw [this]
      exact (digits _ ⟨i, hi⟩ ⟨j, hj⟩).1)
    (fun i hi => List.all_eq_true.1 hc i (List.mem_range.2 hi))
  have hdet := det_eq_sign_mul_submatrix ((extra π).map (Int.cast : ℤ → ZMod certPrime))
    rowOrder 1
  rw [e, sign_rowOrder, map_one, mul_one, Units.val_one, Int.cast_one, one_mul] at hdet
  rw [hdet]
  exact hs

/-- Three equal image lines give a singular matrix, and the check rejects the word. -/
example : check [0, 0, 0, 1, 2, 3] = false := by decide +kernel

/-! ### The thirty groups

Each theorem checks the 24 permutations with the given first two values. -/

private theorem group01 : (group (0, 1)).all check = true := by decide +kernel
private theorem group02 : (group (0, 2)).all check = true := by decide +kernel
private theorem group03 : (group (0, 3)).all check = true := by decide +kernel
private theorem group04 : (group (0, 4)).all check = true := by decide +kernel
private theorem group05 : (group (0, 5)).all check = true := by decide +kernel
private theorem group10 : (group (1, 0)).all check = true := by decide +kernel
private theorem group12 : (group (1, 2)).all check = true := by decide +kernel
private theorem group13 : (group (1, 3)).all check = true := by decide +kernel
private theorem group14 : (group (1, 4)).all check = true := by decide +kernel
private theorem group15 : (group (1, 5)).all check = true := by decide +kernel
private theorem group20 : (group (2, 0)).all check = true := by decide +kernel
private theorem group21 : (group (2, 1)).all check = true := by decide +kernel
private theorem group23 : (group (2, 3)).all check = true := by decide +kernel
private theorem group24 : (group (2, 4)).all check = true := by decide +kernel
private theorem group25 : (group (2, 5)).all check = true := by decide +kernel
private theorem group30 : (group (3, 0)).all check = true := by decide +kernel
private theorem group31 : (group (3, 1)).all check = true := by decide +kernel
private theorem group32 : (group (3, 2)).all check = true := by decide +kernel
private theorem group34 : (group (3, 4)).all check = true := by decide +kernel
private theorem group35 : (group (3, 5)).all check = true := by decide +kernel
private theorem group40 : (group (4, 0)).all check = true := by decide +kernel
private theorem group41 : (group (4, 1)).all check = true := by decide +kernel
private theorem group42 : (group (4, 2)).all check = true := by decide +kernel
private theorem group43 : (group (4, 3)).all check = true := by decide +kernel
private theorem group45 : (group (4, 5)).all check = true := by decide +kernel
private theorem group50 : (group (5, 0)).all check = true := by decide +kernel
private theorem group51 : (group (5, 1)).all check = true := by decide +kernel
private theorem group52 : (group (5, 2)).all check = true := by decide +kernel
private theorem group53 : (group (5, 3)).all check = true := by decide +kernel
private theorem group54 : (group (5, 4)).all check = true := by decide +kernel

private theorem pairs_eq : pairs =
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 2), (1, 3), (1, 4),
    (1, 5), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2),
    (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 5), (5, 0), (5, 1),
    (5, 2), (5, 3), (5, 4)] := by
  decide +kernel

theorem check_group : ∀ p ∈ pairs, (group p).all check = true := by
  rw [pairs_eq]
  simp only [List.forall_mem_cons]
  exact ⟨group01, group02, group03, group04, group05, group10, group12, group13, group14, group15,
    group20, group21, group23, group24, group25, group30, group31, group32, group34, group35,
    group40, group41, group42, group43, group45, group50, group51, group52, group53, group54,
    by simp⟩

theorem check_word (π : LinePerm 6) : check (word π) = true :=
  List.all_eq_true.1 (check_group _ (mem_pairs π)) _ ((mem_group_iff π _).2 rfl)

/-! ### All matchings -/

/-- All 720 determinants are units modulo `1000003`. -/
theorem isUnit_det_extra (π : LinePerm 6) :
    IsUnit ((extra π).map (Int.cast : ℤ → ZMod certPrime)).det :=
  (det_of_check π (check_word π)).2

theorem det_extra_ne_zero (π : LinePerm 6) : (extra π).det ≠ 0 :=
  Modular.det_ne_zero_of_zmod certPrime (isUnit_det_extra π).ne_zero

variable (F : Type*)

theorem det_cameraMatrix_ne_zero [CommRing F] [CharZero F] (π : LinePerm 6) :
    (cameraMatrix (fun i a => ((h LINES C (π i) a : ℤ) : F))
      fun i s b => ((DUAL i s b : ℤ) : F)).det ≠ 0 := by
  have hd := Modular.det_map_ne_zero F (det_extra_ne_zero π)
  have e := map_cameraMatrix (Int.castRingHom F) (fun i => h LINES C (π i)) DUAL
  exact fun h0 => hd ((congrArg Matrix.det e).trans h0)

variable [Field F] [CharZero F]

/-- No camera on the second world gives the unordered image of the extra view. -/
theorem observation_ne {c : Camera F} (hv : Valid c (world F (goodB 0))) :
    hv.observation ≠ (validC F).observation :=
  observation_ne_of_det (validC F) (ynz F goodC)
    (projected F goodC goodC (rankC F)) (x := x F DUAL)
    (fun i => Line.ofBasis_isBasis _ _ (independent F (goodB 0) i))
    (det_cameraMatrix_ne_zero F) hv

/-- No world equivalent to the second one explains the extra view. -/
theorem not_explains :
    ¬ (World.toClass (world F (goodB 0))).Explains (validC F).observation :=
  not_explains_of_det (validC F) (ynz F goodC)
    (projected F goodC goodC (rankC F)) (x := x F DUAL)
    (fun i => Line.ofBasis_isBasis _ _ (independent F (goodB 0) i))
    (det_cameraMatrix_ne_zero F)

/-- The two worlds are inequivalent, also after a renaming of the lines. -/
theorem worlds_ne : World.toClass (world F goodC) ≠ World.toClass (world F (goodB 0)) := fun he =>
  not_explains F (he ▸ ⟨_, _, validC F, rfl, rfl⟩)

end SixPerm

end Unlabeled
