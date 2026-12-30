module

public import Unlabeled.Data
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worlds, cameras and complete observations (§§1–2)

Everything is over an arbitrary field `F`, for any number `n` of lines and any index type `ι` of
views. The paper uses `F = ℂ, ℝ`, `n ≥ 6` and `ι = Fin m`.

* `ImageLine F` is the dual image plane `H`, `Line F` the two-dimensional subspaces of `F⁴` and
  `Camera F` the `3 × 4` matrices of rank three up to nonzero scale.
* `Visible c L` says that `C|L` has rank two. Then `imageLine c L` is `[Cu × Cv]` for every basis
  `u, v` of `L` and every matrix `C` of the camera (`imageLine_mk`).
* `Valid c w` says that all lines of the world `w` are visible with distinct images.
* `Scene F n ι` is a world with a camera for each view, all of them valid. `Scene.ordered` is the
  ordered observation map and `Scene.observation` the indexed family of unordered images.
* `PGL(4, F)` acts by `(L, C) ↦ (G L, C G⁻¹)`. `OrderedSceneClass` is the quotient by this action,
  `SceneClass` the further quotient by one renaming of the lines common to all views.
  `WorldClass` forgets the cameras and `CameraClass` forgets the world.

Views are never exchanged by these relations, see `exists_viewSwap_ne`. Independent permutations of
the views act by `relabel` on ordered image data only, not on scenes.
-/

@[expose] public section

open Module
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Unlabeled

variable {F : Type*} [Field F]

/-! ### Lines and worlds -/

variable (F) in
/-- The dual projective plane `H` of image lines. -/
abbrev ImageLine := ℙ F (Fin 3 → F)

variable (F) in
/-- A line of projective three-space, as a two-dimensional subspace of `F⁴`. -/
@[ext]
structure Line where
  /-- The underlying subspace. -/
  space : Submodule F (Fin 4 → F)
  finrank_eq : finrank F space = 2

variable (F) in
/-- An ordered world of `n` lines. -/
abbrev World (n : ℕ) := Fin n → Line F

/-- The vectors `u, v` form a basis of the line `L`. -/
def Line.IsBasis (L : Line F) (u v : Fin 4 → F) : Prop := Submodule.span F {u, v} = L.space

theorem finrank_span_pair_iff {V : Type*} [AddCommGroup V] [Module F V] (x y : V) :
    finrank F (Submodule.span F {x, y}) = 2 ↔ LinearIndependent F ![x, y] := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.range_cons,
    Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Fintype.card_fin]
  exact eq_comm

theorem Line.IsBasis.linearIndependent {L : Line F} {u v : Fin 4 → F} (h : L.IsBasis u v) :
    LinearIndependent F ![u, v] := by
  rw [← finrank_span_pair_iff, h]; exact L.finrank_eq

/-- The line spanned by two independent vectors. -/
def Line.ofBasis (u v : Fin 4 → F) (h : LinearIndependent F ![u, v]) : Line F :=
  ⟨Submodule.span F {u, v}, (finrank_span_pair_iff u v).2 h⟩

theorem Line.ofBasis_isBasis (u v : Fin 4 → F) (h : LinearIndependent F ![u, v]) :
    (Line.ofBasis u v h).IsBasis u v := rfl

theorem Line.exists_isBasis (L : Line F) : ∃ u v, L.IsBasis u v := by
  let b := finBasisOfFinrankEq F L.space L.finrank_eq
  refine ⟨b 0, b 1, ?_⟩
  have h := congrArg (Submodule.map L.space.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  refine Eq.trans (congrArg _ ?_) h
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-! ### Cameras -/

/-- The rank of a matrix up to scale. -/
noncomputable def projRank : ℙ F (Matrix (Fin 3) (Fin 4) F) → ℕ :=
  Projectivization.lift (fun M => M.1.rank) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
    have ht : t ≠ 0 := by rintro rfl; exact ha (by simp [h])
    simp only [h]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors b (mem_nonZeroDivisors_of_ne_zero ht))

variable (F) in
/-- A camera, a `3 × 4` matrix of rank three up to nonzero scale. -/
@[ext]
structure Camera where
  /-- The point of the projective space of matrices. -/
  point : ℙ F (Matrix (Fin 3) (Fin 4) F)
  rank_eq : projRank point = 3

namespace Camera

theorem ne_zero_of_rank {C : Matrix (Fin 3) (Fin 4) F} (h : C.rank = 3) : C ≠ 0 := by
  rintro rfl; simp at h

/-- The camera of a matrix of rank three. -/
def mk' (C : Matrix (Fin 3) (Fin 4) F) (h : C.rank = 3) : Camera F :=
  ⟨Projectivization.mk F C (ne_zero_of_rank h), h⟩

theorem ind {P : Camera F → Prop} (h : ∀ C hC, P (mk' C hC)) (c : Camera F) : P c := by
  obtain ⟨p, hp⟩ := c
  induction p using Projectivization.ind with
  | h C hC => exact h C hp

/-- Two matrices give the same camera exactly when they agree up to a nonzero scalar. -/
theorem mk'_eq_iff {C D : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) (hD : D.rank = 3) :
    mk' C hC = mk' D hD ↔ ∃ a : Fˣ, a • D = C := by
  rw [Camera.ext_iff]
  exact Projectivization.mk_eq_mk_iff F C D _ _

/-- A chosen matrix of the camera. -/
noncomputable def matrix (c : Camera F) : Matrix (Fin 3) (Fin 4) F := c.point.rep

theorem rank_matrix (c : Camera F) : c.matrix.rank = 3 := by
  have h := c.rank_eq
  rw [← c.point.mk_rep] at h
  exact h

theorem mk'_matrix (c : Camera F) : mk' c.matrix c.rank_matrix = c :=
  Camera.ext c.point.mk_rep

theorem exists_smul_eq_matrix {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) :
    ∃ a : F, a ≠ 0 ∧ a • C = (mk' C hC).matrix := by
  obtain ⟨a, ha⟩ := (mk'_eq_iff (rank_matrix _) hC).1 (mk'_matrix (mk' C hC))
  exact ⟨a, a.ne_zero, ha⟩

theorem mulVecLin_smul (a : F) (C : Matrix (Fin 3) (Fin 4) F) :
    (a • C).mulVecLin = a • C.mulVecLin := by
  ext; simp

/-- The center of a camera, as a subspace of `F⁴`. -/
noncomputable def center (c : Camera F) : Submodule F (Fin 4 → F) :=
  LinearMap.ker c.matrix.mulVecLin

theorem center_mk' {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) :
    (mk' C hC).center = LinearMap.ker C.mulVecLin := by
  obtain ⟨a, ha, h⟩ := exists_smul_eq_matrix hC
  rw [center, ← h, mulVecLin_smul, LinearMap.ker_smul _ _ ha]

/-- The center is a point of projective space. -/
theorem finrank_center (c : Camera F) : finrank F c.center = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker c.matrix.mulVecLin
  have hr : finrank F (LinearMap.range c.matrix.mulVecLin) = 3 := c.rank_matrix
  rw [hr, finrank_fin_fun] at h
  rw [center]; lia

/-- The image of a subspace of the world under a camera. -/
noncomputable def image (c : Camera F) (S : Submodule F (Fin 4 → F)) : Submodule F (Fin 3 → F) :=
  S.map c.matrix.mulVecLin

theorem image_mk' {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) (S : Submodule F (Fin 4 → F)) :
    (mk' C hC).image S = S.map C.mulVecLin := by
  obtain ⟨a, ha, h⟩ := exists_smul_eq_matrix hC
  rw [image, ← h, mulVecLin_smul, Submodule.map_smul _ _ _ ha]

end Camera

/-! ### The image of a line -/

/-- The coordinates `Cu × Cv` of the image of the line spanned by `u, v`. -/
def imageVec (C : Matrix (Fin 3) (Fin 4) F) (u v : Fin 4 → F) : Fin 3 → F :=
  (C *ᵥ u) ⨯₃ (C *ᵥ v)

/-- Change of basis of the line multiplies the coordinates by the determinant. -/
theorem imageVec_basis (C : Matrix (Fin 3) (Fin 4) F) (u v : Fin 4 → F) (a b c d : F) :
    imageVec C (a • u + b • v) (c • u + d • v) = (a * d - b * c) • imageVec C u v := by
  simp only [imageVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize C *ᵥ u = x
  generalize C *ᵥ v = y
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Rescaling the matrix rescales the coordinates by the square. -/
theorem imageVec_smul (a : F) (C : Matrix (Fin 3) (Fin 4) F) (u v : Fin 4 → F) :
    imageVec (a • C) u v = a ^ 2 • imageVec C u v := by
  simp only [imageVec, Matrix.smul_mulVec, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

/-- A simultaneous projective change of world coordinates leaves the coordinates unchanged. -/
theorem imageVec_projective (C : Matrix (Fin 3) (Fin 4) F) (g : GL (Fin 4) F) (u v : Fin 4 → F) :
    imageVec (C * (g⁻¹).val) (g.val *ᵥ u) (g.val *ᵥ v) = imageVec C u v := by
  have h : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [imageVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]

/-- The camera restricts to a map of rank two on the line. -/
def Visible (c : Camera F) (L : Line F) : Prop := finrank F (c.image L.space) = 2

theorem Line.IsBasis.map_eq {L : Line F} {u v : Fin 4 → F} (h : L.IsBasis u v)
    (C : Matrix (Fin 3) (Fin 4) F) :
    L.space.map C.mulVecLin = Submodule.span F {C *ᵥ u, C *ᵥ v} := by
  rw [← h, Submodule.map_span, Set.image_pair]; rfl

/-- Visibility in coordinates, for any matrix of the camera and any basis of the line. -/
theorem visible_mk'_iff {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) {L : Line F}
    {u v : Fin 4 → F} (h : L.IsBasis u v) :
    Visible (Camera.mk' C hC) L ↔ imageVec C u v ≠ 0 := by
  rw [Visible, Camera.image_mk', h.map_eq, finrank_span_pair_iff, imageVec,
    crossProduct_ne_zero_iff_linearIndependent]

/-- A line is visible exactly when it misses the center. -/
theorem visible_iff_disjoint_center (c : Camera F) (L : Line F) :
    Visible c L ↔ Disjoint L.space c.center := by
  have h := LinearMap.finrank_range_add_finrank_ker (c.matrix.mulVecLin.domRestrict L.space)
  rw [LinearMap.range_domRestrict, L.finrank_eq] at h
  change finrank F (c.image L.space) + _ = 2 at h
  rw [Visible, Camera.center, Submodule.disjoint_iff_comap_eq_bot,
    ← LinearMap.ker_domRestrict, ← Submodule.finrank_eq_zero]
  lia

/-- A line through the center is rejected. -/
theorem not_visible_of_mem_center {c : Camera F} {L : Line F} {x : Fin 4 → F} (hx : x ≠ 0)
    (hL : x ∈ L.space) (hc : x ∈ c.center) : ¬ Visible c L := by
  rw [visible_iff_disjoint_center, Submodule.disjoint_def]
  exact fun h => hx (h x hL hc)

/-- The image of a visible line, computed from a chosen matrix and basis. By `imageLine_mk` the
choices do not matter. -/
noncomputable def imageLine (c : Camera F) (L : Line F) (h : Visible c L) : ImageLine F :=
  Projectivization.mk F
    (imageVec c.matrix L.exists_isBasis.choose L.exists_isBasis.choose_spec.choose)
    ((visible_mk'_iff c.rank_matrix L.exists_isBasis.choose_spec.choose_spec).1
      (by rwa [c.mk'_matrix]))

/-- Vectors spanning the same line of the image have proportional cross products. -/
theorem exists_smul_cross {x y x' y' : Fin 3 → F}
    (h : Submodule.span F {x', y'} ≤ Submodule.span F {x, y}) :
    ∃ t : F, t • (x ⨯₃ y) = x' ⨯₃ y' := by
  obtain ⟨a, b, hx⟩ := Submodule.mem_span_pair.1 (h (Submodule.subset_span (by simp : x' ∈ _)))
  obtain ⟨c, d, hy⟩ := Submodule.mem_span_pair.1 (h (Submodule.subset_span (by simp : y' ∈ _)))
  refine ⟨a * d - b * c, ?_⟩
  subst hx hy
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- The image line is `[Cu × Cv]` for any matrix `C` of the camera and any basis of the line. -/
theorem imageLine_mk {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) {L : Line F}
    {u v : Fin 4 → F} (hb : L.IsBasis u v) (h : Visible (Camera.mk' C hC) L) :
    imageLine (Camera.mk' C hC) L h =
      Projectivization.mk F (imageVec C u v) ((visible_mk'_iff hC hb).1 h) := by
  rw [imageLine, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha, hm⟩ := Camera.exists_smul_eq_matrix hC
  refine exists_smul_cross (le_of_eq ?_)
  rw [← hb.map_eq, ← Line.IsBasis.map_eq L.exists_isBasis.choose_spec.choose_spec, ← hm,
    Camera.mulVecLin_smul, Submodule.map_smul _ _ _ ha]

/-- Points of the image of a line are those incident to the image line. -/
theorem mem_image_iff {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) {L : Line F}
    {u v : Fin 4 → F} (hb : L.IsBasis u v) (h : Visible (Camera.mk' C hC) L) (y : Fin 3 → F) :
    y ∈ (Camera.mk' C hC).image L.space ↔ imageVec C u v ⬝ᵥ y = 0 := by
  have h0 := (visible_mk'_iff hC hb).1 h
  let φ : (Fin 3 → F) →ₗ[F] F := dotProductBilin F F (imageVec C u v)
  have hle : (Camera.mk' C hC).image L.space ≤ LinearMap.ker φ := by
    rw [Camera.image_mk', hb.map_eq, Submodule.span_le]
    rintro z (rfl | rfl)
    · change imageVec C u v ⬝ᵥ _ = 0
      rw [dotProduct_comm]; exact dot_self_cross _ _
    · change imageVec C u v ⬝ᵥ _ = 0
      rw [dotProduct_comm]; exact dot_cross_self _ _
  have hφ : φ ≠ 0 := by
    intro hφ
    refine h0 (funext fun i => ?_)
    have := LinearMap.congr_fun hφ (Pi.single i 1)
    simpa [φ] using this
  have hk : finrank F (LinearMap.ker φ) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ), finrank_top, finrank_self,
      finrank_fin_fun] at this
    lia
  rw [Submodule.eq_of_le_of_finrank_eq hle (h.trans hk.symm)]
  rfl

/-- Two visible lines have the same image line exactly when their images agree as subspaces. -/
theorem imageLine_eq_iff {c : Camera F} {L L' : Line F} (h : Visible c L) (h' : Visible c L') :
    imageLine c L h = imageLine c L' h' ↔ c.image L.space = c.image L'.space := by
  induction c using Camera.ind with
  | h C hC =>
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  obtain ⟨u', v', hb'⟩ := L'.exists_isBasis
  rw [imageLine_mk hC hb, imageLine_mk hC hb']
  constructor
  · intro he
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 he
    ext y
    rw [mem_image_iff hC hb h, mem_image_iff hC hb' h', ← ha, Units.smul_def, smul_dotProduct,
      smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]
  · intro he
    rw [Camera.image_mk', Camera.image_mk', hb.map_eq, hb'.map_eq] at he
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 (exists_smul_cross he.le)

/-- Two visible lines have the same image exactly when they span the same plane with the center. -/
theorem imageLine_eq_iff_sup_center {c : Camera F} {L L' : Line F} (h : Visible c L)
    (h' : Visible c L') :
    imageLine c L h = imageLine c L' h' ↔ L.space ⊔ c.center = L'.space ⊔ c.center := by
  rw [imageLine_eq_iff, Camera.image, Camera.image, Camera.center, ← Submodule.comap_map_eq,
    ← Submodule.comap_map_eq]
  refine ⟨fun he => by rw [he], fun he => ?_⟩
  have := congrArg (Submodule.map c.matrix.mulVecLin) he
  simpa only [Submodule.map_comap_eq, inf_eq_right.2 (LinearMap.map_le_range)] using this

/-! ### Valid views -/

variable {n k : ℕ}

/-- All lines are visible and their images are distinct. -/
structure Valid (c : Camera F) (w : World F n) : Prop where
  visible : ∀ i, Visible c (w i)
  injective : Function.Injective fun i => imageLine c (w i) (visible i)

namespace Valid

variable {c c' : Camera F} {w w' : World F n}

/-- The ordered image of a valid view. -/
noncomputable def ordered (h : Valid c w) (i : Fin n) : ImageLine F :=
  imageLine c (w i) (h.visible i)

theorem ordered_injective (h : Valid c w) : Function.Injective h.ordered := h.injective

/-- The unordered image of a valid view. -/
noncomputable def observation (h : Valid c w) : Finset (ImageLine F) :=
  Finset.univ.map ⟨h.ordered, h.ordered_injective⟩

theorem mem_observation (h : Valid c w) (x : ImageLine F) :
    x ∈ h.observation ↔ ∃ i, h.ordered i = x := by simp [observation]

/-- A complete observation contains exactly `n` lines. -/
theorem card_observation (h : Valid c w) : h.observation.card = n := by simp [observation]

/-- The lines of a world with a valid view are distinct. -/
theorem world_injective (h : Valid c w) : Function.Injective w := by
  intro i j hij
  apply h.injective
  change imageLine c (w i) _ = imageLine c (w j) _
  rw [imageLine_eq_iff, hij]

/-- Selecting lines without repetition preserves validity. -/
theorem select (h : Valid c w) (e : Fin k ↪ Fin n) : Valid c (w ∘ e) :=
  ⟨fun i => h.visible (e i), fun _ _ hij => e.injective (h.injective hij)⟩

/-- Two valid views have the same unordered image exactly when a permutation matches their ordered
images, and that permutation is then unique. Every observed line is used exactly once. -/
theorem observation_eq_iff (h : Valid c w) (h' : Valid c' w') :
    h'.observation = h.observation ↔ ∃! σ : LinePerm n, ∀ i, h'.ordered i = h.ordered (σ i) := by
  constructor
  · intro he
    have hex : ∀ i, ∃ j, h.ordered j = h'.ordered i := fun i => by
      rw [← mem_observation, ← he, mem_observation]; exact ⟨i, rfl⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun i j hij => h'.ordered_injective (by
      rw [← hf i, ← hf j, hij])
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => (hf i).symm, ?_⟩
    intro τ hτ
    ext i
    exact congrArg Fin.val (h.ordered_injective ((hτ i).symm.trans (hf i).symm))
  · rintro ⟨σ, hσ, -⟩
    ext x
    simp only [mem_observation]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, (hσ i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by rw [hσ, Equiv.apply_symm_apply]⟩

end Valid

/-- A view in which two different indices have the same image is rejected. -/
theorem not_valid_of_image_eq {c : Camera F} {w : World F n} {i j : Fin n} (hij : i ≠ j)
    (h : c.image (w i).space = c.image (w j).space) : ¬ Valid c w := fun hv =>
  hij (hv.injective ((imageLine_eq_iff (hv.visible i) (hv.visible j)).2 h))

/-- A view of a world with a line through the center is rejected. -/
theorem not_valid_of_mem_center {c : Camera F} {w : World F n} {i : Fin n} {x : Fin 4 → F}
    (hx : x ≠ 0) (hL : x ∈ (w i).space) (hc : x ∈ c.center) : ¬ Valid c w := fun hv =>
  not_visible_of_mem_center hx hL hc (hv.visible i)

/-! ### Projective changes of world coordinates -/

section Action

theorem mulVecLin_injective (g : GL (Fin 4) F) : Function.Injective g.val.mulVecLin := by
  apply Function.LeftInverse.injective (g := (g⁻¹).val.mulVecLin)
  intro x
  simp [Matrix.mulVec_mulVec]

/-- `G` acts on lines by `L ↦ G L`. -/
instance : MulAction (GL (Fin 4) F) (Line F) where
  smul g L := ⟨L.space.map g.val.mulVecLin, by
    rw [← (Submodule.equivMapOfInjective _ (mulVecLin_injective g) L.space).finrank_eq,
      L.finrank_eq]⟩
  one_smul L := Line.ext (by
    change L.space.map (1 : GL (Fin 4) F).val.mulVecLin = _
    rw [Units.val_one, Matrix.mulVecLin_one, Submodule.map_id])
  mul_smul g h L := Line.ext (by
    change L.space.map (g * h).val.mulVecLin = (L.space.map _).map _
    rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp])

theorem Line.smul_space (g : GL (Fin 4) F) (L : Line F) :
    (g • L).space = L.space.map g.val.mulVecLin := rfl

theorem Line.IsBasis.smul {L : Line F} {u v : Fin 4 → F} (h : L.IsBasis u v) (g : GL (Fin 4) F) :
    (g • L).IsBasis (g.val *ᵥ u) (g.val *ᵥ v) := by
  rw [Line.IsBasis, Line.smul_space, ← h, Submodule.map_span, Set.image_pair]; rfl

theorem rank_mul_inv (g : GL (Fin 4) F) (C : Matrix (Fin 3) (Fin 4) F) :
    (C * (g⁻¹).val).rank = C.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (g⁻¹).isUnit)

theorem mulRight_injective (g : GL (Fin 4) F) :
    Function.Injective (mulRightLinearMap (Fin 3) F (g⁻¹).val) := by
  apply Function.LeftInverse.injective (g := fun C => C * g.val)
  intro C
  simp [Matrix.mul_assoc]

/-- `G` acts on cameras by `C ↦ C G⁻¹`. -/
noncomputable instance : MulAction (GL (Fin 4) F) (Camera F) where
  smul g c := ⟨c.point.map _ (mulRight_injective g), by
    induction c using Camera.ind with
    | h C hC => exact (rank_mul_inv g C).trans hC⟩
  one_smul c := by
    induction c using Camera.ind with
    | h C hC =>
      refine (Camera.mk'_eq_iff ((rank_mul_inv 1 C).trans hC) hC).2 ⟨1, ?_⟩
      simp
  mul_smul g h c := by
    induction c using Camera.ind with
    | h C hC =>
      refine (Camera.mk'_eq_iff ((rank_mul_inv (g * h) C).trans hC)
        ((rank_mul_inv g _).trans ((rank_mul_inv h C).trans hC))).2 ⟨1, ?_⟩
      rw [one_smul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem Camera.smul_mk' (g : GL (Fin 4) F) {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) :
    g • Camera.mk' C hC = Camera.mk' (C * (g⁻¹).val) ((rank_mul_inv g C).trans hC) := rfl

theorem scalar_smul_line (a : Fˣ) (L : Line F) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) a • L = L := by
  have h : (Matrix.GeneralLinearGroup.scalar (Fin 4) a).val.mulVecLin =
      a.val • (LinearMap.id : (Fin 4 → F) →ₗ[F] _) := by
    refine LinearMap.ext fun x => ?_
    simp [Matrix.GeneralLinearGroup.coe_scalar]
  exact Line.ext (by rw [Line.smul_space, h, Submodule.map_smul _ _ _ a.ne_zero, Submodule.map_id])

theorem scalar_smul_camera (a : Fˣ) (c : Camera F) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) a • c = c := by
  induction c using Camera.ind with
  | h C hC =>
    rw [Camera.smul_mk', Camera.mk'_eq_iff]
    refine ⟨a⁻¹, ?_⟩
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Units.smul_def, mul_comm]

/-- The induced action of the projective group on lines. -/
instance : MulAction PGL(4, F) (Line F) := Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul_line

/-- The induced action of the projective group on cameras. -/
noncomputable instance : MulAction PGL(4, F) (Camera F) :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul_camera

theorem mk_smul_line (g : GL (Fin 4) F) (L : Line F) :
    (Matrix.ProjGenLinGroup.mk g : PGL(4, F)) • L = g • L := rfl

theorem mk_smul_camera (g : GL (Fin 4) F) (c : Camera F) :
    (Matrix.ProjGenLinGroup.mk g : PGL(4, F)) • c = g • c := rfl

theorem Visible.smul {c : Camera F} {L : Line F} (h : Visible c L) (g : PGL(4, F)) :
    Visible (g • c) (g • L) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
  induction c using Camera.ind with
  | h C hC =>
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  rw [mk_smul_camera, mk_smul_line, Camera.smul_mk', visible_mk'_iff _ (hb.smul g),
    imageVec_projective]
  exact (visible_mk'_iff hC hb).1 h

/-- The image line is invariant under simultaneous projective changes. -/
theorem imageLine_smul {c : Camera F} {L : Line F} (h : Visible c L) (g : PGL(4, F)) :
    imageLine (g • c) (g • L) (h.smul g) = imageLine c L h := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
  induction c using Camera.ind with
  | h C hC =>
  obtain ⟨u, v, hb⟩ := L.exists_isBasis
  rw [imageLine_mk hC hb]
  refine (imageLine_mk ((rank_mul_inv g C).trans hC) (hb.smul g) (h.smul (.mk g))).trans ?_
  simp only [imageVec_projective]

namespace Valid

variable {c : Camera F} {w : World F n}

theorem smul (h : Valid c w) (g : PGL(4, F)) : Valid (g • c) (g • w) where
  visible i := (h.visible i).smul g
  injective i j hij := h.injective (by
    have := (imageLine_smul (h.visible i) g).symm.trans
      (hij.trans (imageLine_smul (h.visible j) g))
    exact this)

theorem ordered_smul (h : Valid c w) (g : PGL(4, F)) : (h.smul g).ordered = h.ordered :=
  funext fun i => imageLine_smul (h.visible i) g

theorem observation_smul (h : Valid c w) (g : PGL(4, F)) :
    (h.smul g).observation = h.observation := by
  ext x
  rw [mem_observation, mem_observation, h.ordered_smul g]

/-- Renaming the lines does not change the unordered image. -/
theorem observation_rename (h : Valid c w) (σ : LinePerm n) :
    (h.select σ.toEmbedding).observation = h.observation := by
  ext x
  simp only [mem_observation]
  exact σ.exists_congr_left.trans (by simp [ordered])

end Valid

end Action

/-! ### Scenes -/

variable {ι κ : Type*}

variable (F n ι) in
/-- A valid generator, an ordered world with one valid camera for each view. -/
@[ext]
structure Scene where
  /-- The ordered lines. -/
  world : World F n
  /-- The cameras, indexed by the views. -/
  camera : ι → Camera F
  valid : ∀ j, Valid (camera j) world

variable (F n ι) in
/-- Ordered image data for all views, the points of `(Hⁿ)ᵐ`. -/
abbrev OrderedData := ι → Fin n → ImageLine F

/-- Independent permutations of the line positions in each view, the action of `(Sₙ)ᵐ`. -/
def relabel (τ : ι → LinePerm n) (h : OrderedData F n ι) : OrderedData F n ι :=
  fun j i => h j (τ j i)

namespace Scene

/-- The ordered observation map. -/
noncomputable def ordered (s : Scene F n ι) : OrderedData F n ι := fun j => (s.valid j).ordered

/-- The unordered image in each view. The views keep their indices. -/
noncomputable def observation (s : Scene F n ι) (j : ι) : Finset (ImageLine F) :=
  (s.valid j).observation

/-- The same world with a selection of its lines. -/
def select (s : Scene F n ι) (e : Fin k ↪ Fin n) : Scene F k ι :=
  ⟨s.world ∘ e, s.camera, fun j => (s.valid j).select e⟩

/-- One renaming of the lines, common to all views. -/
def rename (s : Scene F n ι) (σ : LinePerm n) : Scene F n ι := s.select σ.toEmbedding

/-- The same world with other views taken from the given ones. -/
def restrict (s : Scene F n ι) (f : κ → ι) : Scene F n κ :=
  ⟨s.world, s.camera ∘ f, fun j => s.valid (f j)⟩

/-- The projective group acts by `(L, C) ↦ (G L, C G⁻¹)`, with one `G` for all views. -/
noncomputable instance : MulAction PGL(4, F) (Scene F n ι) where
  smul g s := ⟨g • s.world, g • s.camera, fun j => (s.valid j).smul g⟩
  one_smul s := Scene.ext (one_smul _ s.world) (one_smul _ s.camera)
  mul_smul g h s := Scene.ext (mul_smul g h s.world) (mul_smul g h s.camera)

@[simp] theorem smul_world (g : PGL(4, F)) (s : Scene F n ι) : (g • s).world = g • s.world := rfl

@[simp] theorem smul_camera (g : PGL(4, F)) (s : Scene F n ι) : (g • s).camera = g • s.camera := rfl

@[simp] theorem rename_world (s : Scene F n ι) (σ : LinePerm n) :
    (s.rename σ).world = s.world ∘ σ := rfl

@[simp] theorem rename_camera (s : Scene F n ι) (σ : LinePerm n) :
    (s.rename σ).camera = s.camera := rfl

theorem smul_rename (g : PGL(4, F)) (s : Scene F n ι) (σ : LinePerm n) :
    (g • s).rename σ = g • s.rename σ := rfl

theorem rename_rename (s : Scene F n ι) (σ τ : LinePerm n) :
    (s.rename σ).rename τ = s.rename (σ * τ) := rfl

theorem rename_one (s : Scene F n ι) : s.rename 1 = s := rfl

theorem restrict_ordered (s : Scene F n ι) (f : κ → ι) :
    (s.restrict f).ordered = s.ordered ∘ f := rfl

theorem restrict_observation (s : Scene F n ι) (f : κ → ι) :
    (s.restrict f).observation = s.observation ∘ f := rfl

theorem select_ordered (s : Scene F n ι) (e : Fin k ↪ Fin n) (j : ι) :
    (s.select e).ordered j = s.ordered j ∘ e := rfl

/-- The ordered images are invariant under the projective group. -/
theorem ordered_smul (g : PGL(4, F)) (s : Scene F n ι) : (g • s).ordered = s.ordered :=
  funext fun j => (s.valid j).ordered_smul g

/-- A common renaming moves the ordered images by the diagonal of `(Sₙ)ᵐ`. -/
theorem ordered_rename (s : Scene F n ι) (σ : LinePerm n) :
    (s.rename σ).ordered = relabel (fun _ => σ) s.ordered := rfl

/-- The unordered images are invariant under the projective group. -/
theorem observation_smul (g : PGL(4, F)) (s : Scene F n ι) : (g • s).observation = s.observation :=
  funext fun j => (s.valid j).observation_smul g

/-- The unordered images are invariant under a common renaming. -/
theorem observation_rename (s : Scene F n ι) (σ : LinePerm n) :
    (s.rename σ).observation = s.observation :=
  funext fun j => (s.valid j).observation_rename σ

theorem card_observation (s : Scene F n ι) (j : ι) : (s.observation j).card = n :=
  (s.valid j).card_observation

/-- Two scenes have the same unordered images in every view exactly when independent permutations
of the views match their ordered images, and these permutations are then unique. -/
theorem observation_eq_iff (s s' : Scene F n ι) :
    s'.observation = s.observation ↔
      ∃! τ : ι → LinePerm n, s'.ordered = relabel τ s.ordered := by
  constructor
  · intro h
    choose τ hτ hu using fun j =>
      ((s.valid j).observation_eq_iff (s'.valid j)).1 (congrFun h j)
    refine ⟨τ, funext fun j => funext fun i => hτ j i, fun ρ hρ => funext fun j => ?_⟩
    exact hu j (ρ j) fun i => congrFun (congrFun hρ j) i
  · rintro ⟨τ, hτ, -⟩
    funext j
    refine ((s.valid j).observation_eq_iff (s'.valid j)).2 ⟨τ j, fun i => ?_, fun ρ hρ => ?_⟩
    · exact congrFun (congrFun hτ j) i
    · ext i
      exact congrArg Fin.val ((s.valid j).ordered_injective
        ((hρ i).symm.trans (congrFun (congrFun hτ j) i)))

end Scene

/-! ### Quotients of scenes, worlds and camera families -/

/-- Equality of worlds up to a projective change and a renaming of the lines. -/
def worldSetoid (F : Type*) [Field F] (n : ℕ) : Setoid (World F n) where
  r w w' := ∃ (g : PGL(4, F)) (σ : LinePerm n), w' = g • (w ∘ σ)
  iseqv :=
    { refl w := ⟨1, 1, (one_smul _ w).symm⟩
      symm := by
        rintro w _ ⟨g, σ, rfl⟩
        refine ⟨g⁻¹, σ⁻¹, funext fun i => ?_⟩
        change w i = g⁻¹ • g • w (σ (σ⁻¹ i))
        rw [inv_smul_smul, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]
      trans := by
        rintro w _ _ ⟨g, σ, rfl⟩ ⟨h, τ, rfl⟩
        exact ⟨h * g, σ * τ, funext fun i => (mul_smul h g _).symm⟩ }

/-- Equality of scenes up to a projective change and one renaming of the lines, both common to all
views. The views keep their indices. -/
def sceneSetoid (F : Type*) [Field F] (n : ℕ) (ι : Type*) : Setoid (Scene F n ι) where
  r s s' := ∃ (g : PGL(4, F)) (σ : LinePerm n), s' = g • s.rename σ
  iseqv :=
    { refl s := ⟨1, 1, (one_smul _ s).symm⟩
      symm := by
        rintro s _ ⟨g, σ, rfl⟩
        refine ⟨g⁻¹, σ⁻¹, ?_⟩
        rw [Scene.smul_rename, inv_smul_smul, Scene.rename_rename, mul_inv_cancel,
          Scene.rename_one]
      trans := by
        rintro s _ _ ⟨g, σ, rfl⟩ ⟨h, τ, rfl⟩
        exact ⟨h * g, σ * τ, by rw [Scene.smul_rename, mul_smul, Scene.rename_rename]⟩ }

/-- Ordered scenes modulo the projective group. -/
abbrev OrderedSceneClass (F : Type*) [Field F] (n : ℕ) (ι : Type*) :=
  MulAction.orbitRel.Quotient PGL(4, F) (Scene F n ι)

/-- Ordered worlds modulo the projective group. -/
abbrev OrderedWorldClass (F : Type*) [Field F] (n : ℕ) :=
  MulAction.orbitRel.Quotient PGL(4, F) (World F n)

/-- Scenes modulo the projective group and a common renaming. -/
def SceneClass (F : Type*) [Field F] (n : ℕ) (ι : Type*) := Quotient (sceneSetoid F n ι)

/-- Worlds modulo the projective group and renaming, without cameras. -/
def WorldClass (F : Type*) [Field F] (n : ℕ) := Quotient (worldSetoid F n)

/-- Camera families modulo a projective change common to all views. -/
abbrev CameraClass (F : Type*) [Field F] (ι : Type*) :=
  MulAction.orbitRel.Quotient PGL(4, F) (ι → Camera F)

/-- The class of a world. -/
def World.toClass (w : World F n) : WorldClass F n := Quotient.mk (worldSetoid F n) w

/-- The class of a scene. -/
def Scene.toClass (s : Scene F n ι) : SceneClass F n ι := Quotient.mk (sceneSetoid F n ι) s

theorem World.toClass_eq_iff {w w' : World F n} :
    World.toClass w = World.toClass w' ↔ ∃ (g : PGL(4, F)) (σ : LinePerm n), w' = g • (w ∘ σ) :=
  Quotient.eq

theorem Scene.toClass_eq_iff {s s' : Scene F n ι} :
    s.toClass = s'.toClass ↔ ∃ (g : PGL(4, F)) (σ : LinePerm n), s' = g • s.rename σ :=
  Quotient.eq

namespace SceneClass

/-- The world of a reconstruction. -/
def world : SceneClass F n ι → WorldClass F n :=
  Quotient.lift (fun s => World.toClass s.world) (by
    rintro s _ ⟨g, σ, rfl⟩
    exact World.toClass_eq_iff.2 ⟨g, σ, rfl⟩)

/-- The cameras of a reconstruction. -/
noncomputable def cameras : SceneClass F n ι → CameraClass F ι :=
  Quotient.lift (fun s => Quotient.mk _ s.camera) (by
    rintro s _ ⟨g, σ, rfl⟩
    exact Quotient.sound ⟨g⁻¹, inv_smul_smul g s.camera⟩)

/-- The indexed unordered images of a reconstruction. -/
noncomputable def observation : SceneClass F n ι → ι → Finset (ImageLine F) :=
  Quotient.lift Scene.observation (by
    rintro s _ ⟨g, σ, rfl⟩
    rw [Scene.observation_smul, Scene.observation_rename])

@[simp] theorem world_toClass (s : Scene F n ι) : world s.toClass = World.toClass s.world := rfl

@[simp] theorem cameras_toClass (s : Scene F n ι) :
    cameras s.toClass = Quotient.mk _ s.camera := rfl

@[simp] theorem observation_toClass (s : Scene F n ι) :
    observation s.toClass = s.observation := rfl

end SceneClass

namespace OrderedSceneClass

/-- The ordered images descend to ordered classes. -/
noncomputable def ordered : OrderedSceneClass F n ι → OrderedData F n ι :=
  Quotient.lift Scene.ordered (by
    rintro _ s ⟨g, rfl⟩
    exact Scene.ordered_smul g s)

/-- Forgetting the order of the lines. -/
noncomputable def toClass : OrderedSceneClass F n ι → SceneClass F n ι :=
  Quotient.lift Scene.toClass (by
    rintro _ s ⟨g, rfl⟩
    exact (Scene.toClass_eq_iff.2 ⟨g, 1, rfl⟩).symm)

end OrderedSceneClass

/-! ### One view explained by a world -/

/-- A set of image lines is a complete valid image of the world. Sets that are not valid images,
for example of the wrong size, are explained by no world. -/
def WorldClass.Explains (W : WorldClass F n) (O : Finset (ImageLine F)) : Prop :=
  ∃ (w : World F n) (c : Camera F) (h : Valid c w), World.toClass w = W ∧ h.observation = O

/-- Whether a world explains an image can be tested on any representative. -/
theorem explains_toClass_iff (w : World F n) (O : Finset (ImageLine F)) :
    (World.toClass w).Explains O ↔ ∃ (c : Camera F) (h : Valid c w), h.observation = O := by
  constructor
  · rintro ⟨w', c, h, hw, rfl⟩
    obtain ⟨g, σ, rfl⟩ := World.toClass_eq_iff.1 hw
    exact ⟨g • c, (h.select σ.toEmbedding).smul g,
      (Valid.observation_smul _ g).trans (h.observation_rename σ)⟩
  · rintro ⟨c, h, hO⟩
    exact ⟨w, c, h, rfl, hO⟩

theorem WorldClass.Explains.card_eq {W : WorldClass F n} {O : Finset (ImageLine F)}
    (h : W.Explains O) : O.card = n := by
  obtain ⟨w, c, h, -, rfl⟩ := h
  exact h.card_observation

/-- A world explains every image of a sequence exactly when it is the world of a scene with these
images. The cameras of the views are chosen independently. -/
theorem forall_explains_iff (W : WorldClass F n) (O : ι → Finset (ImageLine F)) :
    (∀ j, W.Explains (O j)) ↔ ∃ S : SceneClass F n ι, S.world = W ∧ S.observation = O := by
  constructor
  · intro h
    induction W using Quotient.ind with
    | _ w =>
    choose c hc hO using fun j => (explains_toClass_iff w (O j)).1 (h j)
    exact ⟨Scene.toClass ⟨w, c, hc⟩, rfl, funext hO⟩
  · rintro ⟨S, rfl, rfl⟩ j
    induction S using Quotient.ind with
    | _ s => exact ⟨s.world, s.camera j, s.valid j, rfl, rfl⟩

/-! ### Views are not exchanged -/

/-- Rearranging the views changes the class of a scene as soon as it changes the images. -/
theorem toClass_restrict_ne (s : Scene F n ι) (f : ι → ι)
    (h : s.observation ∘ f ≠ s.observation) : (s.restrict f).toClass ≠ s.toClass := fun he =>
  h (congrArg SceneClass.observation he)

section Example

/-- The matrix forgetting the last world coordinate. -/
def lastMatrix (F : Type*) [Field F] : Matrix (Fin 3) (Fin 4) F :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- The matrix forgetting the third world coordinate. -/
def thirdMatrix (F : Type*) [Field F] : Matrix (Fin 3) (Fin 4) F :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]

theorem rank_lastMatrix : (lastMatrix F).rank = 3 := by
  refine (Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y => ⟨![y 0, y 1, y 2, 0], ?_⟩).trans
    (Fintype.card_fin 3)
  ext i; fin_cases i <;> simp [lastMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem rank_thirdMatrix : (thirdMatrix F).rank = 3 := by
  refine (Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y => ⟨![y 0, y 1, 0, y 2], ?_⟩).trans
    (Fintype.card_fin 3)
  ext i; fin_cases i <;> simp [thirdMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The line spanned by `(1, 0, a, a)` and `(0, 1, 0, 1)`. -/
def exampleLine (a : F) : Line F :=
  Line.ofBasis ![1, 0, a, a] ![0, 1, 0, 1] (by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩)

theorem imageVec_lastMatrix (a : F) :
    imageVec (lastMatrix F) ![1, 0, a, a] ![0, 1, 0, 1] = ![-a, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [imageVec, lastMatrix, cross_apply]

theorem imageVec_thirdMatrix (a : F) :
    imageVec (thirdMatrix F) ![1, 0, a, a] ![0, 1, 0, 1] = ![-a, -1, 1] := by
  ext i
  fin_cases i <;>
    simp [imageVec, thirdMatrix, cross_apply]

/-- Valid scenes exist for every number of lines, and for some of them exchanging the two views is
not an equivalence. -/
theorem exists_viewSwap_ne (F : Type*) [Field F] [CharZero F] (n : ℕ) (hn : 0 < n) :
    ∃ s : Scene F n (Fin 2), (s.restrict (Equiv.swap 0 1)).toClass ≠ s.toClass := by
  let w : World F n := fun i => exampleLine (i.val : F)
  have hb (a : F) : (exampleLine a).IsBasis ![1, 0, a, a] ![0, 1, 0, 1] := rfl
  have key (C : Matrix (Fin 3) (Fin 4) F) (hC : C.rank = 3) (y : F)
      (hv : ∀ a, imageVec C ![1, 0, a, a] ![0, 1, 0, 1] = ![-a, y, 1]) :
      ∃ h : Valid (Camera.mk' C hC) w, ∀ i, ∃ h0, h.ordered i =
        Projectivization.mk F ![-(i.val : F), y, 1] h0 := by
    have hvis (i : Fin n) : Visible (Camera.mk' C hC) (w i) :=
      (visible_mk'_iff hC (hb _)).2 (by rw [hv]; intro h; simpa using congrFun h 2)
    have himg (i : Fin n) : ∃ h0, imageLine _ (w i) (hvis i) =
        Projectivization.mk F ![-(i.val : F), y, 1] h0 := by
      refine ⟨fun h => by simpa using congrFun h 2, ?_⟩
      rw [imageLine_mk hC (hb _)]
      simp only [hv]
    refine ⟨⟨hvis, fun i j hij => ?_⟩, himg⟩
    obtain ⟨h1, e1⟩ := himg i
    obtain ⟨h2, e2⟩ := himg j
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 (e1.symm.trans (hij.trans e2))
    have t1 : t = 1 := by simpa using congrFun ht 2
    have := congrFun ht 0
    simp only [t1, one_smul, Matrix.cons_val_zero, neg_inj, Nat.cast_inj] at this
    exact Fin.ext this.symm
  obtain ⟨v0, h0⟩ := key _ rank_lastMatrix 0 imageVec_lastMatrix
  obtain ⟨v1, h1⟩ := key _ rank_thirdMatrix (-1) imageVec_thirdMatrix
  let s : Scene F n (Fin 2) := ⟨w, ![Camera.mk' _ rank_lastMatrix, Camera.mk' _ rank_thirdMatrix],
    Fin.forall_fin_two.2 ⟨v0, v1⟩⟩
  refine ⟨s, toClass_restrict_ne s _ fun he => ?_⟩
  have he0 : v1.observation = v0.observation := congrFun he 0
  have hm := (v0.mem_observation (v1.ordered ⟨0, hn⟩)).1
    (he0 ▸ (v1.mem_observation _).2 ⟨⟨0, hn⟩, rfl⟩)
  obtain ⟨i, hi⟩ := hm
  obtain ⟨p, ep⟩ := h0 i
  obtain ⟨q, eq⟩ := h1 ⟨0, hn⟩
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 (ep.symm.trans (hi.trans eq))
  have t1 : t = 1 := by simpa using congrFun ht 2
  simpa [t1] using congrFun ht 1

end Example

end Unlabeled
