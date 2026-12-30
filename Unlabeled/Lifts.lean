module

public import Unlabeled.Two
public import Unlabeled.ImageDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Control of all valid ordered lifts (Lemma 4)

Proves Lemma 4 (`lem:generic`) of the paper and the general bad-image dimension bound without
dominance assumptions.

* **Chart-independent Zariski dimension on an atlas**: `Atlas.zdim` measures the Zariski dimension
  of an irreducible set via any affine chart that meets it (`Atlas.zdim_preimage_chart_eq`,
  `Atlas.zdim_eq_chart_zdim`).
* **`PGL(4, F)` action on `Source`**: extends the projective action from `Scene` to all of
  `Source F n ι`, proves continuity (`continuous_smul_source`), and shows that closures of
  `PGL(4, F)`-invariant sets remain invariant (`IsPGLInvariant.closure`).
* **Multi-view slice across all pivots**: fixing two distinct views `j₀ ≠ j₁`, `SlicePivot` and
  `SliceVar` (of cardinality `4n + 11m - 15`) combine the 18-pivot 7-variable two-view slice of
  `Unlabeled.Two` with all line charts and all remaining camera charts (retaining all valid worlds,
  including coplanar back-projection strata). Every distinct-center scene moves into some slice
  (`exists_sliceSource_of_distinct_centers`).
* **Slice saturation**: in the ambient source chart of each slice pivot `p`, a nonempty Zariski
  open set lies in the `PGL(4, F)`-orbit of `sliceSource p` (`exists_open_saturation_slice`). Hence
  any `PGL(4, F)`-invariant proper closed subset of `Source` intersects every slice in a proper
  closed subset of dimension at most `4n + 11m - 16` (`zdim_preimage_sliceSource_lt`).
* **Bad-image dimension bound (no dominance)**: for any `PGL(4, F)`-invariant subset `E ⊆ Source`
  with proper closure, the image of all distinct-center scenes in `E` has Zariski dimension at most
  `4n + 11m - 16` in every chart of `imageAtlas` (`zdim_distinctCenterImage_le`), without assuming
  dominance or `dim V = 4n + 11m - 15`. Over any irreducible target variety `V` of dimension at
  least `4n + 11m - 15`, this bad image is avoided on a dense open (`genericOn_compl_distinctCenterImage`).
* **Finiteness of projective classes and Lemma 4**: when `n ≥ 5`, `m ≥ 2`, and
  `dim V_{n,m} ≥ 4n + 11m - 15` (equivalently `= 4n + 11m - 15`), `Zariski.genericIn_forall_finite_fiber`
  on the finite slice cover shows that over a general point of `V_{n,m}` there are finitely many
  `PGL(4, F)`-classes of valid ordered lifts (`genericOn_finite_orderedSceneClassLifts`), and every
  valid lift satisfies any prescribed finite list of `PGL(4, F)`-invariant generic conditions
  (`genericOn_lifts_control`, `genericOn_lifts_control_scene`, `genericOn_lifts_control_fin`,
  `genericOn_lifts_control_dominant`).

Everything works over any infinite field `F` (covering both `ℂ` and `ℝ`).
-/

@[expose] public noncomputable section

open Module MvPolynomial Topology
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Unlabeled

variable {F : Type*} [Field F]

/-! ### Chart-independent Zariski dimension on an atlas -/

section AtlasDim

variable {X A σ : Type*} [Finite σ]

/-- The Zariski dimension of a subset of a variety covered by an affine atlas, defined as the
supremum of the affine coordinate-ring transcendence degrees over all charts meeting the set.
For irreducible sets this equals the dimension in any single chart meeting the set
(`Atlas.zdim_eq_chart_zdim`). -/
def Atlas.zdim (𝒜 : Atlas F X A σ) (V : Set X) : ℕ :=
  sSup {d : ℕ | ∃ a : A, (𝒜.chart a ⁻¹' V).Nonempty ∧ d = Zariski.zdim (𝒜.chart a ⁻¹' V)}

/-- On an irreducible set `V`, any two affine charts of `𝒜` that meet `V` compute the same
Zariski dimension. -/
theorem Atlas.zdim_preimage_chart_eq (𝒜 : Atlas F X A σ) {V : Set X}
    (hV : @IsIrreducible X 𝒜.topology V) {a b : A}
    (ha : (𝒜.chart a ⁻¹' V).Nonempty) (hb : (𝒜.chart b ⁻¹' V).Nonempty) :
    Zariski.zdim (𝒜.chart a ⁻¹' V) = Zariski.zdim (𝒜.chart b ⁻¹' V) := by
  let := 𝒜.topology
  obtain ⟨den, num, hdom, hchart⟩ := 𝒜.overlap a b
  obtain ⟨den', num', hdom', hchart'⟩ := 𝒜.overlap b a
  let Va : Set (σ → F) := 𝒜.chart a ⁻¹' V
  let Vb : Set (σ → F) := 𝒜.chart b ⁻¹' V
  have hVa_irred : Zariski.IsIrred Va := 𝒜.isIrred_preimage_chart a hV ha
  have hVb_irred : Zariski.IsIrred Vb := 𝒜.isIrred_preimage_chart b hV hb
  let Oa : Set (σ → F) := {x | eval x den ≠ 0}
  let Ob : Set (σ → F) := {x | eval x den' ≠ 0}
  have hmeet : (V ∩ (Set.range (𝒜.chart a) ∩ Set.range (𝒜.chart b))).Nonempty := by
    simpa [Set.inter_assoc] using hV.isPreirreducible (Set.range (𝒜.chart a))
      (Set.range (𝒜.chart b)) (𝒜.isOpen_range_chart a) (𝒜.isOpen_range_chart b)
      ⟨𝒜.chart a ha.some, ha.some_mem, ha.some, rfl⟩
      ⟨𝒜.chart b hb.some, hb.some_mem, hb.some, rfl⟩
  obtain ⟨_, hpV, ⟨x₀, rfl⟩, hy₀⟩ := hmeet
  have hx₀_den : eval x₀ den ≠ 0 := (hdom x₀).1 hy₀
  have hOa_gen : Zariski.GenericIn Oa Va :=
    ⟨den, Zariski.notMem_vanishingIdeal.2 ⟨x₀, hpV, hx₀_den⟩, fun _ _ h => h⟩
  obtain ⟨y₀, hy₀_eq⟩ := hy₀
  have hy₀_V : y₀ ∈ Vb := by
    change 𝒜.chart b y₀ ∈ V; rw [hy₀_eq]; exact hpV
  have hy₀_den' : eval y₀ den' ≠ 0 := (hdom' y₀).1 ⟨x₀, hy₀_eq.symm⟩
  have hOb_gen : Zariski.GenericIn Ob Vb :=
    ⟨den', Zariski.notMem_vanishingIdeal.2 ⟨y₀, hy₀_V, hy₀_den'⟩, fun _ _ h => h⟩
  have hden_Oa : ∀ x ∈ Oa ∩ Va, ∀ i : σ, eval x ((fun _ : σ => den) i) ≠ 0 :=
    fun x hx _ => hx.1
  have himg_eq : Zariski.ratMap num (fun _ => den) '' (Oa ∩ Va) = Ob ∩ Vb := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxden, hxV⟩, rfl⟩
      have heq : 𝒜.chart b (Zariski.ratMap num (fun _ => den) x) = 𝒜.chart a x := hchart x hxden
      refine ⟨(hdom' _).1 ⟨x, heq.symm⟩, ?_⟩
      change 𝒜.chart b _ ∈ V; rw [heq]; exact hxV
    · rintro ⟨hyden', hyV⟩
      have heq' : 𝒜.chart a (Zariski.ratMap num' (fun _ => den') y) = 𝒜.chart b y :=
        hchart' y hyden'
      have hxden : eval (Zariski.ratMap num' (fun _ => den') y) den ≠ 0 :=
        (hdom _).1 ⟨y, heq'.symm⟩
      refine ⟨Zariski.ratMap num' (fun _ => den') y, ⟨hxden, ?_⟩, ?_⟩
      · change 𝒜.chart a _ ∈ V; rw [heq']; exact hyV
      · exact 𝒜.injective b ((hchart _ hxden).trans heq')
  have hden'_img : ∀ y ∈ Zariski.ratMap num (fun _ => den) '' (Oa ∩ Va),
      ∀ i : σ, eval y ((fun _ : σ => den') i) ≠ 0 := by
    rw [himg_eq]; exact fun y hy _ => hy.1
  have hleft : ∀ x ∈ Oa ∩ Va,
      Zariski.ratMap num' (fun _ => den') (Zariski.ratMap num (fun _ => den) x) = x := by
    intro x hx
    have hy_mem : Zariski.ratMap num (fun _ => den) x ∈ Ob ∩ Vb := by
      rw [← himg_eq]; exact ⟨x, hx, rfl⟩
    exact 𝒜.injective a ((hchart' _ hy_mem.1).trans (hchart x hx.1))
  have hdim_eq := Zariski.zdim_image_eq_of_leftInverse hden_Oa hden'_img hleft
  rw [himg_eq, hOa_gen.zdim_inter hVa_irred, hOb_gen.zdim_inter hVb_irred] at hdim_eq
  exact hdim_eq.symm

/-- For an irreducible set `V`, `𝒜.zdim V` equals the Zariski dimension in any chart meeting `V`. -/
theorem Atlas.zdim_eq_chart_zdim (𝒜 : Atlas F X A σ) {V : Set X}
    (hV : @IsIrreducible X 𝒜.topology V) {a : A} (ha : (𝒜.chart a ⁻¹' V).Nonempty) :
    𝒜.zdim V = Zariski.zdim (𝒜.chart a ⁻¹' V) := by
  have hset : {d : ℕ | ∃ b : A, (𝒜.chart b ⁻¹' V).Nonempty ∧ d = Zariski.zdim (𝒜.chart b ⁻¹' V)} =
      {Zariski.zdim (𝒜.chart a ⁻¹' V)} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact 𝒜.zdim_preimage_chart_eq hV hb ha
    · rintro rfl
      exact ⟨a, ha, rfl⟩
  rw [Atlas.zdim, hset, csSup_singleton]

omit [Finite σ] in
theorem Atlas.exists_chart_nonempty (𝒜 : Atlas F X A σ) {V : Set X} (hV : V.Nonempty) :
    ∃ a : A, (𝒜.chart a ⁻¹' V).Nonempty := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨a, x, rfl⟩ := 𝒜.cover p
  exact ⟨a, x, hp⟩

/-- When `orderedVariety F n ι = Set.univ` (the dominant case), its `Atlas.zdim` is `2nm`. -/
theorem orderedVariety_zdim_eq_of_eq_univ [Infinite F] {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hdom : orderedVariety F n ι = Set.univ) :
    (imageAtlas F n ι).zdim (orderedVariety F n ι) = 2 * n * Fintype.card ι := by
  let q : ι → Fin n → Fin 3 := fun _ _ => 0
  have hne : ((imageAtlas F n ι).chart q ⁻¹' orderedVariety F n ι).Nonempty := by
    rw [hdom]; exact ⟨fun _ => 0, trivial⟩
  rw [(imageAtlas F n ι).zdim_eq_chart_zdim isIrreducible_orderedVariety hne, hdom,
    Set.preimage_univ, Zariski.zdim_univ, Nat.card_eq_fintype_card]
  simp only [ImageVar, Fintype.card_prod, Fintype.card_fin]
  ring

end AtlasDim

/-! ### `PGL(4, F)` action on `Source` and invariance -/

section SourceAction

/-- Right multiplication by `G⁻¹` as a linear equivalence on `3 × 4` matrices. -/
def mulRightEquiv (G : GL (Fin 4) F) :
    Matrix (Fin 3) (Fin 4) F ≃ₗ[F] Matrix (Fin 3) (Fin 4) F where
  toFun C := C * (G⁻¹).val
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _
  invFun C := C * G.val
  left_inv C := by simp [Matrix.mul_assoc]
  right_inv C := by simp [Matrix.mul_assoc]

instance instMulActionGLMatProj : MulAction (GL (Fin 4) F) (ℙ F (Matrix (Fin 3) (Fin 4) F)) where
  smul G P := Projectivization.map (mulRightEquiv G).toLinearMap (mulRightEquiv G).injective P
  one_smul P := by
    induction P using Projectivization.ind with
    | h C hC =>
      change Projectivization.map _ _ _ = _
      rw [Projectivization.map_mk]
      congr 1; simp [mulRightEquiv]
  mul_smul G₁ G₂ P := by
    induction P using Projectivization.ind with
    | h C hC =>
      change Projectivization.map _ _ _ = Projectivization.map _ _ (Projectivization.map _ _ _)
      rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
      congr 1; simp [mulRightEquiv, Matrix.mul_assoc]

theorem gl_smul_matProj_mk (G : GL (Fin 4) F) {C : Matrix (Fin 3) (Fin 4) F} (hC : C ≠ 0) :
    G • Projectivization.mk F C hC =
      Projectivization.mk F (C * (G⁻¹).val) (fun h => hC (by
        have := congrArg (· * G.val) h
        simpa [Matrix.mul_assoc] using this)) :=
  Projectivization.map_mk _ _ _ _

theorem scalar_smul_matProj (a : Fˣ) (P : ℙ F (Matrix (Fin 3) (Fin 4) F)) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) a • P = P := by
  induction P using Projectivization.ind with
  | h C hC =>
    rw [gl_smul_matProj_mk]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨a⁻¹, ?_⟩
    have hinv : ((Matrix.GeneralLinearGroup.scalar (Fin 4) a)⁻¹).val =
        Matrix.diagonal fun _ : Fin 4 => (↑a⁻¹ : F) := by
      have h : (Matrix.GeneralLinearGroup.scalar (Fin 4) a)⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 4) a⁻¹ := (map_inv _ _).symm
      rw [h, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    rw [hinv]
    ext r c
    simp [Units.smul_def, Matrix.mul_diagonal, mul_comm]

instance instMulActionPGLMatProj : MulAction PGL(4, F) (ℙ F (Matrix (Fin 3) (Fin 4) F)) :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul_matProj

theorem mk_smul_matProj (G : GL (Fin 4) F) (P : ℙ F (Matrix (Fin 3) (Fin 4) F)) :
    Matrix.ProjGenLinGroup.mk G • P = G • P := rfl

theorem Camera.point_smul (g : PGL(4, F)) (c : Camera F) :
    (g • c).point = g • c.point := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    induction c using Camera.ind with
    | h C hC =>
      rw [mk_smul_camera, Camera.smul_mk', mk_smul_matProj]
      exact (gl_smul_matProj_mk G (Camera.ne_zero_of_rank hC)).symm

theorem Scene.toSource_smul {n : ℕ} {ι : Type*} (g : PGL(4, F)) (s : Scene F n ι) :
    (g • s).toSource = g • s.toSource :=
  Prod.ext rfl (funext fun j => Camera.point_smul g (s.camera j))

theorem continuous_smul_line (g : PGL(4, F)) :
    @Continuous (Line F) (Line F) (lineAtlas F).topology (lineAtlas F).topology (g • ·) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    let := (lineAtlas F).topology
    rw [continuous_def]
    intro U hU
    refine (lineAtlas F).isOpen_iff.2 fun p_w => ?_
    let U_poly : Fin 4 → MvPolynomial (Fin 2 × Fin 2) F :=
      G.val.map C *ᵥ lineU p_w X
    let V_poly : Fin 4 → MvPolynomial (Fin 2 × Fin 2) F :=
      G.val.map C *ᵥ lineV p_w X
    have hU_eval (a : Fin 2 × Fin 2 → F) : eval a ∘ U_poly = G.val *ᵥ lineU p_w a := by
      funext r
      simp only [Function.comp_apply, U_poly, Matrix.mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Function.comp_apply (f := eval a), map_lineU, eval_comp_X]
    have hV_eval (a : Fin 2 × Fin 2 → F) : eval a ∘ V_poly = G.val *ᵥ lineV p_w a := by
      funext r
      simp only [Function.comp_apply, V_poly, Matrix.mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Function.comp_apply (f := eval a), map_lineV, eval_comp_X]
    have hli (a : (Set.univ : Set (Fin 2 × Fin 2 → F))) :
        LinearIndependent F ![eval a.1 ∘ U_poly, eval a.1 ∘ V_poly] := by
      rw [hU_eval, hV_eval]
      exact ((lineChart_isBasis p_w a.1).smul G).linearIndependent
    have hreg : (lineAtlas F).IsRegular
        (fun a : (Set.univ : Set (Fin 2 × Fin 2 → F)) =>
          Matrix.ProjGenLinGroup.mk G • lineChart p_w a.1) := by
      refine (lineAtlas_isRegular U_poly V_poly hli).congr fun a => ?_
      rw [mk_smul_line]
      exact Line.ext (by
        simp only [Line.ofBasis, hU_eval, hV_eval]
        exact (lineChart_isBasis p_w a.1).smul G)
    have hopen := hreg.isOpen_preimage (@isOpen_univ _ (zariski F _)) hU
    convert hopen using 1
    ext x; simp [lineAtlas]

theorem continuous_smul_matProj (g : PGL(4, F)) :
    @Continuous (ℙ F (Matrix (Fin 3) (Fin 4) F)) (ℙ F (Matrix (Fin 3) (Fin 4) F))
      (matAtlas F).topology (matAtlas F).topology (g • ·) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    let := (matAtlas F).topology
    rw [continuous_def]
    intro U hU
    refine (matAtlas F).isOpen_iff.2 fun r => ?_
    let M_poly : Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 11) F) :=
      matOf (homog (d := 11) r X) * (G⁻¹).val.map C
    let v_poly : Fin 12 → MvPolynomial (Fin 11) F := fun k =>
      let rc := (finProdFinEquiv (m := 3) (n := 4)).symm k
      M_poly rc.1 rc.2
    have hv_eval (y : Fin 11 → F) :
        matEquiv F (eval y ∘ v_poly) = matOf (homog (d := 11) r y) * (G⁻¹).val := by
      ext i j
      change eval y (v_poly (finProdFinEquiv (m := 3) (n := 4) (i, j))) =
        (matOf (homog (d := 11) r y) * (G⁻¹).val) i j
      simp only [v_poly, Equiv.symm_apply_apply, M_poly, Matrix.mul_apply, map_sum, map_mul,
        Matrix.map_apply, eval_C]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hh : eval y (homog (d := 11) r X (finProdFinEquiv (m := 3) (n := 4) (i, k))) =
          homog (d := 11) r y (finProdFinEquiv (m := 3) (n := 4) (i, k)) := by
        rw [← Function.comp_apply (f := eval y), map_homog, eval_comp_X]
      exact congrArg (· * (G⁻¹).val k j) hh
    have hne (y : (Set.univ : Set (Fin 11 → F))) : matEquiv F (eval y.1 ∘ v_poly) ≠ 0 := by
      rw [hv_eval]
      intro h0
      have h1 : matOf (homog (d := 11) r y.1) = 0 := by
        have := congrArg (· * G.val) h0
        simpa [Matrix.mul_assoc] using this
      let rc := (finProdFinEquiv (m := 3) (n := 4)).symm r
      have h2 : homog (d := 11) r y.1 (finProdFinEquiv (m := 3) (n := 4) rc) = 0 := by
        simpa [matOf] using congrFun (congrFun h1 rc.1) rc.2
      rw [Equiv.apply_symm_apply, homog_same] at h2
      exact one_ne_zero h2
    have hreg : (matAtlas F).IsRegular
        (fun y : (Set.univ : Set (Fin 11 → F)) =>
          Matrix.ProjGenLinGroup.mk G • (matAtlas F).chart r y.1) := by
      refine (projAtlas_isRegular (matEquiv F) v_poly hne).congr fun y => ?_
      rw [mk_smul_matProj]
      change Projectivization.mk F (matEquiv F (eval y.1 ∘ v_poly)) (hne y) =
        G • Projectivization.mk F (matEquiv F (homog (d := 11) r y.1)) _
      rw [gl_smul_matProj_mk]
      congr 1; exact hv_eval y.1
    have hopen := hreg.isOpen_preimage (@isOpen_univ _ (zariski F _)) hU
    convert hopen using 1
    ext x; simp

theorem continuous_smul_source {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (g : PGL(4, F)) :
    @Continuous (Source F n ι) (Source F n ι)
      (sourceAtlas F n ι).topology (sourceAtlas F n ι).topology (g • ·) := by
  let := (sourceAtlas F n ι).topology
  rw [continuous_def]
  intro U hU
  refine (sourceAtlas F n ι).isOpen_iff.2 fun c => ?_
  let := zariski F (SourceVar n ι)
  -- Express `g • chart c x` via coordinatewise regularity on `lineAtlas` and `matAtlas`.
  have h1 (i : Fin n) : (lineAtlas F).IsRegular
      (fun x : (Set.univ : Set (SourceVar n ι → F)) =>
        g • lineChart (c.1 i) (fun k => x.1 (.inl (i, k)))) := by
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk G =>
      let U_poly : Fin 4 → MvPolynomial (SourceVar n ι) F :=
        G.val.map C *ᵥ lineU (c.1 i) (fun k => X (.inl (i, k)))
      let V_poly : Fin 4 → MvPolynomial (SourceVar n ι) F :=
        G.val.map C *ᵥ lineV (c.1 i) (fun k => X (.inl (i, k)))
      have hU_eval (x : SourceVar n ι → F) :
          eval x ∘ U_poly = G.val *ᵥ lineU (c.1 i) (fun k => x (.inl (i, k))) := by
        funext r
        simp only [Function.comp_apply, U_poly, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Matrix.map_apply, eval_C]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hl : eval x (lineU (c.1 i) (fun k => X (.inl (i, k))) j) =
            lineU (c.1 i) (fun k => x (.inl (i, k))) j := by
          rw [← Function.comp_apply (f := eval x), map_lineU]
          exact congrFun (congrArg (lineU (c.1 i)) (funext fun k => eval_X _)) j
        rw [hl]
      have hV_eval (x : SourceVar n ι → F) :
          eval x ∘ V_poly = G.val *ᵥ lineV (c.1 i) (fun k => x (.inl (i, k))) := by
        funext r
        simp only [Function.comp_apply, V_poly, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Matrix.map_apply, eval_C]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hl : eval x (lineV (c.1 i) (fun k => X (.inl (i, k))) j) =
            lineV (c.1 i) (fun k => x (.inl (i, k))) j := by
          rw [← Function.comp_apply (f := eval x), map_lineV]
          exact congrFun (congrArg (lineV (c.1 i)) (funext fun k => eval_X _)) j
        rw [hl]
      have hli (x : (Set.univ : Set (SourceVar n ι → F))) :
          LinearIndependent F ![eval x.1 ∘ U_poly, eval x.1 ∘ V_poly] := by
        rw [hU_eval, hV_eval]
        exact ((lineChart_isBasis (c.1 i) _).smul G).linearIndependent
      refine (lineAtlas_isRegular U_poly V_poly hli).congr fun x => ?_
      rw [mk_smul_line]
      exact Line.ext (by
        simp only [Line.ofBasis, hU_eval, hV_eval]
        exact (lineChart_isBasis (c.1 i) _).smul G)
  have h2 (j : ι) : (matAtlas F).IsRegular
      (fun x : (Set.univ : Set (SourceVar n ι → F)) =>
        g • ((sourceAtlas F n ι).chart c x.1).2 j) := by
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk G =>
      let M_poly : Matrix (Fin 3) (Fin 4) (MvPolynomial (SourceVar n ι) F) :=
        chartMat c X j * (G⁻¹).val.map C
      let v_poly : Fin 12 → MvPolynomial (SourceVar n ι) F := fun k =>
        let rc := (finProdFinEquiv (m := 3) (n := 4)).symm k
        M_poly rc.1 rc.2
      have hv_eval (x : SourceVar n ι → F) :
          matEquiv F (eval x ∘ v_poly) = chartMat c x j * (G⁻¹).val := by
        ext r s
        change eval x (v_poly (finProdFinEquiv (m := 3) (n := 4) (r, s))) =
          (chartMat c x j * (G⁻¹).val) r s
        simp only [v_poly, Equiv.symm_apply_apply, M_poly, Matrix.mul_apply, map_sum, map_mul,
          Matrix.map_apply, eval_C]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm := congrFun (congrFun (map_chartMat (eval x) c X j) r) k
        rw [eval_comp_X] at hm
        exact congrArg (· * (G⁻¹).val k s) hm
      have hne (x : (Set.univ : Set (SourceVar n ι → F))) :
          matEquiv F (eval x.1 ∘ v_poly) ≠ 0 := by
        rw [hv_eval]
        intro h0
        apply chartMat_ne_zero c x.1 j
        have := congrArg (· * G.val) h0
        simpa [Matrix.mul_assoc] using this
      refine (projAtlas_isRegular (matEquiv F) v_poly hne).congr fun x => ?_
      rw [mk_smul_matProj, sourceAtlas_chart, gl_smul_matProj_mk]
      congr 1; exact hv_eval x.1
  have hreg : (sourceAtlas F n ι).IsRegular
      (fun x : (Set.univ : Set (SourceVar n ι → F)) => g • (sourceAtlas F n ι).chart c x.1) :=
    (Atlas.IsRegular.pi h1).prod (Atlas.IsRegular.pi h2)
  have hopen := hreg.isOpen_preimage (@isOpen_univ _ (zariski F _)) hU
  convert hopen using 1
  ext x; simp

/-- A subset of `Source F n ι` is `PGL(4, F)`-invariant. -/
def IsPGLInvariant {n : ℕ} {ι : Type*} (E : Set (Source F n ι)) : Prop :=
  ∀ (g : PGL(4, F)) (p : Source F n ι), p ∈ E → g • p ∈ E

/-- A predicate on valid scenes `Scene F n ι` is `PGL(4, F)`-invariant. -/
def IsSceneInvariant {n : ℕ} {ι : Type*} (P : Scene F n ι → Prop) : Prop :=
  ∀ (g : PGL(4, F)) (s : Scene F n ι), P s → P (g • s)

theorem IsPGLInvariant.preimage_smul {n : ℕ} {ι : Type*} {E : Set (Source F n ι)}
    (hE : IsPGLInvariant E) (g : PGL(4, F)) : (g • ·) ⁻¹' E = E := by
  ext p
  exact ⟨fun h => by simpa using hE g⁻¹ (g • p) h, fun h => hE g p h⟩

theorem IsPGLInvariant.closure {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Set (Source F n ι)} (hE : IsPGLInvariant E) :
    IsPGLInvariant (@_root_.closure _ (sourceAtlas F n ι).topology E) := by
  let := (sourceAtlas F n ι).topology
  intro g p hp
  have hcont : Continuous (g • · : Source F n ι → Source F n ι) := continuous_smul_source g
  have hsub : E ⊆ (g • ·) ⁻¹' _root_.closure E := fun q hq => subset_closure (hE g q hq)
  exact closure_minimal hsub (isClosed_closure.preimage hcont) hp

theorem IsPGLInvariant.compl {n : ℕ} {ι : Type*} {E : Set (Source F n ι)}
    (hE : IsPGLInvariant E) : IsPGLInvariant Eᶜ :=
  fun g p hp hgp => hp (by simpa using hE g⁻¹ (g • p) hgp)

theorem IsPGLInvariant.inter {n : ℕ} {ι : Type*} {E₁ E₂ : Set (Source F n ι)}
    (h₁ : IsPGLInvariant E₁) (h₂ : IsPGLInvariant E₂) : IsPGLInvariant (E₁ ∩ E₂) :=
  fun g p ⟨hp₁, hp₂⟩ => ⟨h₁ g p hp₁, h₂ g p hp₂⟩

theorem IsPGLInvariant.sdiff {n : ℕ} {ι : Type*} {E₁ E₂ : Set (Source F n ι)}
    (h₁ : IsPGLInvariant E₁) (h₂ : IsPGLInvariant E₂) : IsPGLInvariant (E₁ \ E₂) :=
  h₁.inter h₂.compl

theorem isPGLInvariant_validSet {n : ℕ} {ι : Type*} :
    IsPGLInvariant (validSet F n ι) := by
  rintro g _ ⟨s, rfl⟩
  exact ⟨g • s, Scene.toSource_smul g s⟩

theorem isPGLInvariant_image_toSource_iff {n : ℕ} {ι : Type*} {P : Scene F n ι → Prop} :
    IsPGLInvariant (Scene.toSource '' {s : Scene F n ι | P s}) ↔ IsSceneInvariant P := by
  constructor
  · intro h g s hs
    obtain ⟨s', hs', heq⟩ := h g s.toSource ⟨s, hs, rfl⟩
    rw [← Scene.toSource_smul] at heq
    exact Scene.toSource_injective heq ▸ hs'
  · rintro h g _ ⟨s, hs, rfl⟩
    exact ⟨g • s, h g s hs, Scene.toSource_smul g s⟩

end SourceAction

/-! ### The `4n + 11m - 15` multi-view slice across all pivots -/

section MultiSlice

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Views other than the two distinguished views `j₀, j₁`. -/
abbrev RestViews (ι : Type*) (j₀ j₁ : ι) := {j : ι // j ≠ j₀ ∧ j ≠ j₁}

/-- Pivots for the multi-view slice: a two-view slice pivot for `(j₀, j₁)`, a line chart pivot
for each of the `n` lines, and a `matAtlas` pivot for each remaining camera. -/
abbrev SlicePivot (n : ℕ) (ι : Type*) (j₀ j₁ : ι) :=
  TwoPivot × (Fin n → Equiv.Perm (Fin 4)) × (RestViews ι j₀ j₁ → Fin 12)

/-- Coordinates of a multi-view slice chart: `7 + 4n + 11(m - 2) = 4n + 11m - 15` variables. -/
abbrev SliceVar (n : ℕ) (ι : Type*) (j₀ j₁ : ι) :=
  TwoSliceVar ⊕ (Fin n × (Fin 2 × Fin 2)) ⊕ (RestViews ι j₀ j₁ × Fin 11)

theorem card_restViews {j₀ j₁ : ι} (hj : j₀ ≠ j₁) :
    Fintype.card (RestViews ι j₀ j₁) = Fintype.card ι - 2 := by
  classical
  have hcard_pair : ({j₀, j₁} : Finset ι).card = 2 := Finset.card_pair hj
  have heq : Fintype.card (RestViews ι j₀ j₁) = (Finset.univ \ ({j₀, j₁} : Finset ι)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext j; simp
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_pair]

theorem two_le_card_of_ne {j₀ j₁ : ι} (hj : j₀ ≠ j₁) : 2 ≤ Fintype.card ι := by
  have := Finset.card_le_univ ({j₀, j₁} : Finset ι)
  rwa [Finset.card_pair hj] at this

theorem card_sliceVar {j₀ j₁ : ι} (hj : j₀ ≠ j₁) :
    Fintype.card (SliceVar n ι j₀ j₁) = 4 * n + 11 * Fintype.card ι - 15 := by
  have h2 := two_le_card_of_ne hj
  simp only [SliceVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_restViews hj]
  omega

/-- The ambient `SourcePivot` containing the image of the slice for pivot `p`. -/
def sourcePivotOfSlice {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) : SourcePivot n ι :=
  (p.2.1, fun j =>
    if h0 : j = j₀ then finProdFinEquiv (m := 3) (n := 4) (0, 0)
    else if h1 : j = j₁ then finProdFinEquiv (m := 3) (n := 4) (p.1.1, 3)
    else p.2.2 ⟨j, h0, h1⟩)

section SliceEmbedCoord

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Affine-linear embedding of slice coordinates `SliceVar` into the ambient chart `SourceVar` of
`sourcePivotOfSlice p`. -/
def sliceEmbed {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (x : SliceVar n ι j₀ j₁ → R) :
    SourceVar n ι → R :=
  Sum.elim (fun ik => x (.inr (.inl ik))) fun jk =>
    let j := jk.1; let k := jk.2
    if h0 : j = j₀ then
      let rc := (finProdFinEquiv (m := 3) (n := 4)).symm
        ((finProdFinEquiv (m := 3) (n := 4) (0, 0)).succAbove k)
      sliceMat1 R rc.1 rc.2
    else if h1 : j = j₁ then
      let rc := (finProdFinEquiv (m := 3) (n := 4)).symm
        ((finProdFinEquiv (m := 3) (n := 4) (p.1.1, 3)).succAbove k)
      sliceMat2 p.1 (x ∘ Sum.inl) rc.1 rc.2
    else
      x (.inr (.inr (⟨j, h0, h1⟩, k)))

omit [Fintype ι] in
theorem map_sliceEmbed {j₀ j₁ : ι} (f : R →+* S) (p : SlicePivot n ι j₀ j₁)
    (x : SliceVar n ι j₀ j₁ → R) :
    f ∘ sliceEmbed p x = sliceEmbed p (f ∘ x) := by
  funext v
  rcases v with ik | ⟨j, k⟩
  · rfl
  · simp only [Function.comp_apply, sliceEmbed, Sum.elim_inr]
    split_ifs with h0 h1
    · simp [sliceMat1]
    · exact congrFun (congrFun (map_sliceMat2 f p.1 (x ∘ Sum.inl)) _) _
    · rfl

omit [Fintype ι] in
theorem chartMat_sliceEmbed_fst {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁)
    (x : SliceVar n ι j₀ j₁ → R) :
    chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j₀ = sliceMat1 R := by
  ext r c
  simp only [chartMat, matOf, Matrix.of_apply, sourcePivotOfSlice, ↓reduceDIte]
  let idx := finProdFinEquiv (m := 3) (n := 4) (r, c)
  let piv := finProdFinEquiv (m := 3) (n := 4) (0, 0)
  by_cases h : idx = piv
  · have hrc : (r, c) = (0, 0) := finProdFinEquiv.injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
    change homog (d := 11) piv _ piv = sliceMat1 R 0 0
    rw [homog_same]; simp [sliceMat1]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
    change homog (d := 11) piv _ idx = sliceMat1 R r c
    rw [← hk, homog_succAbove]
    simp only [sliceEmbed, Sum.elim_inr, ↓reduceDIte]
    change sliceMat1 R ((finProdFinEquiv (m := 3) (n := 4)).symm (piv.succAbove k)).1
      ((finProdFinEquiv (m := 3) (n := 4)).symm (piv.succAbove k)).2 = sliceMat1 R r c
    rw [hk]
    simp [idx]

omit [Fintype ι] in
theorem chartMat_sliceEmbed_snd {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (p : SlicePivot n ι j₀ j₁)
    (x : SliceVar n ι j₀ j₁ → R) :
    chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j₁ = sliceMat2 p.1 (x ∘ Sum.inl) := by
  ext r c
  simp only [chartMat, matOf, Matrix.of_apply, sourcePivotOfSlice, hj.symm, ↓reduceDIte]
  let idx := finProdFinEquiv (m := 3) (n := 4) (r, c)
  let piv := finProdFinEquiv (m := 3) (n := 4) (p.1.1, 3)
  by_cases h : idx = piv
  · have hrc : (r, c) = (p.1.1, 3) := finProdFinEquiv.injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
    change homog (d := 11) piv _ piv = sliceMat2 p.1 (x ∘ Sum.inl) p.1.1 3
    rw [homog_same, sliceMat2_last, sliceB_pivot]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
    change homog (d := 11) piv _ idx = sliceMat2 p.1 (x ∘ Sum.inl) r c
    rw [← hk, homog_succAbove]
    simp only [sliceEmbed, Sum.elim_inr, hj.symm, ↓reduceDIte]
    change sliceMat2 p.1 (x ∘ Sum.inl)
      ((finProdFinEquiv (m := 3) (n := 4)).symm (piv.succAbove k)).1
      ((finProdFinEquiv (m := 3) (n := 4)).symm (piv.succAbove k)).2 =
      sliceMat2 p.1 (x ∘ Sum.inl) r c
    rw [hk]
    simp [idx]

omit [Fintype ι] in
theorem chartMat_sliceEmbed_rest {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁)
    (x : SliceVar n ι j₀ j₁ → R) (j : RestViews ι j₀ j₁) :
    chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j.1 =
      matOf (homog (d := 11) (p.2.2 j) fun k => x (.inr (.inr (j, k)))) := by
  ext r c
  simp only [chartMat, matOf, Matrix.of_apply, sourcePivotOfSlice, j.2.1, j.2.2, ↓reduceDIte]
  congr 1; funext k
  simp [sliceEmbed, j.2.1, j.2.2]

end SliceEmbedCoord

/-- Polynomial coordinate map `SliceVar → SourceVar` for pivot `p`. -/
def sliceEmbedPoly {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) :
    SourceVar n ι → MvPolynomial (SliceVar n ι j₀ j₁) F :=
  sliceEmbed p X

omit [Fintype ι] in
theorem polyMap_sliceEmbedPoly {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁)
    (x : SliceVar n ι j₀ j₁ → F) :
    Zariski.polyMap (sliceEmbedPoly p) x = sliceEmbed p x := by
  change eval x ∘ sliceEmbed p X = sliceEmbed p x
  rw [map_sliceEmbed, eval_comp_X]

/-- The multi-view slice map into `Source F n ι`. -/
def sliceSource {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (x : SliceVar n ι j₀ j₁ → F) :
    Source F n ι :=
  (sourceAtlas F n ι).chart (sourcePivotOfSlice p) (sliceEmbed p x)

theorem continuous_sliceSource {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) :
    @Continuous (SliceVar n ι j₀ j₁ → F) (Source F n ι)
      (zariski F (SliceVar n ι j₀ j₁)) (sourceAtlas F n ι).topology (sliceSource p) := by
  let := zariski F (SliceVar n ι j₀ j₁)
  let := zariski F (SourceVar n ι)
  let := (sourceAtlas F n ι).topology
  have h : sliceSource (F := F) p =
      (sourceAtlas F n ι).chart (sourcePivotOfSlice p) ∘ Zariski.polyMap (sliceEmbedPoly p) :=
    funext fun x => by simp [sliceSource, polyMap_sliceEmbedPoly]
  have hpoly : @Continuous _ _ (zariski F (SliceVar n ι j₀ j₁)) (zariski F (SourceVar n ι))
      (Zariski.polyMap (sliceEmbedPoly p)) := by
    rw [continuous_def]
    intro V hV
    have hrat : ratPoint (1 : MvPolynomial (SliceVar n ι j₀ j₁) F) (sliceEmbedPoly p) =
        Zariski.polyMap (sliceEmbedPoly p) :=
      funext fun x => funext fun v => by simp [ratPoint, Zariski.polyMap]
    convert isOpen_ratPoint_preimage (1 : MvPolynomial (SliceVar n ι j₀ j₁) F)
      (sliceEmbedPoly p) hV using 1
    ext x
    simp [hrat]
  rw [h]
  exact ((sourceAtlas F n ι).continuous_chart _).comp hpoly

omit [Fintype ι] in
theorem sliceEmbed_injective {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (p : SlicePivot n ι j₀ j₁) :
    Function.Injective (sliceEmbed (R := F) p) := by
  intro x y hxy
  funext v
  rcases v with v | ⟨i, k⟩ | ⟨j, k⟩
  · have hmat : sliceMat2 p.1 (x ∘ Sum.inl) = sliceMat2 p.1 (y ∘ Sum.inl) := by
      rw [← chartMat_sliceEmbed_snd hj p x, ← chartMat_sliceEmbed_snd hj p y, hxy]
    rcases v with k | k
    · have := congrFun (congrFun hmat (p.1.1.succAbove k)) 3
      simpa [sliceMat2_last, sliceB_succAbove] using this
    · let rc := (finProdFinEquiv (m := 2) (n := 3)).symm
        ((finProdFinEquiv (m := 2) (n := 3) (p.1.2.1, p.1.2.2)).succAbove k)
      have := congrFun (congrFun hmat (p.1.1.succAbove rc.1)) rc.2.castSucc
      simpa only [sliceMat2_castSucc, sliceM_succAbove, sliceM2, Matrix.of_apply, Prod.mk.eta, rc,
        Equiv.apply_symm_apply, homog_succAbove, Function.comp_apply] using this
  · exact congrFun hxy (.inl (i, k))
  · have := congrFun hxy (.inr (j.1, k))
    simpa only [sliceEmbed, Sum.elim_inr, j.2.1, j.2.2, ↓reduceDIte] using this

theorem sliceSource_injective {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (p : SlicePivot n ι j₀ j₁) :
    Function.Injective (sliceSource (F := F) p) :=
  ((sourceAtlas F n ι).injective _).comp (sliceEmbed_injective hj p)

/-- Every valid scene whose cameras `j₀, j₁` have distinct centers is `PGL(4, F)`-equivalent to
a point of `sliceSource p` for some pivot `p : SlicePivot n ι j₀ j₁`. -/
theorem exists_sliceSource_of_distinct_centers {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    {s : Scene F n ι} (hdist : (s.camera j₀).center ≠ (s.camera j₁).center) :
    ∃ (p : SlicePivot n ι j₀ j₁) (x : SliceVar n ι j₀ j₁ → F) (g : PGL(4, F)),
      (g • s).toSource = sliceSource p x := by
  obtain ⟨p₁, z, hz, g, hg0, hg1⟩ := exists_twoSlice_scene hdist
  obtain ⟨p_w, a_w, ha_w⟩ := ((lineAtlas F).pi (Fin n)).cover (g • s).world
  obtain ⟨p_c, a_c, ha_c⟩ :=
    ((matAtlas F).pi (RestViews ι j₀ j₁)).cover fun j : RestViews ι j₀ j₁ => ((g • s).camera j.1).point
  let p : SlicePivot n ι j₀ j₁ := (p₁, p_w, p_c)
  let x : SliceVar n ι j₀ j₁ → F := Sum.elim z (Sum.elim a_w a_c)
  refine ⟨p, x, g, Prod.ext ?_ ?_⟩
  · change (g • s).world = fun i => lineChart (p_w i) fun k => a_w (i, k)
    exact ha_w.symm
  · funext j
    change ((g • s).camera j).point =
      Projectivization.mk F (chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j) _
    by_cases h0 : j = j₀
    · subst h0
      rw [hg0, sliceCam1_eq]
      change Projectivization.mk F (sliceMat1 F) _ = _
      congr 1; exact (chartMat_sliceEmbed_fst p x).symm
    · by_cases h1 : j = j₁
      · subst h1
        rw [hg1, sliceCam2]
        change Projectivization.mk F (sliceMat2 p₁ z) _ = _
        congr 1; exact (chartMat_sliceEmbed_snd hj p x).symm
      · have hj' := congrFun ha_c.symm ⟨j, h0, h1⟩
        rw [hj']
        change Projectivization.mk F
          (matOf (homog (d := 11) (p_c ⟨j, h0, h1⟩) fun k => a_c (⟨j, h0, h1⟩, k))) _ = _
        congr 1; exact (chartMat_sliceEmbed_rest p x ⟨j, h0, h1⟩).symm

end MultiSlice

/-! ### Saturation of the multi-view slice -/

section Saturation

section PolyNormalize

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem lastCases_three {α : Type*} (a : α) (f : Fin 3 → α) :
    Fin.lastCases (motive := fun _ => α) a f 3 = a := by
  change Fin.lastCases (motive := fun _ => α) a f (Fin.last 3) = a
  exact Fin.lastCases_last

private theorem succAbove_three (r : Fin 3) : (Fin.succAbove (3 : Fin 4)) r = r.castSucc := by
  change (Fin.succAbove (Fin.last 3)) r = r.castSucc
  exact congrFun Fin.succAbove_last r

/-- First polynomial normalization matrix `H̃₁`: sends `C₀ = [A₀ | b₀]` to `det(A₀) • [I₃ | 0]`. -/
private def satH1 (C₀ : Matrix (Fin 3) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  let A₀ : Matrix (Fin 3) (Fin 3) R := C₀.submatrix id Fin.castSucc
  let b₀ : Fin 3 → R := fun i => C₀ i 3
  Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => R)
      (Fin.lastCases (motive := fun _ => R) A₀.det (fun _ => 0) j)
      (fun r => Fin.lastCases (motive := fun _ => R) (-(A₀.adjugate *ᵥ b₀) r) (fun c => A₀.adjugate r c) j)
      i

private theorem map_satH1 (f : R →+* S) (C₀ : Matrix (Fin 3) (Fin 4) R) :
    (satH1 C₀).map f = satH1 (C₀.map f) := by
  have hsub : (C₀.submatrix id Fin.castSucc).map f = (C₀.map f).submatrix id Fin.castSucc := rfl
  have hadj : (C₀.submatrix id Fin.castSucc).adjugate.map f =
      ((C₀.map f).submatrix id Fin.castSucc).adjugate := by
    rw [← hsub]; exact RingHom.map_adjugate f _
  have hdet : f (C₀.submatrix id Fin.castSucc).det = ((C₀.map f).submatrix id Fin.castSucc).det := by
    rw [RingHom.map_det]; rfl
  ext i j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simpa [satH1, lastCases_three] using hdet
    · simp [satH1, lastCases_three]
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [Matrix.map_apply, satH1, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, map_neg, Matrix.mulVec, dotProduct, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hadj r) k
      simpa [Matrix.map_apply] using congrArg (· * f (C₀ k 3)) this
    · have := congrFun (congrFun hadj r) c
      simpa [satH1] using this

private theorem mul_satH1 (C₀ : Matrix (Fin 3) (Fin 4) R) :
    C₀ * satH1 C₀ = (C₀.submatrix id Fin.castSucc).det • sliceMat1 R := by
  let A₀ : Matrix (Fin 3) (Fin 3) R := C₀.submatrix id Fin.castSucc
  let b₀ : Fin 3 → R := fun i => C₀ i 3
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun c => ?_) j
  · have hsum : ∑ k : Fin 3, C₀ i k.castSucc * satH1 C₀ k.castSucc (Fin.last 3) =
        -(A₀ *ᵥ (A₀.adjugate *ᵥ b₀)) i := by
      simp only [satH1, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_neg,
        Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, A₀, b₀, Matrix.submatrix_apply, id_eq]
    have hlast : C₀ i (Fin.last 3) * satH1 C₀ (Fin.last 3) (Fin.last 3) = b₀ i * A₀.det := by
      simp [satH1, b₀, A₀, lastCases_three]
    rw [hsum, hlast, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm (b₀ i), neg_add_cancel]
    have hne : (3 : ℕ) ≠ i.1 := by omega
    simp [sliceMat1, hne]
  · have hsum : ∑ k : Fin 3, C₀ i k.castSucc * satH1 C₀ k.castSucc c.castSucc =
        (A₀ * A₀.adjugate) i c := by
      simp [satH1, A₀, Matrix.mul_apply]
    have hlast : C₀ i (Fin.last 3) * satH1 C₀ (Fin.last 3) c.castSucc = 0 := by
      simp [satH1, lastCases_three]
    rw [hsum, hlast, add_zero, Matrix.mul_adjugate]
    simp [sliceMat1, A₀, Matrix.one_apply, Fin.ext_iff, eq_comm]

private theorem det_satH1 (C₀ : Matrix (Fin 3) (Fin 4) R) :
    (satH1 C₀).det = (C₀.submatrix id Fin.castSucc).det ^ 3 := by
  let A₀ : Matrix (Fin 3) (Fin 3) R := C₀.submatrix id Fin.castSucc
  rw [Matrix.det_succ_row (satH1 C₀) (Fin.last 3), Fin.sum_univ_castSucc]
  have hzero : ∑ k : Fin 3,
      (-1 : R) ^ ((Fin.last 3 : Fin 4) + k.castSucc : ℕ) *
        satH1 C₀ (Fin.last 3) k.castSucc *
        ((satH1 C₀).submatrix (Fin.last 3).succAbove k.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [satH1, lastCases_three]
  rw [hzero, zero_add]
  have hsub : (satH1 C₀).submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove = A₀.adjugate := by
    ext r c
    simp [Matrix.submatrix_apply, succAbove_three, satH1, A₀]
  have hdiag : satH1 C₀ (Fin.last 3) (Fin.last 3) = A₀.det := by
    simp [satH1, A₀, lastCases_three]
  rw [hsub, hdiag, Matrix.det_adjugate, Fintype.card_fin]
  have hsign : (-1 : R) ^ ((Fin.last 3 : Fin 4) + (Fin.last 3 : Fin 4) : ℕ) = 1 := by
    have : ((Fin.last 3 : Fin 4) + (Fin.last 3 : Fin 4) : ℕ) = 6 := rfl
    rw [this]; norm_num
  rw [hsign, one_mul]
  ring

private theorem satH1_sliceMat1 : satH1 (sliceMat1 R) = 1 := by
  have hA : (sliceMat1 R).submatrix id Fin.castSucc = 1 := by
    ext i j; simp [sliceMat1, Matrix.one_apply, Fin.ext_iff, eq_comm]
  ext i j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp [satH1, hA, lastCases_three]
    · have hne : (Fin.last 3 : Fin 4) ≠ c.castSucc := (Fin.castSucc_lt_last c).ne'
      simp [satH1, lastCases_three, show (3 : Fin 4) ≠ c.castSucc from hne]
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · have hb : (fun k : Fin 3 => sliceMat1 R k 3) = 0 := funext fun k => by
        simp [sliceMat1]; omega
      have hne : r.castSucc ≠ (Fin.last 3 : Fin 4) := (Fin.castSucc_lt_last r).ne
      simp [satH1, hb, lastCases_three, show r.castSucc ≠ 3 from hne]
    · simp [satH1, hA, Matrix.one_apply]

/-- Second polynomial normalization matrix `H̃₂` for pivot `p₁` and transformed second camera `C₁'`. -/
private def satH2 (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  let M₀ : Matrix (Fin 3) (Fin 3) R := C₁'.submatrix id Fin.castSucc
  let b₁ : Fin 3 → R := fun i => C₁' i 3
  let D₁ : R := b₁ p₁.1
  let D₂ : R := D₁ * M₀ (p₁.1.succAbove p₁.2.1) p₁.2.2 -
    b₁ (p₁.1.succAbove p₁.2.1) * M₀ p₁.1 p₁.2.2
  Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => R)
      (Fin.lastCases (motive := fun _ => R) D₂ (fun c => -(D₁ * M₀ p₁.1 c)) j)
      (fun r => Fin.lastCases (motive := fun _ => R) 0 (fun c => if r = c then D₁ ^ 2 else 0) j)
      i

private def satD1 (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) : R := C₁' p₁.1 3

private def satD2 (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) : R :=
  C₁' p₁.1 3 * C₁' (p₁.1.succAbove p₁.2.1) p₁.2.2.castSucc -
    C₁' (p₁.1.succAbove p₁.2.1) 3 * C₁' p₁.1 p₁.2.2.castSucc

private theorem map_satD1 (f : R →+* S) (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) :
    f (satD1 p₁ C₁') = satD1 p₁ (C₁'.map f) := rfl

private theorem map_satD2 (f : R →+* S) (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) :
    f (satD2 p₁ C₁') = satD2 p₁ (C₁'.map f) := by
  simp [satD2]

private theorem map_satH2 (f : R →+* S) (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) :
    (satH2 p₁ C₁').map f = satH2 p₁ (C₁'.map f) := by
  ext i j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp [satH2, lastCases_three]
    · simp [satH2, lastCases_three]
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp [satH2, lastCases_three]
    · simp [satH2]; split_ifs <;> simp

private theorem sliceMat1_mul_satH2 (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) :
    sliceMat1 R * satH2 p₁ C₁' = (satD1 p₁ C₁' ^ 2) • sliceMat1 R := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast : sliceMat1 R i (Fin.last 3) * satH2 p₁ C₁' (Fin.last 3) j = 0 := by
    have : sliceMat1 R i (Fin.last 3) = 0 := by simp [sliceMat1]; omega
    rw [this, zero_mul]
  rw [hlast, add_zero]
  have hsum : ∑ k : Fin 3, sliceMat1 R i k.castSucc * satH2 p₁ C₁' k.castSucc j =
      satH2 p₁ C₁' i.castSucc j := by
    rw [Finset.sum_eq_single i]
    · simp [sliceMat1]
    · intro k _ hk
      have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
      simp [sliceMat1, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum]
  refine Fin.lastCases ?_ (fun c => ?_) j
  · have hne : (3 : ℕ) ≠ i.1 := by omega
    simp [satH2, sliceMat1, lastCases_three, hne]
  · simp [satH2, satD1, sliceMat1, Fin.ext_iff, eq_comm]

private theorem det_satH2 (p₁ : TwoPivot) (C₁' : Matrix (Fin 3) (Fin 4) R) :
    (satH2 p₁ C₁').det = satD1 p₁ C₁' ^ 6 * satD2 p₁ C₁' := by
  rw [Matrix.det_succ_column (satH2 p₁ C₁') (Fin.last 3), Fin.sum_univ_castSucc]
  have hzero : ∑ k : Fin 3,
      (-1 : R) ^ (k.castSucc + (Fin.last 3 : Fin 4) : ℕ) *
        satH2 p₁ C₁' k.castSucc (Fin.last 3) *
        ((satH2 p₁ C₁').submatrix k.castSucc.succAbove (Fin.last 3).succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [satH2, lastCases_three]
  rw [hzero, zero_add]
  have hsub : (satH2 p₁ C₁').submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove =
      (satD1 p₁ C₁' ^ 2) • (1 : Matrix (Fin 3) (Fin 3) R) := by
    ext r c
    simp [Matrix.submatrix_apply, succAbove_three, satH2, satD1, Matrix.one_apply]
  have hdiag : satH2 p₁ C₁' (Fin.last 3) (Fin.last 3) = satD2 p₁ C₁' := by
    simp [satH2, satD2, lastCases_three]
  rw [hsub, hdiag, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hsign : (-1 : R) ^ ((Fin.last 3 : Fin 4) + (Fin.last 3 : Fin 4) : ℕ) = 1 := by
    have : ((Fin.last 3 : Fin 4) + (Fin.last 3 : Fin 4) : ℕ) = 6 := rfl
    rw [this]; norm_num
  rw [hsign, one_mul]
  ring

private theorem satH2_sliceMat2_zero (p₁ : TwoPivot) :
    satH2 p₁ (sliceMat2 p₁ (0 : TwoSliceVar → R)) = 1 := by
  have hD2 : satD2 p₁ (sliceMat2 p₁ (0 : TwoSliceVar → R)) = 1 := by
    simp [satD2, sliceMat2_last, sliceMat2_castSucc, sliceB_pivot, sliceM_pivot,
      sliceM_succAbove, sliceM2_pivot]
  ext i j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [Matrix.one_apply_eq]
      rw [← hD2]; simp [satH2, satD2, lastCases_three]
    · have hne : (Fin.last 3 : Fin 4) ≠ c.castSucc := (Fin.castSucc_lt_last c).ne'
      simp [satH2, lastCases_three, sliceMat2_castSucc, sliceM_pivot,
        show (3 : Fin 4) ≠ c.castSucc from hne]
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · have hne : r.castSucc ≠ (Fin.last 3 : Fin 4) := (Fin.castSucc_lt_last r).ne
      simp [satH2, lastCases_three, show r.castSucc ≠ 3 from hne]
    · simp [satH2, sliceMat2_last, sliceB_pivot, Matrix.one_apply]

end PolyNormalize

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Slice saturation**: in the ambient chart `sourcePivotOfSlice p` of `sourceAtlas`, there is a
nonempty Zariski open subset whose image is contained in the `PGL(4, F)`-orbit of
`Set.range (sliceSource p)`. -/
theorem exists_open_saturation_slice {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (p : SlicePivot n ι j₀ j₁) :
    ∃ O : Set (SourceVar n ι → F),
      IsOpen[zariski F (SourceVar n ι)] O ∧ O.Nonempty ∧
      ∀ y ∈ O, ∃ (g : PGL(4, F)) (x : SliceVar n ι j₀ j₁ → F),
        g • (sourceAtlas F n ι).chart (sourcePivotOfSlice p) y = sliceSource p x := by
  let c := sourcePivotOfSlice p
  let C₀P : Matrix (Fin 3) (Fin 4) (MvPolynomial (SourceVar n ι) F) := chartMat c X j₀
  let C₁P : Matrix (Fin 3) (Fin 4) (MvPolynomial (SourceVar n ι) F) := chartMat c X j₁
  let H1P := satH1 C₀P
  let C₁'P := C₁P * H1P
  let H2P := satH2 p.1 C₁'P
  let HP : Matrix (Fin 4) (Fin 4) (MvPolynomial (SourceVar n ι) F) := H1P * H2P
  let D₀P : MvPolynomial (SourceVar n ι) F := (C₀P.submatrix id Fin.castSucc).det
  let D₁P : MvPolynomial (SourceVar n ι) F := satD1 p.1 C₁'P
  let D₂P : MvPolynomial (SourceVar n ι) F := satD2 p.1 C₁'P
  let lineMinP (i : Fin n) : MvPolynomial (SourceVar n ι) F :=
    minor (HP.adjugate *ᵥ lineU (c.1 i) fun k => X (.inl (i, k)))
          (HP.adjugate *ᵥ lineV (c.1 i) fun k => X (.inl (i, k)))
          (p.2.1 i 0) (p.2.1 i 1)
  let camPivP (j : RestViews ι j₀ j₁) : MvPolynomial (SourceVar n ι) F :=
    let rc := (finProdFinEquiv (m := 3) (n := 4)).symm (p.2.2 j)
    ((chartMat (R := MvPolynomial (SourceVar n ι) F) c X j.1) * HP) rc.1 rc.2
  let Psat : MvPolynomial (SourceVar n ι) F :=
    D₀P * D₁P * D₂P * (∏ i : Fin n, lineMinP i) * ∏ j : RestViews ι j₀ j₁, camPivP j
  -- Evaluation lemmas for `H1P`, `C₁'P`, `H2P`, `HP`, `D₀P`, `D₁P`, `D₂P`.
  have hC0 (y : SourceVar n ι → F) : C₀P.map (eval y) = chartMat c y j₀ := by
    rw [map_chartMat, eval_comp_X]
  have hC1 (y : SourceVar n ι → F) : C₁P.map (eval y) = chartMat c y j₁ := by
    rw [map_chartMat, eval_comp_X]
  have hH1 (y : SourceVar n ι → F) : H1P.map (eval y) = satH1 (chartMat c y j₀) := by
    rw [map_satH1, hC0]
  have hC1' (y : SourceVar n ι → F) :
      C₁'P.map (eval y) = chartMat c y j₁ * satH1 (chartMat c y j₀) := by
    rw [Matrix.map_mul, hC1, hH1]
  have hH2 (y : SourceVar n ι → F) :
      H2P.map (eval y) = satH2 p.1 (chartMat c y j₁ * satH1 (chartMat c y j₀)) := by
    rw [map_satH2, hC1']
  have hH (y : SourceVar n ι → F) :
      HP.map (eval y) = satH1 (chartMat c y j₀) *
        satH2 p.1 (chartMat c y j₁ * satH1 (chartMat c y j₀)) := by
    rw [Matrix.map_mul, hH1, hH2]
  have hD0 (y : SourceVar n ι → F) :
      eval y D₀P = ((chartMat c y j₀).submatrix id Fin.castSucc).det := by
    dsimp only [D₀P]; rw [RingHom.map_det]
    congr 1; ext i j
    exact congrFun (congrFun (hC0 y) i) j.castSucc
  have hD1 (y : SourceVar n ι → F) :
      eval y D₁P = satD1 p.1 (chartMat c y j₁ * satH1 (chartMat c y j₀)) := by
    rw [map_satD1, hC1']
  have hD2 (y : SourceVar n ι → F) :
      eval y D₂P = satD2 p.1 (chartMat c y j₁ * satH1 (chartMat c y j₀)) := by
    rw [map_satD2, hC1']
  have hlineMin (y : SourceVar n ι → F) (i : Fin n) :
      eval y (lineMinP i) =
        minor ((HP.map (eval y)).adjugate *ᵥ lineU (c.1 i) fun k => y (.inl (i, k)))
              ((HP.map (eval y)).adjugate *ᵥ lineV (c.1 i) fun k => y (.inl (i, k)))
              (p.2.1 i 0) (p.2.1 i 1) := by
    dsimp only [lineMinP]
    rw [map_minor]
    have hmv (v : Fin 4 → MvPolynomial (SourceVar n ι) F) :
        eval y ∘ (HP.adjugate *ᵥ v) = (HP.map (eval y)).adjugate *ᵥ (eval y ∘ v) := by
      have hadj : HP.adjugate.map (eval y) = (HP.map (eval y)).adjugate :=
        RingHom.map_adjugate (eval y) HP
      funext r
      rw [Function.comp_apply, (eval y).map_mulVec, hadj]
    rw [hmv, hmv, map_lineU, map_lineV]
    simp [Function.comp_def]
  have hcamPiv (y : SourceVar n ι → F) (j : RestViews ι j₀ j₁) :
      eval y (camPivP j) =
        let rc := (finProdFinEquiv (m := 3) (n := 4)).symm (p.2.2 j)
        (chartMat c y j.1 * HP.map (eval y)) rc.1 rc.2 := by
    dsimp only [camPivP]
    have hmul : (chartMat c X j.1 * HP).map (eval y) = chartMat c y j.1 * HP.map (eval y) := by
      rw [Matrix.map_mul, map_chartMat, eval_comp_X]
    exact congrFun (congrFun hmul _) _
  -- Check nonemptiness at `y₀ := sliceEmbed p 0`, where `H(y₀) = 1`.
  let y₀ : SourceVar n ι → F := sliceEmbed p (0 : SliceVar n ι j₀ j₁ → F)
  have hC0_y0 : chartMat c y₀ j₀ = sliceMat1 F := chartMat_sliceEmbed_fst p 0
  have hC1_y0 : chartMat c y₀ j₁ = sliceMat2 p.1 (0 : TwoSliceVar → F) :=
    chartMat_sliceEmbed_snd hj p 0
  have hH_y0 : HP.map (eval y₀) = 1 := by
    rw [hH, hC0_y0, satH1_sliceMat1, Matrix.one_mul, Matrix.mul_one, hC1_y0, satH2_sliceMat2_zero]
  have hPsat_y0 : eval y₀ Psat ≠ 0 := by
    simp only [Psat, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · rw [hD0, hC0_y0]
      have : (sliceMat1 F).submatrix id Fin.castSucc = 1 := by
        ext i j; simp [sliceMat1, Matrix.one_apply, Fin.ext_iff, eq_comm]
      rw [this, Matrix.det_one]; exact one_ne_zero
    · rw [hD1, hC0_y0, satH1_sliceMat1, Matrix.mul_one, hC1_y0]
      simp [satD1, sliceMat2_last, sliceB_pivot]
    · rw [hD2, hC0_y0, satH1_sliceMat1, Matrix.mul_one, hC1_y0]
      simp [satD2, sliceMat2_last, sliceMat2_castSucc, sliceB_pivot, sliceM_pivot,
        sliceM_succAbove, sliceM2_pivot]
    · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      rw [hlineMin, hH_y0, Matrix.adjugate_one, Matrix.one_mulVec, Matrix.one_mulVec]
      change minor (lineU (p.2.1 i) _) (lineV (p.2.1 i) _) (p.2.1 i 0) (p.2.1 i 1) ≠ 0
      simp [minor, lineU_zero, lineU_one, lineV_zero, lineV_one]
    · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      rw [hcamPiv, hH_y0, Matrix.mul_one, chartMat_sliceEmbed_rest p 0 j]
      simp [matOf]
  refine ⟨{y | eval y Psat ≠ 0}, isOpen_ne_zero Psat, ⟨y₀, hPsat_y0⟩, fun y hy => ?_⟩
  simp only [Psat, Set.mem_ofPred_eq, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hy
  obtain ⟨⟨⟨⟨hD0y, hD1y⟩, hD2y⟩, hliney⟩, hcamy⟩ := hy
  rw [hD0] at hD0y; rw [hD1] at hD1y; rw [hD2] at hD2y
  let Hy : Matrix (Fin 4) (Fin 4) F := HP.map (eval y)
  have hHy_det : Hy.det ≠ 0 := by
    change (HP.map (eval y)).det ≠ 0
    rw [hH, Matrix.det_mul, det_satH1, det_satH2]
    exact mul_ne_zero (pow_ne_zero 3 hD0y) (mul_ne_zero (pow_ne_zero 6 hD1y) hD2y)
  let G : GL (Fin 4) F := (Matrix.GeneralLinearGroup.mkOfDetNeZero Hy hHy_det)⁻¹
  have hG_inv : (G⁻¹).val = Hy := by simp [G]
  have hG_val : G.val = Hy.det⁻¹ • Hy.adjugate := by
    have hmul : (Hy.det⁻¹ • Hy.adjugate) * Hy = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hHy_det, one_smul]
    have hGmul : G.val * Hy = 1 := by rw [← hG_inv]; exact Units.mul_inv G
    have := congrArg (· * G.val) (hmul.trans hGmul.symm)
    simpa [Matrix.mul_assoc, hG_inv.symm] using this.symm
  let g : PGL(4, F) := Matrix.ProjGenLinGroup.mk G
  -- Construct `z : TwoSliceVar → F` for camera `j₁`.
  let C₁' := chartMat c y j₁ * satH1 (chartMat c y j₀)
  let b₁ : Fin 3 → F := fun i => C₁' i 3
  let M' : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i k =>
    satD1 p.1 C₁' * C₁' i k.castSucc - b₁ i * C₁' p.1.1 k.castSucc
  let z : TwoSliceVar → F :=
    Sum.elim
      (fun k => b₁ (p.1.1.succAbove k) / satD1 p.1 C₁')
      (fun k =>
        let rc := (finProdFinEquiv (m := 2) (n := 3)).symm
          ((finProdFinEquiv (m := 2) (n := 3) (p.1.2.1, p.1.2.2)).succAbove k)
        M' (p.1.1.succAbove rc.1) rc.2 / satD2 p.1 C₁')
  have hC1_eq : chartMat c y j₁ * Hy = (satD1 p.1 C₁' * satD2 p.1 C₁') • sliceMat2 p.1 z := by
    have hHy : Hy = satH1 (chartMat c y j₀) * satH2 p.1 C₁' := hH y
    rw [hHy, ← Matrix.mul_assoc]
    change C₁' * satH2 p.1 C₁' = _
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hsum : ∑ r : Fin 3, C₁' i r.castSucc * satH2 p.1 C₁' r.castSucc (Fin.last 3) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_; simp [satH2, lastCases_three]
      have hlast : C₁' i (Fin.last 3) * satH2 p.1 C₁' (Fin.last 3) (Fin.last 3) =
          b₁ i * satD2 p.1 C₁' := by simp [satH2, satD2, b₁, lastCases_three]
      rw [hsum, zero_add, hlast]
      clear hsum hlast
      change b₁ i * satD2 p.1 C₁' = satD1 p.1 C₁' * satD2 p.1 C₁' * sliceMat2 p.1 z i 3
      rw [sliceMat2_last]
      revert i
      refine (Fin.forall_iff_succAbove p.1.1).2 ⟨?_, fun k => ?_⟩
      · rw [sliceB_pivot, mul_one]; rfl
      · rw [sliceB_succAbove]
        simp only [z, Sum.elim_inl]
        have hD1' : satD1 p.1 C₁' ≠ 0 := hD1y
        field_simp [hD1']
    · have hsum : ∑ r : Fin 3, C₁' i r.castSucc * satH2 p.1 C₁' r.castSucc k.castSucc =
          C₁' i k.castSucc * satD1 p.1 C₁' ^ 2 := by
        rw [Finset.sum_eq_single k]
        · simp [satH2, satD1]
        · intro r _ hr; simp [satH2, hr]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hlast : C₁' i (Fin.last 3) * satH2 p.1 C₁' (Fin.last 3) k.castSucc =
          b₁ i * -(satD1 p.1 C₁' * C₁' p.1.1 k.castSucc) := by
        simp [satH2, satD1, b₁, lastCases_three]
      rw [hsum, hlast]
      have hlhs : C₁' i k.castSucc * satD1 p.1 C₁' ^ 2 +
          b₁ i * -(satD1 p.1 C₁' * C₁' p.1.1 k.castSucc) = satD1 p.1 C₁' * M' i k := by
        simp only [M', Matrix.of_apply]; ring
      rw [hlhs]
      clear hsum hlast hlhs
      simp only [Matrix.smul_apply, smul_eq_mul, sliceMat2_castSucc]
      revert i
      refine (Fin.forall_iff_succAbove p.1.1).2 ⟨?_, fun r => ?_⟩
      · rw [sliceM_pivot, mul_zero]
        have hM'0 : M' p.1.1 k = 0 := by
          simp only [M', Matrix.of_apply, satD1, b₁]; ring
        rw [hM'0, mul_zero]
      · rw [sliceM_succAbove]
        simp only [sliceM2, Matrix.of_apply]
        by_cases hrc : (r, k) = (p.1.2.1, p.1.2.2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
          rw [homog_same, mul_one]
          rfl
        · have hne : finProdFinEquiv (m := 2) (n := 3) (r, k) ≠
              finProdFinEquiv (m := 2) (n := 3) (p.1.2.1, p.1.2.2) :=
            fun h => hrc (finProdFinEquiv.injective h)
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
          rw [← hm, homog_succAbove]
          simp only [Function.comp_apply, z, Sum.elim_inr, hm, Equiv.symm_apply_apply]
          have hD2' : satD2 p.1 C₁' ≠ 0 := hD2y
          field_simp [hD2']
  -- Extract line coordinates for each `i : Fin n` from `hliney i`.
  have hex_line (i : Fin n) :
      ∃ a_i : Fin 2 × Fin 2 → F,
        g • lineChart (p.2.1 i) (fun k => y (.inl (i, k))) = lineChart (p.2.1 i) a_i := by
    have hmin := hliney i
    rw [hlineMin] at hmin
    have hb : (g • lineChart (p.2.1 i) (fun k => y (.inl (i, k)))).IsBasis
        (G.val *ᵥ lineU (p.2.1 i) fun k => y (.inl (i, k)))
        (G.val *ᵥ lineV (p.2.1 i) fun k => y (.inl (i, k))) := by
      rw [mk_smul_line]
      exact (lineChart_isBasis (p.2.1 i) _).smul G
    have hminG : minor (G.val *ᵥ lineU (p.2.1 i) fun k => y (.inl (i, k)))
        (G.val *ᵥ lineV (p.2.1 i) fun k => y (.inl (i, k)))
        (p.2.1 i 0) (p.2.1 i 1) ≠ 0 := by
      rw [hG_val, Matrix.smul_mulVec, Matrix.smul_mulVec]
      have hsc : minor (Hy.det⁻¹ • (Hy.adjugate *ᵥ lineU (p.2.1 i) fun k => y (.inl (i, k))))
          (Hy.det⁻¹ • (Hy.adjugate *ᵥ lineV (p.2.1 i) fun k => y (.inl (i, k))))
          (p.2.1 i 0) (p.2.1 i 1) =
          (Hy.det⁻¹ * Hy.det⁻¹) *
          minor (Hy.adjugate *ᵥ lineU (p.2.1 i) fun k => y (.inl (i, k)))
                (Hy.adjugate *ᵥ lineV (p.2.1 i) fun k => y (.inl (i, k)))
                (p.2.1 i 0) (p.2.1 i 1) := by
        simp [minor]; ring
      rw [hsc]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hHy_det) (inv_ne_zero hHy_det)) hmin
    obtain ⟨a_i, ha_i⟩ := (mem_range_lineChart_iff hb (p.2.1 i)).2 hminG
    exact ⟨a_i, ha_i.symm⟩
  choose a_w ha_w using hex_line
  -- Extract remaining camera coordinates for each `j : RestViews ι j₀ j₁` from `hcamy j`.
  have hex_cam (j : RestViews ι j₀ j₁) :
      ∃ a_j : Fin 11 → F,
        g • ((sourceAtlas F n ι).chart c y).2 j.1 =
          Projectivization.mk F (matOf (homog (d := 11) (p.2.2 j) a_j))
            (by
              intro h0
              let rc0 := (finProdFinEquiv (m := 3) (n := 4)).symm (p.2.2 j)
              have h1 : homog (d := 11) (p.2.2 j) a_j
                  (finProdFinEquiv (m := 3) (n := 4) rc0) = 0 := by
                simpa [matOf] using congrFun (congrFun h0 rc0.1) rc0.2
              rw [Equiv.apply_symm_apply, homog_same] at h1
              exact one_ne_zero h1) := by
    have hpiv := hcamy j
    rw [hcamPiv] at hpiv
    let Mj := chartMat c y j.1 * Hy
    let rc := (finProdFinEquiv (m := 3) (n := 4)).symm (p.2.2 j)
    let a_j : Fin 11 → F := fun k =>
      let rc' := (finProdFinEquiv (m := 3) (n := 4)).symm ((p.2.2 j).succAbove k)
      Mj rc'.1 rc'.2 / Mj rc.1 rc.2
    refine ⟨a_j, ?_⟩
    rw [mk_smul_matProj, sourceAtlas_chart, gl_smul_matProj_mk]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨Units.mk0 (Mj rc.1 rc.2) hpiv, ?_⟩
    rw [hG_inv]
    ext r s
    simp only [Units.smul_def, Units.val_mk0, Matrix.smul_apply, smul_eq_mul, matOf,
      Matrix.of_apply]
    by_cases h : finProdFinEquiv (m := 3) (n := 4) (r, s) = p.2.2 j
    · rw [h, homog_same, mul_one]
      have hrc : (r, s) = rc := by
        dsimp only [rc]; rw [← h, Equiv.symm_apply_apply]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      rfl
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
      rw [← hk, homog_succAbove]
      simp only [a_j, hk, Equiv.symm_apply_apply]
      exact mul_div_cancel₀ _ hpiv
  choose a_c ha_c using hex_cam
  let x : SliceVar n ι j₀ j₁ → F := Sum.elim z (Sum.elim (fun ik => a_w ik.1 ik.2) (fun jk => a_c jk.1 jk.2))
  refine ⟨g, x, Prod.ext ?_ ?_⟩
  · funext i
    change g • lineChart (p.2.1 i) (fun k => y (.inl (i, k))) =
      lineChart (p.2.1 i) (fun k => a_w i k)
    exact ha_w i
  · funext j
    change g • ((sourceAtlas F n ι).chart c y).2 j =
      Projectivization.mk F (chartMat c (sliceEmbed p x) j) _
    by_cases h0 : j = j₀
    · subst h0
      rw [mk_smul_matProj, sourceAtlas_chart, gl_smul_matProj_mk]
      refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2
        ⟨Units.mk0 _ (mul_ne_zero hD0y (pow_ne_zero 2 hD1y)), ?_⟩
      rw [Units.smul_def, Units.val_mk0, hG_inv, chartMat_sliceEmbed_fst]
      have hHy : Hy = satH1 (chartMat c y j) * satH2 p.1 C₁' := hH y
      rw [hHy, ← Matrix.mul_assoc, mul_satH1, Matrix.smul_mul, sliceMat1_mul_satH2, smul_smul]
    · by_cases h1 : j = j₁
      · subst h1
        rw [mk_smul_matProj, sourceAtlas_chart, gl_smul_matProj_mk]
        refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2
          ⟨Units.mk0 _ (mul_ne_zero hD1y hD2y), ?_⟩
        rw [Units.smul_def, Units.val_mk0, hG_inv, chartMat_sliceEmbed_snd hj p x]
        exact hC1_eq.symm
      · rw [ha_c ⟨j, h0, h1⟩]
        refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨1, ?_⟩
        rw [one_smul, chartMat_sliceEmbed_rest p x ⟨j, h0, h1⟩]
        rfl

/-- A `PGL(4, F)`-invariant proper closed subset of `Source F n ι` cannot contain the full image
of any slice `sliceSource p`. -/
theorem not_range_sliceSource_subset_of_isPGLInvariant [Infinite F]
    {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (p : SlicePivot n ι j₀ j₁)
    {Z : Set (Source F n ι)} (hZ_closed : IsClosed[(sourceAtlas F n ι).topology] Z)
    (hZ_inv : IsPGLInvariant Z) (hZ_proper : Z ≠ Set.univ) :
    ¬ Set.range (sliceSource p) ⊆ Z := by
  intro hsub
  obtain ⟨O, hO_open, hO_ne, hO_sat⟩ := exists_open_saturation_slice (F := F) hj p
  have hO_sub : O ⊆ (sourceAtlas F n ι).chart (sourcePivotOfSlice p) ⁻¹' Z := by
    intro y hy
    obtain ⟨g, x, hgx⟩ := hO_sat y hy
    have hmem : g • (sourceAtlas F n ι).chart (sourcePivotOfSlice p) y ∈ Z := by
      rw [hgx]; exact hsub ⟨x, rfl⟩
    simpa using hZ_inv g⁻¹ _ hmem
  have hO_img_open : IsOpen[(sourceAtlas F n ι).topology]
      ((sourceAtlas F n ι).chart (sourcePivotOfSlice p) '' O) :=
    (sourceAtlas F n ι).isOpen_chart_image _ hO_open
  have hO_img_ne : ((sourceAtlas F n ι).chart (sourcePivotOfSlice p) '' O).Nonempty :=
    hO_ne.image _
  have hO_img_sub : (sourceAtlas F n ι).chart (sourcePivotOfSlice p) '' O ⊆ Z := by
    rintro _ ⟨y, hy, rfl⟩; exact hO_sub hy
  have hdense := dense_of_isOpen_source hO_img_open hO_img_ne
  have huniv : Z = Set.univ := by
    let := (sourceAtlas F n ι).topology
    rw [← Set.univ_subset_iff, ← hdense.closure_eq]
    exact closure_minimal hO_img_sub hZ_closed
  exact hZ_proper huniv

/-- **Slice dimension drop for invariant proper closed sets**: for any `PGL(4, F)`-invariant proper
closed subset `Z ⊂ Source F n ι` and any slice pivot `p`, the preimage `sliceSource p ⁻¹' Z` has
Zariski dimension strictly less than `4n + 11m - 15` (hence `≤ 4n + 11m - 16`). -/
theorem zdim_preimage_sliceSource_lt [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (p : SlicePivot n ι j₀ j₁) {Z : Set (Source F n ι)}
    (hZ_closed : IsClosed[(sourceAtlas F n ι).topology] Z)
    (hZ_inv : IsPGLInvariant Z) (hZ_proper : Z ≠ Set.univ) :
    Zariski.zdim (sliceSource p ⁻¹' Z) < 4 * n + 11 * Fintype.card ι - 15 := by
  have h2 := two_le_card_of_ne hj
  rcases (sliceSource p ⁻¹' Z).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Zariski.zdim_empty]; omega
  have hnot_univ : sliceSource p ⁻¹' Z ≠ Set.univ := fun heq =>
    not_range_sliceSource_subset_of_isPGLInvariant hj p hZ_closed hZ_inv hZ_proper
      (by rintro _ ⟨x, rfl⟩; have : x ∈ sliceSource p ⁻¹' Z := heq ▸ Set.mem_univ x; exact this)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ sliceSource p ⁻¹' Z := by
    by_contra! hall; exact hnot_univ (Set.eq_univ_of_forall hall)
  have hcl : IsClosed[Zariski.zariskiTopology (SliceVar n ι j₀ j₁) F] (sliceSource p ⁻¹' Z) := by
    let := zariski F (SliceVar n ι j₀ j₁)
    let := (sourceAtlas F n ι).topology
    exact hZ_closed.preimage (continuous_sliceSource p)
  have hnot_mem_cl : x₀ ∉ Zariski.zClosure (sliceSource p ⁻¹' Z) := by
    rwa [Zariski.isClosed_iff.1 hcl]
  obtain ⟨g, hg_mem, hg_x0⟩ : ∃ g ∈ vanishingIdeal F (sliceSource p ⁻¹' Z),
      eval x₀ g ≠ 0 := by
    by_contra! h0
    apply hnot_mem_cl
    intro g hg; simpa [aeval_eq_eval] using h0 g hg
  have hg_not_univ : g ∉ vanishingIdeal F (Set.univ : Set (SliceVar n ι j₀ j₁ → F)) :=
    Zariski.notMem_vanishingIdeal.2 ⟨x₀, trivial, hg_x0⟩
  have hlt := Zariski.zdim_lt_of_relation Zariski.isIrred_univ hne
    (fun x _ g hg => hg x (Set.mem_univ x)) hg_mem hg_not_univ
  rwa [Zariski.zdim_univ, Nat.card_eq_fintype_card, card_sliceVar hj] at hlt

theorem zdim_preimage_sliceSource_le [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (p : SlicePivot n ι j₀ j₁) {Z : Set (Source F n ι)}
    (hZ_closed : IsClosed[(sourceAtlas F n ι).topology] Z)
    (hZ_inv : IsPGLInvariant Z) (hZ_proper : Z ≠ Set.univ) :
    Zariski.zdim (sliceSource p ⁻¹' Z) ≤ 4 * n + 11 * Fintype.card ι - 16 := by
  have h := zdim_preimage_sliceSource_lt hj p hZ_closed hZ_inv hZ_proper
  have h2 := two_le_card_of_ne hj
  omega

end Saturation

/-! ### Observation map on the slice, bad-image dimension bound, and Lemma 4 -/

section Lifts

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Numerator polynomials of the ordered observation map from slice pivot `p` to target chart `q`. -/
def sliceNum {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3) :
    ImageVar n ι → MvPolynomial (SliceVar n ι j₀ j₁) F := fun v =>
  chartImage (sourcePivotOfSlice p) (sliceEmbedPoly p) v.1 v.2.1 ((q v.1 v.2.1).succAbove v.2.2)

/-- Denominator polynomials of the ordered observation map from slice pivot `p` to target chart `q`. -/
def sliceDen {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3) :
    ImageVar n ι → MvPolynomial (SliceVar n ι j₀ j₁) F := fun v =>
  chartImage (sourcePivotOfSlice p) (sliceEmbedPoly p) v.1 v.2.1 (q v.1 v.2.1)

/-- The domain of slice points `x` representing valid scenes whose ordered images lie in target
chart `q`. -/
def sliceDom {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3) :
    Set (SliceVar n ι j₀ j₁ → F) :=
  {x | sliceSource p x ∈ validSet F n ι ∧
    ∀ j i, chartImage (sourcePivotOfSlice p) (sliceEmbed p x) j i (q j i) ≠ 0}

omit [Fintype ι] in
theorem eval_sliceNum {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3)
    (x : SliceVar n ι j₀ j₁ → F) (v : ImageVar n ι) :
    eval x (sliceNum p q v) =
      chartImage (sourcePivotOfSlice p) (sliceEmbed p x) v.1 v.2.1 ((q v.1 v.2.1).succAbove v.2.2) := by
  have h := congrFun (map_chartImage (eval x) (sourcePivotOfSlice p) (sliceEmbedPoly p) v.1 v.2.1)
    ((q v.1 v.2.1).succAbove v.2.2)
  have he : eval x ∘ sliceEmbedPoly p = sliceEmbed p x := polyMap_sliceEmbedPoly p x
  simpa [sliceNum, he] using h

omit [Fintype ι] in
theorem eval_sliceDen {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3)
    (x : SliceVar n ι j₀ j₁ → F) (v : ImageVar n ι) :
    eval x (sliceDen p q v) =
      chartImage (sourcePivotOfSlice p) (sliceEmbed p x) v.1 v.2.1 (q v.1 v.2.1) := by
  have h := congrFun (map_chartImage (eval x) (sourcePivotOfSlice p) (sliceEmbedPoly p) v.1 v.2.1)
    (q v.1 v.2.1)
  have he : eval x ∘ sliceEmbedPoly p = sliceEmbed p x := polyMap_sliceEmbedPoly p x
  simpa [sliceDen, he] using h

theorem eval_sliceDen_ne_zero {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3)
    {x : SliceVar n ι j₀ j₁ → F} (hx : x ∈ sliceDom p q) (v : ImageVar n ι) :
    eval x (sliceDen p q v) ≠ 0 := by
  rw [eval_sliceDen]; exact hx.2 v.1 v.2.1

/-- On a slice point `x`, the ordered image of the corresponding scene lies in chart `q` with
coordinates `y` if and only if `x ∈ sliceDom p q` and `ratMap (sliceNum p q) (sliceDen p q) x = y`. -/
theorem ordered_eq_chart_iff_slice {j₀ j₁ : ι} (p : SlicePivot n ι j₀ j₁) (q : ι → Fin n → Fin 3)
    {s : Scene F n ι} {x : SliceVar n ι j₀ j₁ → F} (hs : s.toSource = sliceSource p x)
    (y : ImageVar n ι → F) :
    s.ordered = (imageAtlas F n ι).chart q y ↔
      x ∈ sliceDom p q ∧ Zariski.ratMap (sliceNum p q) (sliceDen p q) x = y := by
  rw [ordered_eq_chart_iff hs q y]
  constructor
  · intro h
    have hdom : x ∈ sliceDom p q := ⟨⟨s, hs⟩, fun j i => (h j i).1⟩
    refine ⟨hdom, funext fun ⟨j, i, k⟩ => ?_⟩
    simp only [Zariski.ratMap, eval_sliceNum, eval_sliceDen]
    rw [div_eq_iff (h j i).1]
    exact (h j i).2 k |>.symm
  · rintro ⟨hdom, rfl⟩ j i
    refine ⟨hdom.2 j i, fun k => ?_⟩
    simp only [Zariski.ratMap, eval_sliceNum, eval_sliceDen]
    exact div_mul_cancel₀ _ (hdom.2 j i)

/-- The ordered images of valid scenes in `E ⊆ Source` whose cameras `j₀, j₁` have distinct
centers. -/
def distinctCenterImage (j₀ j₁ : ι) (E : Set (Source F n ι)) : Set (OrderedData F n ι) :=
  {h | ∃ s : Scene F n ι, s.toSource ∈ E ∧ (s.camera j₀).center ≠ (s.camera j₁).center ∧
    s.ordered = h}

/-- In any target chart `q`, `distinctCenterImage j₀ j₁ E` for a `PGL(4, F)`-invariant set `E` is
covered by the finite union over slice pivots `p` of the `ratMap` images of
`sliceDom p q ∩ sliceSource p ⁻¹' E`. -/
theorem distinctCenterImage_chart_subset_iUnion {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (q : ι → Fin n → Fin 3) {E : Set (Source F n ι)} (hE_inv : IsPGLInvariant E) :
    (imageAtlas F n ι).chart q ⁻¹' distinctCenterImage j₀ j₁ E ⊆
      ⋃ p : SlicePivot n ι j₀ j₁,
        Zariski.ratMap (sliceNum p q) (sliceDen p q) '' (sliceDom p q ∩ sliceSource p ⁻¹' E) := by
  rintro y ⟨s, hsE, hdist, hs_ord⟩
  obtain ⟨p, x, g, hgx⟩ := exists_sliceSource_of_distinct_centers hj hdist
  have hgs_ord : (g • s).ordered = (imageAtlas F n ι).chart q y := by
    rw [Scene.ordered_smul, hs_ord]
  obtain ⟨hx_dom, hrat⟩ := (ordered_eq_chart_iff_slice p q hgx y).1 hgs_ord
  have hxE : x ∈ sliceSource p ⁻¹' E := by
    change sliceSource p x ∈ E
    rw [← hgx, Scene.toSource_smul]
    exact hE_inv g s.toSource hsE
  exact Set.mem_iUnion.2 ⟨p, x, ⟨hx_dom, hxE⟩, hrat⟩

/-- **Bad-image dimension bound without dominance**: for any `PGL(4, F)`-invariant subset
`E ⊆ Source F n ι` whose closure in `Source` is proper, the ordered images of all distinct-center
scenes in `E` have Zariski dimension at most `4n + 11m - 16` in every target chart `q`.
No dominance or `dim V = 4n + 11m - 15` hypothesis is needed. -/
theorem zdim_distinctCenterImage_le [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (q : ι → Fin n → Fin 3) {E : Set (Source F n ι)}
    (hE_inv : IsPGLInvariant E)
    (hE_proper : @closure _ (sourceAtlas F n ι).topology E ≠ Set.univ) :
    Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹' distinctCenterImage j₀ j₁ E) ≤
      4 * n + 11 * Fintype.card ι - 16 := by
  let Z := @closure _ (sourceAtlas F n ι).topology E
  have hZ_closed : IsClosed[(sourceAtlas F n ι).topology] Z :=
    @isClosed_closure _ (sourceAtlas F n ι).topology E
  have hZ_inv : IsPGLInvariant Z := hE_inv.closure
  have hsub : (imageAtlas F n ι).chart q ⁻¹' distinctCenterImage j₀ j₁ E ⊆
      ⋃ p : SlicePivot n ι j₀ j₁,
        Zariski.ratMap (sliceNum p q) (sliceDen p q) '' (sliceDom p q ∩ sliceSource p ⁻¹' Z) := by
    refine (distinctCenterImage_chart_subset_iUnion hj q hE_inv).trans (Set.iUnion_mono fun p => ?_)
    exact Set.image_mono (Set.inter_subset_inter_right _ (Set.preimage_mono
      (@subset_closure _ (sourceAtlas F n ι).topology E)))
  refine Zariski.zdim_le_of_subset_iUnion hsub fun p => ?_
  have hden : ∀ x ∈ sliceDom p q ∩ sliceSource p ⁻¹' Z, ∀ v, eval x (sliceDen p q v) ≠ 0 :=
    fun x hx => eval_sliceDen_ne_zero p q hx.1
  exact (Zariski.zdim_image_le hden).trans
    ((Zariski.zdim_mono Set.inter_subset_right).trans
      (zdim_preimage_sliceSource_le hj p hZ_closed hZ_inv hE_proper))

/-- Scene-predicate version of the bad-image dimension bound without dominance. -/
theorem zdim_distinctCenterImage_scene_le [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (q : ι → Fin n → Fin 3) {B : Scene F n ι → Prop}
    (hB_inv : IsSceneInvariant B)
    (hB_proper : @closure _ (sourceAtlas F n ι).topology
      (Scene.toSource '' {s : Scene F n ι | B s}) ≠ Set.univ) :
    Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹'
      {h | ∃ s : Scene F n ι, B s ∧ (s.camera j₀).center ≠ (s.camera j₁).center ∧ s.ordered = h}) ≤
      4 * n + 11 * Fintype.card ι - 16 := by
  have heq : {h : OrderedData F n ι | ∃ s : Scene F n ι, B s ∧
      (s.camera j₀).center ≠ (s.camera j₁).center ∧ s.ordered = h} =
      distinctCenterImage j₀ j₁ (Scene.toSource '' {s : Scene F n ι | B s}) := by
    ext h
    simp only [distinctCenterImage, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨s, hsB, hdist, rfl⟩
      exact ⟨s, ⟨s, hsB, rfl⟩, hdist, rfl⟩
    · rintro ⟨s, ⟨s', hs'B, heq⟩, hdist, rfl⟩
      exact ⟨s, Scene.toSource_injective heq ▸ hs'B, hdist, rfl⟩
  rw [heq]
  exact zdim_distinctCenterImage_le hj q (isPGLInvariant_image_toSource_iff.2 hB_inv) hB_proper

/-- Upper bound `4n + 11m - 15` on the image dimension of all distinct-center scenes in any chart. -/
theorem zdim_distinctCenterImage_univ_le {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (q : ι → Fin n → Fin 3) :
    Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹' distinctCenterImage j₀ j₁ Set.univ) ≤
      4 * n + 11 * Fintype.card ι - 15 := by
  have hsub := distinctCenterImage_chart_subset_iUnion (F := F) (n := n) hj q
    (E := Set.univ) (fun _ _ _ => trivial)
  refine Zariski.zdim_le_of_subset_iUnion hsub fun p => ?_
  have hden : ∀ x ∈ sliceDom (F := F) p q ∩ sliceSource p ⁻¹' Set.univ,
      ∀ v, eval x (sliceDen p q v) ≠ 0 :=
    fun x hx => eval_sliceDen_ne_zero p q hx.1
  exact (Zariski.zdim_image_le hden).trans
    ((Zariski.zdim_le_card _).trans_eq (by rw [Nat.card_eq_fintype_card, card_sliceVar hj]))

/-- For `n ≥ 5` and at least two views (`j₀ ≠ j₁`), the ordered image variety `V_{n,m}` has
Zariski dimension at most `4n + 11m - 15`. -/
theorem zdim_orderedVariety_le [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (hn : 5 ≤ n) :
    (imageAtlas F n ι).zdim (orderedVariety F n ι) ≤ 4 * n + 11 * Fintype.card ι - 15 := by
  let := (imageAtlas F n ι).topology
  obtain ⟨q, hq⟩ := (imageAtlas F n ι).exists_chart_nonempty
    (isIrreducible_orderedVariety (F := F) (n := n) (ι := ι)).nonempty
  rw [(imageAtlas F n ι).zdim_eq_chart_zdim isIrreducible_orderedVariety hq]
  have hgen_dc : GenericOn (imageAtlas F n ι).topology
      {h | ∀ j₁' j₂' : ι, j₁' ≠ j₂' → ∀ τ : LinePerm n, ¬ HomographyRelated (h j₁') (h j₂' ∘ τ)}
      (orderedVariety F n ι) :=
    genericOn_distinct_centers_all_pairs hn
  have hgen_q := (imageAtlas F n ι).genericIn_preimage_chart q isIrreducible_orderedVariety hq
    hgen_dc
  have hirr_q := (imageAtlas F n ι).isIrred_preimage_chart q isIrreducible_orderedVariety hq
  -- Note `orderedImage` is dense in `orderedVariety`, so its chart preimage has the same closure
  -- and hence the same `zdim`.
  have hcl_img : Zariski.zClosure ((imageAtlas F n ι).chart q ⁻¹' orderedImage F n ι) =
      (imageAtlas F n ι).chart q ⁻¹' orderedVariety F n ι := by
    rw [(imageAtlas F n ι).zClosure_preimage_chart q (orderedImage F n ι)]
    rfl
  have hdim_img : Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹' orderedImage F n ι) =
      Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹' orderedVariety F n ι) := by
    rw [← Zariski.zdim_zClosure, hcl_img]
  have hirr_img : Zariski.IsIrred ((imageAtlas F n ι).chart q ⁻¹' orderedImage F n ι) := by
    rw [Zariski.IsIrred, ← Zariski.vanishingIdeal_zClosure, hcl_img]
    exact hirr_q
  have hgen_img : Zariski.GenericIn
      ((imageAtlas F n ι).chart q ⁻¹'
        {h | ∀ j₁' j₂' : ι, j₁' ≠ j₂' → ∀ τ : LinePerm n, ¬ HomographyRelated (h j₁') (h j₂' ∘ τ)})
      ((imageAtlas F n ι).chart q ⁻¹' orderedImage F n ι) := by
    obtain ⟨f, hf, hmem⟩ := hgen_q
    refine ⟨f, fun hf0 => hf ?_, fun y hy hy0 => hmem y (subset_orderedVariety hy) hy0⟩
    rwa [← hcl_img, Zariski.vanishingIdeal_zClosure]
  rw [← hdim_img, ← hgen_img.zdim_inter hirr_img]
  refine (Zariski.zdim_mono ?_).trans (zdim_distinctCenterImage_univ_le hj q)
  rintro y ⟨hnh, s, hs_ord⟩
  refine ⟨s, trivial, ?_, hs_ord⟩
  intro hcenter
  have hhr := homographyRelated_of_center_eq (s.valid j₀) (s.valid j₁) hcenter
  have := hnh j₀ j₁ hj 1
  rw [← hs_ord] at this
  exact this (by simpa [Function.comp_def, Scene.ordered] using hhr)

/-- **Excluding a bad invariant locus over any irreducible target variety `V` of dimension at least
`4n + 11m - 15`**: no dominance onto `OrderedData` is required. -/
theorem genericOn_compl_distinctCenterImage [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    {V : Set (OrderedData F n ι)} (hV : @IsIrreducible _ (imageAtlas F n ι).topology V)
    (hdim : 4 * n + 11 * Fintype.card ι - 15 ≤ (imageAtlas F n ι).zdim V)
    {E : Set (Source F n ι)} (hE_inv : IsPGLInvariant E)
    (hE_proper : @closure _ (sourceAtlas F n ι).topology E ≠ Set.univ) :
    GenericOn (imageAtlas F n ι).topology (distinctCenterImage j₀ j₁ E)ᶜ V := by
  let := (imageAtlas F n ι).topology
  have h2 := two_le_card_of_ne hj
  obtain ⟨q, hq⟩ := (imageAtlas F n ι).exists_chart_nonempty hV.nonempty
  let Vq := (imageAtlas F n ι).chart q ⁻¹' V
  have hVq_dim : 4 * n + 11 * Fintype.card ι - 15 ≤ Zariski.zdim Vq := by
    rwa [← (imageAtlas F n ι).zdim_eq_chart_zdim hV hq]
  have hlt : Zariski.zdim ((imageAtlas F n ι).chart q ⁻¹' distinctCenterImage j₀ j₁ E) <
      Zariski.zdim Vq := by
    have hle := zdim_distinctCenterImage_le hj q hE_inv hE_proper
    omega
  have hgen := Zariski.genericIn_compl_of_zdim_lt hlt
  exact (imageAtlas F n ι).genericOn_of_chart_genericIn q hgen

/-- Any `PGL(4, F)`-invariant generic condition on `validSet F n ι` has a bad complement with
proper closure in `Source F n ι`. -/
theorem closure_validSet_sdiff_ne_univ [Infinite F] {U : Set (Source F n ι)}
    (hU : GenericOn (sourceAtlas F n ι).topology U (validSet F n ι)) :
    @closure _ (sourceAtlas F n ι).topology (validSet F n ι \ U) ≠ Set.univ := by
  let := (sourceAtlas F n ι).topology
  obtain ⟨O, hO_open, hne, hOU⟩ := hU
  have hdisj : validSet F n ι \ U ⊆ (validSet F n ι ∩ O)ᶜ := fun p ⟨hpv, hpU⟩ hpO =>
    hpU (hOU hpO)
  have hclosed : IsClosed (validSet F n ι ∩ O)ᶜ :=
    (isOpen_validSet.inter hO_open).isClosed_compl
  intro huniv
  obtain ⟨p, hp⟩ := hne
  have : p ∈ (validSet F n ι ∩ O)ᶜ :=
    (closure_minimal hdisj hclosed) (huniv ▸ Set.mem_univ p)
  exact this hp

/-- On `orderedVariety F n ι` with `n ≥ 5`, `j₀ ≠ j₁`, and `dim V ≥ 4n + 11m - 15`, any
`PGL(4, F)`-invariant generic condition `U` on `validSet F n ι` holds for EVERY valid ordered lift
over a generic point of `orderedVariety F n ι`. -/
theorem genericOn_forall_lift_mem [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (hn : 5 ≤ n)
    (hdim : 4 * n + 11 * Fintype.card ι - 15 ≤ (imageAtlas F n ι).zdim (orderedVariety F n ι))
    {U : Set (Source F n ι)}
    (hU_inv : IsPGLInvariant (validSet F n ι ∩ U))
    (hU_gen : GenericOn (sourceAtlas F n ι).topology U (validSet F n ι)) :
    GenericOn (imageAtlas F n ι).topology
      {h | ∀ s : Scene F n ι, s.ordered = h → s.toSource ∈ U}
      (orderedVariety F n ι) := by
  let E := validSet F n ι \ U
  have hE_inv : IsPGLInvariant E := by
    have : E = validSet F n ι \ (validSet F n ι ∩ U) := by ext p; simp [E]
    rw [this]; exact isPGLInvariant_validSet.sdiff hU_inv
  have hE_proper : @closure _ (sourceAtlas F n ι).topology E ≠ Set.univ :=
    closure_validSet_sdiff_ne_univ hU_gen
  have h1 := genericOn_distinct_centers_all_pairs (F := F) (ι := ι) hn
  have h2 := genericOn_compl_distinctCenterImage hj isIrreducible_orderedVariety hdim hE_inv hE_proper
  refine (h1.inter isIrreducible_orderedVariety h2).mono ?_
  rintro h ⟨-, hnh, hnotE⟩ s hs_ord
  by_contra hsU
  apply hnotE
  refine ⟨s, ⟨⟨s, rfl⟩, hsU⟩, ?_, hs_ord⟩
  intro hcenter
  have hhr := homographyRelated_of_center_eq (s.valid j₀) (s.valid j₁) hcenter
  have := hnh j₀ j₁ hj 1
  rw [← hs_ord] at this
  exact this (by simpa [Function.comp_def, Scene.ordered] using hhr)

/-- The set of `PGL(4, F)`-classes of valid ordered scenes projecting to `h`. -/
def orderedSceneClassLifts (h : OrderedData F n ι) : Set (OrderedSceneClass F n ι) :=
  {C | ∃ s : Scene F n ι, Quotient.mk (MulAction.orbitRel PGL(4, F) (Scene F n ι)) s = C ∧
    s.ordered = h}

/-- The set of `PGL(4, F)`-classes of ordered worlds projecting to `h`. -/
def orderedWorldClassLifts (h : OrderedData F n ι) : Set (OrderedWorldClass F n) :=
  {W | ∃ s : Scene F n ι, Quotient.mk (MulAction.orbitRel PGL(4, F) (World F n)) s.world = W ∧
    s.ordered = h}

/-- The set of unlabeled scene classes (up to `PGL(4, F)` and common renaming) projecting to `h`. -/
def sceneClassLifts (h : OrderedData F n ι) : Set (SceneClass F n ι) :=
  {C | ∃ s : Scene F n ι, s.toClass = C ∧ s.ordered = h}

/-- The set of unlabeled world classes (up to `PGL(4, F)` and renaming) projecting to `h`. -/
def worldClassLifts (h : OrderedData F n ι) : Set (WorldClass F n) :=
  {W | ∃ s : Scene F n ι, s.world.toClass = W ∧ s.ordered = h}

omit [Fintype ι] [DecidableEq ι] in
theorem finite_orderedWorldClassLifts_of_finite {h : OrderedData F n ι}
    (hf : (orderedSceneClassLifts h).Finite) : (orderedWorldClassLifts h).Finite := by
  let proj : OrderedSceneClass F n ι → OrderedWorldClass F n :=
    Quotient.lift (fun s => Quotient.mk (MulAction.orbitRel PGL(4, F) (World F n)) s.world)
      fun s₁ s₂ ⟨g, hg⟩ => Quotient.sound ⟨g, congrArg Scene.world hg⟩
  refine (hf.image proj).subset ?_
  rintro W ⟨s, rfl, hs⟩
  exact ⟨Quotient.mk _ s, ⟨s, rfl, hs⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem finite_sceneClassLifts_of_finite {h : OrderedData F n ι}
    (hf : (orderedSceneClassLifts h).Finite) : (sceneClassLifts h).Finite := by
  let proj : OrderedSceneClass F n ι → SceneClass F n ι :=
    Quotient.lift Scene.toClass fun s₁ s₂ ⟨g, hg⟩ =>
      Quotient.sound ⟨g⁻¹, 1, by rw [Scene.rename_one, ← hg, inv_smul_smul]⟩
  refine (hf.image proj).subset ?_
  rintro C ⟨s, rfl, hs⟩
  exact ⟨Quotient.mk _ s, ⟨s, rfl, hs⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem finite_worldClassLifts_of_finite {h : OrderedData F n ι}
    (hf : (orderedSceneClassLifts h).Finite) : (worldClassLifts h).Finite := by
  let proj : OrderedSceneClass F n ι → WorldClass F n :=
    Quotient.lift (fun s => s.world.toClass) fun s₁ s₂ ⟨g, hg⟩ =>
      Quotient.sound ⟨g⁻¹, 1, by
        have hw : g • s₂.world = s₁.world := congrArg Scene.world hg
        simp [← hw]⟩
  refine (hf.image proj).subset ?_
  rintro W ⟨s, rfl, hs⟩
  exact ⟨Quotient.mk _ s, ⟨s, rfl, hs⟩, rfl⟩

/-- **Finiteness of projective classes of all valid ordered lifts (equal-dimension case)**:
when `n ≥ 5`, `j₀ ≠ j₁`, and `dim V_{n,m} ≥ 4n + 11m - 15` (equivalently `= 4n + 11m - 15`),
over a general point `h ∈ V_{n,m}` there are finitely many `PGL(4, F)`-classes of valid ordered
lifts of `h`. -/
theorem genericOn_finite_orderedSceneClassLifts [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁)
    (hn : 5 ≤ n)
    (hdim : 4 * n + 11 * Fintype.card ι - 15 ≤ (imageAtlas F n ι).zdim (orderedVariety F n ι)) :
    GenericOn (imageAtlas F n ι).topology
      {h | (orderedSceneClassLifts h).Finite}
      (orderedVariety F n ι) := by
  classical
  let := (imageAtlas F n ι).topology
  obtain ⟨q, hq⟩ := (imageAtlas F n ι).exists_chart_nonempty
    (isIrreducible_orderedVariety (F := F) (n := n) (ι := ι)).nonempty
  let Vq := (imageAtlas F n ι).chart q ⁻¹' orderedVariety F n ι
  have hVq_irred : Zariski.IsIrred Vq :=
    (imageAtlas F n ι).isIrred_preimage_chart q isIrreducible_orderedVariety hq
  have hVq_dim : 4 * n + 11 * Fintype.card ι - 15 ≤ Zariski.zdim Vq := by
    rwa [← (imageAtlas F n ι).zdim_eq_chart_zdim isIrreducible_orderedVariety hq]
  have hden : ∀ (p : SlicePivot n ι j₀ j₁), ∀ x ∈ sliceDom (F := F) p q,
      ∀ v, eval x (sliceDen p q v) ≠ 0 :=
    fun p x hx => eval_sliceDen_ne_zero p q hx
  have hle : ∀ (p : SlicePivot n ι j₀ j₁), Zariski.zdim (sliceDom (F := F) p q) ≤ Zariski.zdim Vq :=
    fun p => ((Zariski.zdim_le_card (sliceDom (F := F) p q)).trans_eq
      (by rw [Nat.card_eq_fintype_card, card_sliceVar hj])).trans hVq_dim
  have hfin_q : Zariski.GenericIn
      {y | ∀ p : SlicePivot n ι j₀ j₁,
        {x ∈ sliceDom (F := F) p q | Zariski.ratMap (sliceNum p q) (sliceDen p q) x = y}.Finite} Vq :=
    Zariski.genericIn_forall_finite_fiber hden hVq_irred hle
  -- Upgrade to `orderedVariety F n ι` and intersect with distinct centers.
  let U_fin : Set (OrderedData F n ι) :=
    (imageAtlas F n ι).chart q ''
      {y | ∀ p : SlicePivot n ι j₀ j₁,
        {x ∈ sliceDom (F := F) p q | Zariski.ratMap (sliceNum p q) (sliceDen p q) x = y}.Finite}
  have hgen_fin : GenericOn (imageAtlas F n ι).topology U_fin (orderedVariety F n ι) := by
    refine (imageAtlas F n ι).genericOn_of_chart_genericIn q (hfin_q.mono ?_)
    rintro y ⟨hy, -⟩
    exact ⟨y, hy, rfl⟩
  have hgen_dc := genericOn_distinct_centers_all_pairs (F := F) (ι := ι) hn
  refine (hgen_fin.inter isIrreducible_orderedVariety hgen_dc).mono ?_
  rintro h ⟨-, ⟨y, hy_fin, rfl⟩, hnh⟩
  -- For each pivot `p`, map points of the finite fiber in `sliceDom p q` to `OrderedSceneClass`.
  let fiber (p : SlicePivot n ι j₀ j₁) : Set (SliceVar n ι j₀ j₁ → F) :=
    {x ∈ sliceDom (F := F) p q | Zariski.ratMap (sliceNum p q) (sliceDen p q) x = y}
  let toClass (p : SlicePivot n ι j₀ j₁) (x : SliceVar n ι j₀ j₁ → F) :
      Set (OrderedSceneClass F n ι) :=
    {C | ∃ s : Scene F n ι, s.toSource = sliceSource p x ∧
      Quotient.mk (MulAction.orbitRel PGL(4, F) (Scene F n ι)) s = C}
  have hsub_union : orderedSceneClassLifts ((imageAtlas F n ι).chart q y) ⊆
      ⋃ p : SlicePivot n ι j₀ j₁, ⋃ x ∈ fiber p, toClass p x := by
    rintro C ⟨s, rfl, hs_ord⟩
    have hdist : (s.camera j₀).center ≠ (s.camera j₁).center := fun hcenter => by
      have hhr := homographyRelated_of_center_eq (s.valid j₀) (s.valid j₁) hcenter
      have := hnh j₀ j₁ hj 1
      rw [← hs_ord] at this
      exact this (by simpa [Function.comp_def, Scene.ordered] using hhr)
    obtain ⟨p, x, g, hgx⟩ := exists_sliceSource_of_distinct_centers hj hdist
    have hgs_ord : (g • s).ordered = (imageAtlas F n ι).chart q y := by
      rw [Scene.ordered_smul, hs_ord]
    have hx_fib : x ∈ fiber p := (ordered_eq_chart_iff_slice p q hgx y).1 hgs_ord
    refine Set.mem_iUnion.2 ⟨p, Set.mem_iUnion₂.2 ⟨x, hx_fib, g • s, hgx, ?_⟩⟩
    exact Quotient.sound ⟨g, rfl⟩
  have hcard_toClass (p : SlicePivot n ι j₀ j₁) (x : SliceVar n ι j₀ j₁ → F) :
      (toClass p x).Finite := by
    rcases (toClass p x).eq_empty_or_nonempty with hemp | ⟨C₀, s₀, hs₀, rfl⟩
    · rw [hemp]; exact Set.finite_empty
    · refine (Set.finite_singleton
        (Quotient.mk (MulAction.orbitRel PGL(4, F) (Scene F n ι)) s₀)).subset ?_
      rintro C ⟨s, hs, rfl⟩
      rw [Set.mem_singleton_iff]
      have : s = s₀ := Scene.toSource_injective (hs.trans hs₀.symm)
      rw [this]
  refine (Set.finite_iUnion fun p => (hy_fin p).biUnion fun x _ => hcard_toClass p x).subset
    hsub_union

/-- **Lemma 4 (`lem:generic`, full statement on `Source`)**:
Suppose `n ≥ 5`, `j₀ ≠ j₁` (so `m ≥ 2`), and `dim V_{n,m} ≥ 4n + 11m - 15` (equivalently
`dim V_{n,m} = 4n + 11m - 15`). Given any finite family `U : κ → Set (Source F n ι)` of
`PGL(4, F)`-invariant generic conditions on `validSet F n ι` (in particular any finite list of
`PGL(4, F)`-invariant dense open sets), over a general point `h ∈ orderedVariety F n ι`:
1. There are finitely many `PGL(4, F)`-classes of valid ordered lifts of `h` (hence also finitely
   many `OrderedWorldClass`, `SceneClass`, and `WorldClass` lifts).
2. Every valid ordered lift `s` of `h` has pairwise distinct camera centers (and trivial
   `PGL(4, F)`-stabilizer) and satisfies `s.toSource ∈ U k` for every `k : κ`. -/
theorem genericOn_lifts_control [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (hn : 5 ≤ n)
    (hdim : 4 * n + 11 * Fintype.card ι - 15 ≤ (imageAtlas F n ι).zdim (orderedVariety F n ι))
    {κ : Type*} [Finite κ] {U : κ → Set (Source F n ι)}
    (hU_inv : ∀ k, IsPGLInvariant (validSet F n ι ∩ U k))
    (hU_gen : ∀ k, GenericOn (sourceAtlas F n ι).topology (U k) (validSet F n ι)) :
    GenericOn (imageAtlas F n ι).topology
      {h | (orderedSceneClassLifts h).Finite ∧
        ∀ s : Scene F n ι, s.ordered = h →
          (∀ j₁' j₂' : ι, j₁' ≠ j₂' → (s.camera j₁').center ≠ (s.camera j₂').center) ∧
          (∀ g : PGL(4, F), g • s = s → g = 1) ∧
          ∀ k : κ, s.toSource ∈ U k}
      (orderedVariety F n ι) := by
  have hirr := isIrreducible_orderedVariety (F := F) (n := n) (ι := ι)
  have hfin := genericOn_finite_orderedSceneClassLifts hj hn hdim
  have hdc := genericOn_distinct_centers_all_pairs (F := F) (ι := ι) hn
  have hU : GenericOn (imageAtlas F n ι).topology
      (⋂ k : κ, {h | ∀ s : Scene F n ι, s.ordered = h → s.toSource ∈ U k})
      (orderedVariety F n ι) :=
    GenericOn.iInter hirr fun k => genericOn_forall_lift_mem hj hn hdim (hU_inv k) (hU_gen k)
  refine ((hfin.inter hirr hdc).inter hirr hU).mono ?_
  rintro h ⟨-, ⟨hfin_h, hnh⟩, hmem_all⟩
  refine ⟨hfin_h, fun s hs_ord => ?_⟩
  have hdist : ∀ j₁' j₂' : ι, j₁' ≠ j₂' → (s.camera j₁').center ≠ (s.camera j₂').center :=
    fun j₁' j₂' hne hcenter => by
      have hhr := homographyRelated_of_center_eq (s.valid j₁') (s.valid j₂') hcenter
      have := hnh j₁' j₂' hne 1
      rw [← hs_ord] at this
      exact this (by simpa [Function.comp_def, Scene.ordered] using hhr)
  refine ⟨hdist, fun g hg => eq_one_of_smul_scene_eq (hdist j₀ j₁ hj) hg, fun k => ?_⟩
  exact Set.mem_iInter.1 hmem_all k s hs_ord

/-- **Lemma 4 (`lem:generic`, `Scene`-predicate version)**. -/
theorem genericOn_lifts_control_scene [Infinite F] {j₀ j₁ : ι} (hj : j₀ ≠ j₁) (hn : 5 ≤ n)
    (hdim : 4 * n + 11 * Fintype.card ι - 15 ≤ (imageAtlas F n ι).zdim (orderedVariety F n ι))
    {κ : Type*} [Finite κ] {P : κ → Scene F n ι → Prop}
    (hP_inv : ∀ k, IsSceneInvariant (P k))
    (hP_gen : ∀ k, GenericOn (sourceAtlas F n ι).topology
      (Scene.toSource '' {s : Scene F n ι | P k s}) (validSet F n ι)) :
    GenericOn (imageAtlas F n ι).topology
      {h | (orderedSceneClassLifts h).Finite ∧
        ∀ s : Scene F n ι, s.ordered = h →
          (∀ j₁' j₂' : ι, j₁' ≠ j₂' → (s.camera j₁').center ≠ (s.camera j₂').center) ∧
          (∀ g : PGL(4, F), g • s = s → g = 1) ∧
          ∀ k : κ, P k s}
      (orderedVariety F n ι) := by
  have hU_inv (k : κ) : IsPGLInvariant
      (validSet F n ι ∩ (Scene.toSource '' {s : Scene F n ι | P k s})) :=
    isPGLInvariant_validSet.inter (isPGLInvariant_image_toSource_iff.2 (hP_inv k))
  refine (genericOn_lifts_control hj hn hdim hU_inv hP_gen).mono ?_
  rintro h ⟨-, hfin, hall⟩
  refine ⟨hfin, fun s hs => ?_⟩
  obtain ⟨hdist, hstab, hmem⟩ := hall s hs
  refine ⟨hdist, hstab, fun k => ?_⟩
  obtain ⟨s', hs', heq⟩ := hmem k
  exact Scene.toSource_injective heq ▸ hs'

/-- **Lemma 4 (`lem:generic`) specialized to `ι = Fin m` with `2 ≤ m`**. -/
theorem genericOn_lifts_control_fin [Infinite F] {n m : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m)
    (hdim : 4 * n + 11 * m - 15 ≤ (imageAtlas F n (Fin m)).zdim (orderedVariety F n (Fin m)))
    {κ : Type*} [Finite κ] {U : κ → Set (Source F n (Fin m))}
    (hU_inv : ∀ k, IsPGLInvariant (validSet F n (Fin m) ∩ U k))
    (hU_gen : ∀ k, GenericOn (sourceAtlas F n (Fin m)).topology (U k) (validSet F n (Fin m))) :
    GenericOn (imageAtlas F n (Fin m)).topology
      {h | (orderedSceneClassLifts h).Finite ∧
        ∀ s : Scene F n (Fin m), s.ordered = h →
          (∀ j₁' j₂' : Fin m, j₁' ≠ j₂' → (s.camera j₁').center ≠ (s.camera j₂').center) ∧
          (∀ g : PGL(4, F), g • s = s → g = 1) ∧
          ∀ k : κ, s.toSource ∈ U k}
      (orderedVariety F n (Fin m)) := by
  have hj : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hdim' : 4 * n + 11 * Fintype.card (Fin m) - 15 ≤
      (imageAtlas F n (Fin m)).zdim (orderedVariety F n (Fin m)) := by
    simpa using hdim
  exact genericOn_lifts_control hj hn hdim' hU_inv hU_gen

/-- **Lemma 4 (`lem:generic`) specialized to the dominant case (`V_{n,m} = Set.univ`,
`4n + 11m - 15 ≤ 2nm`)**, directly covering minimal problems such as `(n, m) = (6, 9), (7, 5),
(8, 4), (9, 3)`. -/
theorem genericOn_lifts_control_dominant [Infinite F] {n m : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m)
    (hdom : orderedVariety F n (Fin m) = Set.univ)
    (hnum : 4 * n + 11 * m - 15 ≤ 2 * n * m)
    {κ : Type*} [Finite κ] {U : κ → Set (Source F n (Fin m))}
    (hU_inv : ∀ k, IsPGLInvariant (validSet F n (Fin m) ∩ U k))
    (hU_gen : ∀ k, GenericOn (sourceAtlas F n (Fin m)).topology (U k) (validSet F n (Fin m))) :
    GenericOn (imageAtlas F n (Fin m)).topology
      {h | (orderedSceneClassLifts h).Finite ∧
        ∀ s : Scene F n (Fin m), s.ordered = h →
          (∀ j₁' j₂' : Fin m, j₁' ≠ j₂' → (s.camera j₁').center ≠ (s.camera j₂').center) ∧
          (∀ g : PGL(4, F), g • s = s → g = 1) ∧
          ∀ k : κ, s.toSource ∈ U k}
      Set.univ := by
  have hdim : 4 * n + 11 * m - 15 ≤ (imageAtlas F n (Fin m)).zdim (orderedVariety F n (Fin m)) := by
    rw [orderedVariety_zdim_eq_of_eq_univ hdom, Fintype.card_fin]
    exact hnum
  have hres := genericOn_lifts_control_fin hn hm hdim hU_inv hU_gen
  rwa [hdom] at hres

end Lifts

end Unlabeled
