module

public import Unlabeled.Tests
public import Unlabeled.Generic
public import Unlabeled.ImageDimension
public import Unlabeled.OpenBox
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Image coordinate projections and separating equations (§5, Separating)

Connects the complex analytic full-rank tests of `Unlabeled.Tests` (Tests) with `Unlabeled.OpenBox`
(OpenBox) and `Unlabeled.ImageDimension` (ImageDimension) to obtain:

1. **Analytic submersion → algebraic independence & image dimension lower bound** (for Separating and
   PartialEight, including partial projections omitting observation rows):
   * `hasStrictFDerivAt_eval`, `hasStrictFDerivAt_ratMap`
   * `exists_open_subset_image_ratMap_of_surjective`, `vanishingIdeal_image_eq_bot_of_surjective`
   * `card_le_zdim_image_of_surjective_proj`, `finrank_fderiv_le_zdim_image`,
     `finrank_fderiv_proj_le_zdim_proj`, `finrank_fderiv_proj_le_zdim_proj_of_eqOn`
2. **Separating minimal equations and nonvanishing partial derivatives**:
   * `exists_separating_equation`, `exists_separating_system`: over any field of characteristic
     zero, given an irreducible `V` of dimension `≤ |κ|` on which coordinates `π : κ → τ` are
     algebraically independent, each remaining coordinate `i ∉ range π` satisfies a minimal-degree
     equation `F_i(p, z_i) = 0` on `V` whose partial derivative `∂F_i/∂z_i` does not vanish
     identically on `V`, and whose product `H` defines a nonempty Zariski-open subset of `V`.
   * `separatingMap`, `hasStrictFDerivAt_separatingMap`, `bijective_fderiv_separatingMap`: on
     `D(H)`, `(p, z) ↦ (p, F)` has bijective strict Fréchet derivative (ready for Branches).
3. **Normalized imaging dimension `dim V = 68, 61` and separating systems for `(7, 5)` and `(8, 4)`**:
   * `exists_open_normalizable`, `zdim_orderedVariety_le_normCard`
   * `zdim_orderedVariety_seven_five` (`= 68`), `zdim_orderedVariety_eight_four` (`= 61`)
   * `exists_separating_seven_five`, `exists_separating_eight_four`

Does not pre-empt Lifts equal-dimension lift control or Branches local branch matching.
-/

@[expose] public noncomputable section

open MvPolynomial Module Topology Unlabeled.Jets Unlabeled.Tests
open scoped Matrix MatrixGroups

namespace Unlabeled

namespace Separating

/-! ### Section 1: Strict derivatives and submersion → algebraic independence / image dimension -/

section Submersion

variable {σ τ κ : Type*}

/-- Every complex polynomial `eval · p` has an explicit strict Fréchet derivative given by its
formal partial derivatives `pderiv i p`. -/
theorem hasStrictFDerivAt_eval [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    HasStrictFDerivAt (fun y : σ → ℂ => eval y p)
      (∑ i : σ, eval x (pderiv i p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i) x := by
  let pr (i : σ) : (σ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i
  change HasStrictFDerivAt (fun y : σ → ℂ => eval y p) (∑ i : σ, eval x (pderiv i p) • pr i) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : σ, eval x (pderiv i (C a)) • pr i) = 0 := by
      ext u; simp
    rw [h0]
    simpa using hasStrictFDerivAt_const a x
  | add p q hp hq =>
    have hadd : (∑ i : σ, eval x (pderiv i (p + q)) • pr i) =
        (∑ i : σ, eval x (pderiv i p) • pr i) + (∑ i : σ, eval x (pderiv i q) • pr i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext u; simp [add_mul]
    rw [hadd]
    simpa [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hmul : (∑ i : σ, eval x (pderiv i (p * X j)) • pr i) =
        eval x p • pr j + x j • (∑ i : σ, eval x (pderiv i p) • pr i) := by
      rw [Finset.smul_sum]
      have hterm : ∀ i : σ,
          eval x (pderiv i (p * X j)) • pr i =
            (if i = j then eval x p • pr i else 0) + x j • (eval x (pderiv i p) • pr i) := by
        intro i
        rw [pderiv_mul, pderiv_X]
        by_cases hij : i = j
        · subst hij
          ext u; simp only [add_apply, smul_apply, smul_eq_mul, add_mul, Pi.single_eq_same, mul_one, map_add, map_mul, eval_X, ite_true,
            smul_smul, mul_comm (eval x (pderiv i p))]
          rw [add_comm]
        · ext u; simp only [smul_apply, smul_eq_mul, add_zero, Pi.single_eq_of_ne (Ne.symm hij), mul_zero, zero_add, map_mul, eval_X,
            hij, ite_false, smul_smul, mul_comm (eval x (pderiv i p))]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hmul]
    have hXj : HasStrictFDerivAt (fun y : σ → ℂ => y j) (pr j) x := (pr j).hasStrictFDerivAt
    simpa [map_mul, eval_X] using hp.fun_mul hXj

theorem fderiv_eval_apply [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℂ) (x v : σ → ℂ) :
    fderiv ℂ (fun y : σ → ℂ => eval y p) x v = ∑ i : σ, eval x (pderiv i p) * v i := by
  rw [(hasStrictFDerivAt_eval p x).hasFDerivAt.fderiv]
  simp [smul_eq_mul]

/-- A rational map `Zariski.ratMap num den` has a strict Fréchet derivative at every point where
all denominators are nonzero. -/
theorem hasStrictFDerivAt_ratMap [Fintype σ] [Fintype τ]
    (num den : τ → MvPolynomial σ ℂ) {x₀ : σ → ℂ} (hden : ∀ i, eval x₀ (den i) ≠ 0) :
    HasStrictFDerivAt (Zariski.ratMap num den) (fderiv ℂ (Zariski.ratMap num den) x₀) x₀ := by
  classical
  have hcomp : ∀ i : τ, ∃ L : (σ → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => Zariski.ratMap num den y i) L x₀ := by
    intro i
    have hn := hasStrictFDerivAt_eval (num i) x₀
    have hd := hasStrictFDerivAt_eval (den i) x₀
    have hq := hn.fun_mul ((hasStrictDerivAt_inv (hden i)).hasStrictFDerivAt.comp x₀ hd)
    exact ⟨_, by simpa [Zariski.ratMap, div_eq_mul_inv, Function.comp_def] using hq⟩
  choose L hL using hcomp
  have hall : HasStrictFDerivAt (Zariski.ratMap num den) (ContinuousLinearMap.pi L) x₀ :=
    hasStrictFDerivAt_pi.2 hL
  rwa [← hall.hasFDerivAt.fderiv] at hall

/-- If `fderiv ℂ (Zariski.ratMap num den) x₀` is surjective at a point `x₀` in the interior of `S`,
then `Zariski.ratMap num den '' S` contains a nonempty Euclidean-open neighborhood of the image
point. -/
theorem exists_open_subset_image_ratMap_of_surjective [Fintype σ] [Fintype τ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0)
    (hsurj : Function.Surjective (fderiv ℂ (Zariski.ratMap num den) x₀)) :
    ∃ U : Set (τ → ℂ), IsOpen U ∧ Zariski.ratMap num den x₀ ∈ U ∧
      U ⊆ Zariski.ratMap num den '' S := by
  have hstrict := hasStrictFDerivAt_ratMap num den hden
  have hrange : (fderiv ℂ (Zariski.ratMap num den) x₀).range = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  have hmap := hstrict.map_nhds_eq_of_surj hrange
  have himg_nhds : Zariski.ratMap num den '' S ∈ 𝓝 (Zariski.ratMap num den x₀) := by
    rw [← hmap, Filter.mem_map]
    exact Filter.mem_of_superset hS (Set.subset_preimage_image _ _)
  exact ⟨interior (Zariski.ratMap num den '' S), isOpen_interior,
    mem_interior_iff_mem_nhds.2 himg_nhds, interior_subset⟩

/-- Surjectivity of `fderiv ℂ (Zariski.ratMap num den) x₀` implies no nonzero complex polynomial
vanishes on `Zariski.ratMap num den '' S`. -/
theorem vanishingIdeal_image_eq_bot_of_surjective [Fintype σ] [Fintype τ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0)
    (hsurj : Function.Surjective (fderiv ℂ (Zariski.ratMap num den) x₀)) :
    vanishingIdeal ℂ (Zariski.ratMap num den '' S) = ⊥ := by
  obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
    exists_open_subset_image_ratMap_of_surjective hS hden hsurj
  rw [Submodule.eq_bot_iff]
  intro p hp
  exact OpenBox.eq_zero_of_eval_comp_eq_zero_of_open_subset_image hU_open ⟨_, hxU⟩ hU_sub
    fun x hx => Zariski.mem_vanishingIdeal.1 hp _ ⟨x, hx, rfl⟩

/-- Surjectivity of `fderiv ℂ (Zariski.ratMap num den) x₀` forces the image closure to have full
dimension `Fintype.card τ`. -/
theorem zdim_image_eq_card_of_surjective [Fintype σ] [Fintype τ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0)
    (hsurj : Function.Surjective (fderiv ℂ (Zariski.ratMap num den) x₀)) :
    Zariski.zdim (Zariski.zClosure (Zariski.ratMap num den '' S)) = Fintype.card τ := by
  rw [Zariski.zdim_zClosure]
  refine le_antisymm ((Zariski.zdim_le_card _).trans_eq (Nat.card_eq_fintype_card)) ?_
  rw [← Nat.card_eq_fintype_card, ← Zariski.zdim_univ (σ := τ) (K := ℂ)]
  exact Zariski.zdim_le_of_vanishingIdeal_le
    ((vanishingIdeal_image_eq_bot_of_surjective hS hden hsurj).trans_le bot_le)

/-- **Partial-projection algebraic independence and dimension lower bound (Separating & PartialEight)**:
given any coordinate selection `φ : κ → τ` (e.g., selecting `s` rows for Separating or omitting 2 rows
of an observation for PartialEight), if the projected derivative `fderiv ℂ (fun x k => ratMap num den x (φ k)) x₀`
is surjective, then:
1. the projected coordinates are algebraically independent on `ratMap num den '' S`,
2. the projected image closure has dimension `Fintype.card κ`, and
3. `Fintype.card κ ≤ zdim (zClosure (ratMap num den '' S))`. -/
theorem card_le_zdim_image_of_surjective_proj [Fintype σ] [Fintype τ] [Fintype κ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0) (φ : κ → τ)
    (hsurj : Function.Surjective
      (fderiv ℂ (fun x k => Zariski.ratMap num den x (φ k)) x₀)) :
    vanishingIdeal ℂ ((fun y k => y (φ k)) '' (Zariski.ratMap num den '' S)) = ⊥ ∧
    Zariski.zdim (Zariski.zClosure ((fun y k => y (φ k)) '' (Zariski.ratMap num den '' S))) =
      Fintype.card κ ∧
    Fintype.card κ ≤ Zariski.zdim (Zariski.zClosure (Zariski.ratMap num den '' S)) := by
  have heq_map : (fun x k => Zariski.ratMap num den x (φ k)) =
      Zariski.ratMap (num ∘ φ) (den ∘ φ) := rfl
  have heq_img : (fun y k => y (φ k)) '' (Zariski.ratMap num den '' S) =
      Zariski.ratMap (num ∘ φ) (den ∘ φ) '' S := by
    rw [← Set.image_comp]; rfl
  rw [heq_map] at hsurj
  have hbot := vanishingIdeal_image_eq_bot_of_surjective hS (fun k => hden (φ k)) hsurj
  have hdim := zdim_image_eq_card_of_surjective hS (fun k => hden (φ k)) hsurj
  refine ⟨heq_img ▸ hbot, heq_img ▸ hdim, ?_⟩
  rw [← hdim, Zariski.zdim_zClosure, Zariski.zdim_zClosure]
  change Zariski.zdim (Zariski.ratMap (num ∘ φ) (den ∘ φ) '' S) ≤ _
  rw [← heq_img]
  have hpoly : (fun (y : τ → ℂ) (k : κ) => y (φ k)) = Zariski.polyMap (fun k => X (φ k)) := by
    ext y k; simp [Zariski.polyMap]
  rw [hpoly]
  exact Zariski.zdim_image_polyMap_le _ _

/-- Any linear map `D : (σ → ℂ) →L[ℂ] (τ → ℂ)` of rank `r` admits an injective coordinate selection
`π : Fin r ↪ τ` onto which `D` projects surjectively. -/
theorem exists_surjective_coord_proj [Fintype σ] [Fintype τ]
    (D : (σ → ℂ) →L[ℂ] (τ → ℂ)) :
    ∃ π : Fin (finrank ℂ (LinearMap.range D.toLinearMap)) ↪ τ,
      Function.Surjective
        ((ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (π k)).comp D) := by
  classical
  let r := finrank ℂ (LinearMap.range D.toLinearMap)
  let M : Matrix τ σ ℂ := derivMatrix D
  have hrank : M.rank = r := by
    have hlin : M.mulVecLin = D.toLinearMap :=
      LinearMap.ext fun v => derivMatrix_mulVec D v
    rw [Matrix.rank, hlin]
  let rowFun : τ → (σ → ℂ) := fun j => M j
  have hrow_rank : finrank ℂ (Submodule.span ℂ (Set.range rowFun)) = r := by
    have heq : Submodule.span ℂ (Set.range rowFun) = LinearMap.range Mᵀ.mulVecLin := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        ext i
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, rowFun]
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        ext i
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, rowFun]
    rw [heq, ← Matrix.rank, Matrix.rank_transpose, hrank]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range rowFun)
  have hs_fin : s.Finite := (Set.finite_range rowFun).subset hs_sub
  have _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = r := by
    rw [← hrow_rank, ← hs_span]
    have hh := finrank_span_eq_card hs_li
    rw [Subtype.range_coe] at hh
    exact hh.symm
  let e_s : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hex_idx : ∀ a : s, ∃ j : τ, rowFun j = a.1 := fun a => hs_sub a.2
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := fun a b hab => Subtype.ext (by
    rw [← hidx a, ← hidx b, hab])
  let π : Fin r ↪ τ := ⟨fun k => idx (e_s k), hidx_inj.comp e_s.injective⟩
  refine ⟨π, ?_⟩
  let P : (σ → ℂ) →L[ℂ] (Fin r → ℂ) :=
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (π k)).comp D
  have hP_rows : LinearIndependent ℂ (fun k : Fin r => M (π k)) := by
    have hcomp : (fun k : Fin r => M (π k)) = ((↑) : s → σ → ℂ) ∘ e_s := by
      funext k; exact hidx (e_s k)
    rw [hcomp]
    exact hs_li.comp e_s e_s.injective
  have hMsub : (M.submatrix π id).mulVecLin = P.toLinearMap := by
    refine LinearMap.ext fun v => funext fun k => ?_
    change (M *ᵥ v) (π k) = D v (π k)
    rw [derivMatrix_mulVec]
  have hP_rank : finrank ℂ (LinearMap.range P.toLinearMap) = r := by
    rw [← hMsub, ← Matrix.rank, ← Matrix.rank_transpose]
    have htr : LinearMap.range (M.submatrix π id)ᵀ.mulVecLin =
        Submodule.span ℂ (Set.range fun k : Fin r => M (π k)) := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c, by ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, by ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩
    rw [Matrix.rank, htr, finrank_span_eq_card hP_rows, Fintype.card_fin]
  have htop : LinearMap.range P.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hP_rank, finrank_fintype_fun_eq_card, Fintype.card_fin])
  exact LinearMap.range_eq_top.1 htop

/-- **Differential rank lower bound on image dimension**: at any point `x₀` in the interior of `S`
where denominators do not vanish, the rank of `fderiv ℂ (ratMap num den) x₀` bounds the Zariski
dimension of the image closure from below, and there is an explicit algebraically independent
coordinate projection `π : Fin r ↪ τ`. -/
theorem exists_indep_proj_of_fderiv [Fintype σ] [Fintype τ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0) :
    ∃ π : Fin (finrank ℂ (LinearMap.range (fderiv ℂ (Zariski.ratMap num den) x₀).toLinearMap)) ↪ τ,
      Function.Surjective (fderiv ℂ (fun x k => Zariski.ratMap num den x (π k)) x₀) ∧
      vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π k)) '' (Zariski.ratMap num den '' S)) = ⊥ ∧
      finrank ℂ (LinearMap.range (fderiv ℂ (Zariski.ratMap num den) x₀).toLinearMap) ≤
        Zariski.zdim (Zariski.zClosure (Zariski.ratMap num den '' S)) := by
  obtain ⟨π, hπ⟩ := exists_surjective_coord_proj (fderiv ℂ (Zariski.ratMap num den) x₀)
  have hdiff := (hasStrictFDerivAt_ratMap num den hden).hasFDerivAt
  let Lproj : (τ → ℂ) →L[ℂ] (Fin _ → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (π k)
  have hfd : fderiv ℂ (fun x k => Zariski.ratMap num den x (π k)) x₀ =
      Lproj.comp (fderiv ℂ (Zariski.ratMap num den) x₀) :=
    (Lproj.hasFDerivAt.comp x₀ hdiff).fderiv
  rw [← hfd] at hπ
  obtain ⟨hbot, -, hle⟩ := card_le_zdim_image_of_surjective_proj hS hden π hπ
  have hpoly : (fun (y : τ → ℂ) k => y (π k)) = Zariski.polyMap (fun k => X (π k)) := by
    ext y k; simp [Zariski.polyMap]
  rw [hpoly] at hbot
  exact ⟨π, hπ, hbot, by simpa using hle⟩

theorem finrank_fderiv_le_zdim_image [Fintype σ] [Fintype τ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0) :
    finrank ℂ (LinearMap.range (fderiv ℂ (Zariski.ratMap num den) x₀).toLinearMap) ≤
      Zariski.zdim (Zariski.zClosure (Zariski.ratMap num den '' S)) :=
  (exists_indep_proj_of_fderiv hS hden).choose_spec.2.2

/-- **Partial-projection rank lower bound (for PartialEight)**: for any subset/map of image coordinates
`φ : κ → τ` (e.g., omitting the 2 rows of one deleted observation), the rank of the projected
differential at `x₀` bounds the Zariski dimension of the projected image closure from below. -/
theorem finrank_fderiv_proj_le_zdim_proj [Fintype σ] [Fintype τ] [Fintype κ]
    {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0) (φ : κ → τ) :
    finrank ℂ (LinearMap.range
        (fderiv ℂ (fun x k => Zariski.ratMap num den x (φ k)) x₀).toLinearMap) ≤
      Zariski.zdim (Zariski.zClosure ((fun y k => y (φ k)) '' (Zariski.ratMap num den '' S))) := by
  have heq : (fun y k => y (φ k)) '' (Zariski.ratMap num den '' S) =
      Zariski.ratMap (num ∘ φ) (den ∘ φ) '' S := by
    rw [← Set.image_comp]; rfl
  rw [heq]
  exact finrank_fderiv_le_zdim_image hS fun k => hden (φ k)

/-- Same partial-projection rank lower bound for any map `f : (σ → ℂ) → (τ → ℂ)` agreeing with
`Zariski.ratMap num den` on a neighborhood `S ∈ 𝓝 x₀` (e.g., `imaging r α ∘ normLift`). -/
theorem finrank_fderiv_proj_le_zdim_proj_of_eqOn [Fintype σ] [Fintype τ] [Fintype κ]
    {f : (σ → ℂ) → (τ → ℂ)} {num den : τ → MvPolynomial σ ℂ} {S : Set (σ → ℂ)} {x₀ : σ → ℂ}
    (hS : S ∈ 𝓝 x₀) (hden : ∀ i, eval x₀ (den i) ≠ 0)
    (heq : Set.EqOn f (Zariski.ratMap num den) S) (φ : κ → τ) :
    finrank ℂ (LinearMap.range (fderiv ℂ (fun x k => f x (φ k)) x₀).toLinearMap) ≤
      Zariski.zdim (Zariski.zClosure ((fun y k => y (φ k)) '' (f '' S))) := by
  have hfeq : (fun x k => f x (φ k)) =ᶠ[𝓝 x₀] (fun x k => Zariski.ratMap num den x (φ k)) := by
    filter_upwards [hS] with x hx
    funext k
    exact congrFun (heq hx) (φ k)
  rw [hfeq.fderiv_eq, Set.EqOn.image_eq heq]
  exact finrank_fderiv_proj_le_zdim_proj hS hden φ

end Submersion

/-! ### Section 2: Separating minimal equations and nonvanishing partial derivatives -/

section SeparatingEquations

variable {K : Type*} [Field K] {τ κ : Type*}

/-- Evaluating `P.eval₂ (rename π).toRingHom (X i)` at `y : τ → K` agrees with evaluating the
specialized univariate polynomial `P.map (eval (y ∘ π))` at `y i`. -/
theorem eval_eval₂_rename_X (π : κ → τ) (i : τ) (P : Polynomial (MvPolynomial κ K)) (y : τ → K) :
    eval y (P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i)) =
      (P.map (eval (y ∘ π))).eval (y i) := by
  rw [Polynomial.eval_map, Polynomial.hom_eval₂]
  congr 1
  · ext a
    · simp
    · simp
  · simp

private theorem pderiv_rename_of_notMem_range {π : κ → τ} {i : τ} (hi : i ∉ Set.range π)
    (c : MvPolynomial κ K) :
    pderiv i (rename π c) = 0 := by
  classical
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add,
      pderiv_X_of_ne (fun h => hi ⟨k, h⟩), mul_zero]

/-- For `i ∉ Set.range π`, the `i`-th partial derivative of `P(π, X i)` equals `(∂P)(π, X i)`. -/
theorem pderiv_eval₂_rename_self {π : κ → τ} {i : τ} (hi : i ∉ Set.range π)
    (P : Polynomial (MvPolynomial κ K)) :
    pderiv i (P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i)) =
      (Polynomial.derivative P).eval₂
        (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, Polynomial.eval₂_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [pderiv_mul, pderiv_rename_of_notMem_range hi, zero_mul, zero_add,
      pderiv_pow, pderiv_X_self, mul_one]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, map_add, map_one, map_natCast]
      ring

/-- For `j ∉ Set.range π` and `j ≠ i`, the `j`-th partial derivative of `P(π, X i)` is zero. -/
theorem pderiv_eval₂_rename_other {π : κ → τ} {i j : τ} (hj : j ∉ Set.range π) (hji : j ≠ i)
    (P : Polynomial (MvPolynomial κ K)) :
    pderiv j (P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i)) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [pderiv_mul, pderiv_rename_of_notMem_range hj, zero_mul, zero_add,
      pderiv_pow, pderiv_X_of_ne hji.symm, mul_zero, mul_zero]

/-- **Minimal-degree separating equation for one remaining coordinate**:
over a field `K` of characteristic `0`, given an irreducible `V ⊆ (τ → K)` with `zdim V ≤ |κ|`
on which the `π`-coordinates are algebraically independent, any remaining coordinate `i ∉ range π`
satisfies a minimal-degree polynomial relation `F = P(π, X i) ∈ vanishingIdeal K V` whose partial
derivative `pderiv i F` does not vanish identically on `V` (and `pderiv j F = 0` for all
`j ∉ range π` with `j ≠ i`). -/
theorem exists_separating_equation [CharZero K] [Finite τ] [Finite κ]
    {V : Set (τ → K)} (hV : Zariski.IsIrred V) {π : κ → τ}
    (hdim : Zariski.zdim V ≤ Nat.card κ)
    (hind : vanishingIdeal K (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥)
    {i : τ} (hi : i ∉ Set.range π) :
    ∃ P : Polynomial (MvPolynomial κ K),
      1 ≤ P.natDegree ∧
      P.leadingCoeff ≠ 0 ∧
      P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i) ∈
        vanishingIdeal K V ∧
      pderiv i (P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i)) ∉
        vanishingIdeal K V ∧
      ∀ j : τ, j ∉ Set.range π → j ≠ i →
        pderiv j (P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i)) = 0 := by
  classical
  have hrat_eq : Zariski.ratMap (fun k : κ => (X (π k) : MvPolynomial τ K)) (fun _ => 1) =
      Zariski.polyMap (fun k => X (π k)) := by
    ext y k; simp [Zariski.ratMap, Zariski.polyMap]
  have hdim_img : Nat.card κ ≤ Zariski.zdim
      (Zariski.ratMap (fun k : κ => (X (π k) : MvPolynomial τ K)) (fun _ => 1) '' V) := by
    rw [hrat_eq, ← Zariski.zdim_univ (σ := κ) (K := K)]
    exact Zariski.zdim_le_of_vanishingIdeal_le (hind.trans_le bot_le)
  have hex_rel : ∃ d : ℕ, ∃ P : Polynomial (MvPolynomial κ K),
      P ≠ 0 ∧ P.natDegree = d ∧
      P.eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i) ∈
        vanishingIdeal K V := by
    obtain ⟨Q, hQlead, hQeval⟩ :=
      Zariski.exists_fiber_relation (num := fun k : κ => (X (π k) : MvPolynomial τ K))
        (den := fun _ => 1) hV (fun _ _ _ => by simp) (hdim.trans hdim_img) (X i)
    have hQne : Q ≠ 0 := fun h0 => hQlead (by simp [h0])
    refine ⟨Q.natDegree, Q, hQne, rfl, Zariski.mem_vanishingIdeal.2 fun y hy => ?_⟩
    rw [eval_eval₂_rename_X]
    have h1 := hQeval y hy
    have hpy : Zariski.polyMap (fun k : κ => (X (π k) : MvPolynomial τ K)) y = y ∘ π :=
      funext fun k => by simp [Zariski.polyMap]
    rw [hrat_eq, hpy] at h1
    simpa using h1
  set d₀ := Nat.find hex_rel with hd₀_def
  obtain ⟨P, hPne, hPdeg, hPmem⟩ := Nat.find_spec hex_rel
  rw [← hd₀_def] at hPdeg
  have hd0_pos : 1 ≤ d₀ := by
    by_contra! hlt
    have hd0 : d₀ = 0 := by omega
    rw [hd0] at hPdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg] at hPne hPmem
    have hc_ne : P.coeff 0 ≠ 0 := fun h0 => hPne (by simp [h0])
    have hc_mem : P.coeff 0 ∈ vanishingIdeal K (Zariski.polyMap (fun k => X (π k)) '' V) := by
      rw [Zariski.mem_vanishingIdeal]
      rintro _ ⟨y, hy, rfl⟩
      have h0 := Zariski.mem_vanishingIdeal.1 hPmem y hy
      have he : Zariski.polyMap (fun k => X (π k)) y = y ∘ π := by ext; simp [Zariski.polyMap]
      rw [he]
      simpa [Polynomial.eval₂_C, Zariski.polyMap, eval_rename] using h0
    rw [hind, Ideal.mem_bot] at hc_mem
    exact hc_ne hc_mem
  have hdP_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial (MvPolynomial κ K) => q.coeff (d₀ - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hsub : d₀ - 1 + 1 = d₀ := by omega
    have hcast : ((d₀ - 1 : ℕ) : MvPolynomial κ K) + 1 = (d₀ : MvPolynomial κ K) := by
      exact_mod_cast hsub
    rw [hsub, hcast] at hc
    have hlead : P.coeff d₀ ≠ 0 := by
      rw [← hPdeg]; exact Polynomial.leadingCoeff_ne_zero.2 hPne
    have hnat : ((d₀ : ℕ) : MvPolynomial κ K) ≠ 0 := by
      exact_mod_cast (show d₀ ≠ 0 by omega)
    exact mul_ne_zero hlead hnat hc
  have hdP_deg : (Polynomial.derivative P).natDegree < d₀ :=
    (Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)).trans_eq hPdeg
  have hdP_notMem :
      (Polynomial.derivative P).eval₂
        (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i) ∉
        vanishingIdeal K V := by
    intro hmem
    exact Nat.find_min hex_rel hdP_deg ⟨Polynomial.derivative P, hdP_ne, rfl, hmem⟩
  refine ⟨P, hPdeg ▸ hd0_pos, Polynomial.leadingCoeff_ne_zero.2 hPne, hPmem, ?_,
    fun j hj hji => pderiv_eval₂_rename_other hj hji P⟩
  rwa [pderiv_eval₂_rename_self hi]

/-- **Simultaneous separating system for all remaining coordinates**:
produces a polynomial `F i` for each `i ∉ Set.range π` vanishing on `V`, and a single product
`H = ∏ i, pderiv i (F i)` not identically zero on `V`, defining a common nonempty relative
Zariski-open subset of `V` where every `pderiv i (F i)` is nonzero. -/
theorem exists_separating_system [CharZero K] [Finite τ] [Finite κ]
    {V : Set (τ → K)} (hV : Zariski.IsIrred V) {π : κ → τ}
    (hdim : Zariski.zdim V ≤ Nat.card κ)
    (hind : vanishingIdeal K (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥) :
    ∃ (F : {i : τ // i ∉ Set.range π} → MvPolynomial τ K) (H : MvPolynomial τ K),
      (∀ i, F i ∈ vanishingIdeal K V) ∧
      (∀ i j : {i : τ // i ∉ Set.range π}, j ≠ i → pderiv j.1 (F i) = 0) ∧
      H ∉ vanishingIdeal K V ∧
      Zariski.GenericIn {y | ∀ i : {i : τ // i ∉ Set.range π}, eval y (pderiv i.1 (F i)) ≠ 0} V ∧
      (∀ y : τ → K, eval y H ≠ 0 → ∀ i : {i : τ // i ∉ Set.range π}, eval y (pderiv i.1 (F i)) ≠ 0) := by
  have _ := Fintype.ofFinite τ
  have _ := Fintype.ofFinite {i : τ // i ∉ Set.range π}
  choose P _ _ hPmem hPderiv hPother using fun i : {i : τ // i ∉ Set.range π} =>
    exists_separating_equation hV hdim hind i.2
  let F : {i : τ // i ∉ Set.range π} → MvPolynomial τ K := fun i =>
    (P i).eval₂ (rename π : MvPolynomial κ K →ₐ[K] MvPolynomial τ K).toRingHom (X i.1)
  let H : MvPolynomial τ K := ∏ i : {i : τ // i ∉ Set.range π}, pderiv i.1 (F i)
  have hH_notMem : H ∉ vanishingIdeal K V := by
    intro hH
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hV)).1 hH
    exact hPderiv i hi
  have hH_ne : ∀ y : τ → K, eval y H ≠ 0 →
      ∀ i : {i : τ // i ∉ Set.range π}, eval y (pderiv i.1 (F i)) ≠ 0 := by
    intro y hy i
    rw [map_prod, Finset.prod_ne_zero_iff] at hy
    exact hy i (Finset.mem_univ i)
  refine ⟨F, H, hPmem, fun i j hji => hPother i j.1 j.2 (fun h => hji (Subtype.ext h)),
    hH_notMem, ⟨H, hH_notMem, fun y _ hy => hH_ne y hy⟩, hH_ne⟩

/-- The combined map `(p, z) ↦ (p, F(p, z))` associated to a coordinate selection `π : κ → τ` and
separating equations `F` for the remaining coordinates (for Branches inverse function theorem). -/
def separatingMap (π : κ → τ) (F : {i : τ // i ∉ Set.range π} → MvPolynomial τ ℂ)
    (y : τ → ℂ) : κ ⊕ {i : τ // i ∉ Set.range π} → ℂ :=
  Sum.elim (fun k => y (π k)) (fun i => eval y (F i))

theorem hasStrictFDerivAt_separatingMap [Fintype τ] [Fintype κ] [DecidableEq τ]
    (π : κ → τ) (F : {i : τ // i ∉ Set.range π} → MvPolynomial τ ℂ) (y : τ → ℂ) :
    HasStrictFDerivAt (separatingMap π F) (fderiv ℂ (separatingMap π F) y) y := by
  have _ : Fintype {i : τ // i ∉ Set.range π} := Fintype.ofFinite _
  have hcomp : ∀ q : κ ⊕ {i : τ // i ∉ Set.range π}, ∃ L : (τ → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun z => separatingMap π F z q) L y := by
    rintro (k | i)
    · exact ⟨ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : τ => ℂ) (π k),
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : τ => ℂ) (π k)).hasStrictFDerivAt⟩
    · exact ⟨_, hasStrictFDerivAt_eval (F i) y⟩
  choose L hL using hcomp
  have hall := hasStrictFDerivAt_pi.2 hL
  rwa [← hall.hasFDerivAt.fderiv] at hall

/-- At every point `y` where all diagonal partial derivatives `eval y (pderiv i (F i))` are nonzero
(and off-diagonal non-`π` partials vanish), the strict Fréchet derivative of `separatingMap π F`
is bijective (hence a continuous linear equivalence for the inverse function theorem in Branches). -/
theorem bijective_fderiv_separatingMap [Fintype τ] [Fintype κ] [DecidableEq τ]
    {π : κ ↪ τ} {F : {i : τ // i ∉ Set.range π} → MvPolynomial τ ℂ}
    (hoff : ∀ i j : {i : τ // i ∉ Set.range π}, j ≠ i → pderiv j.1 (F i) = 0)
    {y : τ → ℂ} (hdiag : ∀ i : {i : τ // i ∉ Set.range π}, eval y (pderiv i.1 (F i)) ≠ 0) :
    Function.Bijective (fderiv ℂ (separatingMap π F) y) := by
  classical
  have _ : Fintype {i : τ // i ∉ Set.range π} := Fintype.ofFinite _
  have hdiff := (hasStrictFDerivAt_separatingMap π F y).hasFDerivAt.differentiableAt
  have hinj : Function.Injective (fderiv ℂ (separatingMap π F) y).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_pi : ∀ k : κ, v (π k) = 0 := by
      intro k
      have hk : fderiv ℂ (separatingMap π F) y v (Sum.inl k) = 0 := congrFun hv (Sum.inl k)
      have hpr := fderiv_apply hdiff (Sum.inl k)
      have hk' : fderiv ℂ (fun z : τ → ℂ => z (π k)) y v = 0 := by
        simpa [separatingMap] using (congrArg (fun L => L v) hpr).trans hk
      have hproj : fderiv ℂ (fun z : τ → ℂ => z (π k)) y =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : τ => ℂ) (π k) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : τ => ℂ) (π k)).hasFDerivAt.fderiv
      rwa [hproj] at hk'
    funext j
    by_cases hj : j ∈ Set.range π
    · obtain ⟨k, rfl⟩ := hj
      exact hv_pi k
    · let i : {i : τ // i ∉ Set.range π} := ⟨j, hj⟩
      have hi : fderiv ℂ (separatingMap π F) y v (Sum.inr i) = 0 := congrFun hv (Sum.inr i)
      have hpr := fderiv_apply hdiff (Sum.inr i)
      have hi' : fderiv ℂ (fun z : τ → ℂ => eval z (F i)) y v = 0 := by
        simpa [separatingMap] using (congrArg (fun L => L v) hpr).trans hi
      rw [fderiv_eval_apply] at hi'
      have hsingle : ∑ a : τ, eval y (pderiv a (F i)) * v a =
          eval y (pderiv j (F i)) * v j := by
        rw [Finset.sum_eq_single j]
        · intro a _ haj
          by_cases ha : a ∈ Set.range π
          · obtain ⟨k, rfl⟩ := ha; rw [hv_pi k, mul_zero]
          · rw [hoff i ⟨a, ha⟩ (fun h => haj (congrArg Subtype.val h)), map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle] at hi'
      exact (mul_eq_zero.1 hi').resolve_left (hdiag i)
  have hcard : Fintype.card τ = Fintype.card (κ ⊕ {i : τ // i ∉ Set.range π}) := by
    let e : κ ⊕ {i : τ // i ∉ Set.range π} ≃ τ :=
      Equiv.ofBijective (Sum.elim π Subtype.val)
        ⟨by
          rintro (k₁ | ⟨i₁, hi₁⟩) (k₂ | ⟨i₂, hi₂⟩) h
          · exact congrArg Sum.inl (π.injective h)
          · exact absurd ⟨k₁, h⟩ hi₂
          · exact absurd ⟨k₂, h.symm⟩ hi₁
          · exact congrArg Sum.inr (Subtype.ext h),
         fun j => by
          by_cases hj : j ∈ Set.range π
          · obtain ⟨k, rfl⟩ := hj; exact ⟨Sum.inl k, rfl⟩
          · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩⟩
    exact (Fintype.card_congr e).symm
  have hfin : finrank ℂ (τ → ℂ) = finrank ℂ (κ ⊕ {i : τ // i ∉ Set.range π} → ℂ) := by
    rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hcard]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

end SeparatingEquations

/-! ### Section 3: Normalized source, `dim V_{7,5} = 68`, `dim V_{8,4} = 61`, and separating systems -/

section NormalizedVariety

/-- Polynomial numerators of the normalized imaging map `imaging r2 (fun _ _ => 1) ∘ normLift`. -/
def normImgNum (K : Type*) [CommRing K] (m t : ℕ) :
    ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) K := fun v =>
  lineVec
    (normCamera (fun g => X (.inl (v.1, g))))
    (normLines (fun k => X (.inr k)) v.2.1)
    ((2 : Fin 3).succAbove v.2.2)

/-- Polynomial denominators (third coordinate) of `imaging r2 (fun _ _ => 1) ∘ normLift`. -/
def normImgDen (K : Type*) [CommRing K] (m t : ℕ) :
    ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) K := fun v =>
  lineVec
    (normCamera (fun g => X (.inl (v.1, g))))
    (normLines (fun k => X (.inr k)) v.2.1)
    2

private theorem eval_normImg_vec {K : Type*} [Field K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) (j : Fin m) (i : Fin (5 + t)) (a : Fin 3) :
    eval x (lineVec (normCamera (fun g => X (.inl (j, g))))
      (normLines (fun k => X (.inr k)) i) a) =
      lineVec (normCamera (fun g => x (.inl (j, g))))
        (normLines (fun k => x (.inr k)) i) a := by
  rw [map_lineVec]
  congr 1
  · ext r c
    fin_cases r <;> fin_cases c <;> simp [normCamera]
  · funext s b
    simpa [Function.comp_def] using map_normLines (eval x) (fun k => X (.inr k)) i s b

theorem eval_normImgNum {K : Type*} [Field K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) (v : ImageVar (5 + t) (Fin m)) :
    eval x (normImgNum K m t v) =
      lineVec (normCamera (fun g => x (.inl (v.1, g))))
        (normLines (fun k => x (.inr k)) v.2.1) ((2 : Fin 3).succAbove v.2.2) :=
  eval_normImg_vec x v.1 v.2.1 _

theorem eval_normImgDen {K : Type*} [Field K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) (v : ImageVar (5 + t) (Fin m)) :
    eval x (normImgDen K m t v) =
      lineVec (normCamera (fun g => x (.inl (v.1, g))))
        (normLines (fun k => x (.inr k)) v.2.1) 2 :=
  eval_normImg_vec x v.1 v.2.1 2

theorem rawImage_normLift_eq {K : Type*} [NontriviallyNormedField K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) (j : Fin m) (i : Fin (5 + t)) :
    rawImage (normLift x) j i =
      lineVec (normCamera (fun g => x (.inl (j, g))))
        (normLines (fun k => x (.inr k)) i) := by
  rfl

theorem inChart_r2_iff_normImgDen {K : Type*} [NontriviallyNormedField K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) :
    InChart (r2 (m := m) (t := t)) x ↔ ∀ v, eval x (normImgDen K m t v) ≠ 0 := by
  constructor
  · intro hx v
    rw [eval_normImgDen]
    exact hx v.1 v.2.1
  · intro h j i
    rw [rawImage_normLift_eq]
    simpa only [eval_normImgDen] using h (j, i, 0)

theorem imaging_normLift_eq_ratMap {K : Type*} [NontriviallyNormedField K] {m t : ℕ}
    (x : NormIndex (Fin m) t → K) :
    imaging (r2 (m := m) (t := t)) (fun _ _ => (1 : K)) (normLift x) =
      Zariski.ratMap (normImgNum K m t) (normImgDen K m t) x := by
  funext ⟨j, i, k⟩
  simp only [imaging, chartRep, r2, Pi.smul_apply, smul_eq_mul, Zariski.ratMap,
    eval_normImgNum, eval_normImgDen, rawImage_normLift_eq]
  rw [one_div, inv_mul_eq_div]

/-! #### Explicit witness showing normalized valid scenes in chart `r2` are nonempty -/

private def stdCamVec (K : Type*) [Field K] : Fin 11 → K :=
  ![1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 1]

private def stdWorldVec (K : Type*) [Field K] (t : ℕ) : NormVar t → K :=
  Sum.elim ![2, 2]
    (Sum.elim ![3, 0, 3] fun p =>
      if p.2.1 = p.2.2 then ((p.1 : ℕ) + 4 : K) else 0)

private def stdNormPoint (K : Type*) [Field K] (m t : ℕ) : NormIndex (Fin m) t → K :=
  Sum.elim (fun p => stdCamVec K p.2) (stdWorldVec K t)

private theorem normCamera_stdCamVec (K : Type*) [Field K] :
    normCamera (stdCamVec K) = !![1, 0, 1, 0; 0, 1, 0, 2; 0, 0, 1, 1] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [normCamera, stdCamVec]

private theorem det_stdCamVec_left (K : Type*) [Field K] :
    ((normCamera (stdCamVec K)).submatrix id Fin.castSucc).det = 1 := by
  rw [normCamera_stdCamVec, Matrix.det_fin_three]
  simp

private theorem rank_stdCamVec (K : Type*) [Field K] :
    (normCamera (stdCamVec K)).rank = 3 := by
  have h1 : ((normCamera (stdCamVec K)).submatrix id Fin.castSucc).det ≠ 0 := by
    rw [det_stdCamVec_left]; exact one_ne_zero
  exact le_antisymm (Matrix.rank_le_card_height _)
    (by simpa using Modular.card_le_rank_of_minor (normCamera (stdCamVec K)) id Fin.castSucc h1)

private theorem lineVec_stdNormPoint {K : Type*} [Field K] [CharZero K] (t : ℕ) (i : Fin (5 + t)) :
    let v := lineVec (normCamera (stdCamVec K)) (normLines (stdWorldVec K t) i)
    (v 2 ≠ 0) ∧
    (i = Fin.castAdd t 1 → v 0 / v 2 = -1) ∧
    (i ≠ Fin.castAdd t 1 →
      let k : ℕ := if i = Fin.castAdd t 0 then 0
        else if i = Fin.castAdd t 2 then 1
        else if i = Fin.castAdd t 3 then 2
        else if i = Fin.castAdd t 4 then 3
        else i.1 - 1
      v 0 / v 2 = -((k : K) / ((k : K) + 1))) := by
  intro v
  induction i using Fin.addCases with
  | left i =>
    fin_cases i
    · have hv : v = ![0, 0, 1] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines]
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      simp
    · have hv : v = ![-2, -1, 2] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines]
      rw [hv]
      refine ⟨by norm_num, fun _ => ?_, fun h => absurd rfl h⟩
      norm_num
    · have hv : v = ![-3, -2, 6] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
    · have hv : v = ![-10, -6, 15] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
    · have hv : v = ![-21, -13, 28] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
  | right q =>
    let α : K := (q : ℕ) + 4
    have hv0 : v 0 = -(α * (2 * α + 1)) := by
      simp [v, α, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec]; ring
    have hv2 : v 2 = (α + 1) * (2 * α + 1) := by
      simp [v, α, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec]; ring
    have hα1 : α + 1 ≠ 0 := by
      have : α + 1 = ((q.1 + 5 : ℕ) : K) := by simp [α]; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    have hα2 : 2 * α + 1 ≠ 0 := by
      have : 2 * α + 1 = ((2 * q.1 + 9 : ℕ) : K) := by simp [α]; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    have hne_left (a : Fin 5) : Fin.natAdd 5 q ≠ Fin.castAdd t a := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨by rw [hv2]; exact mul_ne_zero hα1 hα2,
      fun h => absurd h (hne_left 1), fun _ => ?_⟩
    simp only [hne_left 0, hne_left 2, hne_left 3, hne_left 4, ↓reduceIte]
    have hk : ((Fin.natAdd 5 q).1 - 1 : ℕ) = q.1 + 4 := by simp; omega
    rw [hk, hv0, hv2]
    have hcast : ((q.1 + 4 : ℕ) : K) = α := by simp [α]
    rw [hcast, neg_div]
    congr 1
    field_simp [hα1, hα2]
    rw [mul_comm α 2, mul_div_cancel_right₀ _ hα2]

/-- Zariski-open (hence Euclidean-open) subset of normalized coordinates defining valid scenes
whose images lie in the chart `r2` (`h₂ ≠ 0` everywhere) with pairwise distinct image lines. -/
def validNormSet (m t : ℕ) : Set (NormIndex (Fin m) t → ℂ) :=
  {x | (∀ j : Fin m, ((normCamera fun g => x (.inl (j, g))).submatrix id Fin.castSucc).det ≠ 0) ∧
       (∀ j : Fin m, ∀ i : Fin (5 + t),
         lineVec (normCamera fun g => x (.inl (j, g))) (normLines (fun k => x (.inr k)) i) 2 ≠ 0) ∧
       (∀ j : Fin m, ∀ i₁ i₂ : Fin (5 + t), i₁ ≠ i₂ →
         lineVec (normCamera fun g => x (.inl (j, g))) (normLines (fun k => x (.inr k)) i₁) 0 *
           lineVec (normCamera fun g => x (.inl (j, g))) (normLines (fun k => x (.inr k)) i₂) 2 ≠
         lineVec (normCamera fun g => x (.inl (j, g))) (normLines (fun k => x (.inr k)) i₂) 0 *
           lineVec (normCamera fun g => x (.inl (j, g))) (normLines (fun k => x (.inr k)) i₁) 2)}

private theorem stdNormPoint_mem_validNormSet (m t : ℕ) :
    stdNormPoint ℂ m t ∈ validNormSet m t := by
  refine ⟨fun j => by simp [stdNormPoint, det_stdCamVec_left],
    fun j i => (lineVec_stdNormPoint (K := ℂ) t i).1,
    fun j i₁ i₂ hne => ?_⟩
  change lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 0 *
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 2 ≠
    lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 0 *
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 2
  have h1 := lineVec_stdNormPoint (K := ℂ) t i₁
  have h2 := lineVec_stdNormPoint (K := ℂ) t i₂
  intro heq
  have hdiv : lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 0 /
        lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 2 =
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 0 /
        lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 2 := by
    rw [div_eq_div_iff h1.1 h2.1]
    exact heq
  let idxNat : Fin (5 + t) → ℕ := fun i =>
    if i = Fin.castAdd t 0 then 0
    else if i = Fin.castAdd t 2 then 1
    else if i = Fin.castAdd t 3 then 2
    else if i = Fin.castAdd t 4 then 3
    else i.1 - 1
  have hidx_inj : ∀ a b : Fin (5 + t), a ≠ Fin.castAdd t 1 → b ≠ Fin.castAdd t 1 →
      idxNat a = idxNat b → a = b := by
    intro a b ha hb he
    have hval : ∀ c : Fin (5 + t), c ≠ Fin.castAdd t 1 →
        (c = Fin.castAdd t 0 ∧ idxNat c = 0) ∨
        (c ≠ Fin.castAdd t 0 ∧ idxNat c = c.1 - 1 ∧ 2 ≤ c.1) := by
      intro c hc
      by_cases h0 : c = Fin.castAdd t 0
      · exact Or.inl ⟨h0, by simp [idxNat, h0]⟩
      · refine Or.inr ⟨h0, ?_, ?_⟩
        · have hc0 : c.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hc1 : c.1 ≠ 1 := fun h => hc (Fin.ext h)
          by_cases h2 : c = Fin.castAdd t 2
          · simp [idxNat, h2]
          · by_cases h3 : c = Fin.castAdd t 3
            · simp [idxNat, h3]
            · by_cases h4 : c = Fin.castAdd t 4
              · simp [idxNat, h4]
              · simp [idxNat, h0, h2, h3, h4]
        · have hc0 : c.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hc1 : c.1 ≠ 1 := fun h => hc (Fin.ext h)
          omega
    rcases hval a ha with ⟨rfl, ha0⟩ | ⟨ha0, ha1, ha2⟩ <;>
      rcases hval b hb with ⟨rfl, hb0⟩ | ⟨hb0, hb1, hb2⟩
    · rfl
    · omega
    · omega
    · exact Fin.ext (by omega)
  have hrat_ne_neg_one : ∀ k : ℕ, -((k : ℂ) / ((k : ℂ) + 1)) ≠ -1 := by
    intro k hk
    have hden : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : (k : ℂ) / ((k : ℂ) + 1) = 1 := neg_inj.1 hk
    rw [div_eq_iff hden, one_mul] at h1
    have : (k : ℂ) + 0 = (k : ℂ) + 1 := (add_zero _).trans h1
    exact zero_ne_one (add_left_cancel this)
  by_cases h11 : i₁ = Fin.castAdd t 1
  · have h21 : i₂ ≠ Fin.castAdd t 1 := fun h => hne (h11.trans h.symm)
    rw [h1.2.1 h11, h2.2.2 h21] at hdiv
    exact hrat_ne_neg_one (idxNat i₂) hdiv.symm
  · by_cases h21 : i₂ = Fin.castAdd t 1
    · rw [h1.2.2 h11, h2.2.1 h21] at hdiv
      exact hrat_ne_neg_one (idxNat i₁) hdiv
    · rw [h1.2.2 h11, h2.2.2 h21] at hdiv
      have heq_rat : (idxNat i₁ : ℂ) / ((idxNat i₁ : ℂ) + 1) =
          (idxNat i₂ : ℂ) / ((idxNat i₂ : ℂ) + 1) := neg_inj.1 hdiv
      have hd1 : (idxNat i₁ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (idxNat i₁)
      have hd2 : (idxNat i₂ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (idxNat i₂)
      rw [div_eq_div_iff hd1 hd2] at heq_rat
      have hnat_eq : (idxNat i₁ : ℂ) = (idxNat i₂ : ℂ) := by linear_combination heq_rat
      exact hne (hidx_inj i₁ i₂ h11 h21 (Nat.cast_injective hnat_eq))

theorem isOpen_zariski_validNormSet (m t : ℕ) :
    IsOpen[zariski ℂ (NormIndex (Fin m) t)] (validNormSet m t) := by
  let := zariski ℂ (NormIndex (Fin m) t)
  let P_det (j : Fin m) : MvPolynomial (NormIndex (Fin m) t) ℂ :=
    ((normCamera fun g => X (.inl (j, g))).submatrix id Fin.castSucc).det
  let P_vec (j : Fin m) (i : Fin (5 + t)) (a : Fin 3) : MvPolynomial (NormIndex (Fin m) t) ℂ :=
    lineVec (normCamera fun g => X (.inl (j, g))) (normLines (fun k => X (.inr k)) i) a
  have hdet_eval (j : Fin m) (x : NormIndex (Fin m) t → ℂ) :
      eval x (P_det j) =
        ((normCamera fun g => x (.inl (j, g))).submatrix id Fin.castSucc).det := by
    simp only [P_det, RingHom.map_det]
    congr 1; ext r c
    fin_cases r <;> fin_cases c <;> simp [normCamera]
  have hset : validNormSet m t =
      (⋂ j : Fin m, {x | eval x (P_det j) ≠ 0}) ∩
      ((⋂ j : Fin m, ⋂ i : Fin (5 + t), {x | eval x (P_vec j i 2) ≠ 0}) ∩
      (⋂ j : Fin m, ⋂ i₁ : Fin (5 + t), ⋂ i₂ : Fin (5 + t),
        if i₁ = i₂ then Set.univ
        else {x | eval x (P_vec j i₁ 0 * P_vec j i₂ 2 - P_vec j i₂ 0 * P_vec j i₁ 2) ≠ 0})) := by
    ext x
    simp only [validNormSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hdet_eval,
      P_vec, eval_normImg_vec, map_sub, map_mul, sub_ne_zero]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun i₁ => forall_congr' fun i₂ => ?_
    by_cases h : i₁ = i₂ <;> simp [h]
  rw [hset]
  refine (isOpen_iInter_of_finite fun j => isOpen_ne_zero (P_det j)).inter
    ((isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_ne_zero (P_vec j i 2)).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i₁ =>
      isOpen_iInter_of_finite fun i₂ => ?_))
  by_cases h : i₁ = i₂
  · simp [h]
  · simp only [h, ↓reduceIte]; exact isOpen_ne_zero _

theorem isOpen_euclidean_validNormSet (m t : ℕ) : IsOpen (validNormSet m t) := by
  let P_det (j : Fin m) : MvPolynomial (NormIndex (Fin m) t) ℂ :=
    ((normCamera fun g => X (.inl (j, g))).submatrix id Fin.castSucc).det
  let P_vec (j : Fin m) (i : Fin (5 + t)) (a : Fin 3) : MvPolynomial (NormIndex (Fin m) t) ℂ :=
    lineVec (normCamera fun g => X (.inl (j, g))) (normLines (fun k => X (.inr k)) i) a
  have hdet_eval (j : Fin m) (x : NormIndex (Fin m) t → ℂ) :
      eval x (P_det j) =
        ((normCamera fun g => x (.inl (j, g))).submatrix id Fin.castSucc).det := by
    simp only [P_det, RingHom.map_det]
    congr 1; ext r c
    fin_cases r <;> fin_cases c <;> simp [normCamera]
  have hset : validNormSet m t =
      (⋂ j : Fin m, {x | eval x (P_det j) ≠ 0}) ∩
      ((⋂ j : Fin m, ⋂ i : Fin (5 + t), {x | eval x (P_vec j i 2) ≠ 0}) ∩
      (⋂ j : Fin m, ⋂ i₁ : Fin (5 + t), ⋂ i₂ : Fin (5 + t),
        if i₁ = i₂ then Set.univ
        else {x | eval x (P_vec j i₁ 0 * P_vec j i₂ 2 - P_vec j i₂ 0 * P_vec j i₁ 2) ≠ 0})) := by
    ext x
    simp only [validNormSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hdet_eval,
      P_vec, eval_normImg_vec, map_sub, map_mul, sub_ne_zero]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun i₁ => forall_congr' fun i₂ => ?_
    by_cases h : i₁ = i₂ <;> simp [h]
  rw [hset]
  refine (isOpen_iInter_of_finite fun j => OpenBox.isOpen_setOf_eval_ne_zero (P_det j)).inter
    ((isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      OpenBox.isOpen_setOf_eval_ne_zero (P_vec j i 2)).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i₁ =>
      isOpen_iInter_of_finite fun i₂ => ?_))
  by_cases h : i₁ = i₂
  · simp [h]
  · simp only [h, ↓reduceIte]; exact OpenBox.isOpen_setOf_eval_ne_zero _

/-- Every point of `validNormSet m t` represents a valid scene whose ordered image lies in chart
`r2` at `Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) x`. -/
theorem validNormSet_maps_to_orderedImage (m t : ℕ) :
    Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) '' validNormSet m t ⊆
      (imageAtlas ℂ (5 + t) (Fin m)).chart r2 ⁻¹' orderedImage ℂ (5 + t) (Fin m) := by
  rintro _ ⟨x, ⟨hdet, h2, hdist⟩, rfl⟩
  let w : NormVar t → ℂ := fun k => x (.inr k)
  let W : World ℂ (5 + t) := normWorld w
  have hrank (j : Fin m) : (normCamera fun g => x (.inl (j, g))).rank = 3 := by
    let Cj : Matrix (Fin 3) (Fin 4) ℂ := normCamera fun g => x (.inl (j, g))
    exact le_antisymm (Matrix.rank_le_card_height _)
      (by simpa using Modular.card_le_rank_of_minor Cj id Fin.castSucc (hdet j))
  let cam : Fin m → Camera ℂ := fun j => Camera.mk' (normCamera fun g => x (.inl (j, g))) (hrank j)
  have hvis (j : Fin m) (i : Fin (5 + t)) : Visible (cam j) (W i) := by
    rw [visible_mk'_iff (hrank j) (normWorld_isBasis w i)]
    intro h0
    exact h2 j i (congrFun h0 2)
  have hvalid (j : Fin m) : Valid (cam j) W := by
    refine ⟨hvis j, fun i₁ i₂ heq => ?_⟩
    by_contra hne
    dsimp only [cam, W] at heq
    rw [imageLine_mk (hrank j) (normWorld_isBasis w i₁) (hvis j i₁),
        imageLine_mk (hrank j) (normWorld_isBasis w i₂) (hvis j i₂),
        Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    have h0 := congrFun ha 0
    have h2' := congrFun ha 2
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h2'
    apply hdist j i₁ i₂ hne
    change imageVec _ _ _ 0 * imageVec _ _ _ 2 = imageVec _ _ _ 0 * imageVec _ _ _ 2
    rw [← h0, ← h2']
    ring
  let s : Scene ℂ (5 + t) (Fin m) := ⟨W, cam, hvalid⟩
  refine ⟨s, ?_⟩
  funext j i
  change imageLine (cam j) (W i) (hvis j i) =
    Projectivization.mk ℂ (homog (d := 2) (r2 j i) fun k =>
      Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) x (j, i, k)) _
  rw [imageLine_mk (hrank j) (normWorld_isBasis w i) (hvis j i)]
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2
    ⟨Units.mk0 (lineVec (normCamera fun g => x (.inl (j, g))) (normLines w i) 2) (h2 j i), ?_⟩
  ext a
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  revert a
  refine (Fin.forall_iff_succAbove (2 : Fin 3)).2 ⟨?_, fun k => ?_⟩
  · rw [homog_same, mul_one]; rfl
  · rw [homog_succAbove]
    simp only [Zariski.ratMap, eval_normImgNum, eval_normImgDen]
    exact mul_div_cancel₀ _ (h2 j i)

/-! #### Upper bound `zdim V ≤ 4n - 15 + 11m` via `Normalizable` open set and `matAtlas` charts -/

private def swap0213 : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
private theorem lineChart_refl_eq_graphLine {F : Type*} [Field F] (a : Fin 2 × Fin 2 → F) :
    lineChart (Equiv.refl (Fin 4)) a = graphLine (Matrix.of fun r c => a (c, r)) := by
  apply Line.ext
  apply Submodule.eq_of_le_of_finrank_eq _
    ((lineChart (Equiv.refl (Fin 4)) a).finrank_eq.trans (graphLine (Matrix.of fun r c => a (c, r))).finrank_eq.symm)
  change Submodule.span F {lineU (Equiv.refl _) a, lineV (Equiv.refl _) a} ≤ _
  rw [Submodule.span_le, Set.pair_subset_iff]
  constructor
  · rw [SetLike.mem_coe, mem_graphLine]; simp [lineU]
  · rw [SetLike.mem_coe, mem_graphLine]; simp [lineV]
set_option maxHeartbeats 2400000 in
/-- Over any infinite field `F`, there is a nonempty Zariski-open subset of `Source F (5 + t) (Fin m)`
all of whose worlds are `Normalizable`. -/
theorem exists_open_normalizable {F : Type*} [Field F] [Infinite F] (m t : ℕ) :
    ∃ U : Set (Source F (5 + t) (Fin m)),
      IsOpen[(sourceAtlas F (5 + t) (Fin m)).topology] U ∧
      U.Nonempty ∧
      ∀ s : Scene F (5 + t) (Fin m), s.toSource ∈ U → Normalizable s.world := by
  let p_w : Fin (5 + t) → Equiv.Perm (Fin 4) := fun i =>
    if i = Fin.castAdd t 1 then swap0213 else Equiv.refl (Fin 4)
  let c : SourcePivot (5 + t) (Fin m) := (p_w, fun _ => 0)
  let uP (i : Fin (5 + t)) : Fin 4 → MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    lineU (p_w i) fun k => X (.inl (i, k))
  let vP (i : Fin (5 + t)) : Fin 4 → MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    lineV (p_w i) fun k => X (.inl (i, k))
  let MP : Matrix (Fin 4) (Fin 4) (MvPolynomial (SourceVar (5 + t) (Fin m)) F) :=
    Matrix.of fun r col =>
      ![uP (Fin.castAdd t 0), vP (Fin.castAdd t 0),
        uP (Fin.castAdd t 1), vP (Fin.castAdd t 1)] col r
  let UP (i : Fin (5 + t)) : Fin 4 → MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    MP.adjugate *ᵥ uP i
  let VP (i : Fin (5 + t)) : Fin 4 → MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    MP.adjugate *ᵥ vP i
  let DP (i : Fin (5 + t)) : MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    minor (UP i) (VP i) 0 1
  let GP (i : Fin (5 + t)) : Matrix (Fin 2) (Fin 2) (MvPolynomial (SourceVar (5 + t) (Fin m)) F) :=
    Matrix.of fun r col => lineNum (UP i) (VP i) (Equiv.refl (Fin 4)) (col, r)
  let P3 : Matrix (Fin 2) (Fin 2) (MvPolynomial (SourceVar (5 + t) (Fin m)) F) :=
    (GP (Fin.castAdd t 2)).adjugate * GP (Fin.castAdd t 3)
  let P4 : Matrix (Fin 2) (Fin 2) (MvPolynomial (SourceVar (5 + t) (Fin m)) F) :=
    (GP (Fin.castAdd t 2)).adjugate * GP (Fin.castAdd t 4)
  let discP : MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    (P3 0 0 - P3 1 1) ^ 2 + 4 * (P3 0 1 * P3 1 0)
  let commP : MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    (P3 * P4 - P4 * P3).det
  let P_all : MvPolynomial (SourceVar (5 + t) (Fin m)) F :=
    MP.det * (∏ i : Fin (5 + t), if i = Fin.castAdd t 1 then 1 else DP i) *
      (GP (Fin.castAdd t 2)).det * discP * commP
  -- Evaluation lemmas
  have hu_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      eval y ∘ uP i = lineU (p_w i) fun k => y (.inl (i, k)) := by
    rw [map_lineU]; simp [Function.comp_def]
  have hv_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      eval y ∘ vP i = lineV (p_w i) fun k => y (.inl (i, k)) := by
    rw [map_lineV]; simp [Function.comp_def]
  have hM_eval (y : SourceVar (5 + t) (Fin m) → F) :
      MP.map (eval y) = Matrix.of fun r col =>
        ![lineU (p_w (Fin.castAdd t 0)) fun k => y (.inl (Fin.castAdd t 0, k)),
          lineV (p_w (Fin.castAdd t 0)) fun k => y (.inl (Fin.castAdd t 0, k)),
          lineU (p_w (Fin.castAdd t 1)) fun k => y (.inl (Fin.castAdd t 1, k)),
          lineV (p_w (Fin.castAdd t 1)) fun k => y (.inl (Fin.castAdd t 1, k))] col r := by
    ext r col
    fin_cases col <;> simp [MP, ← hu_eval, ← hv_eval]
  have hU_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      eval y ∘ UP i = (MP.map (eval y)).adjugate *ᵥ lineU (p_w i) fun k => y (.inl (i, k)) := by
    have hadj : MP.adjugate.map (eval y) = (MP.map (eval y)).adjugate :=
      RingHom.map_adjugate (eval y) MP
    funext r
    rw [Function.comp_apply, (eval y).map_mulVec, hadj, hu_eval]
  have hV_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      eval y ∘ VP i = (MP.map (eval y)).adjugate *ᵥ lineV (p_w i) fun k => y (.inl (i, k)) := by
    have hadj : MP.adjugate.map (eval y) = (MP.map (eval y)).adjugate :=
      RingHom.map_adjugate (eval y) MP
    funext r
    rw [Function.comp_apply, (eval y).map_mulVec, hadj, hv_eval]
  have hD_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      eval y (DP i) = minor (eval y ∘ UP i) (eval y ∘ VP i) 0 1 := by
    simp [DP, map_minor]
  have hG_eval (y : SourceVar (5 + t) (Fin m) → F) (i : Fin (5 + t)) :
      (GP i).map (eval y) =
        Matrix.of fun r col => lineNum (eval y ∘ UP i) (eval y ∘ VP i) (Equiv.refl _) (col, r) := by
    ext r col
    fin_cases r <;> fin_cases col <;> simp [GP, lineNum, map_minor]
  -- Witness `y₀` where `MP = 1`, `GP 2 = 1`, `GP 3 = diag(0, 1)`, `GP 4 = !![0, 1; 1, 0]`.
  let G₀ (i : Fin (5 + t)) : Matrix (Fin 2) (Fin 2) F :=
    if i = Fin.castAdd t 2 then 1
    else if i = Fin.castAdd t 3 then !![0, 0; 0, 1]
    else if i = Fin.castAdd t 4 then !![0, 1; 1, 0]
    else 0
  let y₀ : SourceVar (5 + t) (Fin m) → F :=
    Sum.elim (fun ik => G₀ ik.1 ik.2.2 ik.2.1) (fun _ => 0)
  have hM_y0 : MP.map (eval y₀) = 1 := by
    rw [hM_eval]
    have h01 : Fin.castAdd t (0 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
    have h02 : Fin.castAdd t (0 : Fin 5) ≠ Fin.castAdd t 2 := by simp [Fin.ext_iff]
    have h03 : Fin.castAdd t (0 : Fin 5) ≠ Fin.castAdd t 3 := by simp [Fin.ext_iff]
    have h04 : Fin.castAdd t (0 : Fin 5) ≠ Fin.castAdd t 4 := by simp [Fin.ext_iff]
    have h12 : Fin.castAdd t (1 : Fin 5) ≠ Fin.castAdd t 2 := by simp [Fin.ext_iff]
    have h13 : Fin.castAdd t (1 : Fin 5) ≠ Fin.castAdd t 3 := by simp [Fin.ext_iff]
    have h14 : Fin.castAdd t (1 : Fin 5) ≠ Fin.castAdd t 4 := by simp [Fin.ext_iff]
    ext r col
    fin_cases r <;> fin_cases col <;>
      simp [p_w, h01, h02, h03, h04, h12, h13, h14, swap0213, lineU, lineV, y₀, G₀]
  have hG_y0 (i : Fin (5 + t)) (hi : i ≠ Fin.castAdd t 1) :
      eval y₀ (DP i) = 1 ∧ (GP i).map (eval y₀) = G₀ i := by
    have hu : eval y₀ ∘ UP i = lineU (Equiv.refl _) fun k => G₀ i k.2 k.1 := by
      rw [hU_eval, hM_y0, Matrix.adjugate_one, Matrix.one_mulVec]
      simp [p_w, hi, y₀]
    have hv : eval y₀ ∘ VP i = lineV (Equiv.refl _) fun k => G₀ i k.2 k.1 := by
      rw [hV_eval, hM_y0, Matrix.adjugate_one, Matrix.one_mulVec]
      simp [p_w, hi, y₀]
    refine ⟨by rw [hD_eval, hu, hv]; simp [minor, lineU, lineV], ?_⟩
    rw [hG_eval, hu, hv]
    ext r col
    fin_cases r <;> fin_cases col <;> simp [lineNum, minor, lineU, lineV]
  have hP_y0 : eval y₀ P_all ≠ 0 := by
    have h21 : Fin.castAdd t (2 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
    have h31 : Fin.castAdd t (3 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
    have h41 : Fin.castAdd t (4 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
    have h32 : Fin.castAdd t (3 : Fin 5) ≠ Fin.castAdd t 2 := by simp [Fin.ext_iff]
    have h42 : Fin.castAdd t (4 : Fin 5) ≠ Fin.castAdd t 2 := by simp [Fin.ext_iff]
    have h43 : Fin.castAdd t (4 : Fin 5) ≠ Fin.castAdd t 3 := by simp [Fin.ext_iff]
    have hG2 : (GP (Fin.castAdd t 2)).map (eval y₀) = 1 := by
      rw [(hG_y0 _ h21).2]; simp [G₀]
    have hG3 : (GP (Fin.castAdd t 3)).map (eval y₀) = !![0, 0; 0, 1] := by
      rw [(hG_y0 _ h31).2]; simp [G₀, h32]
    have hG4 : (GP (Fin.castAdd t 4)).map (eval y₀) = !![0, 1; 1, 0] := by
      rw [(hG_y0 _ h41).2]; simp [G₀, h42, h43]
    have hmap_adj (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (SourceVar (5 + t) (Fin m)) F)) :
        M.adjugate.map (eval y₀) = (M.map (eval y₀)).adjugate :=
      RingHom.map_adjugate (eval y₀) M
    have hmap_det {k : ℕ}
        (M : Matrix (Fin k) (Fin k) (MvPolynomial (SourceVar (5 + t) (Fin m)) F)) :
        eval y₀ M.det = (M.map (eval y₀)).det :=
      RingHom.map_det (eval y₀) M
    have hP3 : P3.map (eval y₀) = !![0, 0; 0, 1] := by
      simp only [P3, Matrix.map_mul, hmap_adj, hG2, Matrix.adjugate_one, Matrix.one_mul, hG3]
    have hP4 : P4.map (eval y₀) = !![0, 1; 1, 0] := by
      simp only [P4, Matrix.map_mul, hmap_adj, hG2, Matrix.adjugate_one, Matrix.one_mul, hG4]
    have hdetM : eval y₀ MP.det = 1 := by
      rw [hmap_det, hM_y0, Matrix.det_one]
    have hprodD : eval y₀ (∏ i : Fin (5 + t), if i = Fin.castAdd t 1 then 1 else DP i) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i = Fin.castAdd t 1
      · simp [hi]
      · simp [hi, (hG_y0 i hi).1]
    have hdetG2 : eval y₀ (GP (Fin.castAdd t 2)).det = 1 := by
      rw [hmap_det, hG2, Matrix.det_one]
    have hdisc : eval y₀ discP = 1 := by
      have e00 : eval y₀ (P3 0 0) = 0 := by simpa using congrFun (congrFun hP3 0) 0
      have e11 : eval y₀ (P3 1 1) = 1 := by simpa using congrFun (congrFun hP3 1) 1
      have e01 : eval y₀ (P3 0 1) = 0 := by simpa using congrFun (congrFun hP3 0) 1
      have e10 : eval y₀ (P3 1 0) = 0 := by simpa using congrFun (congrFun hP3 1) 0
      simp [discP, e00, e11, e01, e10]
    have hcomm : eval y₀ commP = 1 := by
      change eval y₀ (P3 * P4 - P4 * P3).det = 1
      rw [hmap_det, Matrix.map_sub, Matrix.map_mul (L := P3) (M := P4), Matrix.map_mul (L := P4) (M := P3), hP3, hP4,
        Matrix.det_fin_two]
      simp
      exact map_sub (eval y₀)
    simp [P_all, hdetM, hprodD, hdetG2, hdisc, hcomm]
  let O : Set (SourceVar (5 + t) (Fin m) → F) := {y | eval y P_all ≠ 0}
  refine ⟨(sourceAtlas F (5 + t) (Fin m)).chart c '' O,
    (sourceAtlas F (5 + t) (Fin m)).isOpen_chart_image c (isOpen_ne_zero P_all),
    ⟨_, y₀, hP_y0, rfl⟩, ?_⟩
  rintro s ⟨y, hy, hsy⟩
  simp only [O, Set.mem_ofPred_eq, P_all, map_mul, map_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨hdetM, hDall⟩, hdetG2⟩, hdisc⟩, hcomm⟩ := hy
  let My : Matrix (Fin 4) (Fin 4) F := MP.map (eval y)
  have hMy_det : My.det ≠ 0 := by
    have hmd : eval y MP.det = My.det := RingHom.map_det (eval y) MP
    rwa [← hmd]
  let g₁ : GL (Fin 4) F := (Matrix.GeneralLinearGroup.mkOfDetNeZero My hMy_det)⁻¹
  have hg1_val : g₁.val = My.det⁻¹ • My.adjugate := by
    have hmul : My.det⁻¹ • My.adjugate * My = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hMy_det, one_smul]
    have hright : My * g₁.val = 1 := congrArg Units.val (mul_inv_cancel (Matrix.GeneralLinearGroup.mkOfDetNeZero My hMy_det))
    have h3 := congrArg (· * g₁.val) hmul
    rw [Matrix.mul_assoc, hright, Matrix.mul_one, Matrix.one_mul] at h3
    exact h3.symm
  have hworld (i : Fin (5 + t)) :
      s.world i = lineChart (p_w i) fun k => y (.inl (i, k)) := by
    have h := congrFun (congrArg Prod.fst hsy.symm) i
    exact h
  have hg1_mul_col (k : Fin 4) :
      g₁.val *ᵥ (fun r => My r k) = Pi.single k 1 := by
    have h1 : g₁.val * My = 1 := by
      change (g₁ * Matrix.GeneralLinearGroup.mkOfDetNeZero My hMy_det).val = 1
      rw [inv_mul_cancel]; rfl
    have h2 := congrArg (· *ᵥ Pi.single k 1) h1
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one] at h2
    exact h2
  have hg1_0 : g₁ • s.world (Fin.castAdd t 0) = firstLine := by
    rw [hworld]
    apply smul_line_eq (lineChart_isBasis _ _)
    · have h := hg1_mul_col 0
      have hcol : (fun r => My r 0) = lineU (p_w (Fin.castAdd t 0)) fun k => y (.inl (Fin.castAdd t 0, k)) := by
        funext r; rw [show My = MP.map (eval y) from rfl, hM_eval]; rfl
      rw [hcol] at h; rw [h, mem_firstLine]; simp
    · have h := hg1_mul_col 1
      have hcol : (fun r => My r 1) = lineV (p_w (Fin.castAdd t 0)) fun k => y (.inl (Fin.castAdd t 0, k)) := by
        funext r; rw [show My = MP.map (eval y) from rfl, hM_eval]; rfl
      rw [hcol] at h; rw [h, mem_firstLine]; simp
  have hg1_1 : g₁ • s.world (Fin.castAdd t 1) = secondLine := by
    rw [hworld]
    apply smul_line_eq (lineChart_isBasis _ _)
    · have h := hg1_mul_col 2
      have hcol : (fun r => My r 2) = lineU (p_w (Fin.castAdd t 1)) fun k => y (.inl (Fin.castAdd t 1, k)) := by
        funext r; rw [show My = MP.map (eval y) from rfl, hM_eval]; rfl
      rw [hcol] at h; rw [h, mem_secondLine]; simp
    · have h := hg1_mul_col 3
      have hcol : (fun r => My r 3) = lineV (p_w (Fin.castAdd t 1)) fun k => y (.inl (Fin.castAdd t 1, k)) := by
        funext r; rw [show My = MP.map (eval y) from rfl, hM_eval]; rfl
      rw [hcol] at h; rw [h, mem_secondLine]; simp
  let Dy (i : Fin (5 + t)) : F := eval y (DP i)
  let Gy (i : Fin (5 + t)) : Matrix (Fin 2) (Fin 2) F := (GP i).map (eval y)
  have hDy_ne (i : Fin (5 + t)) (hi : i ≠ Fin.castAdd t 1) : Dy i ≠ 0 := by
    have := hDall i (Finset.mem_univ i)
    simpa [hi, Dy] using this
  have hg1_graph (i : Fin (5 + t)) (hi : i ≠ Fin.castAdd t 1) :
      g₁ • s.world i = graphLine ((Dy i)⁻¹ • Gy i) := by
    rw [hworld]
    have hb_raw := (lineChart_isBasis (p_w i) fun k => y (.inl (i, k))).smul g₁
    have hb_adj : (g₁ • lineChart (p_w i) fun k => y (.inl (i, k))).IsBasis
        (eval y ∘ UP i) (eval y ∘ VP i) := by
      have hU : eval y ∘ UP i = My.det • (g₁.val *ᵥ lineU (p_w i) fun k => y (.inl (i, k))) := by
        rw [hU_eval, hg1_val, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hMy_det, one_smul]
      have hV : eval y ∘ VP i = My.det • (g₁.val *ᵥ lineV (p_w i) fun k => y (.inl (i, k))) := by
        rw [hV_eval, hg1_val, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hMy_det, one_smul]
      rw [hU, hV]
      unfold Line.IsBasis at hb_raw ⊢
      symm
      rw [← hb_raw]
      apply le_antisymm <;> rw [Submodule.span_le, Set.pair_subset_iff]
      · exact ⟨by
          have : g₁.val *ᵥ lineU (p_w i) (fun k => y (.inl (i, k))) =
              My.det⁻¹ • (My.det • (g₁.val *ᵥ lineU (p_w i) fun k => y (.inl (i, k)))) := by
            rw [smul_smul, inv_mul_cancel₀ hMy_det, one_smul]
          nth_rw 2 [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)),
         by
          have : g₁.val *ᵥ lineV (p_w i) (fun k => y (.inl (i, k))) =
              My.det⁻¹ • (My.det • (g₁.val *ᵥ lineV (p_w i) fun k => y (.inl (i, k)))) := by
            rw [smul_smul, inv_mul_cancel₀ hMy_det, one_smul]
          nth_rw 2 [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
      · exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)),
         Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
    have hmin : minor (eval y ∘ UP i) (eval y ∘ VP i) ((Equiv.refl (Fin 4)) 0) ((Equiv.refl (Fin 4)) 1) ≠ 0 := by
      simpa [Dy, hD_eval] using hDy_ne i hi
    have hlc := lineChart_lineNum hb_adj (Equiv.refl (Fin 4)) hmin
    rw [← hlc, lineChart_refl_eq_graphLine]
    congr 1
    ext r col
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Gy, hG_eval, Dy, hD_eval,
      div_eq_inv_mul]
    rfl
  -- Apply `blockGL G2 1` so `L 2 ↦ graphLine 1`.
  have h21 : Fin.castAdd t (2 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
  have h31 : Fin.castAdd t (3 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
  have h41 : Fin.castAdd t (4 : Fin 5) ≠ Fin.castAdd t 1 := by simp [Fin.ext_iff]
  have hGy2_det : (Gy (Fin.castAdd t 2)).det ≠ 0 := by
    simpa [Gy, RingHom.map_det] using hdetG2
  let G2 : Matrix (Fin 2) (Fin 2) F := (Dy (Fin.castAdd t 2))⁻¹ • Gy (Fin.castAdd t 2)
  have hG2_det : G2.det ≠ 0 := by
    simp only [G2, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hDy_ne _ h21))) hGy2_det
  let g₂ : GL (Fin 4) F := blockGL G2 1 hG2_det (by simp)
  let G' (i : Fin (5 + t)) : Matrix (Fin 2) (Fin 2) F := G2⁻¹ * ((Dy i)⁻¹ • Gy i)
  refine ⟨g₂ * g₁, G', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (g₂ * g₁) • s.world (Fin.castAdd t 0) = firstLine
    rw [mul_smul, hg1_0]; exact blockGL_first _ _ _ _
  · change (g₂ * g₁) • s.world (Fin.castAdd t 1) = secondLine
    rw [mul_smul, hg1_1]; exact blockGL_second _ _ _ _
  · change (g₂ * g₁) • s.world (Fin.castAdd t 2) = graphLine 1
    rw [mul_smul, hg1_graph _ h21]
    exact blockGL_graph _ _ _ _ (by simp [G2])
  · intro i hi
    rw [mul_smul, hg1_graph i hi]
    apply blockGL_graph
    rw [Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG2_det), Matrix.one_mul]
  · -- Discriminant of `G' 3` is a nonzero scalar multiple of `eval y discP`.
    have hG2_inv : G2⁻¹ = (Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹) •
        (Gy (Fin.castAdd t 2)).adjugate := by
      apply Matrix.inv_eq_left_inv
      simp only [G2, Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
      have h1 : Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ *
          ((Dy (Fin.castAdd t 2))⁻¹ * (Gy (Fin.castAdd t 2)).det) = 1 := by
        field_simp [hDy_ne _ h21, hGy2_det]
      have he : (Dy (Fin.castAdd t 2))⁻¹ * (Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ * (Gy (Fin.castAdd t 2)).det) = 1 := by
        exact Eq.trans (by ac_rfl) h1
      rw [he, one_smul]
    let c3 : F := Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ * (Dy (Fin.castAdd t 3))⁻¹
    have hc3 : c3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hDy_ne _ h21) (inv_ne_zero hGy2_det)) (inv_ne_zero (hDy_ne _ h31))
    have hG'3 : G' (Fin.castAdd t 3) = c3 • P3.map (eval y) := by
      simp only [G', hG2_inv, P3, Matrix.map_mul, Gy,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, c3]
      rw [mul_comm]
      have ha : ((GP (Fin.castAdd t 2)).adjugate.map (eval y)) = ((GP (Fin.castAdd t 2)).map (eval y)).adjugate := RingHom.map_adjugate _ _
      rw [ha]
    have hdisc_eq : (G' (Fin.castAdd t 3) 0 0 - G' (Fin.castAdd t 3) 1 1) ^ 2 +
        4 * (G' (Fin.castAdd t 3) 0 1 * G' (Fin.castAdd t 3) 1 0) =
        c3 ^ 2 * eval y discP := by
      simp only [hG'3, discP, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hdisc_eq]
    exact mul_ne_zero (pow_ne_zero 2 hc3) hdisc
  · -- Commutator determinant of `(G' 3, G' 4)` is a nonzero scalar multiple of `eval y commP`.
    have hG2_inv : G2⁻¹ = (Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹) •
        (Gy (Fin.castAdd t 2)).adjugate := by
      apply Matrix.inv_eq_left_inv
      simp only [G2, Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
      have h1 : Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ *
          ((Dy (Fin.castAdd t 2))⁻¹ * (Gy (Fin.castAdd t 2)).det) = 1 := by
        field_simp [hDy_ne _ h21, hGy2_det]
      have he : (Dy (Fin.castAdd t 2))⁻¹ * (Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ * (Gy (Fin.castAdd t 2)).det) = 1 := by
        exact Eq.trans (by ac_rfl) h1
      rw [he, one_smul]
    let c3 : F := Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ * (Dy (Fin.castAdd t 3))⁻¹
    let c4 : F := Dy (Fin.castAdd t 2) * (Gy (Fin.castAdd t 2)).det⁻¹ * (Dy (Fin.castAdd t 4))⁻¹
    have hc3 : c3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hDy_ne _ h21) (inv_ne_zero hGy2_det)) (inv_ne_zero (hDy_ne _ h31))
    have hc4 : c4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hDy_ne _ h21) (inv_ne_zero hGy2_det)) (inv_ne_zero (hDy_ne _ h41))
    have hG'3 : G' (Fin.castAdd t 3) = c3 • P3.map (eval y) := by
      simp only [G', hG2_inv, P3, Matrix.map_mul, Gy,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, c3]
      rw [mul_comm]
      have ha : ((GP (Fin.castAdd t 2)).adjugate.map (eval y)) = ((GP (Fin.castAdd t 2)).map (eval y)).adjugate := RingHom.map_adjugate _ _
      rw [ha]
    have hG'4 : G' (Fin.castAdd t 4) = c4 • P4.map (eval y) := by
      simp only [G', hG2_inv, P4, Matrix.map_mul, Gy,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, c4]
      rw [mul_comm]
      have ha : ((GP (Fin.castAdd t 2)).adjugate.map (eval y)) = ((GP (Fin.castAdd t 2)).map (eval y)).adjugate := RingHom.map_adjugate _ _
      rw [ha]
    have hcomm_eq : (G' (Fin.castAdd t 3) * G' (Fin.castAdd t 4) -
        G' (Fin.castAdd t 4) * G' (Fin.castAdd t 3)).det =
        (c3 * c4) ^ 2 * eval y commP := by
      have hmat : G' (Fin.castAdd t 3) * G' (Fin.castAdd t 4) -
          G' (Fin.castAdd t 4) * G' (Fin.castAdd t 3) =
          (c3 * c4) • (P3.map (eval y) * P4.map (eval y) - P4.map (eval y) * P3.map (eval y)) := by
        rw [hG'3, hG'4, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm c4 c3, ← smul_sub]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
      congr 1
      change _ = eval y (P3 * P4 - P4 * P3).det
      rw [RingHom.map_det]; change _ = ((P3 * P4 - P4 * P3).map (eval y)).det
      rw [Matrix.map_sub, Matrix.map_mul (L := P3) (M := P4), Matrix.map_mul (L := P4) (M := P3)]
      exact map_sub (eval y)
    rw [hcomm_eq]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc3 hc4)) hcomm

/-- **Upper bound on the ordered image variety dimension from the normalized source**:
over an algebraically closed field `F` with `2 ≠ 0` (in particular `ℂ`), for any `m, t` and any
target chart `q`, `zdim (chart q ⁻¹' orderedVariety F (5 + t) (Fin m)) ≤ 4(5 + t) - 15 + 11m`. -/
theorem zdim_orderedVariety_le_normCard {F : Type*} [Field F] [IsAlgClosed F] (h2 : (2 : F) ≠ 0)
    (m t : ℕ) (q : Fin m → Fin (5 + t) → Fin 3) :
    Zariski.zdim ((imageAtlas F (5 + t) (Fin m)).chart q ⁻¹' orderedVariety F (5 + t) (Fin m)) ≤
      4 * (5 + t) - 15 + 11 * m := by
  obtain ⟨U, hU_open, hU_ne, hU_norm⟩ := exists_open_normalizable (F := F) m t
  have hcl := closure_orderedImageOn hU_open hU_ne
  rw [← hcl, ← (imageAtlas F (5 + t) (Fin m)).zClosure_preimage_chart, Zariski.zdim_zClosure]
  -- Parameterize every camera chart `p_c : Fin m → Fin 12` together with `normWorld w`.
  let camP (p_c : Fin m → Fin 12) (j : Fin m) :
      Matrix (Fin 3) (Fin 4) (MvPolynomial (NormIndex (Fin m) t) F) :=
    matOf (homog (d := 11) (p_c j) fun k => X (.inl (j, k)))
  let vecP (p_c : Fin m → Fin 12) (j : Fin m) (i : Fin (5 + t)) (a : Fin 3) :
      MvPolynomial (NormIndex (Fin m) t) F :=
    lineVec (camP p_c j) (normLines (fun k => X (.inr k)) i) a
  let numP (p_c : Fin m → Fin 12) : ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) F :=
    fun v => vecP p_c v.1 v.2.1 ((q v.1 v.2.1).succAbove v.2.2)
  let denP (p_c : Fin m → Fin 12) : ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) F :=
    fun v => vecP p_c v.1 v.2.1 (q v.1 v.2.1)
  let domP (p_c : Fin m → Fin 12) : Set (NormIndex (Fin m) t → F) :=
    {x | ∀ v, eval x (denP p_c v) ≠ 0}
  have hvec_eval (p_c : Fin m → Fin 12) (x : NormIndex (Fin m) t → F) (j : Fin m)
      (i : Fin (5 + t)) (a : Fin 3) :
      eval x (vecP p_c j i a) =
        lineVec (matOf (homog (d := 11) (p_c j) fun k => x (.inl (j, k))))
          (normLines (fun k => x (.inr k)) i) a := by
    simp only [vecP, map_lineVec]
    congr 1
    · ext r col
      simp only [camP, Matrix.map_apply, matOf, Matrix.of_apply]
      have hh := congrFun (map_homog (eval x) (p_c j) (fun k => X (.inl (j, k))))
        (finProdFinEquiv (m := 3) (n := 4) (r, col))
      simpa [Function.comp_def] using hh
    · funext s b
      simpa [Function.comp_def] using map_normLines (eval x) (fun k => X (.inr k)) i s b
  have hcover : (imageAtlas F (5 + t) (Fin m)).chart q ⁻¹' orderedImageOn U ⊆
      ⋃ p_c : Fin m → Fin 12, Zariski.ratMap (numP p_c) (denP p_c) '' domP p_c := by
    rintro y ⟨s, hsU, hs_ord⟩
    obtain ⟨g, w, -, -, hgw⟩ := (hU_norm s hsU).exists_normWorld h2
    let g' : PGL(4, F) := Matrix.ProjGenLinGroup.mk g
    let s' : Scene F (5 + t) (Fin m) := g' • s
    have hs'_world : s'.world = normWorld w := hgw
    have hs'_ord : s'.ordered = (imageAtlas F (5 + t) (Fin m)).chart q y := by
      rw [Scene.ordered_smul, hs_ord]
    obtain ⟨p_c, c_coord, hc_eq⟩ := ((matAtlas F).pi (Fin m)).cover fun j => (s'.camera j).point
    let x : NormIndex (Fin m) t → F := Sum.elim c_coord w
    have hcam_eq (j : Fin m) :
        ∃ u : Fˣ, u.val • (s'.camera j).matrix =
          matOf (homog (d := 11) (p_c j) fun k => x (.inl (j, k))) := by
      have h1 : (s'.camera j).point =
          Projectivization.mk F (matOf (homog (d := 11) (p_c j) fun k => c_coord (j, k))) _ :=
        congrFun hc_eq.symm j
      exact (Projectivization.mk_eq_mk_iff F _ _ _ _).1
        (h1.symm.trans (s'.camera j).point.mk_rep.symm)
    have hrel (j : Fin m) (i : Fin (5 + t)) :
        eval x (vecP p_c j i (q j i)) ≠ 0 ∧
        ∀ k : Fin 2, eval x (vecP p_c j i ((q j i).succAbove k)) / eval x (vecP p_c j i (q j i)) =
          y (j, i, k) := by
      obtain ⟨u, hu⟩ := hcam_eq j
      have hord_ji := congrFun (congrFun hs'_ord j) i
      have hcam_mk : s'.camera j = Camera.mk' (s'.camera j).matrix (s'.camera j).rank_matrix :=
        (Camera.ext (s'.camera j).point.mk_rep).symm
      have hvis := (s'.valid j).visible i
      have hbasis : (s'.world i).IsBasis (normLines w i 0) (normLines w i 1) := by
        rw [hs'_world]; exact normWorld_isBasis w i
      have hmk_img : s'.ordered j i =
          Projectivization.mk F (imageVec (s'.camera j).matrix (normLines w i 0) (normLines w i 1))
            ((visible_mk'_iff (s'.camera j).rank_matrix hbasis).1 (hcam_mk ▸ hvis)) := by
        change imageLine (s'.camera j) (s'.world i) hvis = _
        have h : ∀ hv' : Visible (Camera.mk' (s'.camera j).matrix (s'.camera j).rank_matrix) (s'.world i),
            imageLine _ (s'.world i) hv' =
              Projectivization.mk F (imageVec (s'.camera j).matrix (normLines w i 0) (normLines w i 1)) _ :=
          fun hv' => imageLine_mk (s'.camera j).rank_matrix hbasis hv'
        have transport {c d : Camera F} (e : c = d) (hv : Visible c (s'.world i)) :
            imageLine c _ hv = imageLine d _ (e ▸ hv) := by subst d; rfl
        exact (transport hcam_mk hvis).trans (h _)
      rw [hmk_img] at hord_ji
      change Projectivization.mk F (imageVec (s'.camera j).matrix (normLines w i 0) (normLines w i 1)) _ =
        Projectivization.mk F (homog (d := 2) (q j i) fun k => y (j, i, k)) _ at hord_ji
      obtain ⟨v, hv⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 hord_ji
      have hscale : eval x ∘ (fun a => vecP p_c j i a) =
          (u.val * u.val * v.val) • homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
        funext a
        rw [Function.comp_apply, hvec_eval, ← hu]
        have hl : lineVec (u.val • (s'.camera j).matrix) (normLines w i) a =
            (u.val * u.val) * imageVec (s'.camera j).matrix (normLines w i 0) (normLines w i 1) a := by
          fin_cases a <;> simp [lineVec, imageVec, cross_apply, Matrix.smul_mulVec] <;> ring
        have hva := congrFun hv a
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hva ⊢
        change lineVec (u.val • (s'.camera j).matrix) (normLines w i) a = _
        rw [hl, ← hva, mul_assoc]; ring
      have huv : u.val * u.val * v.val ≠ 0 :=
        mul_ne_zero (mul_ne_zero u.ne_zero u.ne_zero) v.ne_zero
      have hq_val : eval x (vecP p_c j i (q j i)) = u.val * u.val * v.val := by
        have := congrFun hscale (q j i)
        simpa [homog_same] using this
      refine ⟨hq_val ▸ huv, fun k => ?_⟩
      have hk_val : eval x (vecP p_c j i ((q j i).succAbove k)) =
          (u.val * u.val * v.val) * y (j, i, k) := by
        have := congrFun hscale ((q j i).succAbove k)
        simpa [homog_succAbove] using this
      rw [hk_val, hq_val, mul_div_cancel_left₀ _ huv]
    refine Set.mem_iUnion.2 ⟨p_c, x, fun v => (hrel v.1 v.2.1).1, ?_⟩
    funext ⟨j, i, k⟩
    exact (hrel j i).2 k
  refine Zariski.zdim_le_of_subset_iUnion hcover fun p_c => ?_
  have hden : ∀ x ∈ domP p_c, ∀ v, eval x (denP p_c v) ≠ 0 := fun x hx => hx
  exact (Zariski.zdim_image_le hden).trans
    ((Zariski.zdim_le_card _).trans_eq (by rw [Nat.card_eq_fintype_card, card_normIndex]))

/-! #### Main theorems for `(7, 5)` (`s = 68`) and `(8, 4)` (`s = 61`) -/

/-- Generic bridge from a full-rank normalized test locus in `NormIndex (Fin m) t → ℂ` to:
1. exact dimension `zdim V = 4(5 + t) - 15 + 11m` in chart `r2`,
2. an algebraically independent coordinate projection `π : Fin s ↪ ImageVar (5 + t) (Fin m)`,
3. separating equations `F i` on `V` and a common polynomial `H ∉ vanishingIdeal ℂ V` on whose
   nonvanishing locus all diagonal partials `∂F_i/∂z_i` are nonzero and `fderiv ℂ (separatingMap π F)`
   is bijective. -/
theorem exists_separating_of_fullRank_generic {m t : ℕ}
    {T : Set (NormIndex (Fin m) t → ℂ)}
    (hT : Zariski.GenericIn T Set.univ)
    (hfull : ∀ x ∈ T,
      InChart (r2 (m := m) (t := t)) x ∧
      finrank ℂ (LinearMap.range
        (fderiv ℂ (imaging (r2 (m := m) (t := t)) (fun _ _ => (1 : ℂ)) ∘ normLift) x).toLinearMap) =
        4 * (5 + t) - 15 + 11 * m) :
    let V := (imageAtlas ℂ (5 + t) (Fin m)).chart r2 ⁻¹' orderedVariety ℂ (5 + t) (Fin m)
    let s := 4 * (5 + t) - 15 + 11 * m
    Zariski.IsIrred V ∧
    Zariski.zdim V = s ∧
    ∃ (π : Fin s ↪ ImageVar (5 + t) (Fin m))
      (F : {i : ImageVar (5 + t) (Fin m) // i ∉ Set.range π} →
        MvPolynomial (ImageVar (5 + t) (Fin m)) ℂ)
      (H : MvPolynomial (ImageVar (5 + t) (Fin m)) ℂ),
      vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥ ∧
      (∀ i, F i ∈ vanishingIdeal ℂ V) ∧
      (∀ i j, j ≠ i → pderiv j.1 (F i) = 0) ∧
      H ∉ vanishingIdeal ℂ V ∧
      Zariski.GenericIn {y | ∀ i, eval y (pderiv i.1 (F i)) ≠ 0} V ∧
      ∀ y : ImageVar (5 + t) (Fin m) → ℂ, eval y H ≠ 0 →
        (∀ i, eval y (pderiv i.1 (F i)) ≠ 0) ∧
        Function.Bijective (fderiv ℂ (separatingMap π F) y) := by
  intro V s
  have hval_gen : Zariski.GenericIn (validNormSet m t) Set.univ :=
    genericOn_zariski_iff.1 (GenericOn.of_isOpen (isOpen_zariski_validNormSet m t)
      ⟨stdNormPoint ℂ m t, trivial, stdNormPoint_mem_validNormSet m t⟩)
  obtain ⟨x₀, ⟨hxT, hxV⟩, -⟩ := (hT.inter Zariski.isIrred_univ hval_gen).nonempty
  obtain ⟨hchart0, hrank0⟩ := hfull x₀ hxT
  have hS_nhds : validNormSet m t ∈ 𝓝 x₀ := (isOpen_euclidean_validNormSet m t).mem_nhds hxV
  have hden0 : ∀ v, eval x₀ (normImgDen ℂ m t v) ≠ 0 :=
    (inChart_r2_iff_normImgDen x₀).1 hchart0
  have heq_map : (imaging (r2 (m := m) (t := t)) (fun _ _ => (1 : ℂ)) ∘ normLift) =
      Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) :=
    funext fun x => imaging_normLift_eq_ratMap x
  rw [heq_map] at hrank0
  obtain ⟨π₀, -, hbot0, hle0⟩ := exists_indep_proj_of_fderiv hS_nhds hden0
  let π : Fin s ↪ ImageVar (5 + t) (Fin m) := (finCongr hrank0).symm.toEmbedding.trans π₀
  have hsub_V : Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) '' validNormSet m t ⊆ V :=
    (validNormSet_maps_to_orderedImage m t).trans (Set.preimage_mono subset_orderedVariety)
  have hV_ne : V.Nonempty := ⟨_, hsub_V ⟨x₀, hxV, rfl⟩⟩
  have hV_irred : Zariski.IsIrred V :=
    (imageAtlas ℂ (5 + t) (Fin m)).isIrred_preimage_chart r2 isIrreducible_orderedVariety hV_ne
  have hle_V : s ≤ Zariski.zdim V := by
    change 4 * (5 + t) - 15 + 11 * m ≤ _
    rw [← hrank0]
    refine hle0.trans ?_
    rw [Zariski.zdim_zClosure]
    exact Zariski.zdim_mono hsub_V
  have hge_V : Zariski.zdim V ≤ s :=
    zdim_orderedVariety_le_normCard (F := ℂ) two_ne_zero m t r2
  have hdim_V : Zariski.zdim V = s := le_antisymm hge_V hle_V
  have hbot_V : vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    have hre : rename (finCongr hrank0).symm p ∈
        vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π₀ k)) ''
          (Zariski.ratMap (normImgNum ℂ m t) (normImgDen ℂ m t) '' validNormSet m t)) := by
      rw [Zariski.mem_vanishingIdeal]
      rintro _ ⟨y, hy, rfl⟩
      have hp0 := Zariski.mem_vanishingIdeal.1 hp _ ⟨y, hsub_V hy, rfl⟩
      rw [eval_rename]
      have harg : Zariski.polyMap (fun k => X (π₀ k)) y ∘ ⇑(finCongr hrank0).symm =
          Zariski.polyMap (fun k => X (π k)) y := by
        funext k; simp [Zariski.polyMap, π]
      rw [harg]
      exact hp0
    rw [hbot0, Ideal.mem_bot] at hre
    exact rename_injective _ (finCongr hrank0).symm.injective (by simpa using hre)
  obtain ⟨F, H, hF_mem, hF_off, hH_notMem, hH_gen, hH_ne⟩ :=
    exists_separating_system hV_irred (by simp [hdim_V]) hbot_V
  refine ⟨hV_irred, hdim_V, π, F, H, hbot_V, hF_mem, hF_off, hH_notMem, hH_gen, fun y hy => ?_⟩
  exact ⟨hH_ne y hy, bijective_fderiv_separatingMap hF_off (hH_ne y hy)⟩

/-- **Exact dimension `dim V_{7,5} = 68` and separating equations for `(n, m) = (7, 5)`** (Separating). -/
theorem exists_separating_seven_five :
    let V := (imageAtlas ℂ 7 (Fin 5)).chart (r2 (t := 2)) ⁻¹' orderedVariety ℂ 7 (Fin 5)
    Zariski.IsIrred V ∧
    Zariski.zdim V = 68 ∧
    ∃ (π : Fin 68 ↪ ImageVar 7 (Fin 5))
      (F : {i : ImageVar 7 (Fin 5) // i ∉ Set.range π} →
        MvPolynomial (ImageVar 7 (Fin 5)) ℂ)
      (H : MvPolynomial (ImageVar 7 (Fin 5)) ℂ),
      vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥ ∧
      (∀ i, F i ∈ vanishingIdeal ℂ V) ∧
      (∀ i j, j ≠ i → pderiv j.1 (F i) = 0) ∧
      H ∉ vanishingIdeal ℂ V ∧
      Zariski.GenericIn {y | ∀ i, eval y (pderiv i.1 (F i)) ≠ 0} V ∧
      ∀ y : ImageVar 7 (Fin 5) → ℂ, eval y H ≠ 0 →
        (∀ i, eval y (pderiv i.1 (F i)) ≠ 0) ∧
        Function.Bijective (fderiv ℂ (separatingMap π F) y) := by
  refine exists_separating_of_fullRank_generic (m := 5) (t := 2)
    (Tests.seven_tests (K := ℂ)) fun x hx => ?_
  have h1 := hx (Equiv.refl (Fin 5))
  have hre : Tests.reorder (Equiv.refl (Fin 5)) x = x := by
    funext q; rcases q with ⟨j, g⟩ | k <;> rfl
  rw [hre] at h1
  exact ⟨h1.1, (h1.2 (fun _ _ => 1) fun _ _ => one_ne_zero).1.fullRank⟩

theorem zdim_orderedVariety_seven_five :
    Zariski.zdim ((imageAtlas ℂ 7 (Fin 5)).chart (r2 (t := 2)) ⁻¹' orderedVariety ℂ 7 (Fin 5)) = 68 :=
  exists_separating_seven_five.2.1

/-- **Exact dimension `dim V_{8,4} = 61` and separating equations for `(n, m) = (8, 4)`** (Separating). -/
theorem exists_separating_eight_four :
    let V := (imageAtlas ℂ 8 (Fin 4)).chart (r2 (t := 3)) ⁻¹' orderedVariety ℂ 8 (Fin 4)
    Zariski.IsIrred V ∧
    Zariski.zdim V = 61 ∧
    ∃ (π : Fin 61 ↪ ImageVar 8 (Fin 4))
      (F : {i : ImageVar 8 (Fin 4) // i ∉ Set.range π} →
        MvPolynomial (ImageVar 8 (Fin 4)) ℂ)
      (H : MvPolynomial (ImageVar 8 (Fin 4)) ℂ),
      vanishingIdeal ℂ (Zariski.polyMap (fun k => X (π k)) '' V) = ⊥ ∧
      (∀ i, F i ∈ vanishingIdeal ℂ V) ∧
      (∀ i j, j ≠ i → pderiv j.1 (F i) = 0) ∧
      H ∉ vanishingIdeal ℂ V ∧
      Zariski.GenericIn {y | ∀ i, eval y (pderiv i.1 (F i)) ≠ 0} V ∧
      ∀ y : ImageVar 8 (Fin 4) → ℂ, eval y H ≠ 0 →
        (∀ i, eval y (pderiv i.1 (F i)) ≠ 0) ∧
        Function.Bijective (fderiv ℂ (separatingMap π F) y) := by
  refine exists_separating_of_fullRank_generic (m := 4) (t := 3)
    (Tests.eight_tests (K := ℂ)) fun x hx => ?_
  have h1 := hx (Equiv.refl (Fin 4))
  have hre : Tests.reorder (Equiv.refl (Fin 4)) x = x := by
    funext q; rcases q with ⟨j, g⟩ | k <;> rfl
  rw [hre] at h1
  exact ⟨h1.1, (h1.2 (fun _ _ => 1) fun _ _ => one_ne_zero).1.fullRank⟩

theorem zdim_orderedVariety_eight_four :
    Zariski.zdim ((imageAtlas ℂ 8 (Fin 4)).chart (r2 (t := 3)) ⁻¹' orderedVariety ℂ 8 (Fin 4)) = 61 :=
  exists_separating_eight_four.2.1

end NormalizedVariety

end Separating

end Unlabeled
