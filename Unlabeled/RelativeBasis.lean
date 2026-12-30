module

public import Unlabeled.ImageDimension
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Relative coordinate basis and finitization (Lemma 16 / RelativeBasis)

Given an irreducible source set `S ⊆ (σ → K)` and a rational map `f = ratMap num den : S → (τ → K)`
whose denominators do not vanish on `S`, let `Z = zClosure (f '' S)`.

* `exists_relative_coordinates`: chooses a subset `J : Finset σ` of source coordinates whose images
  in `FunctionField S` form a transcendence basis over `(imageHom S num den).range` (and hence also
  over its fraction field `imageFractionField S num den` inside `FunctionField S`), with
  `J.card + zdim Z = zdim S`.
* `dense_augmented_image`: for the augmented map `F = (f, π_J)` on the sum index `τ ⊕ J`, the
  vanishing ideal of `F '' S` agrees with that of `Z × 𝔸^J` (`prodAffine Z J`), so
  `zClosure (F '' S) = prodAffine Z J` (over any infinite field `K`), and `zdim (F '' S) = zdim S`.
* `exists_augmented_relations`: applies `exists_fiber_relation` to `F` and each source coordinate
  `X i`, recording both the coordinate relations `p i` valid on all of `S` and the product `h` of
  their leading coefficients, which does not vanish identically on `F '' S` (or `Z × 𝔸^J`), and
  gives finiteness of every fiber of `F` over `D(h)`.
* `exists_relative_basis`: bundles `J`, the product closure equality, the coordinate relations `p`,
  the leading-coefficient product `h`, and fiber finiteness on `D(h)` in a single simultaneous
  choice, handling `J = ∅` and constant maps uniformly without using closed-point transcendence
  degree.
-/

@[expose] public noncomputable section

open MvPolynomial Cardinal

namespace Unlabeled

namespace Zariski

variable {σ τ K : Type*} [Field K]

/-! ### Augmented rational maps, product cylinders, and polynomial splitting -/

section Augmented

/-- Numerators of the augmented rational map `F = (f, π_J)` on the sum index `τ ⊕ J`. -/
def augNum (num : τ → MvPolynomial σ K) (J : Finset σ) :
    τ ⊕ J → MvPolynomial σ K :=
  Sum.elim num fun j => X j.1

/-- Denominators of the augmented rational map `F = (f, π_J)` on the sum index `τ ⊕ J`. -/
def augDen (den : τ → MvPolynomial σ K) (J : Finset σ) :
    τ ⊕ J → MvPolynomial σ K :=
  Sum.elim den fun _ => 1

theorem augDen_ne_zero {S : Set (σ → K)} {den : τ → MvPolynomial σ K}
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (J : Finset σ) :
    ∀ x ∈ S, ∀ k : τ ⊕ J, eval x (augDen den J k) ≠ 0 := by
  rintro x hx (i | j)
  · exact hden x hx i
  · simp [augDen]

@[simp]
theorem ratMap_aug_inl (num den : τ → MvPolynomial σ K) (J : Finset σ) (x : σ → K) (i : τ) :
    ratMap (augNum num J) (augDen den J) x (Sum.inl i) = ratMap num den x i := rfl

@[simp]
theorem ratMap_aug_inr (num den : τ → MvPolynomial σ K) (J : Finset σ) (x : σ → K) (j : J) :
    ratMap (augNum num J) (augDen den J) x (Sum.inr j) = x j.1 := by
  simp [ratMap, augNum, augDen]

theorem ratMap_aug_eq_sumElim (num den : τ → MvPolynomial σ K) (J : Finset σ) (x : σ → K) :
    ratMap (augNum num J) (augDen den J) x = Sum.elim (ratMap num den x) (fun j : J => x j.1) := by
  ext (i | j) <;> simp

/-- The product cylinder `Z × 𝔸^J` inside `τ ⊕ J → K`. -/
def prodAffine (Z : Set (τ → K)) (J : Finset σ) : Set (τ ⊕ J → K) :=
  {w | w ∘ Sum.inl ∈ Z}

omit [Field K] in
@[simp]
theorem mem_prodAffine_iff {Z : Set (τ → K)} {J : Finset σ} {w : τ ⊕ J → K} :
    w ∈ prodAffine Z J ↔ w ∘ Sum.inl ∈ Z := Iff.rfl

omit [Field K] in
@[simp]
theorem sumElim_mem_prodAffine_iff {Z : Set (τ → K)} {J : Finset σ} {z : τ → K} {u : J → K} :
    Sum.elim z u ∈ prodAffine Z J ↔ z ∈ Z := by
  simp [prodAffine, Function.comp_def]

/-- Expand a polynomial in `(τ ⊕ J)`-variables as a polynomial in `J`-variables with coefficients
in `MvPolynomial τ K`. -/
def splitAug (J : Finset σ) :
    MvPolynomial (τ ⊕ J) K ≃ₐ[K] MvPolynomial J (MvPolynomial τ K) :=
  (MvPolynomial.renameEquiv K (Equiv.sumComm τ J)).trans (MvPolynomial.sumAlgEquiv K J τ)

@[simp]
theorem splitAug_C (J : Finset σ) (a : K) :
    splitAug (τ := τ) J (C a) = C (C a) := by
  change MvPolynomial.sumAlgEquiv K J τ (rename (Equiv.sumComm τ J) (C a)) = C (C a)
  rw [rename_C, MvPolynomial.sumAlgEquiv_C_inl]

@[simp]
theorem splitAug_X_inl (J : Finset σ) (i : τ) :
    splitAug (τ := τ) (K := K) J (X (Sum.inl i)) = C (X i) := by
  change MvPolynomial.sumAlgEquiv K J τ (rename (Equiv.sumComm τ J) (X (Sum.inl i))) = C (X i)
  rw [rename_X]
  exact MvPolynomial.sumAlgEquiv_X_inr K J τ i

@[simp]
theorem splitAug_X_inr (J : Finset σ) (j : J) :
    splitAug (τ := τ) (K := K) J (X (Sum.inr j)) = X j := by
  change MvPolynomial.sumAlgEquiv K J τ (rename (Equiv.sumComm τ J) (X (Sum.inr j))) = X j
  rw [rename_X]
  exact MvPolynomial.sumAlgEquiv_X_inl K J τ j

/-- Specialize the `τ`-variables of a polynomial in `τ ⊕ J` at `z : τ → K`, leaving a polynomial
in `J`-variables over `K`. -/
def specializeAug (J : Finset σ) (z : τ → K) :
    MvPolynomial (τ ⊕ J) K →ₐ[K] MvPolynomial J K :=
  MvPolynomial.aeval (Sum.elim (fun i => C (z i)) X)

@[simp]
theorem specializeAug_X_inl (J : Finset σ) (z : τ → K) (i : τ) :
    specializeAug J z (X (Sum.inl i)) = C (z i) := by
  simp [specializeAug]

@[simp]
theorem specializeAug_X_inr (J : Finset σ) (z : τ → K) (j : J) :
    specializeAug J z (X (Sum.inr j)) = X j := by
  simp [specializeAug]

theorem specializeAug_eq_map_splitAug (J : Finset σ) (z : τ → K)
    (p : MvPolynomial (τ ⊕ J) K) :
    specializeAug J z p = (splitAug J p).map (eval z) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [specializeAug]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i => simp [map_mul, hp]
    | inr j => simp [map_mul, hp]

theorem eval_specializeAug (J : Finset σ) (z : τ → K) (u : J → K)
    (p : MvPolynomial (τ ⊕ J) K) :
    eval u (specializeAug J z p) = eval (Sum.elim z u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specializeAug]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i => simp [map_mul, hp]
    | inr j => simp [map_mul, hp]

theorem eval_eq_eval_specializeAug (J : Finset σ) (w : τ ⊕ J → K)
    (p : MvPolynomial (τ ⊕ J) K) :
    eval w p = eval (w ∘ Sum.inr) (specializeAug J (w ∘ Sum.inl) p) := by
  rw [eval_specializeAug]
  exact congrArg (fun f => eval f p) (by ext (i | j) <;> rfl)

theorem mem_vanishingIdeal_prodAffine_of_coeff {Z : Set (τ → K)} {J : Finset σ}
    {p : MvPolynomial (τ ⊕ J) K}
    (h : ∀ m : J →₀ ℕ, (splitAug J p).coeff m ∈ vanishingIdeal K Z) :
    p ∈ vanishingIdeal K (prodAffine Z J) := by
  rw [mem_vanishingIdeal]
  intro w hw
  rw [eval_eq_eval_specializeAug, specializeAug_eq_map_splitAug]
  have hzero : (splitAug J p).map (eval (w ∘ Sum.inl)) = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
    exact mem_vanishingIdeal.1 (h m) (w ∘ Sum.inl) hw
  rw [hzero, map_zero]

/-- If `g` does not vanish identically on `Z × 𝔸^J`, then some `J`-monomial coefficient of `g`
does not vanish identically on `Z`. (Used in RelativeLower to find a nonempty slice open set.) -/
theorem exists_coeff_notMem_vanishingIdeal_of_notMem_prodAffine {Z : Set (τ → K)} {J : Finset σ}
    {g : MvPolynomial (τ ⊕ J) K} (hg : g ∉ vanishingIdeal K (prodAffine Z J)) :
    ∃ m : J →₀ ℕ, (splitAug J g).coeff m ∉ vanishingIdeal K Z := by
  by_contra! hall
  exact hg (mem_vanishingIdeal_prodAffine_of_coeff hall)

theorem mem_vanishingIdeal_prodAffine_iff [Infinite K] {Z : Set (τ → K)} {J : Finset σ}
    {p : MvPolynomial (τ ⊕ J) K} :
    p ∈ vanishingIdeal K (prodAffine Z J) ↔
      ∀ m : J →₀ ℕ, (splitAug J p).coeff m ∈ vanishingIdeal K Z := by
  refine ⟨fun hp m => mem_vanishingIdeal.2 fun z hz => ?_, mem_vanishingIdeal_prodAffine_of_coeff⟩
  have hpoly : (splitAug J p).map (eval z) ∈ vanishingIdeal K (Set.univ : Set (J → K)) := by
    rw [mem_vanishingIdeal]
    intro u _
    rw [← specializeAug_eq_map_splitAug, eval_specializeAug]
    exact mem_vanishingIdeal.1 hp (Sum.elim z u) (by simpa using hz)
  rw [vanishingIdeal_univ, Ideal.mem_bot] at hpoly
  have hc := congrArg (fun q : MvPolynomial J K => q.coeff m) hpoly
  simpa [MvPolynomial.coeff_map] using hc

/-- The product of a Zariski-closed set with affine space `𝔸^J` is Zariski-closed. -/
theorem zClosure_prodAffine_zClosure (T : Set (τ → K)) (J : Finset σ) :
    zClosure (prodAffine (zClosure T) J) = prodAffine (zClosure T) J := by
  refine Set.Subset.antisymm (fun w hw => ?_) (subset_zClosure _)
  rw [mem_prodAffine_iff, mem_zClosure]
  intro q hq
  have hq' : rename (Sum.inl : τ → τ ⊕ J) q ∈ vanishingIdeal K (prodAffine (zClosure T) J) := by
    rw [mem_vanishingIdeal]
    intro w' hw'
    rw [MvPolynomial.eval_rename]
    exact mem_zClosure.1 hw' q hq
  have h0 := mem_zClosure.1 hw (rename Sum.inl q) hq'
  rwa [MvPolynomial.eval_rename] at h0

end Augmented

/-! ### Step 1: Relative transcendence basis from source coordinates -/

section RelativeCoords

variable {S : Set (σ → K)} {num den : τ → MvPolynomial σ K}

/-- The fraction field of `(imageHom S num den).range` inside `FunctionField S`. -/
def imageFractionField (S : Set (σ → K)) [(vanishingIdeal K S).IsPrime]
    (num den : τ → MvPolynomial σ K) : IntermediateField K (FunctionField S) :=
  IntermediateField.adjoin K ((imageHom S num den).range : Set (FunctionField S))

/-- Every element of `imageFractionField S num den` is a quotient of elements of
`(imageHom S num den).range`, hence algebraic over `(imageHom S num den).range`. -/
theorem isAlgebraic_mem_imageFractionField [(vanishingIdeal K S).IsPrime]
    (x : imageFractionField S num den) :
    IsAlgebraic (imageHom S num den).range (x : FunctionField S) := by
  let A := (imageHom S num den).range
  let E := imageFractionField S num den
  let fracSub : Subfield (FunctionField S) :=
    { carrier := {y | ∃ a b : A, (b : FunctionField S) ≠ 0 ∧
        y = (a : FunctionField S) / (b : FunctionField S)}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          push_cast; rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          push_cast; rw [div_add_div _ _ hb₁ hb₂]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by push_cast; rw [neg_div]⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : (a : FunctionField S) = 0
        · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : (E : Set (FunctionField S)) ⊆ fracSub := by
    have hE : E.toSubfield ≤ fracSub := by
      change (IntermediateField.adjoin K (A : Set (FunctionField S))).toSubfield ≤ fracSub
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro y (⟨c, rfl⟩ | hy)
      · exact ⟨algebraMap K A c, 1, one_ne_zero, by simp⟩
      · exact ⟨⟨y, hy⟩, 1, one_ne_zero, by simp⟩
    exact fun y hy => hE hy
  obtain ⟨a, b, hb, hx⟩ := hle x.2
  have hbA : b ≠ 0 := fun h => hb (by rw [h]; rfl)
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun q : Polynomial A => q.coeff 1) h0
    simp at hc
    exact hbA hc
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (b : FunctionField S) * (x : FunctionField S) - (a : FunctionField S) = 0
    rw [hx, mul_div_cancel₀ _ hb, sub_self]

/-- The relative transcendence degree of `FunctionField S` over `(imageHom S num den).range` is
invariant under passing to the fraction field `imageFractionField S num den`. -/
theorem trdeg_imageFractionField_eq [(vanishingIdeal K S).IsPrime] :
    Algebra.trdeg (imageFractionField S num den) (FunctionField S) =
      Algebra.trdeg (imageHom S num den).range (FunctionField S) := by
  let A := (imageHom S num den).range
  let E := imageFractionField S num den
  have hA_le : A ≤ E.toSubalgebra := fun x hx =>
    IntermediateField.subset_adjoin K (A : Set (FunctionField S)) hx
  let _ : Algebra A E := RingHom.toAlgebra (Subalgebra.inclusion hA_le).toRingHom
  have _ : IsScalarTower A E (FunctionField S) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FaithfulSMul A E :=
    (faithfulSMul_iff_algebraMap_injective A E).2 fun a b h =>
      Subtype.ext (congrArg (Subtype.val : E → FunctionField S) h)
  have _ : Algebra.IsAlgebraic A E := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hq⟩ := isAlgebraic_mem_imageFractionField (S := S) (num := num) (den := den) x
    refine ⟨q, hq0, Subtype.ext ?_⟩
    have hcomp : (algebraMap E (FunctionField S)).comp (algebraMap A E) =
        algebraMap A (FunctionField S) := rfl
    have hmap := Polynomial.hom_eval₂ q (algebraMap A E) (algebraMap E (FunctionField S)) x
    rw [hcomp] at hmap
    change algebraMap E (FunctionField S) (Polynomial.aeval x q) = 0
    rw [Polynomial.aeval_def, hmap, ← Polynomial.aeval_def]
    exact hq
  rw [← trdeg_add_eq A E (A := FunctionField S), trdeg_eq_zero (R := A) (A := E), zero_add]

/-- A subalgebra of `FunctionField S` containing all coordinate images `toField S (X i)` makes
`FunctionField S` algebraic over it. -/
theorem isAlgebraic_adjoin_range_toField_X [(vanishingIdeal K S).IsPrime]
    (A : Subalgebra K (FunctionField S)) :
    Algebra.IsAlgebraic (Algebra.adjoin A (Set.range fun i : σ => toField S (X i)))
      (FunctionField S) := by
  let R := MvPolynomial σ K ⧸ vanishingIdeal K S
  let B := Algebra.adjoin A (Set.range fun i : σ => toField S (X i))
  have hmem : ∀ p : MvPolynomial σ K, toField S p ∈ B := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : toField S (C a) = algebraMap A (FunctionField S) (algebraMap K A a) := by
        simp [toField, ← algebraMap_eq]
      rw [this]
      exact Subalgebra.algebraMap_mem B _
    | add p q hp hq =>
      rw [map_add]; exact Subalgebra.add_mem B hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem B hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hmemR : ∀ r : R, algebraMap R (FunctionField S) r ∈ B := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hmem p
  let ιR : R →+* B :=
    { toFun := fun r => ⟨algebraMap R (FunctionField S) r, hmemR r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hιR_inj : Function.Injective ιR := fun x y h =>
    IsFractionRing.injective R (FunctionField S) (congrArg Subtype.val h)
  have _ : Algebra.IsAlgebraic R (FunctionField S) := algebraicFunctionField
  refine ⟨fun y => ?_⟩
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) y
  refine ⟨q.map ιR, ?_, ?_⟩
  · intro h0
    exact hq0 ((Polynomial.map_injective ιR hιR_inj) (by simpa using h0))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap B (FunctionField S)).comp ιR = algebraMap R (FunctionField S) := rfl
    rw [hcomp]
    exact hq

/-- **Step 1 (Relative coordinate basis)**: for any irreducible `S ⊆ (σ → K)` and rational map
`ratMap num den` with denominators nonvanishing on `S`, there is a finite subset `J : Finset σ`
of source coordinates forming a transcendence basis of `FunctionField S` over
`(imageHom S num den).range`, with `J.card + zdim (zClosure (ratMap num den '' S)) = zdim S`. -/
theorem exists_relative_coordinates [Finite σ] [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    ∃ J : Finset σ,
      IsTranscendenceBasis (imageHom S num den).range (fun j : J => toField S (X j.1)) ∧
      J.card + zdim (zClosure (ratMap num den '' S)) = zdim S := by
  classical
  let A := (imageHom S num den).range
  let coordSet : Set (FunctionField S) := Set.range fun i : σ => toField S (X i)
  have _ : Algebra.IsAlgebraic (Algebra.adjoin A coordSet) (FunctionField S) :=
    isAlgebraic_adjoin_range_toField_X A
  obtain ⟨t, ht_sub, ht_tb⟩ := exists_isTranscendenceBasis_subset (R := A) coordSet
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  -- Pick one source coordinate `idx a : σ` for each `a : t`.
  have hex : ∀ a : t, ∃ i : σ, toField S (X i) = a.1 := fun a => ht_sub a.2
  choose idx hidx using hex
  have hidx_inj : Function.Injective idx := fun a b hab => Subtype.ext (by
    rw [← hidx a, ← hidx b, hab])
  let J : Finset σ := ht_fin.toFinset.attach.image fun a => idx ⟨a.1, ht_fin.mem_toFinset.1 a.2⟩
  have hmemJ : ∀ i : σ, i ∈ J ↔ ∃ a : t, idx a = i := by
    intro i
    simp only [J, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, ht_fin.mem_toFinset.1 a.2⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, ht_fin.mem_toFinset.2 a.2⟩, rfl⟩
  let e : t ≃ J := Equiv.ofBijective (fun a => ⟨idx a, (hmemJ _).2 ⟨a, rfl⟩⟩)
    ⟨fun a b h => hidx_inj (congrArg Subtype.val h),
     fun ⟨i, hi⟩ => by
       obtain ⟨a, rfl⟩ := (hmemJ i).1 hi
       exact ⟨a, rfl⟩⟩
  have hcomp : (fun j : J => toField S (X j.1)) ∘ e = ((↑) : t → FunctionField S) := by
    funext a
    exact hidx a
  have hJ_tb : IsTranscendenceBasis A (fun j : J => toField S (X j.1)) :=
    (isTranscendenceBasis_equiv' e hcomp).1 ht_tb
  have htrdeg : J.card = (Algebra.trdeg A (FunctionField S)).toNat := by
    have hcard := hJ_tb.lift_cardinalMk_eq_trdeg
    have hfin : Algebra.trdeg A (FunctionField S) < ℵ₀ := by
      have h := trdeg_add_eq K A (A := FunctionField S)
      have hf := trdeg_functionField_lt_aleph0 (S := S)
      rw [← h, add_lt_aleph0_iff] at hf
      exact hf.2
    have hnat : ((J.card : ℕ) : Cardinal) = Algebra.trdeg A (FunctionField S) := by
      have := congrArg Cardinal.toNat hcard
      simp only [toNat_lift, Cardinal.mk_fintype, Fintype.card_coe, toNat_natCast] at this
      rw [this, cast_toNat_of_lt_aleph0 hfin]
    simp [← hnat]
  refine ⟨J, hJ_tb, ?_⟩
  rw [zdim_zClosure, zdim_eq_image_add hden, htrdeg, Nat.add_comm]

end RelativeCoords

/-! ### Step 2: Density of the augmented image in `Z × 𝔸^J` and equal dimension -/

section AugmentedImage

variable {S : Set (σ → K)} {num den : τ → MvPolynomial σ K}

theorem imageHom_aug_eq_eval₂_splitAug [(vanishingIdeal K S).IsPrime] (J : Finset σ)
    (p : MvPolynomial (τ ⊕ J) K) :
    imageHom S (augNum num J) (augDen den J) p =
      MvPolynomial.eval₂ (imageHom S num den).toRingHom (fun j : J => toField S (X j.1))
        (splitAug J p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [imageHom, ← algebraMap_eq]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i =>
      rw [map_mul, hp, map_mul, MvPolynomial.eval₂_mul, splitAug_X_inl, MvPolynomial.eval₂_C]
      simp [imageHom, augNum, augDen]
    | inr j =>
      rw [map_mul, hp, map_mul, MvPolynomial.eval₂_mul, splitAug_X_inr, MvPolynomial.eval₂_X]
      simp [imageHom, augNum, augDen]

/-- A polynomial in `(τ ⊕ J)`-variables vanishes on the augmented image `F '' S` if and only if
every coefficient in its `J`-variable expansion vanishes on `f '' S`. -/
theorem mem_vanishingIdeal_augImage_iff [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {J : Finset σ}
    (hind : AlgebraicIndependent (imageHom S num den).range (fun j : J => toField S (X j.1)))
    (p : MvPolynomial (τ ⊕ J) K) :
    p ∈ vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) ↔
      ∀ m : J →₀ ℕ, (splitAug J p).coeff m ∈ vanishingIdeal K (ratMap num den '' S) := by
  let A := (imageHom S num den).range
  rw [← imageHom_eq_zero_iff (augDen_ne_zero hden J), imageHom_aug_eq_eval₂_splitAug]
  let q : MvPolynomial J A := (splitAug J p).map (imageHom S num den).rangeRestrict.toRingHom
  have heval : MvPolynomial.eval₂ (imageHom S num den).toRingHom
      (fun j : J => toField S (X j.1)) (splitAug J p) =
      aeval (fun j : J => toField S (X j.1)) q := by
    rw [aeval_def, MvPolynomial.eval₂_map]
    rfl
  rw [heval]
  have hiff : aeval (fun j : J => toField S (X j.1)) q = 0 ↔ q = 0 :=
    ⟨hind.eq_zero_of_aeval_eq_zero q, fun h => by rw [h, map_zero]⟩
  rw [hiff, MvPolynomial.ext_iff]
  refine forall_congr' fun m => ?_
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Subtype.ext_iff]
  exact imageHom_eq_zero_iff hden

/-- The vanishing ideal of the augmented image `F '' S` equals that of `Z × 𝔸^J`. -/
theorem vanishingIdeal_augImage_eq_prodAffine [Infinite K] [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {J : Finset σ}
    (hind : AlgebraicIndependent (imageHom S num den).range (fun j : J => toField S (X j.1))) :
    vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) =
      vanishingIdeal K (prodAffine (zClosure (ratMap num den '' S)) J) := by
  ext p
  rw [mem_vanishingIdeal_augImage_iff hden hind, mem_vanishingIdeal_prodAffine_iff]
  simp only [vanishingIdeal_zClosure]

/-- **Step 2 (Density of the augmented image)**: for any `J` whose coordinates are algebraically
independent over `(imageHom S num den).range`, the Zariski closure of the augmented image
`F '' S` is the product `zClosure (f '' S) × 𝔸^J`. -/
theorem dense_augmented_image [Infinite K] [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {J : Finset σ}
    (hind : AlgebraicIndependent (imageHom S num den).range (fun j : J => toField S (X j.1))) :
    zClosure (ratMap (augNum num J) (augDen den J) '' S) =
      prodAffine (zClosure (ratMap num den '' S)) J := by
  rw [← zClosure_prodAffine_zClosure (ratMap num den '' S) J]
  exact zClosure_eq_iff.2 (vanishingIdeal_augImage_eq_prodAffine hden hind)

/-- The augmented image `F '' S` of an irreducible source `S` is irreducible. -/
theorem isIrred_augImage (hS : IsIrred S) (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (J : Finset σ) :
    IsIrred (ratMap (augNum num J) (augDen den J) '' S) := by
  have _ : (vanishingIdeal K S).IsPrime := hS
  have hker : vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) =
      RingHom.ker (imageHom S (augNum num J) (augDen den J)) :=
    Ideal.ext fun p => (imageHom_eq_zero_iff (augDen_ne_zero hden J)).symm
  rw [IsIrred, hker]
  exact RingHom.ker_isPrime _

/-- Over an infinite field, `zClosure (f '' S) × 𝔸^J` is irreducible when `S` is irreducible and
`J` is relatively algebraically independent. -/
theorem isIrred_prodAffine_zClosure [Infinite K] [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {J : Finset σ}
    (hind : AlgebraicIndependent (imageHom S num den).range (fun j : J => toField S (X j.1))) :
    IsIrred (prodAffine (zClosure (ratMap num den '' S)) J) := by
  rw [← dense_augmented_image hden hind, isIrred_zClosure]
  exact isIrred_augImage ‹_› hden J

/-- When `J` is a relative transcendence basis, the augmented image `F '' S` has the same
dimension as `S`. -/
theorem zdim_augImage_eq [Finite σ] [(vanishingIdeal K S).IsPrime]
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {J : Finset σ}
    (htb : IsTranscendenceBasis (imageHom S num den).range (fun j : J => toField S (X j.1))) :
    zdim (ratMap (augNum num J) (augDen den J) '' S) = zdim S := by
  let A := (imageHom S num den).range
  let B := (imageHom S (augNum num J) (augDen den J)).range
  let M := Algebra.adjoin A (Set.range fun j : J => toField S (X j.1))
  have hA_le_B : (A : Set (FunctionField S)) ⊆ B := by
    rintro _ ⟨p, rfl⟩
    refine ⟨rename Sum.inl p, ?_⟩
    have hcomp : (imageHom S (augNum num J) (augDen den J)).comp (rename Sum.inl) =
        imageHom S num den := by
      ext i; simp [imageHom, augNum, augDen]
    exact DFunLike.congr_fun hcomp p
  have hM_le_B : (M : Set (FunctionField S)) ⊆ B := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨X (Sum.inr j), by simp [imageHom, augNum, augDen]⟩
    · intro a
      exact hA_le_B a.2
    · intro _ _ _ _ hx hy
      exact B.add_mem hx hy
    · intro _ _ _ _ hx hy
      exact B.mul_mem hx hy
  let ιMB : M →+* B :=
    { toFun := fun m => ⟨m.1, hM_le_B m.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra M B := RingHom.toAlgebra ιMB
  have _ : IsScalarTower M B (FunctionField S) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FaithfulSMul M B :=
    (faithfulSMul_iff_algebraMap_injective M B).2 fun x y h =>
      Subtype.ext (congrArg (Subtype.val : B → FunctionField S) h)
  have _ : Algebra.IsAlgebraic M (FunctionField S) := htb.isAlgebraic
  have hsum := trdeg_add_eq M B (A := FunctionField S)
  rw [trdeg_eq_zero (R := M) (A := FunctionField S)] at hsum
  have hzero : Algebra.trdeg B (FunctionField S) = 0 := (add_eq_zero.1 hsum).2
  have hadd := zdim_eq_image_add (S := S) (num := augNum num J) (den := augDen den J)
    (augDen_ne_zero hden J)
  change zdim S = zdim (ratMap (augNum num J) (augDen den J) '' S) +
    (Algebra.trdeg B (FunctionField S)).toNat at hadd
  rw [hzero, map_zero, add_zero] at hadd
  exact hadd.symm

end AugmentedImage

/-! ### Step 3: Coordinate relations, leading-coefficient product, and fiber finiteness -/

section Relations

variable {S : Set (σ → K)} {num den : τ → MvPolynomial σ K}

/-- Specialization compatibility for coordinate relations along a fiber `ratMap num den x = z`.
Used in RelativeUpper to specialize relations over `Z × 𝔸^J` to polynomial relations over `𝔸^J`. -/
theorem eval_specializeAug_rel (J : Finset σ) (p : Polynomial (MvPolynomial (τ ⊕ J) K))
    {x : σ → K} {z : τ → K} (hz : ratMap num den x = z) (a : K) :
    ((p.map (specializeAug J z).toRingHom).map (eval fun j : J => x j.1)).eval a =
      (p.map (eval (ratMap (augNum num J) (augDen den J) x))).eval a := by
  rw [Polynomial.map_map]
  congr 1
  refine congrArg (fun φ => p.map φ) (RingHom.ext fun q => ?_)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_specializeAug,
    ratMap_aug_eq_sumElim, hz]

/-- **Step 3 (Augmented coordinate relations and finitization)**: if `zdim S ≤ zdim (F '' S)`,
then each source coordinate `X i` satisfies a polynomial relation `p i` over `MvPolynomial (τ ⊕ J) K`
valid on all of `S`, the product `h` of the leading coefficients of `p i` does not vanish
identically on `F '' S`, and over every point `w` with `eval w h ≠ 0`, every specialized relation
`(p i).map (eval w)` is nonzero and the fiber `{x ∈ S | F x = w}` is finite. -/
theorem exists_augmented_relations [Finite σ] (hS : IsIrred S)
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (J : Finset σ)
    (hd : zdim S ≤ zdim (ratMap (augNum num J) (augDen den J) '' S)) :
    ∃ (p : σ → Polynomial (MvPolynomial (τ ⊕ J) K)) (h : MvPolynomial (τ ⊕ J) K),
      (∀ i, (p i).leadingCoeff ∉
        vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S)) ∧
      (∀ i, ∀ x ∈ S,
        ((p i).map (eval (ratMap (augNum num J) (augDen den J) x))).eval (x i) = 0) ∧
      (∀ i, (p i).leadingCoeff ∣ h) ∧
      h ∉ vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) ∧
      (∀ w : τ ⊕ J → K, eval w h ≠ 0 →
        (∀ i, (p i).map (eval w) ≠ 0) ∧
        {x ∈ S | ratMap (augNum num J) (augDen den J) x = w}.Finite) := by
  have _ := Fintype.ofFinite σ
  have hirr : IsIrred (ratMap (augNum num J) (augDen den J) '' S) :=
    isIrred_augImage hS hden J
  choose p hp_lead hp_eval using fun i : σ =>
    exists_fiber_relation hS (augDen_ne_zero hden J) hd (X i)
  let h : MvPolynomial (τ ⊕ J) K := ∏ i : σ, (p i).leadingCoeff
  have hdvd : ∀ i : σ, (p i).leadingCoeff ∣ h := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hh_notMem : h ∉ vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) := by
    intro hh
    obtain ⟨i, -, hi⟩ := (hirr.prod_mem_iff).1 hh
    exact hp_lead i hi
  refine ⟨p, h, hp_lead, fun i x hx => by simpa using hp_eval i x hx, hdvd, hh_notMem, ?_⟩
  intro w hw
  have hlead_ne : ∀ i : σ, eval w (p i).leadingCoeff ≠ 0 := by
    intro i h0
    obtain ⟨q, hq⟩ := hdvd i
    exact hw (by rw [hq, map_mul, h0, zero_mul])
  have hpoly_ne : ∀ i : σ, (p i).map (eval w) ≠ 0 := by
    intro i h0
    have hc := congrArg (fun q : Polynomial K => q.coeff (p i).natDegree) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hlead_ne i hc
  refine ⟨hpoly_ne, ?_⟩
  refine (Set.Finite.pi' fun i : σ => Polynomial.finite_setOfPred_isRoot (hpoly_ne i)).subset ?_
  rintro x ⟨hx, rfl⟩ i
  simpa [Polynomial.IsRoot] using hp_eval i x hx

/-- **Unified relative basis and finitization theorem (RelativeBasis)**:
Simultaneously returns a single choice of relative coordinates `J : Finset σ`, coordinate
relations `p : σ → Polynomial (MvPolynomial (τ ⊕ J) K)`, and leading-coefficient product
`h : MvPolynomial (τ ⊕ J) K` satisfying:
1. `J.card + zdim (zClosure (f '' S)) = zdim S`;
2. `zdim (F '' S) = zdim S`, `vanishingIdeal K (F '' S) = vanishingIdeal K (Z × 𝔸^J)`, and
   `zClosure (F '' S) = Z × 𝔸^J` (exact product closure equality);
3. for every `i : σ` and every `x ∈ S`, `p i` vanishes at `x i` over `F x`;
4. `(p i).leadingCoeff ∣ h` for all `i`, `h ∉ vanishingIdeal K (F '' S)` (equivalently
   `h ∉ vanishingIdeal K (Z × 𝔸^J)`), and over every `w` with `eval w h ≠ 0`, each specialized
   relation `(p i).map (eval w)` is nonzero and `{x ∈ S | F x = w}` is finite.

Handles `J = ∅` and constant maps uniformly without using closed-point transcendence degree. -/
theorem exists_relative_basis [Finite σ] [Infinite K] (hS : IsIrred S)
    (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    ∃ (J : Finset σ) (p : σ → Polynomial (MvPolynomial (τ ⊕ J) K)) (h : MvPolynomial (τ ⊕ J) K),
      J.card + zdim (zClosure (ratMap num den '' S)) = zdim S ∧
      zdim (ratMap (augNum num J) (augDen den J) '' S) = zdim S ∧
      vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) =
        vanishingIdeal K (prodAffine (zClosure (ratMap num den '' S)) J) ∧
      zClosure (ratMap (augNum num J) (augDen den J) '' S) =
        prodAffine (zClosure (ratMap num den '' S)) J ∧
      (∀ i, ∀ x ∈ S,
        ((p i).map (eval (ratMap (augNum num J) (augDen den J) x))).eval (x i) = 0) ∧
      (∀ i, (p i).leadingCoeff ∣ h) ∧
      h ∉ vanishingIdeal K (ratMap (augNum num J) (augDen den J) '' S) ∧
      h ∉ vanishingIdeal K (prodAffine (zClosure (ratMap num den '' S)) J) ∧
      (∀ w : τ ⊕ J → K, eval w h ≠ 0 →
        (∀ i, (p i).map (eval w) ≠ 0) ∧
        {x ∈ S | ratMap (augNum num J) (augDen den J) x = w}.Finite) := by
  have _ : (vanishingIdeal K S).IsPrime := hS
  obtain ⟨J, htb, hcard⟩ := exists_relative_coordinates hden
  have hdim := zdim_augImage_eq hden htb
  have hideal := vanishingIdeal_augImage_eq_prodAffine hden htb.1
  have hcl := dense_augmented_image hden htb.1
  obtain ⟨p, h, -, hrel, hdvd, hh, hfin⟩ :=
    exists_augmented_relations hS hden J (le_of_eq hdim.symm)
  exact ⟨J, p, h, hcard, hdim, hideal, hcl, hrel, hdvd, hh, hideal ▸ hh, hfin⟩

end Relations

end Zariski

end Unlabeled
