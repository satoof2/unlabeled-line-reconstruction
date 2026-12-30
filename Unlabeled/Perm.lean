module

public import Unlabeled.Generic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace Unlabeled
open MvPolynomial

variable {F : Type*} [Field F] {n m : ℕ} {ι : Type*}

/-- Reindexing is by precomposition. -/
theorem relabel_mul (g k : ι → LinePerm n) (h : OrderedData F n ι) :
    relabel (g * k) h = relabel k (relabel g h) := rfl

theorem relabel_image_eq_of_subset [Finite ι] (g : ι → LinePerm n)
    {V : Set (OrderedData F n ι)} (h : relabel g '' V ⊆ V) :
    relabel g '' V = V := by
  classical
  let := Fintype.ofFinite ι
  refine Set.Subset.antisymm h fun x hx => ?_
  have hp (k : ℕ) : relabel (g ^ k) x ∈ V := by
    induction k with
    | zero => rw [pow_zero]; exact hx
    | succ k ih => rw [pow_succ, relabel_mul]; exact h ⟨_,ih,rfl⟩
  refine ⟨_,hp (orderOf g - 1),?_⟩
  rw [← relabel_mul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rfl

theorem diagonal_orderedImage (σ : LinePerm n) :
    relabel (fun _ => σ) '' orderedImage F n ι = orderedImage F n ι := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s.rename σ,s.ordered_rename σ⟩
  · rintro _ ⟨s,rfl⟩
    refine ⟨_,⟨s.rename σ⁻¹,rfl⟩,?_⟩
    rw [Scene.ordered_rename, ← relabel_mul]
    have e : (fun _ : ι => σ⁻¹) * (fun _ => σ) = 1 := funext fun _ => inv_mul_cancel σ
    rw [e]
    rfl

section Geometry
variable [Fintype ι] [DecidableEq ι]

theorem continuous_relabel (g : ι → LinePerm n) :
    @Continuous _ _ (imageAtlas F n ι).topology (imageAtlas F n ι).topology (relabel g) := by
  let := (imageAtlas F n ι).topology
  refine continuous_def.2 fun U hU => (imageAtlas F n ι).isOpen_iff.2 fun q => ?_
  let r : ImageVar n ι → ImageVar n ι := fun k => (k.1,g k.1 k.2.1,k.2.2)
  have ho := isOpen_ratPoint_preimage (1 : MvPolynomial (ImageVar n ι) F)
    (fun k => X (r k)) ((imageAtlas F n ι).isOpen_iff.1 hU (fun j i => q j (g j i)))
  convert ho using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_one, ne_eq, one_ne_zero,
    not_false_eq_true, true_and]
  have hr : ratPoint (1 : MvPolynomial (ImageVar n ι) F) (fun k => X (r k)) x =
      fun k => x (r k) := by
    funext k
    simp [ratPoint]
  rw [hr]
  rfl

theorem diagonal_orderedVariety (σ : LinePerm n) :
    relabel (fun _ => σ) '' orderedVariety F n ι = orderedVariety F n ι := by
  let := (imageAtlas F n ι).topology
  apply relabel_image_eq_of_subset
  exact (image_closure_subset_closure_image (continuous_relabel (F := F)
    (fun _ : ι => σ)) (s := orderedImage F n ι)).trans (by
      rw [diagonal_orderedImage]; exact Set.Subset.rfl)

/-- A single relatively open witness works for every permutation, including the identity. -/
theorem genericOn_relabel_iff [IsAlgClosed F] :
    GenericOn (imageAtlas F n ι).topology
      {h : OrderedData F n ι | h ∈ orderedImage F n ι ∧ ∀ g : ι → LinePerm n,
        relabel g h ∈ orderedImage F n ι ↔
          relabel g '' orderedVariety F n ι = orderedVariety F n ι}
      (orderedVariety F n ι) := by
  classical
  let := (imageAtlas F n ι).topology
  let V := orderedVariety F n ι
  let I := orderedImage F n ι
  let U (g : ι → LinePerm n) := {x | relabel g x ∈ I ↔ relabel g '' V = V}
  have hi : IsIrreducible V := isIrreducible_orderedVariety
  have hI : GenericOn (imageAtlas F n ι).topology I V := genericOn_orderedImage
  have each (g : ι → LinePerm n) : GenericOn (imageAtlas F n ι).topology (U g) V := by
    by_cases e : relabel g '' V = V
    · have h := GenericOn.preimage_of_dominant (continuous_relabel g) e.subset
        (e.symm.subset.trans subset_closure) hI
      exact h.mono fun _ hx => ⟨fun _ => e,fun _ => hx.2⟩
    · have hn : ¬ V ⊆ relabel g ⁻¹' V := fun h =>
        e (relabel_image_eq_of_subset g (Set.image_subset_iff.mpr h))
      have hc : IsClosed (relabel g ⁻¹' V) :=
        (isClosed_orderedVariety (F := F) (n := n) (ι := ι)).preimage (continuous_relabel g)
      exact (GenericOn.of_isClosed_not_subset hc hn).mono fun _ hx =>
        ⟨fun h => (hx.2 (subset_orderedVariety h)).elim,fun h => (e h).elim⟩
  exact (GenericOn.inter hi hI (GenericOn.iInter hi each)).mono fun _ hx =>
    ⟨hx.2.1, fun g => Set.mem_iInter.mp hx.2.2 g⟩

end Geometry

/-- Unique representative for simultaneous renaming, fixing the first view. -/
def normalizePerm (g : Fin (m+1) → LinePerm n) : Fin (m+1) → LinePerm n :=
  fun j => g j * (g 0)⁻¹

theorem normalizePerm_zero (g : Fin (m+1) → LinePerm n) : normalizePerm g 0 = 1 :=
  mul_inv_cancel _

theorem normalizePerm_eq_iff (g k : Fin (m+1) → LinePerm n) :
    normalizePerm g = normalizePerm k ↔ ∃ σ : LinePerm n, ∀ j, k j = g j * σ := by
  constructor
  · intro h
    refine ⟨(g 0)⁻¹ * k 0,fun j => ?_⟩
    have e := congrFun h j
    unfold normalizePerm at e
    rw [← mul_assoc, e, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨σ,h⟩
    funext j
    simp [normalizePerm, h, mul_assoc]

theorem normalizePerm_realizable (g : Fin (m+1) → LinePerm n) (x : OrderedData F n (Fin (m+1))) :
    relabel (normalizePerm g) x ∈ orderedImage F n _ ↔ relabel g x ∈ orderedImage F n _ := by
  change relabel (fun _ => (g 0)⁻¹) (relabel g x) ∈ _ ↔ _
  generalize relabel g x = y
  constructor
  · intro h
    have hy := Set.mem_image_of_mem (relabel (fun _ => g 0)) h
    rw [diagonal_orderedImage, ← relabel_mul] at hy
    have e : (fun _ : Fin (m+1) => (g 0)⁻¹) * (fun _ => g 0) = 1 :=
      funext fun _ => inv_mul_cancel _
    rw [e] at hy
    exact hy
  · intro h
    exact (diagonal_orderedImage _).subset ⟨_,h,rfl⟩

def correspondenceEquiv (n m : ℕ) :
    {g : Fin (m+1) → LinePerm n // g 0 = 1} ≃ (Fin m → LinePerm n) where
  toFun g i := g.val i.succ
  invFun k := ⟨Fin.cons 1 k, by simp⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => simpa using g.property.symm
    | succ j => simp
  right_inv k := by funext i; simp

/-- Number of candidate correspondences, regardless of realizability. -/
theorem card_correspondences (n m : ℕ) (hm : 1 ≤ m) :
    Fintype.card {g : Fin m → LinePerm n // g ⟨0,hm⟩ = 1} = (Nat.factorial n) ^ (m-1) := by
  cases m with
  | zero => omega
  | succ m =>
    refine Eq.trans (b := Fintype.card (Fin m → LinePerm n)) (Fintype.card_congr ?_) ?_
    · exact correspondenceEquiv n m
    · simp [LinePerm, Fintype.card_perm]

end Unlabeled
