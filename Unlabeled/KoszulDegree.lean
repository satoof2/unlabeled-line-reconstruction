module

public import Unlabeled.KoszulSlice
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Fixed total degree part of the Koszul complex of linear rows over
`MvPolynomial (Fin v) A`. The base bidegree of the coefficient ring `A` is not
cut here. No exactness is assumed or claimed.
-/

@[expose] public section
noncomputable section
namespace Unlabeled.KoszulDegree

open MvPolynomial KoszulSlice

variable {A : Type*} [CommRing A] {v w x n : ℕ}

/-- The exterior algebra on `n` rows with polynomial coefficients in `v` variables. -/
abbrev Ext (A : Type*) [CommRing A] (v n : ℕ) :=
  ExteriorAlgebra (MvPolynomial (Fin v) A) (Fin n → MvPolynomial (Fin v) A)

abbrev Row (A : Type*) [CommRing A] (v n : ℕ) :=
  Module.Dual (MvPolynomial (Fin v) A) (Fin n → MvPolynomial (Fin v) A)

/-- The standard generator of the free module of rows. -/
abbrev gen (A : Type*) [CommRing A] (v : ℕ) {n : ℕ} (i : Fin n) :
    Fin n → MvPolynomial (Fin v) A := Pi.single i 1

abbrev extBasis (A : Type*) [CommRing A] (v n : ℕ) :
    Module.Basis (Finset (Fin n)) (MvPolynomial (Fin v) A) (Ext A v n) :=
  subsets (Pi.basisFun (MvPolynomial (Fin v) A) (Fin n))

abbrev coord (s : Finset (Fin n)) : Ext A v n →ₗ[MvPolynomial (Fin v) A] MvPolynomial (Fin v) A :=
  (extBasis A v n).coord s

theorem coord_ext {a b : Ext A v n} (h : ∀ s, coord s a = coord s b) : a = b :=
  (extBasis A v n).ext_elem h

theorem coord_basis (s r : Finset (Fin n)) :
    coord s (extBasis A v n r) = if r = s then 1 else 0 := by
  classical
  simp [coord, Module.Basis.coord_apply, Finsupp.single_apply]

/-- Exterior degree `t` and fiber degree `m`: every coordinate is homogeneous of
degree `m`, and the coordinates are supported on subsets of cardinality `t`. -/
def pieceAt (A : Type*) [CommRing A] (v n t m : ℕ) : Submodule A (Ext A v n) where
  carrier := {z | (∀ s, s.card = t → (coord s z).IsHomogeneous m) ∧
    ∀ s, s.card ≠ t → coord s z = 0}
  zero_mem' := ⟨fun s _ => by rw [map_zero]; exact isHomogeneous_zero _ _ _,
    fun s _ => map_zero _⟩
  add_mem' ha hb := ⟨fun s h => by rw [map_add]; exact (ha.1 s h).add (hb.1 s h),
    fun s h => by rw [map_add, ha.2 s h, hb.2 s h, add_zero]⟩
  smul_mem' c a ha := by
    have e : ∀ s, coord s (c • a) = c • coord s a := fun s =>
      ((coord (A := A) (v := v) s).restrictScalars A).map_smul c a
    exact ⟨fun s h => by
        rw [e]; exact (homogeneousSubmodule (Fin v) A m).smul_mem c (ha.1 s h),
      fun s h => by rw [e, ha.2 s h, smul_zero]⟩

theorem mem_pieceAt {t m : ℕ} {z : Ext A v n} :
    z ∈ pieceAt A v n t m ↔ (∀ s, s.card = t → (coord s z).IsHomogeneous m) ∧
      ∀ s, s.card ≠ t → coord s z = 0 := Iff.rfl

/-- The degree test on nonzero monomials of every coordinate. -/
theorem mem_pieceAt_iff_coeff {t m : ℕ} {z : Ext A v n} :
    z ∈ pieceAt A v n t m ↔ ∀ s (q : Fin v →₀ ℕ), (coord s z).coeff q ≠ 0 →
      s.card = t ∧ ∑ i, q i = m := by
  have deg : ∀ q : Fin v →₀ ℕ, q.degree = ∑ i, q i := fun q => Finsupp.degree_eq_sum q
  constructor
  · intro h s q hq
    by_cases hs : s.card = t
    · refine ⟨hs, ?_⟩
      by_contra hm
      exact hq ((h.1 s hs).coeff_eq_zero (by rwa [deg]))
    · exact absurd (by rw [h.2 s hs]; rfl) hq
  · intro h
    refine ⟨fun s _ => ?_, fun s hs => ?_⟩
    · intro q hq
      change Finsupp.weight (fun _ => 1) q = m
      rw [← Finsupp.degree_eq_weight_one]
      exact (deg q).trans (h s q hq).2
    · ext q
      by_contra hq
      exact hs (h s q hq).1

theorem pieceAt_of_lt {t : ℕ} (h : n < t) (m : ℕ) : pieceAt A v n t m = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  refine (Submodule.mem_bot A).mpr (coord_ext fun s => ?_)
  rw [map_zero]
  refine hz.2 s fun hs => ?_
  have := Finset.card_le_univ s
  rw [Fintype.card_fin] at this
  omega

theorem smul_mem {t m k : ℕ} {p : MvPolynomial (Fin v) A} (hp : p.IsHomogeneous k)
    {z : Ext A v n} (hz : z ∈ pieceAt A v n t m) : p • z ∈ pieceAt A v n t (m+k) := by
  refine ⟨fun s h => ?_, fun s h => ?_⟩
  · rw [map_smul, smul_eq_mul, add_comm]
    exact hp.mul (hz.1 s h)
  · rw [map_smul, hz.2 s h, smul_zero]

/-! ### Words in the generators -/

/-- Product of `t` generators, in any order and possibly with repetitions. -/
def word (A : Type*) [CommRing A] (v : ℕ) {n t : ℕ} (f : Fin t → Fin n) : Ext A v n :=
  ExteriorAlgebra.ιMulti _ t fun i => gen A v (f i)

theorem word_zero (f : Fin 0 → Fin n) : word A v f = 1 := ExteriorAlgebra.ιMulti_zero_apply _

theorem word_succ {t : ℕ} (f : Fin (t+1) → Fin n) :
    word A v f = CliffordAlgebra.ι 0 (gen A v (f 0)) * word A v (fun i => f i.succ) :=
  ExteriorAlgebra.ιMulti_succ_apply _

theorem word_cons {t : ℕ} (i : Fin n) (f : Fin t → Fin n) :
    CliffordAlgebra.ι 0 (gen A v i) * word A v f = word A v (Fin.cons i f : Fin (t+1) → Fin n) := by
  rw [word_succ]
  rfl

theorem word_repeat {t : ℕ} (f : Fin t → Fin n) (h : ¬ Function.Injective f) :
    word A v f = 0 :=
  ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun hf => h fun _ _ e =>
    hf (congrArg (gen A v) e)

/-- Sorting data do not depend on the coefficient ring. -/
theorem sorted {t : ℕ} (f : Fin t → Fin n) (hf : Function.Injective f) :
    ∃ (s : Finset (Fin n)) (hs : s.card = t) (σ : Equiv.Perm (Fin t)),
      f = s.orderEmbOfFin hs ∘ σ := by
  classical
  have hs : (Finset.univ.image f).card = t := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin t → Fin t := fun i =>
    ((Finset.univ.image f).orderIsoOfFin hs).symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Injective g := fun i j e =>
    hf (congrArg Subtype.val (((Finset.univ.image f).orderIsoOfFin hs).symm.injective e))
  refine ⟨_, hs, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  funext i
  change f i = (((Finset.univ.image f).orderIsoOfFin hs) (g i) : Fin n)
  rw [OrderIso.apply_symm_apply]

theorem basis_word (s : Finset (Fin n)) {t : ℕ} (hs : s.card = t) :
    extBasis A v n s = word A v (s.orderEmbOfFin hs) := by
  refine (ExteriorAlgebra.basis_apply_ofCard
    (Pi.basisFun (MvPolynomial (Fin v) A) (Fin n)) hs).trans ?_
  exact congrArg (ExteriorAlgebra.ιMulti (MvPolynomial (Fin v) A) t)
    (funext fun i => Pi.basisFun_apply _ _ _)

theorem word_sorted {t : ℕ} (s : Finset (Fin n)) (hs : s.card = t) (σ : Equiv.Perm (Fin t)) :
    word A v (s.orderEmbOfFin hs ∘ σ) = Equiv.Perm.sign σ • extBasis A v n s := by
  rw [basis_word s hs]
  exact (ExteriorAlgebra.ιMulti (MvPolynomial (Fin v) A) t).map_perm
    (fun i => gen A v (s.orderEmbOfFin hs i)) σ

theorem word_mem {t : ℕ} (f : Fin t → Fin n) : word A v f ∈ pieceAt A v n t 0 := by
  by_cases hf : Function.Injective f
  · obtain ⟨s, hs, σ, rfl⟩ := sorted f hf
    rw [word_sorted]
    have hb : extBasis A v n s ∈ pieceAt A v n t 0 := by
      refine ⟨fun r _ => ?_, fun r hr => ?_⟩
      · rw [coord_basis]
        split_ifs
        · exact isHomogeneous_one _ _
        · exact isHomogeneous_zero _ _ _
      · rw [coord_basis, ite_eq_right]
        rintro rfl
        exact hr hs
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]
      exact neg_mem hb
  · rw [word_repeat f hf]
    exact zero_mem _

theorem ext_induction {P : Ext A v n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (word : ∀ (t : ℕ) (f : Fin t → Fin n) (p : MvPolynomial (Fin v) A), P (p • word A v f))
    (z : Ext A v n) : P z := by
  rw [← (extBasis A v n).sum_repr z]
  refine Finset.sum_induction _ P add zero fun s _ => ?_
  rw [basis_word s rfl]
  exact word _ _ _

theorem piece_induction {t m : ℕ} {P : Ext A v n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (word : ∀ (f : Fin t → Fin n) (p : MvPolynomial (Fin v) A), p.IsHomogeneous m →
      P (p • word A v f))
    {z : Ext A v n} (hz : z ∈ pieceAt A v n t m) : P z := by
  rw [← (extBasis A v n).sum_repr z]
  refine Finset.sum_induction _ P add zero fun s _ => ?_
  by_cases hs : s.card = t
  · rw [basis_word s hs]
    exact word _ _ (hz.1 s hs)
  · have h : (extBasis A v n).repr z s = 0 := hz.2 s hs
    rwa [h, zero_smul]

theorem gen_mul_mem {t m : ℕ} (i : Fin n) {z : Ext A v n} (hz : z ∈ pieceAt A v n t m) :
    CliffordAlgebra.ι 0 (gen A v i) * z ∈ pieceAt A v n (t+1) m := by
  refine piece_induction (P := fun z => CliffordAlgebra.ι 0 (gen A v i) * z ∈ pieceAt A v n (t+1) m) ?_ ?_ ?_ hz
  · rw [mul_zero]; exact zero_mem _
  · intro a b ha hb
    rw [mul_add]; exact add_mem ha hb
  · intro f p hp
    rw [mul_smul_comm, word_cons]
    simpa using smul_mem hp (word_mem (A := A) (v := v) (Fin.cons i f : Fin (t+1) → Fin n))

theorem vector_sum (a : Fin n → MvPolynomial (Fin v) A) : a = ∑ i, a i • gen A v i := by
  simpa using ((Pi.basisFun (MvPolynomial (Fin v) A) (Fin n)).sum_repr a).symm

/-- Left multiplication by a vector with homogeneous coordinates. -/
theorem vector_mul_mem {t m k : ℕ} (a : Fin n → MvPolynomial (Fin v) A)
    (ha : ∀ i, (a i).IsHomogeneous k) {z : Ext A v n} (hz : z ∈ pieceAt A v n t m) :
    CliffordAlgebra.ι 0 a * z ∈ pieceAt A v n (t+1) (m+k) := by
  rw [vector_sum a, map_sum, Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  rw [map_smul, smul_mul_assoc]
  exact smul_mem (ha i) (gen_mul_mem i hz)

/-! ### The boundary of linear rows -/

/-- All entries of the row functional are linear forms. -/
def LinearRow (F : Row A v n) : Prop := ∀ i, (F (gen A v i)).IsHomogeneous 1

theorem LinearRow.apply {F : Row A v n} (hF : LinearRow F) {k : ℕ}
    (a : Fin n → MvPolynomial (Fin v) A) (ha : ∀ i, (a i).IsHomogeneous k) :
    (F a).IsHomogeneous (k+1) := by
  rw [vector_sum a, map_sum]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact (ha i).mul (hF i)

theorem boundary_one (F : Row A v n) : boundary F 1 = 0 :=
  CliffordAlgebra.contractLeft_one (Q := 0) F

theorem boundary_word_mem {F : Row A v n} (hF : LinearRow F) (t : ℕ) (f : Fin (t+1) → Fin n) :
    boundary F (word A v f) ∈ pieceAt A v n t 1 := by
  induction t with
  | zero =>
    rw [word_succ, sign, word_zero, boundary_one, mul_zero, sub_zero, ← word_zero (fun i => f i.succ)]
    simpa using smul_mem (hF (f 0)) (word_mem (A := A) (v := v) (fun i : Fin 0 => f i.succ))
  | succ t ih =>
    rw [word_succ, sign]
    refine sub_mem ?_ (gen_mul_mem _ (ih _))
    simpa using smul_mem (hF (f 0)) (word_mem (A := A) (v := v) (fun i => f i.succ))

theorem boundary_mem {F : Row A v n} (hF : LinearRow F) {t m : ℕ} {z : Ext A v n}
    (hz : z ∈ pieceAt A v n (t+1) m) : boundary F z ∈ pieceAt A v n t (m+1) := by
  refine piece_induction (P := fun z => boundary F z ∈ pieceAt A v n t (m+1)) ?_ ?_ ?_ hz
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]; exact add_mem ha hb
  · intro f p hp
    rw [map_smul, add_comm]
    exact smul_mem hp (boundary_word_mem hF t f)

theorem boundary_zero (F : Row A v n) {m : ℕ} {z : Ext A v n}
    (hz : z ∈ pieceAt A v n 0 m) : boundary F z = 0 := by
  refine piece_induction (P := fun z => boundary F z = 0) ?_ ?_ ?_ hz
  · exact map_zero _
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]
  · intro f p hp
    rw [map_smul, word_zero, boundary_one, smul_zero]

/-! ### Fixed total degree -/

/-- Exterior degree `t` in total degree `d`, zero outside `t ≤ d`. -/
def fixedTerm (A : Type*) [CommRing A] (v n d t : ℕ) : Submodule A (Ext A v n) :=
  if t ≤ d then pieceAt A v n t (d-t) else ⊥

theorem fixedTerm_of_le {d t : ℕ} (h : t ≤ d) :
    fixedTerm A v n d t = pieceAt A v n t (d-t) := ite_eq_left h

theorem fixedTerm_of_lt {d t : ℕ} (h : d < t) : fixedTerm A v n d t = ⊥ :=
  ite_eq_right (Nat.not_le.mpr h)

theorem fixedTerm_of_card_lt {t : ℕ} (d : ℕ) (h : n < t) : fixedTerm A v n d t = ⊥ := by
  unfold fixedTerm
  split_ifs
  · exact pieceAt_of_lt h _
  · rfl

/-- Reduce a map statement on fixed terms to one on pieces. -/
theorem fixedTerm_map {d t : ℕ} {B : Type*} [CommRing B] {v' n' : ℕ}
    (g : Ext A v n → Ext B v' n') (g0 : g 0 = 0)
    (hg : ∀ m z, z ∈ pieceAt A v n t m → g z ∈ pieceAt B v' n' t m)
    {z : Ext A v n} (hz : z ∈ fixedTerm A v n d t) : g z ∈ fixedTerm B v' n' d t := by
  by_cases h : t ≤ d
  · rw [fixedTerm_of_le h] at hz ⊢
    exact hg _ _ hz
  · rw [fixedTerm_of_lt (Nat.lt_of_not_le h)] at hz ⊢
    rw [(Submodule.mem_bot A).mp hz, g0]
    exact zero_mem _

theorem boundary_fixed {F : Row A v n} (hF : LinearRow F) {d t : ℕ} {z : Ext A v n}
    (hz : z ∈ fixedTerm A v n d (t+1)) : boundary F z ∈ fixedTerm A v n d t := by
  by_cases h : t+1 ≤ d
  · rw [fixedTerm_of_le h] at hz
    rw [fixedTerm_of_le (by omega), show d-t = d-(t+1)+1 by omega]
    exact boundary_mem hF hz
  · rw [fixedTerm_of_lt (Nat.lt_of_not_le h)] at hz
    rw [(Submodule.mem_bot A).mp hz, map_zero]
    exact zero_mem _

def fixedBoundary (F : Row A v n) (hF : LinearRow F) (d t : ℕ) :
    fixedTerm A v n d (t+1) →ₗ[A] fixedTerm A v n d t :=
  ((boundary F).restrictScalars A).restrict fun _ hz => boundary_fixed hF hz

@[simp] theorem fixedBoundary_coe (F : Row A v n) (hF : LinearRow F) (d t : ℕ)
    (z : fixedTerm A v n d (t+1)) :
    (fixedBoundary F hF d t z : Ext A v n) = boundary F (z : Ext A v n) := rfl

theorem fixedBoundary_square (F : Row A v n) (hF : LinearRow F) (d t : ℕ) :
    (fixedBoundary F hF d t).comp (fixedBoundary F hF d (t+1)) = 0 := by
  ext1 z
  exact Subtype.ext (square F _)

/-- The boundary vanishes on exterior degree zero. -/
theorem boundary_fixed_zero (F : Row A v n) {d : ℕ} {z : Ext A v n}
    (hz : z ∈ fixedTerm A v n d 0) : boundary F z = 0 := by
  rw [fixedTerm_of_le (Nat.zero_le d)] at hz
  exact boundary_zero F hz

/-! ### Coordinates of a fixed cardinality -/

theorem coord_sum (a : Finset (Fin n) → MvPolynomial (Fin v) A) (s : Finset (Fin n)) :
    coord s (∑ r, a r • extBasis A v n r) = a s := by
  exact congrFun ((extBasis A v n).repr_sum_self a) s

def pieceCoords (A : Type*) [CommRing A] (v n t m : ℕ) :
    pieceAt A v n t m ≃ₗ[A]
      ({s : Finset (Fin n) // s.card = t} → homogeneousSubmodule (Fin v) A m) where
  toFun z s := ⟨coord s.1 (z : Ext A v n), z.2.1 s.1 s.2⟩
  map_add' a b := by
    funext s
    exact Subtype.ext (map_add (coord s.1) (a : Ext A v n) b)
  map_smul' c a := by
    funext s
    exact Subtype.ext (((coord (A := A) (v := v) s.1).restrictScalars A).map_smul c (a : Ext A v n))
  invFun a := ⟨∑ r, (if h : r.card = t then (a ⟨r, h⟩ : MvPolynomial (Fin v) A) else 0) •
      extBasis A v n r, by
    refine ⟨fun s h => ?_, fun s h => ?_⟩
    · rw [coord_sum, dite_eq_left h]
      exact (a ⟨s, h⟩).2
    · rw [coord_sum, dite_eq_right h]⟩
  left_inv z := by
    refine Subtype.ext (coord_ext fun s => ?_)
    rw [coord_sum]
    split_ifs with h
    · rfl
    · exact (z.2.2 s h).symm
  right_inv a := by
    funext s
    refine Subtype.ext ?_
    change coord s.1 (∑ r, _ • extBasis A v n r) = _
    rw [coord_sum, dite_eq_left s.2]

theorem pieceCoords_apply {t m : ℕ} (z : pieceAt A v n t m)
    (s : {s : Finset (Fin n) // s.card = t}) :
    (pieceCoords A v n t m z s : MvPolynomial (Fin v) A) = coord s.1 (z : Ext A v n) := rfl

theorem pieceCoords_symm_coord {t m : ℕ}
    (a : {s : Finset (Fin n) // s.card = t} → homogeneousSubmodule (Fin v) A m)
    (s : Finset (Fin n)) :
    coord s ((pieceCoords A v n t m).symm a : Ext A v n) =
      if h : s.card = t then (a ⟨s, h⟩ : MvPolynomial (Fin v) A) else 0 :=
  coord_sum _ s

def fixedCoords (A : Type*) [CommRing A] (v n : ℕ) {d t : ℕ} (h : t ≤ d) :
    fixedTerm A v n d t ≃ₗ[A]
      ({s : Finset (Fin n) // s.card = t} → homogeneousSubmodule (Fin v) A (d-t)) :=
  (LinearEquiv.ofEq _ _ (fixedTerm_of_le h)).trans (pieceCoords A v n t (d-t))

theorem fixedCoords_apply {d t : ℕ} (h : t ≤ d) (z : fixedTerm A v n d t)
    (s : {s : Finset (Fin n) // s.card = t}) :
    (fixedCoords A v n h z s : MvPolynomial (Fin v) A) = coord s.1 (z : Ext A v n) := rfl

theorem fixedCoords_symm_coord {d t : ℕ} (h : t ≤ d)
    (a : {s : Finset (Fin n) // s.card = t} → homogeneousSubmodule (Fin v) A (d-t))
    (s : Finset (Fin n)) :
    coord s ((fixedCoords A v n h).symm a : Ext A v n) =
      if h : s.card = t then (a ⟨s, h⟩ : MvPolynomial (Fin v) A) else 0 :=
  coord_sum _ s

/-! ### Invertible row operations over the coefficient ring -/

/-- Constant coefficient extension of an invertible row operation. -/
def extendRows (v : ℕ) (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    (Fin n → MvPolynomial (Fin v) A) ≃ₗ[MvPolynomial (Fin v) A]
      (Fin n → MvPolynomial (Fin v) A) :=
  Matrix.toLin'OfInv
    (M := (LinearMap.toMatrix' e.symm.toLinearMap).map (C : A →+* MvPolynomial (Fin v) A))
    (M' := (LinearMap.toMatrix' e.toLinearMap).map (C : A →+* MvPolynomial (Fin v) A))
    (by rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
        simp only [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
        exact Matrix.map_one _ (map_zero _) (map_one _))
    (by rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
        simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
        exact Matrix.map_one _ (map_zero _) (map_one _))

theorem extendRows_symm (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    (extendRows v e).symm = extendRows v e.symm := rfl

theorem extendRows_gen (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (i j : Fin n) :
    extendRows v e (gen A v i) j = C (e (Pi.single i 1) j) := by
  change Matrix.toLin' ((LinearMap.toMatrix' e.toLinearMap).map
    (C : A →+* MvPolynomial (Fin v) A)) (Pi.single i 1) j = _
  simp [Matrix.toLin'_apply, LinearMap.toMatrix'_apply]

theorem LinearRow.rows {F : Row A v n} (hF : LinearRow F)
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    LinearRow (F.comp (extendRows v e).toLinearMap) := fun i =>
  hF.apply (k := 0) _ fun j => by
    change (extendRows v e (gen A v i) j).IsHomogeneous 0
    rw [extendRows_gen]
    exact isHomogeneous_C _ _

theorem rows_word_mem (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (t : ℕ) (f : Fin t → Fin n) :
    KoszulSlice.rows (extendRows v e) (word A v f) ∈ pieceAt A v n t 0 := by
  induction t with
  | zero =>
    rw [word_zero, map_one, ← word_zero (A := A) (v := v) f]
    exact word_mem f
  | succ t ih =>
    rw [word_succ, map_mul, rows_generator]
    refine vector_mul_mem (k := 0) _ (fun j => ?_) (ih _)
    rw [extendRows_gen]
    exact isHomogeneous_C _ _

theorem rows_mem (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) {t m : ℕ} {z : Ext A v n}
    (hz : z ∈ pieceAt A v n t m) :
    KoszulSlice.rows (extendRows v e) z ∈ pieceAt A v n t m := by
  refine piece_induction (P := fun z => KoszulSlice.rows (extendRows v e) z ∈ pieceAt A v n t m) ?_ ?_ ?_ hz
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]; exact add_mem ha hb
  · intro f p hp
    rw [map_smul]
    simpa using smul_mem hp (rows_word_mem (v := v) e t f)

theorem rows_symm (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    (KoszulSlice.rows (extendRows v e)).symm = KoszulSlice.rows (extendRows v e.symm) := rfl

/-- Restrict an equivalence whose two directions preserve the given submodules. -/
def restrictEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) (p : Submodule A M) (q : Submodule A N)
    (h : ∀ z ∈ p, e z ∈ q) (h' : ∀ z ∈ q, e.symm z ∈ p) : p ≃ₗ[A] q :=
  LinearEquiv.ofLinearMap (e.toLinearMap.restrict h) (e.symm.toLinearMap.restrict h')
    (by ext z; exact e.apply_symm_apply _) (by ext z; exact e.symm_apply_apply _)

def fixedRows (v : ℕ) (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (d t : ℕ) :
    fixedTerm A v n d t ≃ₗ[A] fixedTerm A v n d t :=
  restrictEquiv ((KoszulSlice.rows (extendRows v e)).toLinearEquiv.restrictScalars A) _ _
    (fun _ hz => fixedTerm_map _ (map_zero _) (fun _ _ h => rows_mem e h) hz)
    (fun _ hz => fixedTerm_map _ (map_zero _) (fun _ _ h => rows_mem e.symm h) hz)

@[simp] theorem fixedRows_coe (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (d t : ℕ)
    (z : fixedTerm A v n d t) :
    (fixedRows v e d t z : Ext A v n) = KoszulSlice.rows (extendRows v e) (z : Ext A v n) := rfl

theorem fixedRows_symm (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (d t : ℕ) :
    (fixedRows v e d t).symm = fixedRows v e.symm d t := rfl

/-- The row operation goes from the complex of `F ∘ e` to the complex of `F`. -/
theorem fixedRows_chain (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (F : Row A v n)
    (hF : LinearRow F) (d t : ℕ) (z : fixedTerm A v n d (t+1)) :
    fixedRows v e d t (fixedBoundary (F.comp (extendRows v e).toLinearMap) (hF.rows e) d t z) =
      fixedBoundary F hF d t (fixedRows v e d (t+1) z) :=
  Subtype.ext (rows_chain _ F _)

/-! ### Substitution in the coefficients -/

/-- A substitution whose values on the variables are linear forms, zero included. -/
def LinearSub (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A) : Prop :=
  ∀ i, (φ (X i)).IsHomogeneous 1

theorem LinearSub.apply {φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A}
    (hφ : LinearSub φ) {m : ℕ} {p : MvPolynomial (Fin v) A} (hp : p.IsHomogeneous m) :
    (φ p).IsHomogeneous m := by
  rw [aeval_unique φ]
  simpa using hp.aeval (φ ∘ X) hφ

/-- Apply a substitution to every coordinate. The variable sets may differ. -/
def substitute (n : ℕ) (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A) :
    Ext A v n →ₗ[A] Ext A w n :=
  ((extBasis A w n).equivFun.symm.restrictScalars A).toLinearMap ∘ₗ
    φ.toLinearMap.compLeft _ ∘ₗ ((extBasis A v n).equivFun.restrictScalars A).toLinearMap

theorem coord_substitute (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (s : Finset (Fin n)) (z : Ext A v n) :
    coord s (substitute n φ z) = φ (coord s z) :=
  congrFun ((extBasis A w n).equivFun.apply_symm_apply
    (fun r => φ ((extBasis A v n).equivFun z r))) s

theorem substitute_id (z : Ext A v n) : substitute n (AlgHom.id A _) z = z :=
  coord_ext fun s => coord_substitute _ s z

theorem substitute_comp (ψ : MvPolynomial (Fin w) A →ₐ[A] MvPolynomial (Fin x) A)
    (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A) (z : Ext A v n) :
    substitute n ψ (substitute n φ z) = substitute n (ψ.comp φ) z :=
  coord_ext fun s => by simp only [coord_substitute, AlgHom.comp_apply]

theorem substitute_smul (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (p : MvPolynomial (Fin v) A) (z : Ext A v n) :
    substitute n φ (p • z) = φ p • substitute n φ z :=
  coord_ext fun s => by simp only [coord_substitute, map_smul, smul_eq_mul, map_mul]

theorem substitute_basis (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (r : Finset (Fin n)) : substitute n φ (extBasis A v n r) = extBasis A w n r :=
  coord_ext fun s => by
    rw [coord_substitute, coord_basis, coord_basis]
    split_ifs <;> simp

theorem substitute_word (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    {t : ℕ} (f : Fin t → Fin n) : substitute n φ (word A v f) = word A w f := by
  by_cases hf : Function.Injective f
  · obtain ⟨s, hs, σ, rfl⟩ := sorted f hf
    rw [word_sorted, word_sorted]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul, one_smul, substitute_basis]
    · rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul, map_neg, substitute_basis]
  · rw [word_repeat f hf, word_repeat f hf, map_zero]

theorem substitute_gen_mul (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (i : Fin n) (z : Ext A v n) :
    substitute n φ (CliffordAlgebra.ι 0 (gen A v i) * z) =
      CliffordAlgebra.ι 0 (gen A w i) * substitute n φ z := by
  induction z using ext_induction with
  | zero => simp only [mul_zero, map_zero]
  | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
  | word t f p =>
    rw [mul_smul_comm, substitute_smul, substitute_smul, mul_smul_comm, word_cons,
      substitute_word, substitute_word, word_cons]

/-- Substitute in the entries of a row functional. -/
def substituteRow (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (F : Row A v n) : Row A w n :=
  (Pi.basisFun (MvPolynomial (Fin w) A) (Fin n)).constr (MvPolynomial (Fin w) A)
    fun i => φ (F (gen A v i))

theorem substituteRow_gen (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (F : Row A v n) (i : Fin n) :
    substituteRow φ F (gen A w i) = φ (F (gen A v i)) := by
  have h := (Pi.basisFun (MvPolynomial (Fin w) A) (Fin n)).constr_basis
    (MvPolynomial (Fin w) A) (fun i => φ (F (gen A v i))) i
  rwa [Pi.basisFun_apply] at h

theorem LinearRow.substitute {F : Row A v n} (hF : LinearRow F)
    {φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A} (hφ : LinearSub φ) :
    LinearRow (substituteRow φ F) := fun i => by
  rw [substituteRow_gen]
  exact hφ.apply (hF i)

theorem substitute_boundary (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (F : Row A v n) (z : Ext A v n) :
    substitute n φ (boundary F z) = boundary (substituteRow φ F) (substitute n φ z) := by
  induction z using ext_induction with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | word t f p =>
    rw [map_smul, substitute_smul, substitute_smul, map_smul]
    congr 1
    induction t with
    | zero =>
      rw [substitute_word, word_zero, word_zero, boundary_one, boundary_one, map_zero]
    | succ t ih =>
      rw [word_succ, sign, map_sub, substitute_smul, substitute_gen_mul, ih, substitute_gen_mul,
        sign, substituteRow_gen]

theorem substitute_mem {φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A}
    (hφ : LinearSub φ) {t m : ℕ} {z : Ext A v n} (hz : z ∈ pieceAt A v n t m) :
    substitute n φ z ∈ pieceAt A w n t m := by
  refine ⟨fun s h => ?_, fun s h => ?_⟩
  · rw [coord_substitute]
    exact hφ.apply (hz.1 s h)
  · rw [coord_substitute, hz.2 s h, map_zero]

/-- A linear substitution, not necessarily invertible, in a fixed total degree. -/
def fixedSubstitute (n : ℕ) (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (hφ : LinearSub φ) (d t : ℕ) : fixedTerm A v n d t →ₗ[A] fixedTerm A w n d t :=
  (substitute n φ).restrict fun _ hz =>
    fixedTerm_map _ (map_zero _) (fun _ _ h => substitute_mem hφ h) hz

@[simp] theorem fixedSubstitute_coe (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (hφ : LinearSub φ) (d t : ℕ) (z : fixedTerm A v n d t) :
    (fixedSubstitute n φ hφ d t z : Ext A w n) = substitute n φ (z : Ext A v n) := rfl

theorem fixedSubstitute_chain (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (hφ : LinearSub φ) (F : Row A v n) (hF : LinearRow F) (d t : ℕ)
    (z : fixedTerm A v n d (t+1)) :
    fixedSubstitute n φ hφ d t (fixedBoundary F hF d t z) =
      fixedBoundary (substituteRow φ F) (hF.substitute hφ) d t (fixedSubstitute n φ hφ d (t+1) z) :=
  Subtype.ext (substitute_boundary φ F _)

/-! ### Invertible linear changes of variables -/

def linearForms (u : (Fin v → A) →ₗ[A] (Fin v → A)) :
    MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin v) A :=
  aeval fun i => ∑ j, C (u (Pi.single i 1) j) * X j

theorem linearForms_X (u : (Fin v → A) →ₗ[A] (Fin v → A)) (i : Fin v) :
    linearForms u (X i) = ∑ j, C (u (Pi.single i 1) j) * X j := aeval_X _ _

theorem linearForms_linear (u : (Fin v → A) →ₗ[A] (Fin v → A)) : LinearSub (linearForms u) :=
  fun i => by
    rw [linearForms_X]
    exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _

theorem linearForms_vector (u : (Fin v → A) →ₗ[A] (Fin v → A)) (a : Fin v → A) :
    linearForms u (∑ j, C (a j) * X j) = ∑ j, C (u a j) * X j := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin v → A) := by
    simpa using ((Pi.basisFun A (Fin v)).sum_repr a).symm
  have hu : ∀ j, u a j = ∑ i, a i * u (Pi.single i 1) j := fun j => by
    conv_lhs => rw [ha]
    simp [map_sum, Finset.sum_apply]
  simp only [map_sum, map_mul, linearForms_X, hu, Finset.mul_sum, Finset.sum_mul,
    ← algebraMap_eq, AlgHom.commutes]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem linearForms_comp (u u' : (Fin v → A) →ₗ[A] (Fin v → A)) :
    (linearForms u).comp (linearForms u') = linearForms (u ∘ₗ u') := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, linearForms_X, linearForms_vector, linearForms_X]
  rfl

theorem linearForms_id : linearForms (LinearMap.id : (Fin v → A) →ₗ[A] (Fin v → A)) =
    AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [linearForms_X]
  simp [Pi.single_apply]

def changeVars (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) :
    MvPolynomial (Fin v) A ≃ₐ[A] MvPolynomial (Fin v) A :=
  AlgEquiv.ofAlgHom (linearForms u.toLinearMap) (linearForms u.symm.toLinearMap)
    (by rw [linearForms_comp, LinearEquiv.comp_symm, linearForms_id])
    (by rw [linearForms_comp, LinearEquiv.symm_comp, linearForms_id])

@[simp] theorem changeVars_apply (u : (Fin v → A) ≃ₗ[A] (Fin v → A))
    (p : MvPolynomial (Fin v) A) : changeVars u p = linearForms u.toLinearMap p := rfl

theorem changeVars_symm (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) :
    (changeVars u).symm = changeVars u.symm := rfl

/-- Mutually inverse linear substitutions give an equivalence in every fixed degree. -/
def fixedSubstituteEquiv (n : ℕ) (φ : MvPolynomial (Fin v) A →ₐ[A] MvPolynomial (Fin w) A)
    (ψ : MvPolynomial (Fin w) A →ₐ[A] MvPolynomial (Fin v) A)
    (hφ : LinearSub φ) (hψ : LinearSub ψ)
    (h : φ.comp ψ = AlgHom.id A _) (h' : ψ.comp φ = AlgHom.id A _) (d t : ℕ) :
    fixedTerm A v n d t ≃ₗ[A] fixedTerm A w n d t :=
  LinearEquiv.ofLinearMap (fixedSubstitute n φ hφ d t) (fixedSubstitute n ψ hψ d t)
    (LinearMap.ext fun z => Subtype.ext <|
      (substitute_comp φ ψ _).trans (by rw [h]; exact substitute_id _))
    (LinearMap.ext fun z => Subtype.ext <|
      (substitute_comp ψ φ _).trans (by rw [h']; exact substitute_id _))

def fixedVars (n : ℕ) (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (d t : ℕ) :
    fixedTerm A v n d t ≃ₗ[A] fixedTerm A v n d t :=
  fixedSubstituteEquiv n (linearForms u.toLinearMap) (linearForms u.symm.toLinearMap)
    (linearForms_linear _) (linearForms_linear _)
    (by rw [linearForms_comp, LinearEquiv.comp_symm, linearForms_id])
    (by rw [linearForms_comp, LinearEquiv.symm_comp, linearForms_id]) d t

@[simp] theorem fixedVars_coe (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (d t : ℕ)
    (z : fixedTerm A v n d t) :
    (fixedVars n u d t z : Ext A v n) = substitute n (linearForms u.toLinearMap) (z : Ext A v n) :=
  rfl

theorem fixedVars_symm (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (d t : ℕ) :
    (fixedVars n u d t).symm = fixedVars n u.symm d t := rfl

theorem fixedVars_chain (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (F : Row A v n)
    (hF : LinearRow F) (d t : ℕ) (z : fixedTerm A v n d (t+1)) :
    fixedVars n u d t (fixedBoundary F hF d t z) =
      fixedBoundary (substituteRow (linearForms u.toLinearMap) F)
        (hF.substitute (linearForms_linear _)) d t (fixedVars n u d (t+1) z) :=
  Subtype.ext (substitute_boundary _ F _)

end Unlabeled.KoszulDegree
