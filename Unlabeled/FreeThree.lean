module

public import Unlabeled.CappedErrors
public import Unlabeled.Two
public import Unlabeled.RelativeBound
public import Unlabeled.RelativeFiber
public import Unlabeled.FiveRigid
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.FreeThree
open Finset CappedErrors Zariski MvPolynomial Matrix Module
open scoped Classical

variable {n : ℕ}

theorem overlap (s t : Finset (Fin n)) : s.card + t.card ≤ n + (s ∩ t).card := by
  have := card_union_add_card_inter s t
  have h := card_le_univ (s ∪ t)
  simp only [Fintype.card_fin] at h
  omega

theorem fixed_count {f s : Finset (Fin n)} (hf : f.card = 3) (hs : n - 1 ≤ s.card) :
    2 ≤ (s ∩ f).card ∧ (s ∩ f).card ≤ 3 ∧
    n - 4 ≤ (s \ f).card ∧ ((s ∩ f).card = 2 → fᶜ ⊆ s) := by
  have := overlap s f
  have h := card_le_card (inter_subset_right (s₁ := s) (s₂ := f))
  rw [card_sdiff,inter_comm f s]
  refine ⟨by omega,by omega,by omega,fun he => ?_⟩
  have eq : s \ f = fᶜ := eq_of_subset_of_card_le
    (by intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2)
    (by rw [card_compl, Fintype.card_fin,card_sdiff,inter_comm f s]; omega)
  rw [← eq]
  exact sdiff_subset

def good {ι : Type} [Fintype ι] (d : ι → ℕ) := univ.filter fun j => d j ≤ 2

theorem select {ι : Type} [Fintype ι] (hn : 9 ≤ n) (hm : Fintype.card ι = n+2)
    (d : ι → ℕ) (hs : ∑ j, d j ≤ 2*n) (s : ι → Finset (Fin n))
    (hc : ∀ j, (s j).card = n - d j) (f : Finset (Fin n)) (hf : f.card = 3) :
    ∃ i j, i ≠ j ∧ n-2 ≤ (s i ∩ s j).card ∧
      ((2 ≤ zCount d ∧ s i = univ ∧ s j = univ ∧ 0 < (good d \ {i,j}).card) ∨
      (zCount d ≤ 1 ∧ d i ≤ 1 ∧ d j ≤ 1 ∧ (s i ∩ f).card = (s j ∩ f).card ∧
        4 < (good d \ {i,j}).card)) := by
  have hm' : Fintype.card ι = m0 n 1 := by unfold m0; omega
  obtain ⟨e,_,he,_,_,hz,hg,_⟩ := exists_monotone_equiv hm' d
  have rest (i j : ι) : gCount d - 2 ≤ (good d \ {i,j}).card := by
    have h := le_card_sdiff {i,j} (good d)
    have h' := card_insert_le i ({j} : Finset ι)
    rw [card_singleton] at h'
    change (good d).card - 2 ≤ _
    omega
  rcases le_or_gt (zCount d) 1 with h|h
  · obtain ⟨ha,hb⟩ := appendixB2_z_le_one hn (d := d ∘ e) (by simpa [Function.comp,he]) (hz ▸ h)
    rw [hg] at hb
    let t := univ.filter fun i => (d ∘ e) i ≤ 1
    have ht : ({2,3} : Finset ℕ).card < t.card := by
      change 3 ≤ t.card at ha
      exact lt_of_lt_of_le (by decide) ha
    obtain ⟨i,hi,j,hj,hij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
      (f := fun i => (s (e i) ∩ f).card) (by
        intro k hk
        have hk' : d (e k) ≤ 1 := (mem_filter.mp hk).2
        have H := fixed_count (s := s (e k)) hf (by rw [hc]; omega)
        simp only [SetLike.mem_coe, mem_insert,mem_singleton]
        omega)
    have hi' : d (e i) ≤ 1 := (mem_filter.mp hi).2
    have hj' : d (e j) ≤ 1 := (mem_filter.mp hj).2
    have ho := overlap (s (e i)) (s (e j))
    rw [hc,hc] at ho
    exact ⟨_,_,e.injective.ne hij,by omega,.inr ⟨h,hi',hj',eq,hb.trans_le (rest _ _)⟩⟩
  · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (univ.filter fun i => d i = 0).card from h)
    have full (k) (hk : d k = 0) : s k = univ :=
      eq_univ_of_card _ (by simp [hc,hk])
    have a := full i (mem_filter.mp hi).2
    have b := full j (mem_filter.mp hj).2
    have H : 3 * (univ.filter fun i => ¬ d i ≤ 2).card ≤ ∑ i, d i := by
      rw [card_filter,mul_sum]
      exact sum_le_sum fun i _ => by split <;> omega
    have H' := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => d i ≤ 2)
    rw [card_univ,hm] at H'
    have hg' : 2 < gCount d := by unfold gCount countLe; omega
    exact ⟨i,j,hij,by simp [a,b],.inl ⟨h,a,b,lt_of_lt_of_le (by omega) (rest i j)⟩⟩


variable {K : Type} [Field K] [IsAlgClosed K] {A B D : Type} [Finite A] [Finite B] [Finite D]

def left (x : A ⊕ B → K) := x ∘ Sum.inl
def right (x : A ⊕ B → K) := x ∘ Sum.inr
def fiberAt (S : Set (A ⊕ B → K)) (x : A → K) := {y | Sum.elim x y ∈ S}

theorem left_constructible {S : Set (A ⊕ B → K)} (hc : IsPolyConstructible S) :
    IsPolyConstructible (left '' S) := by
  have eq : (left : (A ⊕ B → K) → A → K) = polyMap (fun i => X (.inl i)) := by
    ext; simp [left,polyMap]
  rw [eq]
  exact hc.image_polyMap _

theorem split_dim {S : Set (A ⊕ B → K)} (hc : IsPolyConstructible S) {d : ℕ}
    (h : ∀ x ∈ left '' S, zdim (fiberAt S x) ≤ d) :
    zdim S ≤ zdim (left '' S) + d := by
  have eq : (left : (A ⊕ B → K) → A → K) =
      ratMap (fun i => X (.inl i)) (fun _ => 1) := by ext; simp [left,ratMap]
  rw [eq] at h ⊢
  apply zdim_le_image_add_of_fiber_le hc (fun _ _ _ => by simp)
  rw [← eq] at h ⊢
  intro x hx
  let p : A ⊕ B → MvPolynomial B K := Sum.elim (fun i => C (x i)) X
  refine (zdim_mono ?_).trans ((zdim_image_polyMap_le p (fiberAt S x)).trans (h x hx))
  rintro w ⟨hw,rfl⟩
  have hw' : Sum.elim (left w) (right w) = w := by ext i; cases i <;> rfl
  refine ⟨right w,show Sum.elim _ _ ∈ S from hw' ▸ hw,?_⟩
  ext i; cases i <;> simp [polyMap,p,left,right]

theorem dim_cap (S : Set (A → K)) : zdim S ≤ Nat.card A :=
  (zdim_mono (Set.subset_univ S)).trans_eq zdim_univ

theorem binary {S : Set (A ⊕ B → K)} (hc : IsPolyConstructible S) :
    zdim S ≤ zdim (left '' S) + zdim (right '' S) := by
  apply split_dim hc
  intro x _
  apply zdim_mono
  exact fun y hy => ⟨Sum.elim x y,hy,rfl⟩

abbrev Entry := Fin 2 × Fin 2
abbrev Pivot := Equiv.Perm (Fin 4)
abbrev Plane (K : Type) := Fin 4 → K

omit [IsAlgClosed K] in
theorem plane_eqs {a : Plane K} {p : Pivot} {w : Entry → K} (h : lineInPlane a p w)
    (j : Fin 2) : a (p j.castSucc.castSucc) + a (p 2)*w (0,j) + a (p 3)*w (1,j) = 0 := by
  have hu := h.1
  have hv := h.2
  rw [dotProduct, ← Equiv.sum_comp p, Fin.sum_univ_four] at hu hv
  fin_cases j
  · simpa [lineU] using hu
  · simpa [lineV] using hv

theorem plane_dim {a : Plane K} (ha : a ≠ 0) (p : Pivot)
    (S : Set (Entry → K)) (h : ∀ w ∈ S, lineInPlane a p w) : zdim S ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · simp
  have cap := dim_cap (Set.univ : Set (Fin 2 → K))
  simp at cap
  rcases lineInPlane_pivot_ne_zero ha (h u hu) with h2|h3
  · let q : Entry → MvPolynomial (Fin 2) K := fun (i,j) =>
      if i = 0 then -(C (a (p j.castSucc.castSucc)) + C (a (p 3))*X j)*C (a (p 2))⁻¹
      else X j
    refine (zdim_mono ?_).trans ((zdim_image_polyMap_le q _).trans cap)
    intro w hw
    refine ⟨fun j => w (1,j),Set.mem_univ _,?_⟩
    ext ⟨i,j⟩
    have he := plane_eqs (h w hw) j
    fin_cases i <;> simp [polyMap,q]
    field_simp
    linear_combination -he
  · let q : Entry → MvPolynomial (Fin 2) K := fun (i,j) =>
      if i = 1 then -(C (a (p j.castSucc.castSucc)) + C (a (p 2))*X j)*C (a (p 3))⁻¹
      else X j
    refine (zdim_mono ?_).trans ((zdim_image_polyMap_le q _).trans cap)
    intro w hw
    refine ⟨fun j => w (0,j),Set.mem_univ _,?_⟩
    ext ⟨i,j⟩
    have he := plane_eqs (h w hw) j
    fin_cases i <;> simp [polyMap,q]
    field_simp
    linear_combination -he

omit [IsAlgClosed K] in
theorem cross_dim {a b : Plane K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : LinearMap.ker (dotProductBilin K K a) ≠ LinearMap.ker (dotProductBilin K K b))
    (p : Pivot) (S : Set (Entry → K))
    (h : ∀ w ∈ S, lineInPlane a p w ∧ lineInPlane b p w) : zdim S = 0 := by
  apply zdim_of_finite
  apply Set.Subsingleton.finite
  intro w hw u hu
  obtain ⟨_,h1,h2,h3,h4⟩ := lineInPlane_cramer ha hb hne (h w hw).1 (h w hw).2
  obtain ⟨_,g1,g2,g3,g4⟩ := lineInPlane_cramer ha hb hne (h u hu).1 (h u hu).2
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta,Fin.isValue] <;> grind


abbrev Triple := (Entry ⊕ Entry) ⊕ Entry

def coord (i : Fin 3) (w : Triple → K) : Entry → K :=
  ![left (left w),right (left w),right w] i

theorem triple_dim {S : Set (Triple → K)} (hc : IsPolyConstructible S)
    (q : Fin 3 → ℕ) (h : ∀ i, zdim (coord i '' S) ≤ q i) : zdim S ≤ ∑ i, q i := by
  rw [Fin.sum_univ_three]
  apply (binary hc).trans
  apply Nat.add_le_add _ (h 2)
  apply (binary (left_constructible hc)).trans
  rw [Set.image_image,Set.image_image]
  exact Nat.add_le_add (h 0) (h 1)

def present (s : Finset (Fin 3)) (i : Fin 3) : ℕ := if i ∈ s then 1 else 0

def perLine (p : Pivot) (a b : Plane K) (t : ℕ) (w : Entry → K) : Prop :=
  (1 ≤ t → lineInPlane a p w) ∧ (2 ≤ t → lineInPlane b p w)

def distinct (a b : Plane K) : Prop :=
  LinearMap.ker (dotProductBilin K K a) ≠ LinearMap.ker (dotProductBilin K K b)

theorem fixed_dim {S : Set (Triple → K)} (hc : IsPolyConstructible S)
    (s t : Finset (Fin 3)) (p : Fin 3 → Pivot) (a b : Fin 3 → Plane K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i ∈ s ∩ t, distinct (a i) (b i))
    (hw : ∀ w ∈ S, ∀ i, perLine (p i) (a i) (b i) (present s i + present t i) (coord i w)) :
    zdim S + 2*(s.card + t.card) ≤ 12 := by
  let q := fun i => 4 - 2*(present s i + present t i)
  have H : zdim S ≤ ∑ i, q i := by
    apply triple_dim hc
    intro i
    have h : ∀ u ∈ coord i '' S, perLine (p i) (a i) (b i) (present s i + present t i) u := by
      rintro _ ⟨w,hw',rfl⟩; exact hw w hw' i
    by_cases hi : i ∈ s ∩ t
    · obtain ⟨hs,ht⟩ := mem_inter.mp hi
      rw [cross_dim (ha i) (hb i) (hd i hi) (p i) _ (fun u hu =>
        ⟨(h u hu).1 (by simp [present,hs,ht]),(h u hu).2 (by simp [present,hs,ht])⟩)]
      exact Nat.zero_le _
    by_cases hn : i ∈ s ∨ i ∈ t
    · apply (plane_dim (ha i) (p i) _ (fun u hu => (h u hu).1 (by unfold present; split_ifs <;> grind))).trans
      simp only [mem_inter] at hi
      unfold q present; split_ifs <;> grind
    · simp only [not_or] at hn
      simpa [q,present,hn.1,hn.2,Entry,Nat.card_eq_fintype_card] using dim_cap (coord i '' S)
  have sum (u : Finset (Fin 3)) : ∑ i, present u i = u.card := by
    simp [present]
  have hq : ∑ i, (q i + 2*(present s i + present t i)) = 12 := by
    calc
      _ = ∑ _ : Fin 3, 4 := sum_congr rfl fun i _ => by unfold q present; split_ifs <;> decide
      _ = 12 := by simp
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum,sum] at hq
  omega

def same (a b : Fin 3 → Plane K) := univ.filter fun i => ¬ distinct (a i) (b i)

theorem lines_dim {S : Set (Triple → K)} (hc : IsPolyConstructible S)
    (p : Fin 3 → Pivot) (a b : Fin 3 → Plane K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hw : ∀ w ∈ S, ∀ i, lineInPlane (a i) (p i) (coord i w) ∧
      lineInPlane (b i) (p i) (coord i w)) :
    zdim S ≤ 2 * (same a b).card := by
  have eq : 2 * (same a b).card = ∑ i, if i ∈ same a b then 2 else 0 := by
    simp [mul_comm]
  rw [eq]
  apply triple_dim hc
  intro i
  have h : ∀ u ∈ coord i '' S, lineInPlane (a i) (p i) u ∧ lineInPlane (b i) (p i) u := by
    rintro _ ⟨w,hw',rfl⟩; exact hw w hw' i
  split
  · exact plane_dim (ha i) (p i) _ fun u hu => (h u hu).1
  · next h' =>
    simp [same] at h'
    exact (cross_dim (ha i) (hb i) h' (p i) _ h).le

omit [IsAlgClosed K] in
theorem exclude_three (c d : Camera K) (x y : Fin 3 → ImageLine K)
    (hd : c.center ≠ d.center)
    (hn : ∀ v : Fin 3 → K, (∀ i, (x i).rep ⬝ᵥ v = 0) → v = 0) :
    ¬ ∀ i, backproj c (x i) = backproj d (y i) := by
  intro he
  apply hd
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (by rw [c.finrank_center,d.finrank_center])
  intro v hv
  apply hn (c.matrix *ᵥ v)
  intro i
  rw [← mem_backproj_iff,he]
  exact center_le_backproj d _ hv


/-- The affine slice of a projective line in any nonempty pivot chart. -/
theorem center_dim (L : Line K) (k : Fin 4) (S : Set (Fin 4 → K))
    (h : ∀ v ∈ S, v ∈ L.space ∧ v k = 1) : zdim S ≤ 1 := by
  obtain ⟨u,w,he⟩ := L.exists_isBasis
  have H (v) (hv : v ∈ S) : ∃ a b : K, a • u + b • w = v := by
    apply Submodule.mem_span_pair.mp
    rw [he]; exact (h v hv).1
  have cap := dim_cap (Set.univ : Set (Unit → K))
  simp at cap
  by_cases hu : u k ≠ 0
  · let p : Fin 4 → MvPolynomial Unit K := fun i =>
      (1-X ()*C (w k))*C (u k)⁻¹*C (u i)+X ()*C (w i)
    refine (zdim_mono ?_).trans ((zdim_image_polyMap_le p _).trans cap)
    intro v hv
    obtain ⟨a,b,rfl⟩ := H v hv
    have eq : a*u k + b*w k = 1 := (h _ hv).2
    refine ⟨fun _ => b,Set.mem_univ _,?_⟩
    ext i
    simp [polyMap,p,show 1-b*w k = a*u k by linear_combination -eq]
    field_simp; simp
  · push Not at hu
    let p : Fin 4 → MvPolynomial Unit K := fun i => X ()*C (u i)+C (w k)⁻¹*C (w i)
    refine (zdim_mono ?_).trans ((zdim_image_polyMap_le p _).trans cap)
    intro v hv
    obtain ⟨a,b,rfl⟩ := H v hv
    have eq : a*u k + b*w k = 1 := (h _ hv).2
    simp [hu] at eq
    refine ⟨fun _ => a,Set.mem_univ _,?_⟩
    ext i
    simp [polyMap,p,← eq_inv_of_mul_eq_one_left eq]

abbrev Block := Fin 3 × Fin 3

theorem normalized_dim (r : Block) (S : Set (Block → K)) (h : ∀ x ∈ S, x r = 1) :
    zdim S ≤ 8 := by
  let p : Block → MvPolynomial {i : Block // i ≠ r} K :=
    fun i => if hi : i ≠ r then X ⟨i,hi⟩ else 1
  have cap := dim_cap (Set.univ : Set ({i : Block // i ≠ r} → K))
  have card : Nat.card {i : Block // i ≠ r} = 8 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    simp [Block]
  rw [card] at cap
  refine (zdim_mono ?_).trans ((zdim_image_polyMap_le p _).trans cap)
  intro x hx
  refine ⟨fun i => x i,Set.mem_univ _,?_⟩
  ext i
  by_cases hi : i = r
  · subst i; simp [p,polyMap,h x hx]
  · simp [p,polyMap,hi]

section CameraChart
omit [IsAlgClosed K]

def quotientBlock (M : Matrix (Fin 3) (Fin 4) K) (k : Fin 4) :=
  M.submatrix id k.succAbove

theorem quotient_formula (M : Matrix (Fin 3) (Fin 4) K) (k : Fin 4) (v : Fin 4 → K)
    (hv : v k = 1) (hk : M *ᵥ v = 0) (x : Fin 4 → K) :
    M *ᵥ x = quotientBlock M k *ᵥ (fun j => x (k.succAbove j) - x k * v (k.succAbove j)) := by
  ext i
  have hi := congrFun hk i
  simp only [mulVec,dotProduct,Pi.zero_apply] at hi ⊢
  rw [Fin.sum_univ_succAbove _ k,hv,mul_one] at hi
  rw [Fin.sum_univ_succAbove _ k]
  simp only [quotientBlock,submatrix_apply,id_eq,mul_sub,sum_sub_distrib,
    show ∀ j, M i (k.succAbove j) * (x k * v (k.succAbove j)) =
      x k * (M i (k.succAbove j) * v (k.succAbove j)) from fun j => by ring,← mul_sum]
  linear_combination x k * hi

theorem quotient_rank (M : Matrix (Fin 3) (Fin 4) K) (hm : M.rank = 3)
    (k : Fin 4) (v : Fin 4 → K) (hv : v k = 1) (hk : M *ᵥ v = 0) :
    (quotientBlock M k).rank = 3 := by
  have hs : Function.Surjective M.mulVec := mulVec_surjective_iff_rank_eq_card.mpr (by rw [hm,Fintype.card_fin])
  suffices Function.Surjective (quotientBlock M k).mulVec by
    simpa using mulVec_surjective_iff_rank_eq_card.mp this
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨_,(quotient_formula M k v hv hk x).symm⟩

def Represents (d : Camera K) (k : Fin 4) (r : Block) (v : Fin 4 → K) (u : Block → K) :=
  v ∈ d.center ∧ v k = 1 ∧ u r = 1 ∧
  ∃ M : Matrix (Fin 3) (Fin 4) K, ∃ hr : M.rank = 3, Camera.mk' M hr = d ∧
    ∀ i j, quotientBlock M k i j = u (i,j)

theorem cover (d : Camera K) :
    ∃ k r v u, Represents d k r v u := by
  have hn : d.center ≠ ⊥ := by
    intro h
    have := d.finrank_center
    rw [h,finrank_bot] at this
    contradiction
  obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw'
  change w k ≠ 0 at hk
  let v := (w k)⁻¹ • w
  have hv : v k = 1 := inv_mul_cancel₀ hk
  have hc : v ∈ d.center := d.center.smul_mem _ hw
  have hr := quotient_rank d.matrix d.rank_matrix k v hv hc
  let N := quotientBlock d.matrix k
  have nz : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    have he : N = 0 := by ext i j; exact h i j
    change N.rank = 3 at hr
    simp [he] at hr
  obtain ⟨i,j,hij⟩ := nz
  let a := (N i j)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hij
  have hm : (a • d.matrix).rank = 3 :=
    (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)).trans d.rank_matrix
  refine ⟨k,(i,j),v,fun ij => a * N ij.1 ij.2,hc,hv,inv_mul_cancel₀ hij,
    a • d.matrix,hm,?_,fun _ _ => rfl⟩
  exact ((Camera.mk'_eq_iff hm d.rank_matrix).mpr ⟨Units.mk0 a ha,rfl⟩).trans d.mk'_matrix

theorem unique_camera {d e : Camera K} {k r v u}
    (h : Represents d k r v u) (g : Represents e k r v u) : d = e := by
  obtain ⟨hd,hv,_,M,hm,rfl,hM⟩ := h
  obtain ⟨he,_,_,N,hn,rfl,hN⟩ := g
  rw [Camera.center_mk'] at hd he
  have eq : quotientBlock M k = quotientBlock N k := by ext i j; rw [hM,hN]
  have h : M = N := by
    apply Matrix.ext
    intro i j
    have h1 := quotient_formula M k v hv hd (Pi.single j 1)
    rw [eq,← quotient_formula N k v hv he,mulVec_single_one,mulVec_single_one] at h1
    exact congrFun h1 i
  subst N
  rfl
end CameraChart


omit [IsAlgClosed K] in
theorem backproj_distinct (c : Camera K) {x y : ImageLine K} (h : x ≠ y) :
    backproj c x ≠ backproj c y := by
  intro he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  change x.rep i ≠ 0 at hi
  have hs : Function.Surjective c.matrix.mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by rw [c.rank_matrix,Fintype.card_fin])
  have eq : (y.rep i / x.rep i) • x.rep = y.rep := by
    ext j
    obtain ⟨v,hv⟩ := hs (Pi.single j (x.rep i) - Pi.single i (x.rep j))
    have H : v ∈ backproj c x := by
      rw [mem_backproj_iff,hv,dotProduct_sub,dotProduct_single,dotProduct_single,mul_comm,sub_self]
    rw [he,mem_backproj_iff,hv,dotProduct_sub,dotProduct_single,dotProduct_single] at H
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
    linear_combination -H
  apply h
  exact x.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨_,eq⟩).symm.trans y.mk_rep)

omit [IsAlgClosed K] in
theorem center_on_line (c d : Camera K) {x y : ImageLine K} (h : x ≠ y)
    (u w : ImageLine K) (h₁ : backproj c x = backproj d u)
    (h₂ : backproj c y = backproj d w) :
    d.center ≤ (backprojLine (backproj_distinct c h)).space :=
  le_inf (h₁.symm ▸ center_le_backproj d u) (h₂.symm ▸ center_le_backproj d w)

abbrev Pair (A : Type) := (A ⊕ Fin 4) ⊕ Block
abbrev Five := Fin 5 × Fin 2

/-- Only the first camera parameters and the prescribed intersection line
enter the restriction on the second camera. -/
theorem pair_dim {S : Set (Pair A → K)} (hc : IsPolyConstructible S)
    (L : (A → K) → Line K) (k : Fin 4) (r : Block)
    (h : ∀ w ∈ S, right (left w) ∈ (L (left (left w))).space ∧
      right (left w) k = 1 ∧ right w r = 1) :
    zdim S ≤ zdim (left '' (left '' S)) + 1 + 8 := by
  apply (split_dim hc (d := 8) ?_).trans
  · apply Nat.add_le_add_right
    apply split_dim (left_constructible hc)
    intro x _
    apply center_dim (L x) k
    rintro v ⟨w,hw,he⟩
    have H := h w hw
    rw [he] at H
    exact ⟨H.1,H.2.1⟩
  · intro x _
    exact normalized_dim r _ fun u hu => (h (Sum.elim x u) hu).2.2

theorem pair_relative {S : Set (Pair (D ⊕ A) → K)} (hc : IsPolyConstructible S)
    (L : (D ⊕ A → K) → Line K) (k : Fin 4) (r : Block)
    (h : ∀ w ∈ S, right (left w) ∈ (L (left (left w))).space ∧
      right (left w) k = 1 ∧ right w r = 1)
    (hf : ∀ x ∈ left '' (left '' (left '' S)), zdim (fiberAt (left '' (left '' S)) x) ≤ 1) :
    zdim S ≤ Nat.card D + 10 := by
  have H := pair_dim hc L k r h
  have G := split_dim (left_constructible (left_constructible hc)) hf
  have := dim_cap (left '' (left '' (left '' S)))
  omega

/-- The target includes the earlier variables. A missed value has empty fiber. -/
theorem generic_five {S : Set (A → K)} (hs : zdim S ≤ Nat.card D + 10)
    (num den : D ⊕ Five → MvPolynomial A K)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    GenericIn {y | zdim {x ∈ S | ratMap num den x = y} = 0} Set.univ := by
  apply (genericIn_relative_upper (num := num) hd isIrred_univ).mono
  rintro y ⟨hy,_⟩
  by_cases h : y ∈ ratMap num den '' S
  · have H := hy h
    rw [zdim_univ,Nat.card_sum,show Nat.card Five = 10 by simp [Five,Nat.card_eq_fintype_card]] at H
    change zdim _ = 0
    omega
  · have he : {x ∈ S | ratMap num den x = y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx.1,hx.2⟩
    simp [he]

/-- Add the line choices after restricting to an actual coincidence stratum. -/
theorem stratum {S : Set (A ⊕ Triple → K)} (hc : IsPolyConstructible S)
    {c d : ℕ} (hd : zdim (left '' S) ≤ d)
    (p : Fin 3 → Pivot) (a b : (A → K) → Fin 3 → Plane K)
    (h : ∀ x ∈ left '' S, (same (a x) (b x)).card ≤ c ∧
      (∀ i, a x i ≠ 0) ∧ (∀ i, b x i ≠ 0))
    (hw : ∀ w ∈ S, ∀ i, lineInPlane (a (left w) i) (p i) (coord i (right w)) ∧
      lineInPlane (b (left w) i) (p i) (coord i (right w))) :
    zdim S ≤ d + 2*c := by
  apply (split_dim hc (d := 2*c) ?_).trans (Nat.add_le_add_right hd _)
  intro x hx
  have hf : IsPolyConstructible (fiberAt S x) := by
    have eq : Sum.elim x = fun u : Triple → K =>
        polyMap (Sum.elim (fun i => C (x i)) X) u := by
      ext u i; cases i <;> simp [polyMap]
    unfold fiberAt
    rw [eq]
    exact hc.preimage_polyMap _
  obtain ⟨he,ha,hb⟩ := h x hx
  exact (lines_dim hf p (a x) (b x) ha hb (fun u hu => hw (Sum.elim x u) hu)).trans
    (Nat.mul_le_mul_left _ he)


section FiveMap
open scoped Matrix

/-- Polynomial lift of a projected basis vector in a center chart. -/
def project (k : Fin 4) (u : Fin 4 → MvPolynomial (Pair A) K) (i : Fin 3) :
    MvPolynomial (Pair A) K :=
  ∑ j : Fin 3, X (.inr (i,j)) *
    (u (k.succAbove j) - u k * X (.inl (.inr (k.succAbove j))))

def observation (k : Fin 4) (u v : Fin 4 → MvPolynomial (Pair A) K) :=
  project k u ⨯₃ project k v

omit [Finite A] [IsAlgClosed K] in
theorem observation_eq (k : Fin 4) (u v : Fin 4 → MvPolynomial (Pair A) K)
    (w : Pair A → K) (M : Matrix (Fin 3) (Fin 4) K)
    (hv : right (left w) k = 1) (hk : M *ᵥ right (left w) = 0)
    (hu : ∀ i j, quotientBlock M k i j = right w (i,j)) :
    eval w ∘ observation k u v = imageVec M (eval w ∘ u) (eval w ∘ v) := by
  have eq (b : Fin 4 → MvPolynomial (Pair A) K) :
      eval w ∘ project k b = M *ᵥ (eval w ∘ b) := by
    rw [quotient_formula M k _ hv hk]
    ext i
    simp [project,mulVec,dotProduct,hu,right,left]
  rw [observation,map_cross,eq,eq]
  rfl

abbrev Source (D A : Type) := Pair (D ⊕ A)
abbrev Frames (D A K : Type) [Field K] :=
  Fin 5 → Fin 4 → MvPolynomial (Source D A) K

def fiveNum (k : Fin 4) (u v : Frames D A K) (p : Fin 5 → Fin 3) :
    D ⊕ Five → MvPolynomial (Source D A) K :=
  Sum.elim (fun i => X (.inl (.inl (.inl i))))
    (fun ij => observation k (u ij.1) (v ij.1) ((p ij.1).succAbove ij.2))

def fiveDen (k : Fin 4) (u v : Frames D A K) (p : Fin 5 → Fin 3) :
    D ⊕ Five → MvPolynomial (Source D A) K :=
  Sum.elim (fun _ => 1) (fun ij => observation k (u ij.1) (v ij.1) (p ij.1))

def fiveMap (k : Fin 4) (u v : Frames D A K) (p : Fin 5 → Fin 3) :=
  ratMap (fiveNum k u v p) (fiveDen k u v p)

/- The first target block retains the earlier variables. The second consists
of five ordinary dehomogenized images. -/
omit [Finite A] [Finite D] [IsAlgClosed K] in
theorem fiveMap_eq (k : Fin 4) (u v : Frames D A K) (p : Fin 5 → Fin 3)
    (w : Source D A → K) (M : Matrix (Fin 3) (Fin 4) K)
    (hv : right (left w) k = 1) (hk : M *ᵥ right (left w) = 0)
    (hu : ∀ i j, quotientBlock M k i j = right w (i,j)) :
    let z := fun i => imageVec M (eval w ∘ u i) (eval w ∘ v i)
    fiveMap k u v p w = Sum.elim (left (left (left w)))
      (fun ij => z ij.1 ((p ij.1).succAbove ij.2) / z ij.1 (p ij.1)) := by
  intro z
  ext i
  cases i with
  | inl i => simp [fiveMap,ratMap,fiveNum,fiveDen,left]
  | inr ij =>
    have eq := observation_eq k (u ij.1) (v ij.1) w M hv hk hu
    exact congrArg₂ (· / ·) (congrFun eq _) (congrFun eq _)

theorem two_coincidences {S : Set (Source D A → K)} (hc : IsPolyConstructible S)
    (L : (D ⊕ A → K) → Line K) (k : Fin 4) (r : Block)
    (h : ∀ w ∈ S, right (left w) ∈ (L (left (left w))).space ∧
      right (left w) k = 1 ∧ right w r = 1)
    (hf : ∀ x ∈ left '' (left '' (left '' S)), zdim (fiberAt (left '' (left '' S)) x) ≤ 1)
    (u v : Frames D A K) (p : Fin 5 → Fin 3)
    (hd : ∀ w ∈ S, ∀ i, eval w (observation k (u i) (v i) (p i)) ≠ 0) :
    GenericIn {y | zdim {w ∈ S | fiveMap k u v p w = y} = 0 ∧
      ∀ T : Set (Source D A ⊕ Triple → K), IsPolyConstructible T →
      left '' T ⊆ {w ∈ S | fiveMap k u v p w = y} →
      ∀ (q : Fin 3 → Pivot) (a b : (Source D A → K) → Fin 3 → Plane K),
        (∀ x ∈ left '' T, (same (a x) (b x)).card = 2 ∧
          (∀ i, a x i ≠ 0) ∧ (∀ i, b x i ≠ 0)) →
        (∀ w ∈ T, ∀ i, lineInPlane (a (left w) i) (q i) (coord i (right w)) ∧
          lineInPlane (b (left w) i) (q i) (coord i (right w))) → zdim T ≤ 4} Set.univ := by
  have H := generic_five (pair_relative hc L k r h hf) (fiveNum k u v p) (fiveDen k u v p)
    (by intro w hw i; cases i with
        | inl i => simp [fiveDen]
        | inr ij => exact hd w hw ij.1)
  apply H.mono
  rintro y ⟨hy,_⟩
  refine ⟨hy,?_⟩
  intro T ht hs q a b he hw
  exact stratum ht (c := 2) ((zdim_mono hs).trans_eq hy) q a b
    (fun x hx => ⟨(he x hx).1.le,(he x hx).2⟩) hw
end FiveMap


/-- A single observation can come from either camera. -/
theorem fixed_views {S : Set (Triple → K)} (hc : IsPolyConstructible S)
    (s t : Finset (Fin 3)) (p : Fin 3 → Pivot) (a b : Fin 3 → Plane K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i ∈ s ∩ t, distinct (a i) (b i))
    (hs : ∀ w ∈ S, ∀ i ∈ s, lineInPlane (a i) (p i) (coord i w))
    (ht : ∀ w ∈ S, ∀ i ∈ t, lineInPlane (b i) (p i) (coord i w)) :
    (s.card = 2 → t.card = 2 → zdim S ≤ 4) ∧
    (s.card = 3 → t.card = 3 → zdim S = 0) := by
  let a' := fun i => if i ∈ s then a i else b i
  have H := fixed_dim hc s t p a' b
    (fun i => by unfold a'; split; exact ha i; exact hb i) hb
    (fun i hi => by simpa [a',(mem_inter.mp hi).1] using hd i hi)
    (by
      intro w hw i
      constructor
      · intro h
        by_cases hi : i ∈ s
        · simpa [a',hi] using hs w hw i hi
        · have hj : i ∈ t := by by_contra h'; simp [present,hi,h'] at h
          simpa [a',hi] using ht w hw i hj
      · intro h
        apply ht w hw i
        by_contra h'
        simp [present,h'] at h
        split at h <;> omega)
  constructor <;> intro h₁ h₂ <;> omega

theorem at_most_one {S : Set ((A ⊕ B) ⊕ Triple → K)} (hc : IsPolyConstructible S)
    (h₁ : zdim (left '' (left '' S)) ≤ 1) (h₂ : zdim (right '' (left '' S)) ≤ 1)
    (p : Fin 3 → Pivot) (a b : (A ⊕ B → K) → Fin 3 → Plane K)
    (h : ∀ x ∈ left '' S, (same (a x) (b x)).card ≤ 1 ∧
      (∀ i, a x i ≠ 0) ∧ (∀ i, b x i ≠ 0))
    (hw : ∀ w ∈ S, ∀ i, lineInPlane (a (left w) i) (p i) (coord i (right w)) ∧
      lineInPlane (b (left w) i) (p i) (coord i (right w))) : zdim S ≤ 4 :=
  stratum hc ((binary (left_constructible hc)).trans (Nat.add_le_add h₁ h₂)) p a b h hw

omit [IsAlgClosed K] in
theorem coincidence_cases (c d : Camera K) (x y : Fin 3 → ImageLine K)
    (hd : c.center ≠ d.center)
    (hn : ∀ v : Fin 3 → K, (∀ i, (x i).rep ⬝ᵥ v = 0) → v = 0)
    (hx : Function.Injective x) :
    let s := same (fun i => c.matrixᵀ *ᵥ (x i).rep) (fun i => d.matrixᵀ *ᵥ (y i).rep)
    s.card ≤ 1 ∨ (s.card = 2 ∧ ∃ i j, ∃ hij : i ≠ j,
      d.center ≤ (backprojLine (backproj_distinct c (hx.ne hij))).space) := by
  intro s
  have eq (i) (hi : i ∈ s) : backproj c (x i) = backproj d (y i) := by
    exact not_not.mp (mem_filter.mp hi).2
  have lt : s.card < 3 := by
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    by_contra! h'
    have he := eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
    exact exclude_three c d x y hd hn fun i => eq i (by rw [he]; simp)
  rcases le_or_gt s.card 1 with h|h
  · exact .inl h
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  exact .inr ⟨by omega,i,j,hij,center_on_line c d (hx.ne hij) _ _ (eq i hi) (eq j hj)⟩

end Unlabeled.FreeThree

