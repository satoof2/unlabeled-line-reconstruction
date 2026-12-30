module

public import Unlabeled.KoszulSlice
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
namespace Unlabeled.KoszulHead

open KoszulSlice Module

section Basis

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
variable (b : Basis I R M)

/-- A subset basis element is the product of its generators in increasing order. -/
theorem subsets_eq_prod (s : Finset I) :
    subsets b s = (s.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  have h : subsets b s =
      ExteriorAlgebra.ιMulti R s.card (b ∘ s.orderEmbOfFin rfl) := by
    rw [subsets, ExteriorAlgebra.basis_apply_ofCard b (rfl : s.card = s.card)]
    rfl
  rw [h, ExteriorAlgebra.ιMulti_apply, ← Finset.listMap_orderEmbOfFin_finRange s rfl,
    List.map_map, List.ofFn_eq_map]
  rfl

@[simp] theorem subsets_empty : subsets b ∅ = 1 := by simp [subsets_eq_prod]

/-- Inserting a new least element multiplies on the left, without a sign. -/
theorem subsets_insert_min (i : I) (s : Finset I) (h : ∀ j ∈ s, i < j) :
    subsets b (insert i s) = ExteriorAlgebra.ι R (b i) * subsets b s := by
  rw [subsets_eq_prod, subsets_eq_prod,
    Finset.sort_insert _ (fun j hj => (h j hj).le) (fun hi => lt_irrefl _ (h i hi)),
    List.map_cons, List.prod_cons]

/-- The number of elements of s before i, so its zero-based position when i ∈ s. -/
def position (s : Finset I) (i : I) : ℕ := (s.filter (· < i)).card

/-- The deletion formula for the Koszul differential. -/
theorem boundary_subsets (F : Dual R M) (s : Finset I) :
    boundary F (subsets b s) =
      ∑ i ∈ s, ((-1 : R) ^ position s i * F (b i)) • subsets b (s.erase i) := by
  induction s using Finset.induction_on_min with
  | empty => simp [boundary]
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have hp : position (insert a s) a = 0 := by
      rw [position, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_irrefl _
      · exact (ha j hj).not_gt
    rw [subsets_insert_min b a s ha, Finset.sum_insert hn, hp, Finset.erase_insert hn]
    refine (sign F (b a) (subsets b s)).trans ?_
    rw [ih, pow_zero, one_mul, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    have hai := ha i hi
    have hq : position (insert a s) i = position s i + 1 := by
      rw [position, Finset.filter_insert, ite_eq_left hai, Finset.card_insert_of_notMem]
      · rfl
      · simp [hn]
    rw [hq, Finset.erase_insert_of_ne hai.ne,
      subsets_insert_min b a _ (fun j hj => ha j (Finset.mem_of_mem_erase hj)),
      mul_smul_comm, ← neg_smul, pow_succ]
    congr 1
    ring

theorem position_orderEmbOfFin (s : Finset I) (r : Fin s.card) :
    position s (s.orderEmbOfFin rfl r) = r := by
  have h : s.filter (· < s.orderEmbOfFin rfl r) =
      (Finset.Iio r).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hj, hlt⟩
      obtain ⟨q, rfl⟩ : j ∈ Set.range (s.orderEmbOfFin rfl) := by simpa using hj
      exact ⟨q, (s.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨s.orderEmbOfFin_mem rfl q, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hq⟩
  rw [position, h, Finset.card_map, Fin.card_Iio]

/-- The same formula indexed by the zero-based position r in increasing order. -/
theorem boundary_subsets_fin (F : Dual R M) (s : Finset I) :
    boundary F (subsets b s) =
      ∑ r : Fin s.card, ((-1 : R) ^ (r : ℕ) * F (b (s.orderEmbOfFin rfl r))) •
        subsets b (s.erase (s.orderEmbOfFin rfl r)) := by
  rw [boundary_subsets]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.map_orderEmbOfFin_univ, RelEmbedding.coe_toEmbedding,
    position_orderEmbOfFin]

/-- Coefficients of the differential. This form transports along coefficient maps. -/
theorem boundary_repr [Fintype I] (F : Dual R M) (z : ExteriorAlgebra R M) (s : Finset I) :
    (subsets b).repr (boundary F z) s =
      ∑ i ∈ sᶜ, (-1 : R) ^ position s i * F (b i) * (subsets b).repr z (insert i s) := by
  have key : (Finsupp.lapply s ∘ₗ (subsets b).repr.toLinearMap) ∘ₗ boundary F =
      ∑ i ∈ sᶜ, ((-1 : R) ^ position s i * F (b i)) •
        (Finsupp.lapply (insert i s) ∘ₗ (subsets b).repr.toLinearMap) := by
    refine (subsets b).ext fun u => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply, Basis.repr_self, boundary_subsets, map_sum,
      map_smul, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hset : u.filter (fun i => u.erase i = s) = sᶜ.filter (fun i => u = insert i s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase hi).symm⟩
      · rintro ⟨hi, rfl⟩
        exact ⟨Finset.mem_insert_self _ _, Finset.erase_insert hi⟩
    rw [← hset]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hi
    have hp : position u i = position (u.erase i) i := by
      rw [position, position, Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp
    rw [hp]
  simpa using LinearMap.congr_fun key z

end Basis

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The exterior algebra of the free module on n rows. -/
abbrev E (S : Type*) [CommRing S] (n : ℕ) := ExteriorAlgebra S (Fin n → S)

/-- The basis indexed by sets of rows. -/
abbrev coords (S : Type*) [CommRing S] (n : ℕ) : Basis (Finset (Fin n)) S (E S n) :=
  subsets (Pi.basisFun S (Fin n))

/-- The unit vector of row i. -/
abbrev unit (S : Type*) [CommRing S] {n : ℕ} (i : Fin n) : Fin n → S := Pi.basisFun S (Fin n) i

/-- Extend a row vector by zero in the first position. -/
def tailMap (S : Type*) [CommRing S] (n : ℕ) : (Fin n → S) →ₗ[S] (Fin (n+1) → S) :=
  (Pi.basisFun S (Fin n)).constr S fun i => unit S i.succ

@[simp] theorem tailMap_unit (i : Fin n) : tailMap S n (unit S i) = unit S i.succ :=
  Basis.constr_basis _ _ _ _

/-- The dual vector of the rows after the first. -/
abbrev tail (F : Dual S (Fin (n+1) → S)) : Dual S (Fin n → S) := F.comp (tailMap S n)

theorem tail_unit (F : Dual S (Fin (n+1) → S)) (i : Fin n) :
    tail F (unit S i) = F (unit S i.succ) := by
  rw [LinearMap.comp_apply, tailMap_unit]

/-- The algebra map j carrying row i to row i+1. -/
abbrev shift (S : Type*) [CommRing S] (n : ℕ) : E S n →ₐ[S] E S (n+1) :=
  ExteriorAlgebra.map (tailMap S n)

/-- The first generator. -/
abbrev head (S : Type*) [CommRing S] (n : ℕ) : E S (n+1) := ExteriorAlgebra.ι S (unit S 0)

theorem boundary_shift (F : Dual S (Fin (n+1) → S)) (a : E S n) :
    boundary F (shift S n a) = shift S n (boundary (tail F) a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => simp [boundary, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul a v ha =>
    have hv : shift S n (CliffordAlgebra.ι 0 v) = CliffordAlgebra.ι 0 (tailMap S n v) :=
      ExteriorAlgebra.map_apply_ι _ _
    rw [map_mul (shift S n), hv, sign, sign, map_sub, map_smul, map_mul (shift S n), hv, ha]
    rfl

theorem boundary_head_mul (F : Dual S (Fin (n+1) → S)) (b : E S n) :
    boundary F (head S n * shift S n b) =
      F (unit S 0) • shift S n b - head S n * shift S n (boundary (tail F) b) := by
  rw [← boundary_shift]
  exact sign F _ _

/-- A set of rows not containing the first. -/
abbrev without (s : Finset (Fin n)) : Finset (Fin (n+1)) := s.map (Fin.succEmb n)

/-- A set of rows containing the first. -/
abbrev withHead (s : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (without s)

theorem zero_notMem_without (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ without s := by
  simp [without, Fin.succ_ne_zero]

theorem card_without (s : Finset (Fin n)) : (without s).card = s.card := Finset.card_map _

theorem card_withHead (s : Finset (Fin n)) : (withHead s).card = s.card + 1 := by
  rw [Finset.card_insert_of_notMem (zero_notMem_without s), card_without]

/-- Subsets of n+1 rows, split by absence or presence of the first row. -/
def splitSet (n : ℕ) : Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n+1)) :=
  Equiv.ofBijective (Sum.elim without withHead) <| by
    constructor
    · rintro (s | s) (t | t) h
      · exact congrArg _ (Finset.map_injective _ h)
      · exact absurd ((congrArg ((0 : Fin (n+1)) ∈ ·) h).mpr (Finset.mem_insert_self _ _))
          (zero_notMem_without s)
      · exact absurd ((congrArg ((0 : Fin (n+1)) ∈ ·) h).mp (Finset.mem_insert_self _ _))
          (zero_notMem_without t)
      · refine congrArg _ (Finset.map_injective (Fin.succEmb n) ?_)
        have := congrArg (fun u : Finset (Fin (n+1)) => u.erase 0) h
        simpa only [Sum.elim_inr, Finset.erase_insert (zero_notMem_without _)] using this
    · intro u
      have hu : without (Finset.univ.filter fun i : Fin n => i.succ ∈ u) = u.erase 0 := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.succ_ne_zero]
        · simp [Fin.succ_ne_zero]
      by_cases h : (0 : Fin (n+1)) ∈ u
      · exact ⟨.inr _, (congrArg (insert 0) hu).trans (Finset.insert_erase h)⟩
      · exact ⟨.inl _, hu.trans (Finset.erase_eq_of_notMem h)⟩

@[simp] theorem splitSet_inl (s : Finset (Fin n)) : splitSet n (.inl s) = without s := rfl
@[simp] theorem splitSet_inr (s : Finset (Fin n)) : splitSet n (.inr s) = withHead s := rfl

theorem shift_coords (s : Finset (Fin n)) : shift S n (coords S n s) = coords S (n+1) (without s) := by
  have hs : (without s).sort = s.sort.map (Fin.succEmb n) :=
    (StrictMonoOn.map_finsetSort (f := Fin.succEmb n) (s := s)
      ((Fin.strictMono_succ (n := n)).strictMonoOn _)).symm
  rw [subsets_eq_prod, subsets_eq_prod, map_list_prod, hs, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  exact (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (tailMap_unit i))

theorem head_mul_shift_coords (s : Finset (Fin n)) :
    head S n * shift S n (coords S n s) = coords S (n+1) (withHead s) := by
  rw [shift_coords]
  refine (subsets_insert_min (Pi.basisFun S (Fin (n+1))) 0 (without s) fun j hj => ?_).symm
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
  exact Fin.succ_pos i

/-- Split the exterior algebra by absence or presence of the first generator. -/
def splitHead (S : Type*) [CommRing S] (n : ℕ) : E S (n+1) ≃ₗ[S] E S n × E S n :=
  (coords S (n+1)).equiv ((coords S n).prod (coords S n)) (splitSet n).symm

theorem splitHead_without (s : Finset (Fin n)) :
    splitHead S n (coords S (n+1) (without s)) = (coords S n s, 0) := by
  rw [splitHead, Basis.equiv_apply, ← splitSet_inl, Equiv.symm_apply_apply]
  ext <;> simp

theorem splitHead_withHead (s : Finset (Fin n)) :
    splitHead S n (coords S (n+1) (withHead s)) = (0, coords S n s) := by
  rw [splitHead, Basis.equiv_apply, ← splitSet_inr, Equiv.symm_apply_apply]
  ext <;> simp

theorem splitHead_symm (a b : E S n) :
    (splitHead S n).symm (a,b) = shift S n a + head S n * shift S n b := by
  have key : (splitHead S n).symm.toLinearMap =
      (shift S n).toLinearMap.coprod
        (LinearMap.mulLeft S (head S n) ∘ₗ (shift S n).toLinearMap) := by
    refine ((coords S n).prod (coords S n)).ext fun i => ?_
    rcases i with s | s
    · rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
      simp [shift_coords, splitHead_without]
    · rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
      simp [head_mul_shift_coords, splitHead_withHead]
  exact LinearMap.congr_fun key (a,b)

theorem splitHead_apply (a b : E S n) :
    splitHead S n (shift S n a + head S n * shift S n b) = (a,b) := by
  rw [← splitHead_symm, LinearEquiv.apply_symm_apply]

theorem splitHead_one : splitHead S n 1 = (1,0) := by
  simpa using splitHead_apply (S := S) (n := n) 1 0

/-- Under splitHead the differential is the cone of the first coefficient. -/
theorem splitHead_boundary (F : Dual S (Fin (n+1) → S)) (z : E S (n+1)) :
    splitHead S n (boundary F z) =
      cone (boundary (tail F)) (F (unit S 0)) (splitHead S n z) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (splitHead S n).symm.surjective z
  rw [LinearEquiv.apply_symm_apply, splitHead_symm, map_add, boundary_shift, boundary_head_mul]
  have h : shift S n (boundary (tail F) a) + (F (unit S 0) • shift S n b -
        head S n * shift S n (boundary (tail F) b)) =
      shift S n (boundary (tail F) a + F (unit S 0) • b) +
        head S n * shift S n (-boundary (tail F) b) := by
    simp only [map_add, map_smul, map_neg, mul_neg]
    abel
  rw [h, splitHead_apply]
  rfl

theorem splitHead_symm_cone (F : Dual S (Fin (n+1) → S)) (p : E S n × E S n) :
    (splitHead S n).symm (cone (boundary (tail F)) (F (unit S 0)) p) =
      boundary F ((splitHead S n).symm p) := by
  rw [LinearEquiv.symm_apply_eq, splitHead_boundary, LinearEquiv.apply_symm_apply]

theorem repr_without (z : E S (n+1)) (s : Finset (Fin n)) :
    (coords S (n+1)).repr z (without s) = (coords S n).repr (splitHead S n z).1 s := by
  have key : Finsupp.lapply (without s) ∘ₗ (coords S (n+1)).repr.toLinearMap =
      Finsupp.lapply s ∘ₗ (coords S n).repr.toLinearMap ∘ₗ LinearMap.fst S _ _ ∘ₗ
        (splitHead S n).toLinearMap := by
    refine (coords S (n+1)).ext fun u => ?_
    obtain ⟨t | t, rfl⟩ := (splitSet n).surjective u
    · have h : without t = without s ↔ t = s := (Finset.map_injective _).eq_iff
      simp [splitHead_without, Finsupp.single_apply, h]
    · have h : withHead t ≠ without s := fun h =>
        zero_notMem_without s (h ▸ Finset.mem_insert_self _ _)
      simp [splitHead_withHead, h]
  exact LinearMap.congr_fun key z

theorem repr_withHead (z : E S (n+1)) (s : Finset (Fin n)) :
    (coords S (n+1)).repr z (withHead s) = (coords S n).repr (splitHead S n z).2 s := by
  have key : Finsupp.lapply (withHead s) ∘ₗ (coords S (n+1)).repr.toLinearMap =
      Finsupp.lapply s ∘ₗ (coords S n).repr.toLinearMap ∘ₗ LinearMap.snd S _ _ ∘ₗ
        (splitHead S n).toLinearMap := by
    refine (coords S (n+1)).ext fun u => ?_
    obtain ⟨t | t, rfl⟩ := (splitSet n).surjective u
    · have h : without t ≠ withHead s := fun h =>
        zero_notMem_without t (h ▸ Finset.mem_insert_self _ _)
      simp [splitHead_without, h]
    · have h : withHead t = withHead s ↔ t = s := by
        rw [← splitSet_inr, ← splitSet_inr, (splitSet n).injective.eq_iff, Sum.inr.injEq]
      simp [splitHead_withHead, Finsupp.single_apply, h]
  exact LinearMap.congr_fun key z

/-- Elements supported on sets of exactly t rows. It is zero for t > n. -/
def part (S : Type*) [CommRing S] (n t : ℕ) : Submodule S (E S n) where
  carrier := {z | ∀ s : Finset (Fin n), s.card ≠ t → (coords S n).repr z s = 0}
  zero_mem' := fun s _ => by simp
  add_mem' := fun ha hb s hs => by simp [ha s hs, hb s hs]
  smul_mem' := fun c a ha s hs => by simp [ha s hs]

theorem mem_part {t : ℕ} {z : E S n} :
    z ∈ part S n t ↔ ∀ s : Finset (Fin n), s.card ≠ t → (coords S n).repr z s = 0 := Iff.rfl

theorem coords_mem_part (s : Finset (Fin n)) : coords S n s ∈ part S n s.card := by
  intro u hu
  rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right]
  rintro rfl
  exact hu rfl

theorem part_eq_bot {t : ℕ} (h : n < t) : part S n t = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun z hz => (coords S n).ext_elem fun s => ?_
  rw [hz s (by have := card_finset_fin_le s; omega)]
  simp

/-- The exterior degree used here is the usual one. -/
theorem part_eq_exteriorPower (t : ℕ) :
    part S n t = ExteriorAlgebra.exteriorPower S t (Fin n → S) := by
  apply le_antisymm
  · intro z hz
    rw [← (coords S n).sum_repr z]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases h : s.card = t
    · refine Submodule.smul_mem _ _ ?_
      have hs := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun S (Fin n)) h
      exact hs ▸ ExteriorAlgebra.ιMulti_range S t ⟨_, rfl⟩
    · rw [hz s h, zero_smul]
      exact Submodule.zero_mem _
  · rw [← exteriorPower.ιMulti_family_span_fixedDegree_of_span S
      (Pi.basisFun S (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have h := coords_mem_part (S := S) s.val
    have hc : s.val.card = t := s.prop
    rw [hc] at h
    exact ExteriorAlgebra.basis_apply_powersetCard (Pi.basisFun S (Fin n)) s ▸ h

theorem boundary_part (F : Dual S (Fin n → S)) {t : ℕ} {z : E S n} (hz : z ∈ part S n (t+1)) :
    boundary F z ∈ part S n t := by
  intro s hs
  rw [boundary_repr]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hz _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]; omega), mul_zero]

/-- The empty product is a cycle, as is every element of exterior degree zero. -/
theorem boundary_part_zero (F : Dual S (Fin n → S)) {z : E S n} (hz : z ∈ part S n 0) :
    boundary F z = 0 := by
  refine (coords S n).ext_elem fun s => ?_
  rw [boundary_repr, map_zero, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hz _ (Finset.card_ne_zero_of_mem (Finset.mem_insert_self i s)), mul_zero]

theorem mem_part_succ_iff {t : ℕ} {z : E S (n+1)} :
    z ∈ part S (n+1) (t+1) ↔
      (splitHead S n z).1 ∈ part S n (t+1) ∧ (splitHead S n z).2 ∈ part S n t := by
  constructor
  · refine fun h => ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [← repr_without, h _ (by rwa [card_without])]
    · rw [← repr_withHead, h _ (by rw [card_withHead]; omega)]
  · rintro ⟨h, g⟩ u hu
    obtain ⟨s | s, rfl⟩ := (splitSet n).surjective u
    · rw [splitSet_inl, card_without] at hu
      rw [splitSet_inl, repr_without, h s hu]
    · rw [splitSet_inr, card_withHead] at hu
      rw [splitSet_inr, repr_withHead, g s (by omega)]

theorem mem_part_zero_iff {z : E S (n+1)} :
    z ∈ part S (n+1) 0 ↔ (splitHead S n z).1 ∈ part S n 0 ∧ (splitHead S n z).2 = 0 := by
  constructor
  · refine fun h => ⟨fun s hs => ?_, (coords S n).ext_elem fun s => ?_⟩
    · rw [← repr_without, h _ (by rwa [card_without])]
    · rw [← repr_withHead, h _ (by rw [card_withHead]; omega), map_zero, Finsupp.zero_apply]
  · rintro ⟨h, g⟩ u hu
    obtain ⟨s | s, rfl⟩ := (splitSet n).surjective u
    · rw [splitSet_inl, card_without] at hu
      rw [splitSet_inl, repr_without, h s hu]
    · rw [splitSet_inr, repr_withHead, g, map_zero, Finsupp.zero_apply]

/-- In positive exterior degree t+1 the two components have degrees t+1 and t. -/
def splitPart (S : Type*) [CommRing S] (n t : ℕ) :
    part S (n+1) (t+1) ≃ₗ[S] part S n (t+1) × part S n t where
  toFun z := (⟨_, (mem_part_succ_iff.mp z.2).1⟩, ⟨_, (mem_part_succ_iff.mp z.2).2⟩)
  invFun p := ⟨(splitHead S n).symm (p.1, p.2), mem_part_succ_iff.mpr <| by
    rw [LinearEquiv.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv z := Subtype.ext ((splitHead S n).symm_apply_apply z)
  right_inv p := by
    have h := (splitHead S n).apply_symm_apply (p.1.1, p.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- In exterior degree zero only the component without the first row remains. -/
def splitPartZero (S : Type*) [CommRing S] (n : ℕ) :
    part S (n+1) 0 ≃ₗ[S] part S n 0 where
  toFun z := ⟨_, (mem_part_zero_iff.mp z.2).1⟩
  invFun a := ⟨(splitHead S n).symm (a, 0), mem_part_zero_iff.mpr <| by
    rw [LinearEquiv.apply_symm_apply]; exact ⟨a.2, rfl⟩⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv z := Subtype.ext <| by
    rw [LinearEquiv.symm_apply_eq]
    exact Prod.ext rfl (mem_part_zero_iff.mp z.2).2.symm
  right_inv a := Subtype.ext (congrArg Prod.fst ((splitHead S n).apply_symm_apply (a.1, 0)))

@[simp] theorem splitPart_fst (t : ℕ) (z : part S (n+1) (t+1)) :
    ((splitPart S n t z).1 : E S n) = (splitHead S n z).1 := rfl
@[simp] theorem splitPart_snd (t : ℕ) (z : part S (n+1) (t+1)) :
    ((splitPart S n t z).2 : E S n) = (splitHead S n z).2 := rfl
@[simp] theorem splitPartZero_coe (z : part S (n+1) 0) :
    (splitPartZero S n z : E S n) = (splitHead S n z).1 := rfl
@[simp] theorem splitPart_symm_coe (t : ℕ) (p : part S n (t+1) × part S n t) :
    ((splitPart S n t).symm p : E S (n+1)) =
      shift S n p.1 + head S n * shift S n p.2 := splitHead_symm _ _
@[simp] theorem splitPartZero_symm_coe (a : part S n 0) :
    ((splitPartZero S n).symm a : E S (n+1)) = shift S n a := by
  change (splitHead S n).symm (a.1, 0) = _
  rw [splitHead_symm, map_zero, mul_zero, add_zero]

end Unlabeled.KoszulHead
