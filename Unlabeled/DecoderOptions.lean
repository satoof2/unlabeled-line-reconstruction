module

public import Unlabeled.DecoderGrid
public import Unlabeled.DecoderKernel
public import Unlabeled.Occurrences
public import Mathlib.Data.Fintype.Perm

/-! One view of §9.5. Permutations act on occurrences, including repeated values.
The DP charges the whole mask even if the stored camera matches some extra lines. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderOptions
open DecoderKernel DecoderGrid
open scoped Classical

variable {F : Type*} [Field F] {n : ℕ} (w : World F n)
    (R : Fin n → ImageLine F) (c : ℕ)

/-- The type passed to the budget DP is independent of the received view. -/
structure Record where
  mask : Finset (Fin n)
  assign : LinePerm n
  camera : Camera F
  valid : Valid camera w

def actual {w : World F n} (r : Record w) : Finset (Fin n) :=
  Occurrences.errors (fun _ : Unit => R) (fun _ => r.valid.ordered)
    (fun _ => r.assign) ()

theorem actual_subset_iff {w : World F n} (r : Record w) (S : Finset (Fin n)) :
    actual R r ⊆ S ↔ ∀ i ∉ S, r.valid.ordered i = R (r.assign i) := by
  simp only [actual, Occurrences.errors, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact forall_congr' fun _ => by rw [← not_imp_comm, eq_comm]

def frame := (exists_frame w).choose

theorem frame_basis (i : Fin n) : (w i).IsBasis (frame w i 0) (frame w i 1) :=
  (exists_frame w).choose_spec i

variable [CharZero F] (S : Finset (Fin n)) (p : LinePerm n)

/-- For a fixed assignment use a uniform degree bound over the component choices. -/
def points :=
  let b := basis (frame w) (R ∘ p) S
  let P := tests (frame w) b
  (grid _ F (bound P)).filter (Satisfies P)

theorem points_nonempty_iff :
    (points w R S p).Nonempty ↔
      ∃ C : Camera F, ∃ hv : Valid C w, ∀ i ∉ S, hv.ordered i = R (p i) := by
  let b := basis (frame w) (R ∘ p) S
  let P := tests (frame w) b
  refine Iff.trans ?_ (exists_iff (frame w) (R ∘ p) S b (frame_basis w))
  change _ ↔ ∃ z, Satisfies P z
  rw [← coeffTest_iff_point, coeffTest_iff_grid]
  exact ⟨fun ⟨z,h⟩ => ⟨z,Finset.mem_filter.mp h⟩,
    fun ⟨z,h⟩ => ⟨z,Finset.mem_filter.mpr h⟩⟩

def assignments : Finset (LinePerm n) :=
  Finset.univ.filter fun q => (points w R S q).Nonempty

def masks : Finset (Finset (Fin n)) :=
  (Finset.univ.powerset.filter fun T : Finset (Fin n) => T.card ≤ c).filter
    fun T => (assignments w R T).Nonempty

theorem mem_masks :
    S ∈ masks w R c ↔ S.card ≤ c ∧ ∃ q : LinePerm n,
      ∃ C : Camera F, ∃ hv : Valid C w, ∀ i ∉ S, hv.ordered i = R (q i) := by
  constructor
  · intro h
    obtain ⟨hs,q,hq⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hs).2, q,
      (points_nonempty_iff w R S q).mp (Finset.mem_filter.mp hq).2⟩
  · rintro ⟨hc,q,hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hc⟩,
      q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(points_nonempty_iff w R S q).mpr hq⟩⟩

/-- Retain the camera obtained from a successful grid point itself. -/
def save (T : ↥(masks w R c)) : Record w :=
  let ha := (Finset.mem_filter.mp T.property).2
  let q := ha.choose
  let hz := (Finset.mem_filter.mp ha.choose_spec).2
  let z := hz.choose
  let b := basis (frame w) (R ∘ q) T.val
  let hv := (tests_iff (frame w) b z (frame_basis w)).mp
    (Finset.mem_filter.mp hz.choose_spec).2
  ⟨T.val, q, Camera.mk' (matrixAt b z) hv.choose, hv.choose_spec⟩

theorem save_subset (T : ↥(masks w R c)) :
    actual R (save w R c T) ⊆ T.val := by
  rw [actual_subset_iff]
  let q := (save w R c T).assign
  let b := basis (frame w) (R ∘ q) T.val
  exact (kernel_iff (frame w) (R ∘ q) T.val (frame_basis w)
    (save w R c T).valid).mp (b.equivFun.symm _).property

def records : List (Record w) :=
  (masks w R c).toList.attach.map fun T => save w R c ⟨T.val, Finset.mem_toList.mp T.property⟩

theorem record_masks :
    (records w R c).map Record.mask = (masks w R c).toList := by
  rw [records, List.map_map]
  change (masks w R c).toList.attach.map Subtype.val = _
  simp

theorem masks_nodup : ((records w R c).map Record.mask).Nodup := by
  rw [record_masks]
  exact Finset.nodup_toList _

theorem length_le : (records w R c).length ≤ 2 ^ n := by
  have h := Finset.card_le_card
    (show masks w R c ⊆ (Finset.univ : Finset (Fin n)).powerset from
      fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ S))
  rw [← List.length_map (f := Record.mask), record_masks, Finset.length_toList]
  simpa only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] using h

theorem sound {r : Record w} (h : r ∈ records w R c) :
    r.mask.card ≤ c ∧ actual R r ⊆ r.mask := by
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp h
  let U : ↥(masks w R c) := ⟨T.val, Finset.mem_toList.mp T.property⟩
  exact ⟨((mem_masks w R c T.val).mp U.property).1, save_subset w R c U⟩

theorem complete (C : Camera F) (hv : Valid C w)
    (hc : S.card ≤ c) (he : ∀ i ∉ S, hv.ordered i = R (p i)) :
    ∃ r ∈ records w R c, r.mask = S := by
  have h := (mem_masks w R c S).mpr ⟨hc,p,C,hv,he⟩
  exact List.mem_map.mp (by rw [record_masks, Finset.mem_toList]; exact h :
    S ∈ (records w R c).map Record.mask)

/-- Take the trial mask to be the actual faults of the input explanation.
The saved assignment and camera may differ from the input. -/
theorem complete_actual (C : Camera F) (hv : Valid C w)
    (hc : (Occurrences.errors (fun _ : Unit => R) (fun _ => hv.ordered)
      (fun _ => p) ()).card ≤ c) :
    ∃ r ∈ records w R c, r.mask = Occurrences.errors (fun _ : Unit => R)
      (fun _ => hv.ordered) (fun _ => p) () := by
  let a : Record w := ⟨∅, p, C, hv⟩
  exact complete w R c (actual R a) p C hv hc
    ((actual_subset_iff R a _).mp (Finset.Subset.refl _))

end Unlabeled.DecoderOptions
