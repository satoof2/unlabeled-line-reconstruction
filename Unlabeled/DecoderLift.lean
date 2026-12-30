module

public import Unlabeled.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Extension of a nine-track candidate in §9.5. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderLift
open Module
open scoped Matrix Classical

variable {F : Type*} [Field F] {n : ℕ}

abbrev Triple (F : Type*) [Field F] := Fin 3 → Camera F
abbrev Track (F : Type*) [Field F] := Fin 3 → ImageLine F
abbrev Data (F : Type*) [Field F] (n : ℕ) := OrderedData F n (Fin 3)

def plane (c : Camera F) (x : ImageLine F) := c.matrixᵀ *ᵥ x.rep

def equations (c : Triple F) (x : Track F) : Matrix (Fin 2) (Fin 4) F :=
  Matrix.of ![plane (c 0) (x 0), plane (c 1) (x 1)]

def Independent (c : Triple F) (x : Track F) :=
  LinearIndependent F (equations c x).row

theorem independent_iff (c : Triple F) (x : Track F) :
    Independent c x ↔ (equations c x).rank = 2 := by
  constructor
  · exact fun h => LinearIndependent.rank_matrix h
  · intro h
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, h]
    rfl

/-- A finite test on the sixteen ordered pairs of world coordinates. -/
theorem independent_minor (c : Triple F) (x : Track F) :
    Independent c x ↔ ∃ i j : Fin 4,
      plane (c 0) (x 0) i * plane (c 1) (x 1) j ≠
      plane (c 0) (x 0) j * plane (c 1) (x 1) i := by
  let u := plane (c 0) (x 0)
  let v := plane (c 1) (x 1)
  change LinearIndependent F ![u,v] ↔ ∃ i j, u i * v j ≠ u j * v i
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h
    by_contra! e
    have hu : u ≠ 0 := fun hz => one_ne_zero (h 1 0 (by simp [hz])).1
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    apply hi
    exact (h (-v i) (u i) (by
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,neg_mul,e i j]
      rw [mul_comm (v i),neg_add_cancel])).2
  · rintro ⟨i,j,hij⟩ a b h
    have e (k) : a * u k + b * v k = 0 := congrFun h k
    have hn := sub_ne_zero.mpr hij
    have ha : a * (u i * v j - u j * v i) = 0 := by
      calc
        _ = (a * u i + b * v i) * v j - (a * u j + b * v j) * v i := by ring
        _ = 0 := by rw [e,e,zero_mul,zero_mul,sub_zero]
    have hb : b * (u i * v j - u j * v i) = 0 := by
      calc
        _ = (a * u j + b * v j) * u i - (a * u i + b * v i) * u j := by ring
        _ = 0 := by rw [e,e,zero_mul,zero_mul,sub_zero]
    exact ⟨(mul_eq_zero.mp ha).resolve_right hn,(mul_eq_zero.mp hb).resolve_right hn⟩

theorem incident {c : Camera F} {L : Line F} (hv : Visible c L)
    {v : Fin 4 → F} (h : v ∈ L.space) :
    plane c (imageLine c L hv) ⬝ᵥ v = 0 := by
  rw [plane, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  let b := L.exists_isBasis.choose_spec.choose_spec
  have hv' : Visible (Camera.mk' _ c.rank_matrix) L := by rwa [c.mk'_matrix]
  have hm := (mem_image_iff c.rank_matrix b hv' (c.matrix *ᵥ v)).mp
    (by rw [Camera.image_mk']; exact ⟨v,h,rfl⟩)
  unfold imageLine
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep
    (imageVec c.matrix L.exists_isBasis.choose L.exists_isBasis.choose_spec.choose)
    ((visible_mk'_iff c.rank_matrix b).mp hv') (K := F)
  rw [← ha,Units.smul_def,smul_dotProduct,hm,smul_zero]

def intersection (c : Triple F) (x : Track F) (h : (equations c x).rank = 2) :
    Line F where
  space := LinearMap.ker (equations c x).mulVecLin
  finrank_eq := by
    have e := (equations c x).mulVecLin.finrank_range_add_finrank_ker
    change (equations c x).rank + _ = _ at e
    rw [h,finrank_fin_fun] at e
    omega

theorem intersection_eq {c : Triple F} {x : Track F} (h : (equations c x).rank = 2)
    {L : Line F} (hv : ∀ j, Visible (c j) L)
    (he : ∀ j, imageLine (c j) L (hv j) = x j) : intersection c x h = L := by
  apply Line.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (L.finrank_eq.trans (intersection c x h).finrank_eq.symm)
  intro v hL
  change (equations c x) *ᵥ v = 0
  funext k
  have e (j) : plane (c j) (x j) ⬝ᵥ v = 0 := by rw [← he]; exact incident (hv j) hL
  fin_cases k
  · exact e 0
  · exact e 1

/-- Only additional labels require an independent pair of planes. -/
def candidate (s : Scene F 9 (Fin 3)) (y : Data F n) (i : Fin n) : Option (Line F) :=
  if hi : i.val < 9 then some (s.world ⟨i.val,hi⟩)
  else if h : (equations s.camera (fun j => y j i)).rank = 2 then
    some (intersection _ _ h)
  else none

def assemble (f : Fin n → Option (Line F)) : Option (World F n) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem assemble_iff (f : Fin n → Option (Line F)) (w : World F n) :
    assemble f = some w ↔ ∀ i, f i = some (w i) := by
  unfold assemble
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl i
      exact (Option.some_get (h i)).symm
    · intro e
      funext i
      exact Option.some.inj ((Option.some_get (h i)).trans (e i))
  · rename_i h
    exact ⟨fun e => by contradiction, fun e => (h (fun i => by simp [e i])).elim⟩

/-- Recheck every label, including the first nine and the third projection. -/
def check (c : Triple F) (y : Data F n) (w : World F n) : Option (Scene F n (Fin 3)) :=
  if hv : ∀ j, Valid (c j) w then
    let t : Scene F n (Fin 3) := ⟨w,c,hv⟩
    if t.ordered = y then some t else none
  else none

def extend (_hn : 9 ≤ n) (y : Data F n) (s : Scene F 9 (Fin 3)) :
    Option (Scene F n (Fin 3)) :=
  (assemble (candidate s y)).bind (check s.camera y)

variable {s : Scene F 9 (Fin 3)} {t : Scene F n (Fin 3)} {y : Data F n}

theorem check_iff {c : Triple F} {w : World F n} :
    check c y w = some t ↔ t.world = w ∧ t.camera = c ∧ t.ordered = y := by
  constructor
  · unfold check
    split
    · dsimp only
      split
      · rename_i he
        intro e
        cases Option.some.inj e
        exact ⟨rfl,rfl,he⟩
      · simp
    · simp
  · rintro ⟨rfl,rfl,rfl⟩
    unfold check
    rw [dite_eq_left t.valid]
    exact ite_eq_left rfl

def IndependentTail (c : Triple F) (y : Data F n) :=
  ∀ i : Fin n, 9 ≤ i.val → Independent c (fun j => y j i)

theorem extend_iff (hn : 9 ≤ n) :
    extend hn y s = some t ↔
      t.select (Fin.castLEEmb hn) = s ∧ t.ordered = y ∧ IndependentTail s.camera y := by
  rw [extend, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w,hw,ht⟩
    obtain ⟨rfl,hc,he⟩ := check_iff.mp ht
    have h := (assemble_iff _ _).mp hw
    refine ⟨Scene.ext ?_ hc,he,?_⟩
    · funext i
      have hi := h (Fin.castLE hn i)
      rw [candidate,dite_eq_left (show (Fin.castLE hn i).val < 9 from i.isLt)] at hi
      exact (Option.some.inj hi).symm
    · intro i hi
      have e := h i
      rw [candidate,dite_eq_right (not_lt.mpr hi)] at e
      split at e
      · exact (independent_iff _ _).mpr (by assumption)
      · contradiction
  · rintro ⟨rfl,rfl,h⟩
    refine ⟨t.world,(assemble_iff _ _).mpr ?_,check_iff.mpr ⟨rfl,rfl,rfl⟩⟩
    intro i
    rw [candidate]
    split
    · rfl
    · rename_i hi
      have hr := (independent_iff _ _).mp (h i (le_of_not_gt hi))
      rw [dite_eq_left hr]
      exact congrArg some (intersection_eq hr (fun j => (t.valid j).visible i) (fun _ => rfl))

theorem recover (hn : 9 ≤ n) (t : Scene F n (Fin 3))
    (h : IndependentTail t.camera t.ordered) :
    extend hn t.ordered (t.select (Fin.castLEEmb hn)) = some t :=
  (extend_iff hn).mpr ⟨rfl,rfl,h⟩

theorem sound {hn : 9 ≤ n} (h : extend hn y s = some t) :
    t.camera = s.camera ∧ (∀ j, Valid (s.camera j) t.world) ∧
      t.ordered = y ∧ (∀ j, Function.Injective (y j)) := by
  obtain ⟨rfl,rfl,_⟩ := (extend_iff hn).mp h
  exact ⟨rfl,t.valid,rfl,fun j => (t.valid j).ordered_injective⟩

theorem empty_extension (s : Scene F 9 (Fin 3)) (y : Data F 9) :
    extend le_rfl y s = if s.ordered = y then some s else none := by
  split
  · rename_i he
    exact (extend_iff le_rfl).mpr ⟨Scene.ext rfl rfl,he,fun i hi => (not_le.mpr i.isLt hi).elim⟩
  · rename_i he
    cases e : extend le_rfl y s with
    | none => rfl
    | some t =>
      obtain ⟨ht,hy,_⟩ := (extend_iff le_rfl).mp e
      have h : t = s := (show t = t.select (Fin.castLEEmb le_rfl) from Scene.ext rfl rfl).trans ht
      exact (he (h ▸ hy)).elim

theorem reject_degenerate (hn : 9 ≤ n) (i : Fin n) (hi : 9 ≤ i.val)
    (h : ¬ Independent s.camera (fun j => y j i)) : extend hn y s = none := by
  cases e : extend hn y s with
  | none => rfl
  | some t => exact (h (((extend_iff hn).mp e).2.2 i hi)).elim

theorem reject_duplicate (hn : 9 ≤ n) (s : Scene F 9 (Fin 3)) (j : Fin 3)
    (h : ¬ Function.Injective (y j)) : extend hn y s = none := by
  cases e : extend hn y s with
  | none => rfl
  | some t => exact (h ((sound e).2.2.2 j)).elim

theorem reject_proportional (hn : 9 ≤ n) (i : Fin n) (hi : 9 ≤ i.val) (a : F)
    (he : plane (s.camera 1) (y 1 i) = a • plane (s.camera 0) (y 0 i)) :
    extend hn y s = none := by
  apply reject_degenerate hn i hi
  intro h
  have hl : LinearIndependent F ![plane (s.camera 0) (y 0 i),plane (s.camera 1) (y 1 i)] := h
  exact one_ne_zero (LinearIndependent.pair_iff.mp hl (-a) 1 (by rw [he,one_smul,neg_smul,
    neg_add_cancel])).2

/-- An invisible third projection or a mismatch rejects this branch. -/
theorem reject_third (hn : 9 ≤ n) (i : Fin n) {L : Line F}
    (hc : candidate s y i = some L)
    (h : ¬ ∃ hv : Visible (s.camera 2) L, imageLine _ _ hv = y 2 i) :
    extend hn y s = none := by
  cases e : extend hn y s with
  | none => rfl
  | some t =>
    obtain ⟨w,hw,ht⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨rfl,he,hy⟩ := check_iff.mp ht
    have hl := Option.some.inj (hc.symm.trans ((assemble_iff _ _).mp hw i))
    apply False.elim
    apply h
    rw [hl,← he,← hy]
    exact ⟨(t.valid 2).visible i,rfl⟩

/-- Each failed extension removes only its own branch. -/
def extendAll (hn : 9 ≤ n) (y : Data F n) (seeds : List (Scene F 9 (Fin 3))) :=
  seeds.filterMap (extend hn y)

theorem length_extendAll (hn : 9 ≤ n) (y : Data F n) (seeds : List (Scene F 9 (Fin 3))) :
    (extendAll hn y seeds).length ≤ seeds.length :=
  List.length_filterMap_le _ _

theorem mem_extendAll (hn : 9 ≤ n) (seeds : List (Scene F 9 (Fin 3))) :
    t ∈ extendAll hn y seeds ↔
      t.select (Fin.castLEEmb hn) ∈ seeds ∧ t.ordered = y ∧ IndependentTail t.camera y := by
  rw [extendAll,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨rfl,hy,hi⟩ := (extend_iff hn).mp he
    exact ⟨hs,hy,hi⟩
  · rintro ⟨hs,rfl,hi⟩
    exact ⟨_,hs,recover hn t hi⟩

end Unlabeled.DecoderLift
