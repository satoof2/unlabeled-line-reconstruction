module

public import Unlabeled.CappedErrors
public import Unlabeled.SixAgreement
public import Unlabeled.Real
public import Unlabeled.DecoderKernel
import Unlabeled.Extra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! Theorem 17. Distances compare one explanation to the true generator. -/
@[expose] public noncomputable section
namespace Unlabeled.CameraDistance
open Finset CappedErrors Filter
open scoped Classical MatrixGroups Matrix Topology LinearAlgebra.Projectivization

variable {n b c m h k : ℕ}

def H (n b c m : ℕ) := if 2*c < n-5 then 0 else min m (2*n*b/(n-5))

theorem table3 :
    [(9,1,12),(9,2,22),(9,3,32),(10,2,24),(20,3,65)].map
      (fun (n,b,m) => (H n b 1 m,H n b 2 m,H n b n m)) =
    [(0,4,4),(0,9,9),(0,13,13),(0,0,8),(0,0,8)] := by decide

def p (k j : ℕ) := (j*k+1)/2

theorem step (j k : ℕ) : p k (j+2) = p k j + k := by
  unfold p
  rw [Nat.add_mul]
  omega

theorem mono (k : ℕ) : Monotone (p k) := by
  intro i j hij
  unfold p
  have := Nat.mul_le_mul_right k hij
  omega

def block (n k j : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∃ x ∈ Ico (p k j) (p k (j+1)), x % n = i.val

theorem mem_block (i : Fin n) (j : ℕ) :
    i ∈ block n k j ↔ ∃ x, p k j ≤ x ∧ x < p k (j+1) ∧ x % n = i.val := by
  simp [block,and_assoc]

private theorem mod_inj {a x y : ℕ} (hx : a ≤ x) (hy : a ≤ y)
    (hx' : x < a+n) (hy' : y < a+n) (he : x%n = y%n) : x = y := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.div_add_mod y n
  rcases lt_trichotomy (x/n) (y/n) with h|h|h
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · rw [h] at h1; omega
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

theorem block_card (hn : 0 < n) (hk : k ≤ n) (j : ℕ) :
    (block n k j).card = p k (j+1) - p k j := by
  rw [← Nat.card_Ico]
  symm
  have hu := mono k (show j+1 ≤ j+2 by omega)
  rw [step] at hu
  apply card_bij (fun x _ => (⟨x%n,Nat.mod_lt _ hn⟩ : Fin n))
  · intro x hx
    exact (mem_block _ _).mpr ⟨x,(mem_Ico.mp hx).1,(mem_Ico.mp hx).2,rfl⟩
  · intro x hx y hy he
    obtain ⟨a,d⟩ := mem_Ico.mp hx
    obtain ⟨a',d'⟩ := mem_Ico.mp hy
    exact mod_inj a a' (by omega) (by omega) (congrArg Fin.val he)
  · intro i hi
    obtain ⟨x,a,d,e⟩ := (mem_block i j).mp hi
    exact ⟨x,mem_Ico.mpr ⟨a,d⟩,Fin.ext e⟩

theorem disjoint_blocks (hk : k ≤ n) (j : ℕ) :
    Disjoint (block n k j) (block n k (j+1)) := by
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨x,a,d,e⟩ := (mem_block i j).mp hi
  obtain ⟨y,a',d',e'⟩ := (mem_block i _).mp hi'
  rw [step] at d'
  have := mod_inj a (show p k j ≤ y by omega) (by omega) (by omega) (e.trans e'.symm)
  omega

theorem cap (hc : k ≤ 2*c) (j : ℕ) : p k (j+1) - p k j ≤ c := by
  unfold p
  rw [Nat.add_mul,one_mul]
  omega

theorem lengths (hb : h*k ≤ 2*n*b) (a : ℕ) (ha : a ≤ 1) :
    p k (h+a) ≤ p k a + n*b := by
  rw [mul_assoc] at hb
  unfold p
  interval_cases a <;> simp only [Nat.add_zero,Nat.add_mul,zero_mul,one_mul] <;> omega

/-- Index each occurrence by its length-n block relative to the start of this side. -/
theorem uses (hn : 0 < n) (hb : h*k ≤ 2*n*b) (a : ℕ) (ha : a ≤ 1) (i : Fin n) :
    (univ.filter fun j : Fin h => i ∈ block n k (j.val+a)).card ≤ b := by
  let U := univ.filter fun j : Fin h => i ∈ block n k (j.val+a)
  have ex (j : ↥U) := (mem_block i _).mp (mem_filter.mp j.property).2
  choose x lo hi rem using ex
  let q (j : ↥U) := (x j - p k a)/n
  have low (j : ↥U) := (mono k (show a ≤ j.val.val+a by omega)).trans (lo j)
  have bound (j : ↥U) : q j < b := by
    have ht := (hi j).trans_le ((mono k (show j.val.val+a+1 ≤ h+a by omega)).trans
      (lengths hb a ha))
    rw [show q j = _ from rfl, Nat.div_lt_iff_lt_mul hn, mul_comm b]
    have := low j
    omega
  let f (j : ↥U) : Fin b := ⟨q j,bound j⟩
  have inj : Function.Injective f := by
    intro j l he
    have eq : q j = q l := congrArg Fin.val he
    have win (r : ↥U) : p k a + n*q r ≤ x r ∧ x r < p k a + n*q r + n := by
      have := Nat.div_add_mod (x r - p k a) n
      have := Nat.mod_lt (x r - p k a) hn
      have := low r
      unfold q
      omega
    have hj := win j
    rw [eq] at hj
    have exl := mod_inj hj.1 (win l).1 hj.2 (win l).2 ((rem j).trans (rem l).symm)
    apply Subtype.ext
    apply Fin.ext
    rcases lt_trichotomy j.val.val l.val.val with t|t|t
    · have := (hi j).trans_le ((mono k (show j.val.val+a+1 ≤ l.val.val+a by omega)).trans (lo l))
      omega
    · exact t
    · have := (hi l).trans_le ((mono k (show l.val.val+a+1 ≤ j.val.val+a by omega)).trans (lo j))
      omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

section Pencil
open DecoderKernel Module
variable {K : Type*} [RCLike K] {w : World K n}

private theorem cross_cont {T : Type*} [TopologicalSpace T] {u v : T → Fin 3 → K}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun t => u t ⨯₃ v t := by
  apply continuous_pi
  intro a
  fin_cases a <;> simp [cross_apply] <;> fun_prop

theorem valid_near {M : Mat K} {hr : M.rank = 3} (hv : Valid (Camera.mk' M hr) w) :
    ∀ᶠ D in 𝓝 M, ∃ hd : D.rank = 3, Valid (Camera.mk' D hd) w := by
  obtain ⟨x,hx⟩ := exists_frame w
  have h := (valid_mk'_iff hr hx).mp hv
  obtain ⟨t,ht⟩ := (rank_eq_three_iff M).mp hr
  have hm : Continuous fun D : Mat K => (D.submatrix id t).det := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => continuous_id.matrix_elem i (t j)
  have hi (i) : Continuous fun D : Mat K => imageVec D (x i 0) (x i 1) := by
    unfold imageVec
    apply cross_cont <;> apply continuous_pi <;> intro a <;>
      simp only [Matrix.mulVec,dotProduct] <;> fun_prop
  have hi' := eventually_all.mpr fun i => (hi i).continuousAt.eventually_ne (h.1 i)
  have hp : ∀ᶠ D in 𝓝 M, ∀ i j, i ≠ j →
      imageVec D (x i 0) (x i 1) ⨯₃ imageVec D (x j 0) (x j 1) ≠ 0 := by
    simp only [eventually_all]
    exact fun i j e => (cross_cont (hi i) (hi j)).continuousAt.eventually_ne (h.2 i j e)
  filter_upwards [hm.continuousAt.eventually_ne ht,hi',hp] with D hd hu hz
  have r := (rank_eq_three_iff D).mpr ⟨t,hd⟩
  exact ⟨r,(valid_mk'_iff r hx).mpr ⟨hu,hz⟩⟩

/-- Ten homogeneous constraints leave a direction independent of the original matrix. -/
theorem pencil {M : Mat K} {hr : M.rank = 3} (hv : Valid (Camera.mk' M hr) w)
    (U : Finset (Fin n)) (hu : n - U.card = 5) (V : Set (Mat K)) (hV : V ∈ 𝓝 M) :
    ∃ D ∈ V, ∃ hd : D.rank = 3, ∃ v : Valid (Camera.mk' D hd) w,
      Camera.mk' D hd ≠ Camera.mk' M hr ∧ ∀ i ∉ U, v.ordered i = hv.ordered i := by
  obtain ⟨x,hx⟩ := exists_frame w
  let L := equations x hv.ordered U
  have hm : M ∈ LinearMap.ker L := (kernel_iff x _ _ hx hv).mpr fun _ _ => rfl
  have hdim : 2 ≤ finrank K (LinearMap.ker L) := by
    have e := L.finrank_range_add_finrank_ker
    rw [show finrank K (Mat K) = 12 by simp [Mat,finrank_matrix]] at e
    have a : Fintype.card {i : Fin n // i ∉ U} = 5 := by simpa using hu
    have z := Submodule.finrank_le (LinearMap.range L)
    rw [finrank_pi,Fintype.card_prod,a,Fintype.card_fin] at z
    omega
  have hn : ¬ LinearMap.ker L ≤ Submodule.span K {M} := by
    intro hh
    have h := Submodule.finrank_mono hh
    rw [finrank_span_singleton (Camera.ne_zero_of_rank hr)] at h
    omega
  obtain ⟨X,hX,hout⟩ := Set.not_subset.mp hn
  have ht : Tendsto (fun t : K => M + t • X) (𝓝[≠] 0) (𝓝 M) := by
    have a : Continuous fun t : K => M + t • X := by fun_prop
    have ht := (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set K)))
    simpa only [zero_smul,add_zero] using ht
  obtain ⟨t,⟨hd,hv'⟩,hmem,ht0⟩ := ((ht.eventually (valid_near hv)).and
    ((ht.eventually hV).and self_mem_nhdsWithin)).exists
  refine ⟨_,hmem,hd,hv',?_,(kernel_iff x _ _ hx hv').mp
    ((LinearMap.ker L).add_mem hm ((LinearMap.ker L).smul_mem t hX))⟩
  intro eq
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
    (congrArg Camera.point eq)
  change a • M = M + t • X at ha
  apply hout
  change X ∈ Submodule.span K {M}
  rw [Submodule.mem_span_singleton]
  refine ⟨t⁻¹ * (a-1),?_⟩
  rw [mul_smul,sub_smul,one_smul,ha,add_sub_cancel_left,inv_smul_smul₀ (show t ≠ 0 from ht0)]

end Pencil

section Distance
variable {K : Type*} [Field K] {w : World K n} {C D : Camera K}
    {s t : Scene K n (Fin m)}

def shared (u : Valid C w) (v : Valid D w) :=
  univ.filter fun i => ∃ a, v.ordered a = u.ordered i

def Rigid (u : Valid C w) :=
  ∀ (D : Camera K) (v : Valid D w), D ≠ C → (shared u v).card ≤ 5

def Free (w : World K n) :=
  ∀ (g : PGL(4,K)) (σ : LinePerm n), w = g • (w ∘ σ) → g = 1 ∧ σ = 1

def Align (s t : Scene K n (Fin m)) (a : PGL(4,K) × LinePerm n) :=
  s.world = a.1 • (t.world ∘ a.2)

theorem unique_alignment (hs : Free s.world) (ht : t.world.toClass = s.world.toClass) :
    ∃! a, Align s t a := by
  obtain ⟨g,σ,h⟩ := World.toClass_eq_iff.mp ht
  refine ⟨(g,σ),h,?_⟩
  rintro ⟨d,τ⟩ he
  have key := hs (d*g⁻¹) (σ⁻¹*τ) (by
    conv_lhs => rw [show s.world = d • (t.world ∘ τ) from he]
    rw [h]
    funext i
    change d • t.world (τ i) = (d*g⁻¹) • g • t.world (σ (σ⁻¹ (τ i)))
    rw [mul_smul,inv_smul_smul,show σ (σ⁻¹ (τ i)) = τ i from σ.apply_symm_apply _])
  exact Prod.ext (mul_inv_eq_one.mp key.1) (inv_mul_eq_one.mp key.2).symm

def changes (s t : Scene K n (Fin m)) :=
  univ.filter fun j => t.camera j ≠ s.camera j

theorem cost {R : OrderedData K n (Fin m)} (A : SceneCappedExplanation s R b c)
    (B : SceneCappedExplanation t R b c) (hw : t.world = s.world)
    (j : Fin m) (hr : Rigid (s.valid j)) (hd : t.camera j ≠ s.camera j) :
    n-5 ≤ deficit A B j := by
  have aux (w' : World K n) (v : Valid (t.camera j) w') (he : w' = s.world)
      (hh : ∀ i : ↥(matched A B j), s.ordered j i = v.ordered (common A B j i)) :
      (matched A B j).card ≤ 5 := by
    subst w'
    refine (card_le_card ?_).trans (hr _ v hd)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,_,(hh ⟨i,hi⟩).symm⟩
  have h := aux _ (t.valid j) hw (agree A B j)
  rw [matched_card_eq] at h
  omega

theorem budget_bounds {R : OrderedData K n (Fin m)} (hr : ∀ j, Rigid (s.valid j))
    (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b c)
    (hw : t.world = s.world) :
    (0 < (changes s t).card → n-5 ≤ 2*c) ∧ (changes s t).card * (n-5) ≤ 2*n*b := by
  have bound (j) (hj : j ∈ changes s t) := cost A B hw j (hr j) (mem_filter.mp hj).2
  constructor
  · intro h
    obtain ⟨j,hj⟩ := card_pos.mp h
    simpa only [two_mul] using (bound j hj).trans (deficit_le_caps A B j)
  · calc
      _ = ∑ _j ∈ changes s t, (n-5) := by simp
      _ ≤ ∑ j ∈ changes s t, deficit A B j := sum_le_sum bound
      _ ≤ ∑ j, deficit A B j := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := sum_deficit_le A B

theorem upper {R : OrderedData K n (Fin m)} (hn : 9 ≤ n) (hr : ∀ j, Rigid (s.valid j))
    (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b c)
    (hw : t.world = s.world) : (changes s t).card ≤ H n b c m := by
  obtain ⟨hc,hb⟩ := budget_bounds hr A B hw
  unfold H
  split
  · omega
  · exact le_min (by simpa using card_le_univ (changes s t))
      ((Nat.le_div_iff_mul_le (by omega : 0 < n-5)).mpr hb)

theorem aligned_upper {R : OrderedData K n (Fin m)} (hn : 9 ≤ n) (hr : ∀ j, Rigid (s.valid j))
    (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b c)
    {a} (ha : Align s t a) :
    (changes s (a.1 • t.rename a.2)).card ≤ H n b c m := by
  apply upper hn hr A _ ha.symm
  unfold SceneCappedExplanation
  rw [Scene.ordered_smul,Scene.ordered_rename]
  exact B.renameLabels a.2

theorem exact_five {u : Valid C w} (hr : Rigid u) {v : Valid D w} (hd : D ≠ C)
    {U : Finset (Fin n)} (hu : n - U.card = 5) (he : ∀ i ∉ U, v.ordered i = u.ordered i) :
    ∀ i ∈ U, ∀ l, v.ordered i ≠ u.ordered l := by
  have hs : univ \ U ⊆ shared u v := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,i,he i (mem_sdiff.mp hi).2⟩
  have eq := eq_of_subset_of_card_le hs ((hr _ v hd).trans (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hu]))
  intro i hi l hl
  have h : l ∈ shared u v := mem_filter.mpr ⟨mem_univ _,i,hl⟩
  rw [← eq] at h
  have hn := (mem_sdiff.mp h).2
  exact hn ((v.ordered_injective (hl.trans (he l hn).symm)) ▸ hi)

end Distance

structure Plan (J : Finset (Fin m)) (n b c : ℕ) where
  S : Fin m → Finset (Fin n)
  T : Fin m → Finset (Fin n)
  left : ∀ j, (S j).card ≤ c
  right : ∀ j, (T j).card ≤ c
  budgetS : ∀ i, (univ.filter fun j => i ∈ S j).card ≤ b
  budgetT : ∀ i, (univ.filter fun j => i ∈ T j).card ≤ b
  disj : ∀ j, Disjoint (S j) (T j)
  size : ∀ j ∈ J, n - (S j ∪ T j).card = 5
  outside : ∀ j ∉ J, S j ∪ T j = ∅

def schedule (hn : 9 ≤ n) (J : Finset (Fin m)) (hJ : J.card = H n b c m) :
    Plan J n b c := by
  let k := n-5
  have hk : k ≤ n := Nat.sub_le _ _
  have hn' : 0 < n := by omega
  have hb : J.card*k ≤ 2*n*b := by
    rw [hJ,H]
    split
    · simp
    · exact (Nat.le_div_iff_mul_le (by unfold k; omega : 0 < k)).mp (min_le_right _ _)
  have hc (j) (hj : j ∈ J) : k ≤ 2*c := by
    have := card_pos.mpr ⟨j,hj⟩
    rw [hJ,H] at this
    unfold k
    split at this <;> omega
  let e := J.equivFin
  let B (a : ℕ) (j : Fin m) := if hj : j ∈ J then block n k ((e ⟨j,hj⟩).val+a) else ∅
  have view (a j) : (B a j).card ≤ c := by
    unfold B
    split
    · rw [block_card hn' hk]; exact cap (hc j ‹_›) _
    · simp
  have budget (a : ℕ) (ha : a ≤ 1) (i : Fin n) :
      (univ.filter fun j => i ∈ B a j).card ≤ b := by
    let f : Fin J.card → Fin m := fun r => (e.symm r).val
    refine le_trans (card_le_card ?_) (card_image_le (f := f) |>.trans (uses hn' hb a ha i))
    intro j hj
    have hh := (mem_filter.mp hj).2
    unfold B at hh
    split at hh
    · rename_i h
      exact mem_image.mpr ⟨e ⟨j,h⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,by simp [f]⟩
    · simp at hh
  refine ⟨B 0,B 1,view 0,view 1,budget 0 (by decide),budget 1 le_rfl,?_,?_,?_⟩
  · intro j
    by_cases h : j ∈ J
    · simpa [B,h] using disjoint_blocks hk (e ⟨j,h⟩).val
    · simp [B,h]
  · intro j hj
    simp only [B,dite_eq_left hj,Nat.add_zero]
    rw [card_union_of_disjoint (disjoint_blocks hk _),block_card hn' hk,block_card hn' hk,step]
    have := mono k (show (e ⟨j,hj⟩).val ≤ (e ⟨j,hj⟩).val+1 by omega)
    have h := mono k (show (e ⟨j,hj⟩).val+1 ≤ (e ⟨j,hj⟩).val+2 by omega)
    rw [step] at h
    unfold k at *
    omega
  · intro j hj; simp [B,hj]

section Attain
variable {K : Type*} [RCLike K] {s : Scene K n (Fin m)}

/-- A condition on cameras that persists near a representative. -/
def Near (C : Camera K) (W : Set (Camera K)) :=
  ∃ M : DecoderKernel.Mat K, ∃ r : M.rank = 3, Camera.mk' M r = C ∧
    ∀ᶠ D in 𝓝 M, ∀ d : D.rank = 3, Camera.mk' D d ∈ W

theorem move {w : World K n} {C : Camera K} (u : Valid C w) (hr : Rigid u)
    (U : Finset (Fin n)) (hu : n-U.card = 5) {W : Set (Camera K)} (hW : Near C W) :
    ∃ D ∈ W, ∃ v : Valid D w, D ≠ C ∧
      (∀ i ∉ U, v.ordered i = u.ordered i) ∧ ∀ i ∈ U, ∀ l, v.ordered i ≠ u.ordered l := by
  obtain ⟨M,r,rfl,hM⟩ := hW
  obtain ⟨D,hD,hd,v,he,ha⟩ := pencil u U hu _ hM
  exact ⟨_,hD hd,v,he,ha,exact_five hr he hu ha⟩

theorem attain_near (hn : 9 ≤ n) (hr : ∀ j, Rigid (s.valid j))
    (W : Fin m → Set (Camera K)) (hW : ∀ j, Near (s.camera j) (W j))
    (J : Finset (Fin m)) (hJ : J.card = H n b c m) :
    ∃ (t : Scene K n (Fin m)) (R : OrderedData K n (Fin m)), t.world = s.world ∧
      changes s t = J ∧ (∀ j, t.camera j ∈ W j) ∧ Nonempty (SceneCappedExplanation s R b c) ∧
      Nonempty (SceneCappedExplanation t R b c) := by
  let P := schedule hn J hJ
  have pick (j : Fin m) : ∃ D ∈ W j, ∃ v : Valid D s.world,
      (D ≠ s.camera j ↔ j ∈ J) ∧ ∀ i,
        v.ordered i ≠ s.ordered j i ↔ i ∈ P.S j ∪ P.T j := by
    by_cases hj : j ∈ J
    · obtain ⟨D,hw,v,hd,he,ha⟩ := move (s.valid j) (hr j) _ (P.size j hj) (hW j)
      exact ⟨D,hw,v,iff_of_true hd hj,fun i =>
        ⟨fun h => by_contra fun hh => h (he i hh),fun h => ha i h i⟩⟩
    · obtain ⟨M,r,eq,hm⟩ := hW j
      have hw : s.camera j ∈ W j := eq ▸ hm.self_of_nhds r
      refine ⟨_,hw,s.valid j,by simp [hj],fun i => ?_⟩
      rw [P.outside j hj]
      simp [Scene.ordered]
  choose D hw v h using pick
  let t : Scene K n (Fin m) := ⟨s.world,D,v⟩
  let R : OrderedData K n (Fin m) := fun j i =>
    if i ∈ P.S j then t.ordered j i else s.ordered j i
  have hs (j) : Occurrences.errors R s.ordered (fun _ => 1) j = P.S j := by
    ext i
    have he : t.ordered j i ≠ s.ordered j i ↔ _ := (h j).2 i
    by_cases hi : i ∈ P.S j <;> simp [Occurrences.errors,R,hi,he]
  have ht (j) : Occurrences.errors R t.ordered (fun _ => 1) j = P.T j := by
    ext i
    have he : s.ordered j i ≠ t.ordered j i ↔ _ := ne_comm.trans ((h j).2 i)
    by_cases hi : i ∈ P.S j
    · have hh := disjoint_left.mp (P.disj j) hi
      simp [Occurrences.errors,R,hi,hh]
    · simp [Occurrences.errors,R,hi,he]
  refine ⟨t,R,rfl,?_,hw,⟨ofScene s R (fun _ => 1) ?_ ?_⟩,⟨ofScene t R (fun _ => 1) ?_ ?_⟩⟩
  · ext j; simpa only [changes,mem_filter,mem_univ,true_and] using (h j).1
  · intro j; rw [hs]; exact P.left j
  · intro i; simp only [hs]; exact P.budgetS i
  · intro j; rw [ht]; exact P.right j
  · intro i; simp only [ht]; exact P.budgetT i

end Attain

/-- Conditions on the true scene only. -/
def Good {K : Type*} [Field K] (s : Scene K n (Fin m)) :=
  Free s.world ∧ ∀ j, Rigid (s.valid j)

def GoodSource (K : Type) [Field K] (n m : ℕ) :=
  {p : Source K n (Fin m) | ∀ s : Scene K n (Fin m), s.toSource = p → Good s}

section Generic
open World GramChart Zariski MvPolynomial Extra

private theorem free_of_good (hn : 9 ≤ n) {w : World ℂ n} (h : FiveRigid.Good w) :
    Free w := by
  intro g σ he
  let e : Fin 5 ↪ Fin n := Fin.castLEEmb (by omega)
  have hg := (FiveRigid.five h (e := e.trans σ.toEmbedding) (f := e) g
    fun i => (congrFun he (e i)).symm).2
  subst g
  rw [one_smul] at he
  exact ⟨rfl,Equiv.ext fun i => h.injective (by omega) (congrFun he i).symm⟩

private theorem source_good (n k : ℕ) :
    GenericOn (sourceAtlas ℂ n (Fin k)).topology
      {p | FiveRigid.Good p.1 ∧ SixAgreement.Strong p.1} (validSet ℂ n (Fin k)) := by
  let := (WA n).topology
  let := (sourceAtlas ℂ n (Fin k)).topology
  have hc : Continuous (Prod.fst : Source ℂ n (Fin k) → World ℂ n) := by
    refine continuous_def.mpr fun U hu => (sourceAtlas ℂ n (Fin k)).isOpen_iff.mpr fun a => ?_
    let φ : Vars n → MvPolynomial (SourceVar n (Fin k)) ℂ := fun i => X (.inl i)
    convert isOpen_ratPoint_preimage 1 φ ((WA n).isOpen_iff.mp hu a.1) using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
    have e : ratPoint 1 φ z = z ∘ Sum.inl := by funext i; simp [ratPoint,φ]
    rw [e]
    rfl
  obtain ⟨O,hO,⟨w,_,hw⟩,hs⟩ := (FiveRigid.generic_good n).inter irreducible_world (SixAgreement.generic_strong n)
  obtain ⟨p,_⟩ := (validSet_nonempty (F := ℂ) (n := n) (ι := Fin k))
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ (hO.preimage hc) ⟨(w,p.2),hw⟩
  exact ⟨_,hO.preimage hc,⟨y,hv,hy⟩,fun _ hx => hs ⟨trivial,hx.2⟩⟩

-- Chart elimination as in Extra, here with two independently selected sextuples.
section Elimination
variable {A B : Type} [Finite A] [Finite B]
private abbrev PC (P : (A → ℂ) → Prop) := IsPolyConstructible {x | P x}

omit [Finite A] in
private theorem pc_fin {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∃ i, P x i := by
  unfold PC
  rw [show {x | ∃ i, P x i} = ⋃ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iUnion h

omit [Finite A] in
private theorem pc_all {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∀ i, P x i := by
  unfold PC
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iInter h

private theorem pc_ex {P : (A → ℂ) → (B → ℂ) → Prop}
    (h : PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    PC fun x => ∃ y, P x y := h.setOf_exists

private theorem pc_chart {Y I : Type} [Finite I] (T : Atlas ℂ Y I B)
    {P : (A → ℂ) → Y → Prop}
    (h : ∀ i, PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (T.chart i (z ∘ Sum.inr))) :
    PC fun x => ∃ y, P x y := by
  have e : (fun x => ∃ y, P x y) = (fun x => ∃ i y, P x (T.chart i y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨i,z,rfl⟩ := T.cover y
      exact ⟨i,z,hy⟩
    · rintro ⟨i,y,hy⟩
      exact ⟨_,hy⟩
  rw [e]
  exact pc_fin fun i => pc_ex (h i)
omit [Finite A] in
private theorem pc_eq (r s : Fin 12) (f g : Fin 11 → A) :
    PC fun z => (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) := by
  let H := homog (d := 11) r (X (R := ℂ) ∘ f)
  have he (z : A → ℂ) : eval z ∘ H = homog r (z ∘ f) := by
    rw [show H = _ from rfl, map_homog]
    simp [Function.comp_def]
  have e (z : A → ℂ) : (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) ↔
      eval z (H s) ≠ 0 ∧ ∀ i, eval z (X (g i) * H s - H (s.succAbove i)) = 0 := by
    have h (i) := congrFun (he z) i
    simp only [Function.comp_apply] at h
    simp only [map_sub,map_mul,eval_X,sub_eq_zero,h]
    exact mk_eq_projChart_iff (matEquiv ℂ) (v := homog r (z ∘ f))
      (fun h0 => by have hh := congrFun ((matEquiv ℂ).map_eq_zero_iff.mp h0) r; simp at hh) s _
  simp only [e]
  exact (IsPolyConstructible.setOf_ne_zero _).inter
    (pc_all fun _ => IsPolyConstructible.setOf_eq_zero _)

end Elimination

private def bad (j : Fin m) (e f : Fin 6 ↪ Fin n) (z : Source ℂ n (Fin m)) :=
  ∃ d, Match (one (z.1 ∘ e) (z.2 j)) (one (z.1 ∘ f) d) ∧ z.2 j ≠ d

private theorem pc_bad (j : Fin m) (e f : Fin 6 ↪ Fin n) (a : SourcePivot n (Fin m)) :
    IsPolyConstructible ((SA n (Fin m)).chart a ⁻¹' {z | bad j e f z}) := by
  change PC fun x => bad j e f ((SA n (Fin m)).chart a x)
  unfold bad
  refine pc_chart (matAtlas ℂ) fun r => ?_
  let ix : Fin 11 → SourceVar n (Fin m) ⊕ Fin 11 := fun i => Sum.inl (.inr (j,i))
  let v (q : Fin 6 ↪ Fin n) (g : Fin 11 → SourceVar n (Fin m) ⊕ Fin 11) :
      SourceVar 6 Unit → SourceVar n (Fin m) ⊕ Fin 11 :=
    Sum.elim (fun i => Sum.inl (.inl (q i.1,i.2))) (fun i => g i.2)
  exact (pc_match (n := 6) (J := Unit) (a.1 ∘ e,fun _ => a.2 j)
    (a.1 ∘ f,fun _ => r) (v e ix) (v f Sum.inr)).inter (pc_eq (a.2 j) r ix Sum.inr).compl

private theorem avoid (hn : 9 ≤ n) (j : Fin m) (e f : Fin 6 ↪ Fin n) :
    GenericOn (SA n (Fin m)).topology {z | bad j e f z}ᶜ (validSet ℂ n (Fin m)) := by
  refine generic_vary j _ (pc_bad j e f) (source_good n m) ?_
  intro s hs
  refine (SixAgreement.generic_identifies (by omega : 6 ≤ n) hs.2).mono ?_
  rintro _ ⟨⟨c,rfl,u⟩,hc⟩ ⟨d,hm,hd⟩
  have eq : (vary s.toSource j c.point).2 j = c.point := by simp [vary]
  rw [eq] at hm hd
  obtain ⟨D,v,rfl,ho⟩ := (one_match (u.select e)).mp hm
  obtain ⟨σ,hσ,_⟩ := ((u.select e).observation_eq_iff v).mp ho
  exact hd (congrArg Camera.point
    (hc c u rfl (σ.toEmbedding.trans e) f D v (funext hσ)).2.symm)

/-- Exclude the constructible bad sets for all views and pairs of sextuples at once. -/
theorem generic_complex (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (sourceAtlas ℂ n (Fin m)).topology (GoodSource ℂ n m)
      (validSet ℂ n (Fin m)) := by
  have ir := isIrreducible_validSet (F := ℂ) (n := n) (ι := Fin m)
  have all := GenericOn.iInter ir fun j => GenericOn.iInter ir fun e =>
    GenericOn.iInter ir (avoid hn j e)
  refine ((source_good n m).inter ir all).mono ?_
  rintro _ ⟨_,hg,ha⟩ s rfl
  refine ⟨free_of_good hn hg.1,?_⟩
  intro j d v hd
  by_contra! h
  let U := shared (s.valid j) v
  let a : Fin 6 ↪ ↥U := (Fin.castLEEmb (show 6 ≤ U.card from h)).trans U.equivFin.symm.toEmbedding
  let e : Fin 6 ↪ Fin n := a.trans (Function.Embedding.subtype _)
  have ex (i : Fin 6) : ∃ k, v.ordered k = (s.valid j).ordered (e i) :=
    (mem_filter.mp (a i).property).2
  choose q hq using ex
  let f : Fin 6 ↪ Fin n := ⟨q,fun i l hi => e.injective ((s.valid j).ordered_injective
    ((hq i).symm.trans ((congrArg v.ordered hi).trans (hq l))))⟩
  have he : (v.select f).ordered = ((s.valid j).select e).ordered := funext hq
  have ho : (v.select f).observation = ((s.valid j).select e).observation := by
    ext y
    rw [Valid.mem_observation,Valid.mem_observation,he]
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ha j) e) f
    ⟨d.point,(one_match ((s.valid j).select e)).mpr ⟨d,v.select f,rfl,ho⟩,
      fun eq => hd (Camera.ext eq.symm)⟩

end Generic

section RealTransfer
open Matrix Matrix.ProjGenLinGroup MvPolynomial
private abbrev ι := Complex.ofRealHom

private theorem real_span {x y u v : Fin 4 → ℝ}
    (h : Submodule.span ℝ {x,y} ≤ Submodule.span ℝ {u,v}) :
    Submodule.span ℂ {ι ∘ x,ι ∘ y} ≤ Submodule.span ℂ {ι ∘ u,ι ∘ v} := by
  have aux (z : Fin 4 → ℝ) (hz : z ∈ ({x,y} : Set _)) :
      ι ∘ z ∈ Submodule.span ℂ {ι ∘ u,ι ∘ v} := by
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp (h (Submodule.subset_span hz))
    exact Submodule.mem_span_pair.mpr ⟨ι a,ι b,by rw [← he]; ext; simp⟩
  rw [Submodule.span_le]
  rintro _ (rfl|h')
  · exact aux x (by simp)
  · rw [Set.mem_singleton_iff] at h'
    rw [h']
    exact aux y (by simp)

private theorem free_real {w : World ℝ n} {v : World ℂ n}
    {x y : Fin n → Fin 4 → ℝ}
    (hw : ∀ i, (w i).IsBasis (x i) (y i))
    (hv : ∀ i, (v i).IsBasis (ι ∘ x i) (ι ∘ y i)) (h : Free v) : Free w := by
  intro g σ he
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    let L := GeneralLinearGroup.map ι
      (n := Fin 4)
    have hh : v = mk (L G) • (v ∘ σ) := by
      funext i
      apply Line.ext
      have hb := (hw (σ i)).smul G
      have eq : w i = G • w (σ i) := congrFun he i
      have hs := (hw i).trans ((congrArg Line.space eq).trans hb.symm)
      change (v i).space = (L G • v (σ i)).space
      rw [← hv i,← (hv (σ i)).smul (L G)]
      have hm (z : Fin 4 → ℝ) : (L G).val *ᵥ (ι ∘ z) = ι ∘ (G.val *ᵥ z) :=
        funext fun a => (ι.map_mulVec G.val z a).symm
      rw [hm,hm]
      exact le_antisymm (real_span hs.le) (real_span hs.ge)
    obtain ⟨hg,hσ⟩ := h _ _ hh
    refine ⟨mk_eq_one.mpr ?_,hσ⟩
    have hi : Function.Injective L := by
      intro A B e
      exact Units.ext (Matrix.ext fun i j =>
        ι.injective (congrArg (fun Z : GL (Fin 4) ℂ => Z.val i j) e))
    rw [Subgroup.mem_center_iff]
    intro A
    apply hi
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (mk_eq_one.mp hg) _

private theorem map_rank {M : DecoderKernel.Mat ℝ} (hr : M.rank = 3) :
    (M.map ι).rank = 3 := by
  obtain ⟨t,ht⟩ := (rank_eq_three_iff _).mp hr
  refine (rank_eq_three_iff _).mpr ⟨t,?_⟩
  change ((M.submatrix id t).map ι).det ≠ 0
  exact (ι.map_det (M.submatrix id t)).symm.trans_ne ((map_ne_zero ι).mpr ht)

private theorem map_image (M : DecoderKernel.Mat ℝ) (x y : Fin 4 → ℝ) :
    ι ∘ imageVec M x y = imageVec (M.map ι) (ι ∘ x) (ι ∘ y) := by
  have eq (z : Fin 4 → ℝ) : ι ∘ (M *ᵥ z) = M.map ι *ᵥ (ι ∘ z) :=
    funext fun i => ι.map_mulVec M z i
  rw [imageVec,map_cross,eq,eq]; rfl

private theorem vector_ne {z : Fin 3 → ℝ} (h : z ≠ 0) : ι ∘ z ≠ 0 := by
  intro he
  exact h (funext fun i => ι.injective ((congrFun he i).trans (map_zero ι).symm))

private theorem map_valid {w : World ℝ n} {v : World ℂ n}
    {x y : Fin n → Fin 4 → ℝ}
    (hw : ∀ i, (w i).IsBasis (x i) (y i))
    (hv : ∀ i, (v i).IsBasis (ι ∘ x i) (ι ∘ y i))
    {M : DecoderKernel.Mat ℝ} {hr : M.rank = 3} (h : Valid (Camera.mk' M hr) w) :
    Valid (Camera.mk' (M.map ι) (map_rank hr)) v := by
  obtain ⟨hl,hp⟩ := (valid_mk'_iff hr hw).mp h
  apply (valid_mk'_iff _ hv).mpr
  constructor
  · intro i; rw [← map_image]; exact vector_ne (hl i)
  · intro i j he; rw [← map_image,← map_image,← map_cross]; exact vector_ne (hp i j he)

private theorem rigid_real {w : World ℝ n} {v : World ℂ n}
    {x y : Fin n → Fin 4 → ℝ}
    (hw : ∀ i, (w i).IsBasis (x i) (y i))
    (hv : ∀ i, (v i).IsBasis (ι ∘ x i) (ι ∘ y i))
    {M : DecoderKernel.Mat ℝ} {hr : M.rank = 3} (u : Valid (Camera.mk' M hr) w)
    (h : Rigid (map_valid hw hv u)) : Rigid u := by
  intro D
  induction D using Camera.ind with
  | h N hn =>
    intro z hd
    have ne : Camera.mk' (N.map ι) (map_rank hn) ≠ Camera.mk' (M.map ι) (map_rank hr) := by
      intro he
      obtain ⟨a,ha⟩ := (Camera.mk'_eq_iff _ _).mp he
      apply hd
      apply Camera.ext
      apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      refine ⟨a.val.re,Matrix.ext fun i j => ?_⟩
      have e : a.val * (M i j : ℂ) = (N i j : ℂ) := congrArg (fun X => X i j) ha
      simpa using congrArg Complex.re e
    refine (card_le_card ?_).trans (h _ (map_valid hw hv z) ne)
    intro i hi
    obtain ⟨_,l,hl⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _,l,?_⟩
    unfold Valid.ordered at hl ⊢
    rw [imageLine_mk hn (hw l),imageLine_mk hr (hw i)] at hl
    rw [imageLine_mk _ (hv l),imageLine_mk _ (hv i)]
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hl
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨ι a,?_⟩
    rw [← map_image,← map_image,← ha]
    ext; simp

private theorem chart_transfer (a : SourcePivot n (Fin m)) (z : SourceVar n (Fin m) → ℝ)
    (hg : (sourceAtlas ℂ n (Fin m)).chart a (ι ∘ z) ∈ GoodSource ℂ n m) :
    (sourceAtlas ℝ n (Fin m)).chart a z ∈ GoodSource ℝ n m := by
  intro s hs
  let M := chartMat a z
  have hr (j) : (M j).rank = 3 :=
    ((chart_mem_validSet_iff a z).mp ⟨s,hs⟩ j).1
  have hc (j) : s.camera j = Camera.mk' (M j) (hr j) :=
    Camera.ext (congrFun (congrArg Prod.snd hs) j)
  let v := ((sourceAtlas ℂ n (Fin m)).chart a (ι ∘ z)).1
  let x (i : Fin n) := lineU (a.1 i) fun k => z (.inl (i,k))
  let y (i : Fin n) := lineV (a.1 i) fun k => z (.inl (i,k))
  have hw (i) : (s.world i).IsBasis (x i) (y i) := by
    rw [show s.world = _ from congrArg Prod.fst hs]
    exact lineChart_isBasis _ _
  have hv (i) : (v i).IsBasis (ι ∘ x i) (ι ∘ y i) := by
    unfold x y
    rw [map_lineU,map_lineV]
    exact lineChart_isBasis _ _
  have hu (j) : Valid (Camera.mk' (M j) (hr j)) s.world := (hc j) ▸ s.valid j
  let t : Scene ℂ n (Fin m) :=
    ⟨v,fun j => Camera.mk' ((M j).map ι) (map_rank (hr j)),fun j => map_valid hw hv (hu j)⟩
  have ht : t.toSource = (sourceAtlas ℂ n (Fin m)).chart a (ι ∘ z) := by
    refine Prod.ext rfl (funext fun j => ?_)
    change Projectivization.mk ℂ ((chartMat a z j).map ι) _ =
      Projectivization.mk ℂ (chartMat a (ι ∘ z) j) _
    simp only [map_chartMat]
  have g := hg t ht
  refine ⟨free_real hw hv g.1,fun j => ?_⟩
  have h := rigid_real hw hv (hu j) (g.2 j)
  exact (show ∀ (C : Camera ℝ) (u : Valid C s.world), C = s.camera j →
    Rigid u → Rigid (s.valid j) from by rintro _ _ rfl; exact id) _ _ (hc j).symm h

/-- Restrict a complex polynomial to real coordinates via its two real components. -/
private theorem parts {σ : Type} (P : MvPolynomial σ ℂ) :
    ∃ A B : MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      eval x A = (eval (ι ∘ x) P).re ∧ eval x B = (eval (ι ∘ x) P).im := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a.re,C a.im,by simp⟩
  | add p q hp hq =>
    obtain ⟨A,B,h⟩ := hp
    obtain ⟨D,E,g⟩ := hq
    exact ⟨A+D,B+E,fun x => by simp [(h x).1,(h x).2,(g x).1,(g x).2]⟩
  | mul_X p i hp =>
    obtain ⟨A,B,h⟩ := hp
    exact ⟨A*X i,B*X i,fun x => by simp [(h x).1,(h x).2,ι]⟩

private theorem real_open {σ : Type} (P : MvPolynomial σ ℂ) :
    IsOpen[zariski ℝ σ] {x : σ → ℝ | eval (ι ∘ x) P ≠ 0} := by
  obtain ⟨A,B,h⟩ := parts P
  let := zariski ℝ σ
  convert (isOpen_ne_zero A).union (isOpen_ne_zero B) using 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_union,(h x).1,(h x).2]
  rw [← not_and_or, ne_eq, Complex.ext_iff]
  simp

theorem generic_real (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (sourceAtlas ℝ n (Fin m)).topology (GoodSource ℝ n m)
      (validSet ℝ n (Fin m)) := by
  obtain ⟨O,ho,⟨p,_,hp⟩,hs⟩ := generic_complex hn m
  obtain ⟨a,z,rfl⟩ := (sourceAtlas ℂ n (Fin m)).cover p
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp
    ((sourceAtlas ℂ n (Fin m)).isOpen_iff.mp ho a)
  have hz : z ∈ (sourceAtlas ℂ n (Fin m)).chart a ⁻¹' O := hp
  rw [hS] at hz
  obtain ⟨P,hP,hnz⟩ := hz
  have hne : P ≠ 0 := fun e => hnz (by rw [e,map_zero])
  obtain ⟨x,_,hx⟩ := OpenBox.exists_eval_ofRealPi_ne_zero_of_open
    isOpen_univ Set.univ_nonempty hne
  let := (sourceAtlas ℝ n (Fin m)).topology
  have hU := (sourceAtlas ℝ n (Fin m)).isOpen_chart_image a (real_open P)
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ hU ⟨_,x,hx,rfl⟩
  refine ⟨_,hU,⟨y,hv,hy⟩,?_⟩
  rintro _ ⟨_,x',hx',rfl⟩
  apply chart_transfer
  have hO : ι ∘ x' ∈ (sourceAtlas ℂ n (Fin m)).chart a ⁻¹' O := by
    rw [hS]; exact ⟨P,hP,hx'⟩
  intro s he
  exact hs ⟨⟨s,he⟩,hO⟩ s he

end RealTransfer

section Statement
variable {K : Type} [RCLike K] {s : Scene K n (Fin m)}

/-- One common word, two feasible explanations, and a single world alignment. -/
def Possible (s : Scene K n (Fin m)) (b c : ℕ) (J : Finset (Fin m)) :=
  ∃ (t : Scene K n (Fin m)) (R : OrderedData K n (Fin m))
    (a : PGL(4,K) × LinePerm n), Align s t a ∧
    Nonempty (SceneCappedExplanation s R b c) ∧ Nonempty (SceneCappedExplanation t R b c) ∧
    changes s (a.1 • t.rename a.2) = J

theorem prescribed (hn : 9 ≤ n) (hs : Good s)
    {J : Finset (Fin m)} (hj : J.card = H n b c m) : Possible s b c J := by
  have hW (j) : Near (s.camera j) Set.univ :=
    ⟨_,(s.camera j).rank_matrix,(s.camera j).mk'_matrix,Eventually.of_forall fun _ _ => trivial⟩
  obtain ⟨t,R,hw,hd,_,ha,hb⟩ := attain_near hn hs.2 _ hW J hj
  refine ⟨t,R,(1,1),?_,ha,hb,?_⟩
  · change s.world = (1 : PGL(4,K)) • (t.world ∘ ⇑(1 : LinePerm n))
    rw [one_smul]
    exact hw.symm
  · simpa only [Scene.rename_one,one_smul] using hd

theorem maximum (hn : 9 ≤ n) (hs : Good s) (b c : ℕ) :
    IsGreatest {h | ∃ J, Possible s b c J ∧ J.card = h} (H n b c m) := by
  constructor
  · have hle : H n b c m ≤ (univ : Finset (Fin m)).card := by
      rw [card_univ,Fintype.card_fin,H]
      split
      · exact Nat.zero_le _
      · exact min_le_left _ _
    obtain ⟨J,_,hj⟩ := le_card_iff_exists_subset_card.mp hle
    exact ⟨J,prescribed hn hs hj,hj⟩
  · rintro _ ⟨_,⟨t,R,a,ha,⟨A⟩,⟨B⟩,rfl⟩,rfl⟩
    exact aligned_upper hn hs.2 A B ha

/-- The same generic set works for all budgets and all prescribed index sets. -/
def Theorem17 (s : Scene K n (Fin m)) :=
  (∀ t : Scene K n (Fin m), t.world.toClass = s.world.toClass → ∃! a, Align s t a) ∧
  ∀ b c : ℕ, IsGreatest {h | ∃ J, Possible s b c J ∧ J.card = h} (H n b c m) ∧
    ∀ J : Finset (Fin m), J.card = H n b c m → Possible s b c J

theorem theorem17 (hn : 9 ≤ n) (hs : Good s) : Theorem17 s :=
  ⟨fun _ => unique_alignment hs.1, fun b c =>
    ⟨maximum hn hs b c,fun _ => prescribed hn hs⟩⟩

def Conclusion (K : Type) [RCLike K] (n m : ℕ) :=
  GenericOn (sourceAtlas K n (Fin m)).topology
    {p | ∀ s : Scene K n (Fin m), s.toSource = p → Theorem17 s} (validSet K n (Fin m))

theorem complex (hn : 9 ≤ n) (m : ℕ) : Conclusion ℂ n m :=
  (generic_complex hn m).mono fun _ hp s he => theorem17 hn (hp.2 s he)

theorem real (hn : 9 ≤ n) (m : ℕ) : Conclusion ℝ n m :=
  (generic_real hn m).mono fun _ hp s he => theorem17 hn (hp.2 s he)

end Statement
end Unlabeled.CameraDistance
