module

import Mathlib.Algebra.MvPolynomial.Funext
public import Unlabeled.Generic
public import Unlabeled.ImageDimension
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public noncomputable section
namespace Unlabeled.DetHypersurface
open MvPolynomial Zariski
open scoped Classical

variable {σ K : Type*} [Fintype σ] [Field K] [IsAlgClosed K]
variable {p q : MvPolynomial σ K}

def zeros (p : MvPolynomial σ K) := {x : σ → K | eval x p = 0}

theorem ideal_factor (hp : Irreducible p) :
    vanishingIdeal K (zeros p) = Ideal.span {p} := by
  have := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have e : zeros p = zeroLocus K (Ideal.span {p}) := by
    ext x
    simp [zeros, zeroLocus_span, aeval_eq_eval]
  rw [e, IsPrime.vanishingIdeal_zeroLocus]

theorem factor_irred (hp : Irreducible p) : IsIrred (zeros p) := by
  rw [IsIrred, ideal_factor hp]
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime

theorem zdim_irredFactor_chart (hp : Irreducible p) :
    zdim (zeros p) = Fintype.card σ - 1 := by
  have hn := (factor_irred hp).nonempty
  have hlt : zdim (zeros p) < zdim (Set.univ : Set (σ → K)) := by
    apply zdim_lt_of_relation isIrred_univ hn
      ((Set.subset_univ _).trans (subset_zClosure _)) (g := p)
    · exact mem_vanishingIdeal.mpr fun _ h => h
    · simpa [vanishingIdeal_univ] using hp.ne_zero
  rw [zdim_univ, Nat.card_eq_fintype_card] at hlt
  refine le_antisymm (by omega) ((le_zdim_iff hn).mpr ?_)
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show p.vars ≠ ∅ from by
    intro h
    have e := vars_eq_empty_iff_eq_C.mp h
    have hc : p.coeff 0 ≠ 0 := fun hz => hp.ne_zero (by rw [e, hz, map_zero])
    exact hp.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C))
  have hcard : Fintype.card {j : σ // j ≠ i} = Fintype.card σ - 1 := by
    simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f := fun j => (e j).val
  refine ⟨fun j => X (f j), fun g hg => ?_⟩
  have h : rename f g ∈ vanishingIdeal K (zeros p) := by
    apply mem_vanishingIdeal.mpr
    intro x hx
    rw [eval_rename]
    have he : polyMap (fun j => X (f j)) x = x ∘ f := by funext j; simp [polyMap]
    rw [← he]; exact hg x hx
  rw [ideal_factor hp, Ideal.mem_span_singleton] at h
  by_contra h0
  have hne : rename f g ≠ 0 :=
    (rename_injective f (Subtype.val_injective.comp e.injective)).ne h0 |>.trans_eq (map_zero _)
  obtain ⟨a, ha⟩ := h
  have han : a ≠ 0 := fun hz => hne (by rw [ha, hz, mul_zero])
  have hm : i ∈ (rename f g).vars := by
    rw [ha, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hp.ne_zero han]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero
      (mem_vars_iff_degreeOf_ne_zero.mp hi)) _)
  obtain ⟨j, _, hj⟩ := mem_vars_rename f g hm
  exact (e j).property hj

theorem dense_factor (hp : Irreducible p) {T : Set (σ → K)}
    (ht : zdim T < Fintype.card σ - 1) :
    zClosure (Tᶜ ∩ zeros p) = zClosure (zeros p) := by
  rw [← zdim_irredFactor_chart hp] at ht
  exact (genericIn_compl_of_zdim_lt ht).zClosure_inter (factor_irred hp)

omit [Fintype σ] [IsAlgClosed K] in
theorem factor_at (hp : p ≠ 0) {x : σ → K} (hx : eval x p = 0) :
    ∃ r, Irreducible r ∧ r ∣ p ∧ eval x r = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (eval x)).ne_zero hx).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    obtain ⟨r, hr, hd, he⟩ := ih ha h
    exact ⟨r, hr, hd.trans (dvd_mul_left _ _), he⟩

theorem dense_outside (hp : p ≠ 0) {T : Set (σ → K)}
    (ht : zdim T < Fintype.card σ - 1) :
    zeros p ⊆ zClosure (Tᶜ ∩ zeros p) := by
  intro x hx
  obtain ⟨r, hr, ⟨a, ha⟩, he⟩ := factor_at hp hx
  have h : zeros r ⊆ zeros p := fun y hy => by
    change eval y p = 0
    rw [ha, map_mul, show eval y r = 0 from hy, zero_mul]
  apply zClosure_mono (Set.inter_subset_inter_right Tᶜ h)
  rw [dense_factor hr ht]
  exact subset_zClosure _ he

omit [Fintype σ] [IsAlgClosed K] in
private theorem covering {S : Set (σ → K)} (hs : IsIrred S) (hp : p ≠ 0)
    (hm : p ∈ vanishingIdeal K S) :
    ∃ r, Irreducible r ∧ r ∣ p ∧ r ∈ vanishingIdeal K S := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    obtain ⟨x,hx⟩ := hs.nonempty
    exact ((hu.map (eval x)).ne_zero (mem_vanishingIdeal.mp hm x hx)).elim
  | mul a i ha hi ih =>
    rcases hs.mem_or_mem hm with h | h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    obtain ⟨r, hr, hd, he⟩ := ih ha h
    exact ⟨r, hr, hd.trans (dvd_mul_left _ _), he⟩

/-- A polynomial arc through a zero with nonzero linear coefficient. -/
def Simple (p : MvPolynomial σ K) : Prop :=
  ∃ (x : σ → K) (φ : MvPolynomial σ K →+* Polynomial K),
    (∀ f, (φ f).coeff 0 = eval x f) ∧ eval x p = 0 ∧ (φ p).coeff 1 ≠ 0

theorem irreducible_simple (hi : IsIrred (zeros p)) (hs : Simple p) :
    Irreducible p := by
  obtain ⟨x, φ, hφ, hx, h1⟩ := hs
  have hn : p ≠ 0 := fun h => h1 (by simp [h])
  obtain ⟨r, hr, ⟨a, ha⟩, hm⟩ :=
    covering hi hn (mem_vanishingIdeal.mpr fun _ h => h)
  have hrx := mem_vanishingIdeal.mp hm x hx
  have hu : IsUnit a := by
    by_contra h
    obtain ⟨s, hsi, hsa⟩ := WfDvdMonoid.exists_irreducible_factor h
      (show a ≠ 0 from fun hz => hn (by rw [ha, hz, mul_zero]))
    have hsr : s ∣ r := by
      rw [← Ideal.mem_span_singleton, ← ideal_factor hsi]
      apply vanishingIdeal_anti_mono _ hm
      intro y hy
      change eval y p = 0
      obtain ⟨c, hc⟩ := hsa
      rw [ha, hc, map_mul, map_mul, show eval y s = 0 from hy, zero_mul, mul_zero]
    have hra := (hsi.dvd_irreducible_iff_associated hr).mp hsr
    obtain ⟨c, hc⟩ := hra.symm.dvd.trans hsa
    apply h1
    rw [ha, map_mul, Polynomial.mul_coeff_one, hφ, hφ, hc, map_mul, hrx]
    simp [hrx]
  exact (show Associated r p from ⟨hu.unit, ha.symm⟩).irreducible hr

theorem proportional (hi : IsIrred (zeros p)) (he : zeros p = zeros q)
    (hp : Simple p) (hq : Simple q) :
    ∃ c : K, c ≠ 0 ∧ q = p * C c := by
  have h := ideal_factor (irreducible_simple hi hp)
  rw [he, ideal_factor (irreducible_simple (he ▸ hi) hq)] at h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← e]; exact hu.symm⟩

abbrev Block := Fin 6 × Fin 3
abbrev Patch := Fin 6 × Fin 2
abbrev Pivot := Fin 6 → Fin 3

def scale (t : Fin 6 → K) (x : Block → K) : Block → K :=
  fun j => t j.1 * x j

def lift (a : Pivot) (y : Patch → K) : Block → K :=
  fun j => homog (a j.1) (fun k => y (j.1,k)) j.2

def Good (x : Block → K) := ∀ i : Fin 6, ∃ k, x (i,k) ≠ 0

def Multi (P : MvPolynomial Block K) : Prop :=
  ∃ d : Fin 6 → ℕ, ∀ t x, eval (scale t x) P = (∏ i, t i ^ d i) * eval x P

variable {P Q : MvPolynomial Block K} {S : Set (Fin 6 → ImageLine K)}

def Defines (P : MvPolynomial Block K) (S : Set (Fin 6 → ImageLine K)) :=
  ∀ a y, eval (lift a y) P = 0 ↔ (viewAtlas K 6).chart a y ∈ S

omit [IsAlgClosed K] in
theorem normalize {x : Block → K} (a : Pivot) (h : ∀ i, x (i,a i) ≠ 0) :
    ∃ y t, (∀ i, t i ≠ 0) ∧ x = scale t (lift a y) := by
  refine ⟨fun j => x (j.1,(a j.1).succAbove j.2) / x (j.1,a j.1),
    fun i => x (i,a i), h, ?_⟩
  funext ⟨i,k⟩
  revert k
  refine (Fin.forall_iff_succAbove (a i)).mpr ?_
  exact ⟨by simp [scale, lift], fun k => by simp [scale, lift, mul_div_cancel₀ _ (h i)]⟩

omit [IsAlgClosed K] in
theorem Multi.iff_scale (hp : Multi P) {t : Fin 6 → K} (ht : ∀ i, t i ≠ 0)
    (x : Block → K) : eval (scale t x) P = 0 ↔ eval x P = 0 := by
  obtain ⟨d, h⟩ := hp
  rw [h, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.mpr
    fun i _ => pow_ne_zero _ (ht i))]

def pull (a : Pivot) (t : Fin 6 → K) (P : MvPolynomial Block K) :
    MvPolynomial Patch K :=
  aeval (fun j : Block => C (t j.1) *
    homog (a j.1) (fun k => X (j.1,k)) j.2) P

omit [IsAlgClosed K] in
theorem eval_pull (a : Pivot) (t : Fin 6 → K) (y : Patch → K) :
    eval y (pull a t P) = eval (scale t (lift a y)) P := by
  unfold pull
  rw [← eval_polyMap]
  apply congrArg (fun x : Block → K => eval x P)
  funext ⟨i,k⟩
  revert k
  refine (Fin.forall_iff_succAbove (a i)).mpr ?_
  simp [polyMap, scale, lift]

theorem patch_ne_zero (hp : Multi P) (hn : P ≠ 0) (a : Pivot) :
    pull a (fun _ => 1) P ≠ 0 := by
  intro hz
  let U := ⋂ i : Fin 6, {x : Block → K | x (i,a i) ≠ 0}
  have hu : GenericIn U Set.univ := by
    apply GenericIn.iInter isIrred_univ
    intro i
    exact ⟨X (i,a i), by simp [vanishingIdeal_univ], fun x _ h => by simpa using h⟩
  apply hn
  have hm : P ∈ vanishingIdeal K (U ∩ Set.univ) := by
    apply mem_vanishingIdeal.mpr
    intro x hx
    obtain ⟨y,t,ht,e⟩ := normalize (x := x) a (Set.mem_iInter.mp hx.1)
    rw [e, hp.iff_scale ht, ← hp.iff_scale (t := fun _ => 1) (fun _ => one_ne_zero),
      ← eval_pull, hz, map_zero]
  rw [hu.vanishingIdeal_inter isIrred_univ, vanishingIdeal_univ] at hm
  exact hm

private theorem good_factor (hp : Irreducible P) :
    GenericIn {x | Good x} (zeros P) := by
  have hu : GenericIn (⋂ i : Fin 6, {x : Block → K | ∃ k, x (i,k) ≠ 0}) (zeros P) := by
    apply GenericIn.iInter (factor_irred hp)
    intro i
    have h : ∃ k : Fin 3, ¬ P ∣ X (i,k) := by
      by_contra! hd
      have he := (hp.dvd_irreducible_iff_associated
        (prime_X (R := K) (i := (i,(0 : Fin 3)))).irreducible).mp (hd 0)
      have h01 := X_dvd_X.mp (he.symm.dvd.trans (hd 1))
      exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd h01)
    obtain ⟨k,hk⟩ := h
    exact ⟨X (i,k), by rwa [ideal_factor hp, Ideal.mem_span_singleton],
      fun x _ he => ⟨k, by simpa using he⟩⟩
  exact hu.mono fun _ hx => Set.mem_iInter.mp hx.1

theorem dense_good (hn : P ≠ 0) :
    zeros P ⊆ zClosure ({x | Good x} ∩ zeros P) := by
  intro x hx
  obtain ⟨r,hr,⟨a,ha⟩,he⟩ := factor_at hn hx
  have h : zeros r ⊆ zeros P := fun y hy => by
    change eval y P = 0
    rw [ha, map_mul, show eval y r = 0 from hy, zero_mul]
  apply zClosure_mono (Set.inter_subset_inter_right _ h)
  rw [(good_factor hr).zClosure_inter (factor_irred hr)]
  exact subset_zClosure _ he

theorem subset_of_defines (hp : Multi P) (hn : P ≠ 0) (hd : Defines P S)
    (hq : Multi Q) (he : Defines Q S) : zeros P ⊆ zeros Q := by
  intro x hx
  apply mem_zClosure.mp (dense_good hn hx) Q
  apply mem_vanishingIdeal.mpr
  rintro y ⟨hy, hz⟩
  choose a ha using (show Good y from hy)
  obtain ⟨z,t,ht,e⟩ := normalize a ha
  change eval y P = 0 at hz
  rw [e, hp.iff_scale ht, hd] at hz
  rw [e, hq.iff_scale ht, he]
  exact hz

omit [IsAlgClosed K] in
private theorem compare_lift {a b : Pivot} {u v : Patch → K}
    (h : (viewAtlas K 6).chart a u = (viewAtlas K 6).chart b v) :
    ∃ t, lift a u = scale t (lift b v) := by
  have hi (i : Fin 6) : ∃ c : K, ∀ k, lift a u (i,k) = c * lift b v (i,k) := by
    have e := congrFun h i
    change projChart (d := 2) (LinearEquiv.refl K (Fin 3 → K)) (a i) (fun k => u (i,k)) =
      projChart (d := 2) (LinearEquiv.refl K (Fin 3 → K)) (b i) (fun k => v (i,k)) at e
    rw [projChart, projChart, Projectivization.mk_eq_mk_iff'] at e
    obtain ⟨c,hc⟩ := e
    exact ⟨c, fun k => (congrFun hc k).symm⟩
  choose t ht using hi
  exact ⟨t, funext fun j => ht j.1 j.2⟩

private theorem open_witness (hp : Multi P) (hn : P ≠ 0) (hd : Defines P S)
    (hq : Q ∉ vanishingIdeal K (zeros P)) :
    ∃ U, @IsOpen _ (viewAtlas K 6).topology U ∧ (S ∩ U).Nonempty ∧
      ∀ a y, (viewAtlas K 6).chart a y ∈ U → ∃ t, eval (scale t (lift a y)) Q ≠ 0 := by
  have hw : Q ∉ vanishingIdeal K ({x | Good x} ∩ zeros P) := by
    intro h
    exact hq (mem_vanishingIdeal.mpr fun _ hx => mem_zClosure.mp (dense_good hn hx) Q h)
  obtain ⟨x,⟨hx,hz⟩,hqx⟩ := notMem_vanishingIdeal.mp hw
  choose a ha using (show Good x from hx)
  obtain ⟨u,t,ht,e⟩ := normalize a ha
  change eval x P = 0 at hz
  rw [e, hp.iff_scale ht, hd] at hz
  rw [e, ← eval_pull] at hqx
  refine ⟨_, (viewAtlas K 6).isOpen_chart_image a (isOpen_ne_zero (pull a t Q)),
    ⟨_, hz, u, hqx, rfl⟩, ?_⟩
  rintro b y ⟨v,hv,hvy⟩
  obtain ⟨s,hs⟩ := compare_lift hvy
  change eval v (pull a t Q) ≠ 0 at hv
  rw [eval_pull, hs] at hv
  have eq : scale t (scale s (lift b y)) = scale (fun i => t i * s i) (lift b y) := by
    funext j; simp [scale, mul_assoc]
  rw [eq] at hv
  exact ⟨_,hv⟩

omit [IsAlgClosed K] in
private theorem orbit [Infinite K] (x : Block → K)
    (h : ∀ t, eval (scale t x) (P * Q) = 0) :
    (∀ t, eval (scale t x) P = 0) ∨ (∀ t, eval (scale t x) Q = 0) := by
  let f : Block → MvPolynomial (Fin 6) K := fun j => X j.1 * C (x j)
  have e (t : Fin 6 → K) (r : MvPolynomial Block K) :
      eval t (aeval f r) = eval (scale t x) r := by
    rw [← eval_polyMap]
    have he : polyMap f t = scale t x := by funext j; simp [polyMap, f, scale]
    rw [he]
  have hz : aeval f (P * Q) = 0 := MvPolynomial.funext fun t => by
    rw [e, h, map_zero]
  rw [map_mul, mul_eq_zero] at hz
  simpa only [← e] using
    (show (∀ t, eval t (aeval f P) = 0) ∨ (∀ t, eval t (aeval f Q) = 0) from
      hz.imp (fun h t => by rw [h,map_zero]) (fun h t => by rw [h,map_zero]))

theorem cone_irred_of_projective (hp : Multi P) (hn : P ≠ 0) (hd : Defines P S)
    (hi : @IsIrreducible _ (viewAtlas K 6).topology S) : IsIrred (zeros P) := by
  let := (viewAtlas K 6).topology
  obtain ⟨s,hs⟩ := hi.nonempty
  obtain ⟨a,u,hu⟩ := (viewAtlas K 6).cover s
  refine ⟨vanishingIdeal_ne_top ⟨lift a u, (hd a u).mpr (hu.symm ▸ hs)⟩, ?_⟩
  intro f g hfg
  by_contra! h
  obtain ⟨U,hU,hu',fu⟩ := open_witness hp hn hd h.1
  obtain ⟨V,hV,hv',gv⟩ := open_witness hp hn hd h.2
  obtain ⟨z,hz,hzu,hzv⟩ := hi.isPreirreducible U V hU hV hu' hv'
  obtain ⟨b,y,hy⟩ := (viewAtlas K 6).cover z
  subst z
  obtain ⟨t,ht⟩ := fu b y hzu
  obtain ⟨s',hs'⟩ := gv b y hzv
  have hall (w : Fin 6 → K) : eval (scale w (lift b y)) (f * g) = 0 := by
    apply mem_vanishingIdeal.mp hfg
    obtain ⟨d,hd'⟩ := hp
    change eval _ P = 0
    rw [hd', (hd b y).mpr hz, mul_zero]
  exact (orbit _ hall).elim (fun h => ht (h t)) (fun h => hs' (h s'))

theorem associated_of_same_projective_zero (hp : Multi P) (hq : Multi Q)
    (hd : Defines P S) (he : Defines Q S)
    (hi : @IsIrreducible _ (viewAtlas K 6).topology S) (sp : Simple P) (sq : Simple Q) :
    ∃ c : K, c ≠ 0 ∧ Q = P * C c := by
  have hn : P ≠ 0 := by
    obtain ⟨_,_,_,_,h⟩ := sp
    exact fun e => h (by simp [e])
  have hm : Q ≠ 0 := by
    obtain ⟨_,_,_,_,h⟩ := sq
    exact fun e => h (by simp [e])
  exact proportional (cone_irred_of_projective hp hn hd hi)
    (Set.Subset.antisymm (subset_of_defines hp hn hd hq he)
      (subset_of_defines hq hm he hp hd)) sp sq

omit [Fintype σ] [IsAlgClosed K] in
theorem simple_of_arc (v : σ → Polynomial K) (x : σ → K)
    (hv : ∀ i, (v i).coeff 0 = x i) (hx : eval x p = 0)
    (h1 : (eval₂Hom Polynomial.C v p).coeff 1 ≠ 0) : Simple p := by
  refine ⟨x, eval₂Hom Polynomial.C v, ?_, hx, h1⟩
  intro f
  change Polynomial.constantCoeff (eval₂Hom Polynomial.C v f) = _
  rw [map_eval₂Hom]
  have h : (Polynomial.constantCoeff : Polynomial K →+* K).comp Polynomial.C =
      RingHom.id K := by ext; simp
  have e : (fun i => Polynomial.constantCoeff (v i)) = x := funext hv
  rw [h,e]
  rfl

omit [IsAlgClosed K] in
theorem patch_zeros (hd : Defines P S) (a : Pivot) :
    (viewAtlas K 6).chart a ⁻¹' S = zeros (pull a (fun _ => 1) P) := by
  ext y
  change (viewAtlas K 6).chart a y ∈ S ↔ eval y _ = 0
  have h : scale (fun _ => 1) (lift a y) = lift a y := by funext j; simp [scale]
  rw [eval_pull, h, hd]

theorem patch_dense (hp : Multi P) (hn : P ≠ 0) (hd : Defines P S) (a : Pivot)
    {T : Set (Patch → K)} (ht : zdim T ≤ 10) :
    (viewAtlas K 6).chart a ⁻¹' S ⊆
      zClosure ((zClosure T)ᶜ ∩ ((viewAtlas K 6).chart a ⁻¹' S)) := by
  rw [patch_zeros hd]
  apply dense_outside (patch_ne_zero hp hn a)
  rw [zdim_zClosure]
  simpa [Patch] using (show zdim T < 11 by omega)

theorem patch_dim (hp : Multi P) (hn : P ≠ 0) (hd : Defines P S) (a : Pivot)
    (hne : ((viewAtlas K 6).chart a ⁻¹' S).Nonempty) :
    zdim ((viewAtlas K 6).chart a ⁻¹' S) = 11 := by
  rw [patch_zeros hd] at hne ⊢
  have h := patch_ne_zero hp hn a
  have hu := zdim_lt_of_relation isIrred_univ hne
    ((Set.subset_univ _).trans (subset_zClosure _))
    (g := pull a (fun _ => 1) P) (mem_vanishingIdeal.mpr fun _ hx => hx)
    (by simpa [vanishingIdeal_univ] using h)
  rw [zdim_univ, Nat.card_eq_fintype_card] at hu
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,⟨c,hc⟩,_⟩ := factor_at h hx
  have hl : zeros r ⊆ zeros (pull a (fun _ => 1) P) := by
    intro y hy
    change eval y _ = 0
    rw [hc,map_mul,show eval y r = 0 from hy,zero_mul]
  have hlow := zdim_mono hl
  rw [zdim_irredFactor_chart hr] at hlow
  rw [show Fintype.card Patch = 12 by simp [Patch]] at hu hlow
  omega

end Unlabeled.DetHypersurface
