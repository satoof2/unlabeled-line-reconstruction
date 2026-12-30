module

public import Unlabeled.ResidualSystem
public import Unlabeled.KoszulNormal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public noncomputable section
namespace Unlabeled.ZeroCoordinates
open Bigraded EventualExact MvPolynomial KoszulNormal KoszulHead KoszulQuotient
open scoped Matrix

variable {σ τ : Type} {n k : ℕ}
abbrev Poly (σ : Type) := MvPolynomial σ ℂ
abbrev away (a : σ → ℂ) := (vanishingIdeal ℂ {a}).primeCompl
abbrev Local (a : σ → ℂ) := Localization (away a)
abbrev inc (a : σ → ℂ) := algebraMap (Poly σ) (Local a)

theorem away_iff (a : σ → ℂ) (x : Poly σ) : x ∈ away a ↔ aeval a x ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff,mem_vanishingIdeal_singleton_iff]

theorem inc_inj (a : σ → ℂ) : Function.Injective (inc a) := by
  apply IsLocalization.injective (M := away a)
  intro x hx
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  exact (away_iff a x).mp hx (by rw [h,map_zero])

variable {a : σ → ℂ} {b : τ → ℂ} {f : Poly σ →ₐ[ℂ] Poly τ}

def Compatible (f : Poly σ →ₐ[ℂ] Poly τ) (a : σ → ℂ) (b : τ → ℂ) :=
  (aeval b).comp f = aeval a

theorem Compatible.mem (h : Compatible f a b) (p : Poly σ) :
    f p ∈ away b ↔ p ∈ away a := by
  rw [away_iff,away_iff,show aeval b (f p) = aeval a p from DFunLike.congr_fun h p]

def localMap (h : Compatible f a b) : Local a →+* Local b :=
  IsLocalization.map (Local b) f.toRingHom (M := away a) (T := away b)
    (fun x hx => (h.mem x).mpr hx)

@[simp] theorem localMap_inc (h : Compatible f a b) (p : Poly σ) :
    localMap h (inc a p) = inc b (f p) :=
  IsLocalization.map_eq _ _

theorem lift_den (h : Compatible f a b) (hf : Function.Surjective f) (y : away b) :
    ∃ x : away a, f x.val = y.val := by
  obtain ⟨x,hx⟩ := hf y.val
  exact ⟨⟨x,(h.mem x).mp (hx.symm ▸ y.property)⟩,hx⟩

theorem localMap_surj (h : Compatible f a b) (hf : Function.Surjective f) :
    Function.Surjective (localMap h) := by
  intro y
  obtain ⟨⟨p,d⟩,e⟩ := IsLocalization.surj (away b) y
  obtain ⟨x,hx⟩ := hf p
  obtain ⟨u,hu⟩ := lift_den h hf d
  refine ⟨IsLocalization.mk' (Local a) x u,?_⟩
  apply (IsLocalization.map_units (Local b) d).mul_left_inj.mp
  change _ * inc b d.val = y * inc b d.val
  rw [← hu,← localMap_inc h,← map_mul,IsLocalization.mk'_spec,localMap_inc,hx,
    localMap_inc,hu]
  exact e.symm

theorem localMap_ker (h : Compatible f a b) {p : Poly σ}
    (hk : ∀ x, f x = 0 ↔ p ∣ x) (z : Local a) :
    localMap h z = 0 ↔ inc a p ∣ z := by
  constructor
  · intro hz
    obtain ⟨⟨x,u⟩,e⟩ := IsLocalization.surj (away a) z
    change z * inc a u.val = inc a x at e
    have hx := congrArg (localMap h) e
    rw [map_mul,hz,zero_mul,localMap_inc] at hx
    obtain ⟨r,hr⟩ := (hk x).mp (inc_inj b (hx.symm.trans (map_zero _).symm))
    rw [hr] at e
    refine ⟨IsLocalization.mk' (Local a) r u,?_⟩
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
    exact IsLocalization.eq_mk'_iff_mul_eq.mpr e
  · rintro ⟨x,rfl⟩
    rw [map_mul,localMap_inc,(hk p).mpr dvd_rfl,map_zero,zero_mul]

theorem localMap_inj (h : Compatible f a b) (hf : Function.Injective f) :
    Function.Injective (localMap h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hk : ∀ p, f p = 0 ↔ (0 : Poly σ) ∣ p := fun p => by
    rw [zero_dvd_iff,← map_zero f, hf.eq_iff]
  have he := (localMap_ker h hk x).mp hx
  simpa using he

section Eval
variable {A B : Type} [CommRing A] [CommRing B]

theorem last_power (π : A →+* B) (μ : B) {p : P A 1} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    eval₂ π (fun _ => μ) p = μ^d * π (p.coeff (powerIndex d)) := by
  have hm : p = monomial (powerIndex d) (p.coeff (powerIndex d)) := by
    ext q
    rw [coeff_monomial]
    split
    · rename_i e; rw [e]
    · rename_i e
      apply hp.coeff_eq_zero
      intro he
      apply e
      rw [Finsupp.degree_eq_sum,Fin.sum_univ_one] at he
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i 0]
      simp [powerIndex,he]
  conv_lhs => rhs; rw [hm]
  rw [eval₂_monomial]
  simp [powerIndex,mul_comm]

theorem last_power16 (π : A →+* B) (μ : B) {p : P A 1} (hp : p.IsHomogeneous 16) :
    eval₂ π (fun _ => μ) p = μ^16 * π (p.coeff (powerIndex 16)) :=
  last_power π μ hp
end Eval

/-- A presentation with independent pivots and an ordered list of discarded coordinates. -/
structure Chart (f : Poly σ →ₐ[ℂ] Poly τ) (n : ℕ) where
  j : Fin n ↪ σ
  pivot : τ → σ
  scale : τ → ℂ
  separate : ∀ t i, pivot t ≠ j i
  right : ∀ t, f (scale t • X (pivot t)) = X t
  fixed : ∀ u, (∀ i, u ≠ j i) → aeval (fun t => scale t • (X (pivot t) : Poly σ)) (f (X u)) = X u

namespace Chart
variable (C : Chart f n)
def sectionMap : Poly τ →ₐ[ℂ] Poly σ := aeval (fun t => C.scale t • (X (C.pivot t) : Poly σ))

theorem retraction : f.comp C.sectionMap = AlgHom.id ℂ _ := by
  ext i : 1
  simp only [AlgHom.comp_apply,sectionMap,aeval_X,AlgHom.id_apply]
  exact C.right i

include C in
theorem surj : Function.Surjective f := fun y =>
  ⟨C.sectionMap y,DFunLike.congr_fun C.retraction y⟩

def diff (i : Fin n) : Poly σ := X (C.j i) - C.sectionMap (f (X (C.j i)))

theorem diff_ne (i : Fin n) : C.diff i ≠ 0 := by
  classical
  let u : σ → ℂ := fun s => if s = C.j i then 1 else 0
  have he : (aeval u).comp C.sectionMap = (aeval (fun _ : σ => (0 : ℂ))).comp C.sectionMap := by
    ext t
    simp [sectionMap,u,C.separate]
  intro hz
  have eq := sub_eq_zero.mp hz
  have hh := DFunLike.congr_fun he (f (X (C.j i)))
  simp only [AlgHom.comp_apply,← eq,aeval_X] at hh
  simp [u] at hh
end Chart

namespace Chart
variable (C : Chart f (n+1))
abbrev Rest := {s : σ // s ≠ C.j 0}
def incl : Poly C.Rest →ₐ[ℂ] Poly σ := rename Subtype.val
def liftRest : Poly τ →ₐ[ℂ] Poly C.Rest :=
  aeval fun t => C.scale t • X ⟨C.pivot t,C.separate t 0⟩

theorem incl_lift : C.incl.comp C.liftRest = C.sectionMap := by
  ext t
  simp [incl,liftRest,sectionMap]

open scoped Classical in
def drop : Poly σ →ₐ[ℂ] Poly C.Rest :=
  aeval fun s => if h : s ≠ C.j 0 then X ⟨s,h⟩ else C.liftRest (f (X s))

theorem drop_head : C.drop (X (C.j 0)) = C.liftRest (f (X (C.j 0))) := by simp [drop]
theorem drop_keep (s : C.Rest) : C.drop (X s.val) = X s := by simp [drop,s.property]

theorem drop_incl : C.drop.comp C.incl = AlgHom.id ℂ _ := by
  ext s : 1
  simpa [incl] using C.drop_keep s

theorem drop_surj : Function.Surjective C.drop := fun y =>
  ⟨C.incl y,DFunLike.congr_fun C.drop_incl y⟩

def restMap := f.comp C.incl

theorem factor : C.restMap.comp C.drop = f := by
  ext s : 1
  by_cases hs : s = C.j 0
  · subst s
    rw [AlgHom.comp_apply,drop_head]
    change (f.comp (C.incl.comp C.liftRest)) _ = _
    rw [incl_lift,retraction,AlgHom.id_apply]
  · have h := C.drop_keep ⟨s,hs⟩
    change C.drop (X s) = _ at h
    rw [AlgHom.comp_apply,h]
    simp [restMap,incl]

theorem drop_section : C.drop.comp C.sectionMap = C.liftRest := by
  ext t
  simp [sectionMap,liftRest,drop,C.separate]

def tailChart : Chart C.restMap n where
  j := ⟨fun i => ⟨C.j i.succ,C.j.injective.ne (Fin.succ_ne_zero i)⟩,
    fun _ _ h => Fin.succ_injective _ (C.j.injective (congrArg Subtype.val h))⟩
  pivot := fun t => ⟨C.pivot t,C.separate t 0⟩
  scale := C.scale
  separate := fun t i h => C.separate t i.succ (congrArg Subtype.val h)
  right := fun t => by
    simpa only [restMap,AlgHom.comp_apply,incl,map_smul,rename_X] using C.right t
  fixed := by
    intro s hs
    have h : C.sectionMap (f (X s.val)) = X s.val := C.fixed s.val (by
      intro i
      cases i using Fin.cases with
      | zero => exact s.property
      | succ i => exact fun e => hs i (Subtype.ext e))
    change C.liftRest (C.restMap (X s)) = X s
    rw [← C.drop_section,AlgHom.comp_apply]
    simpa only [restMap,AlgHom.comp_apply,incl,rename_X,h] using C.drop_keep s

theorem drop_diff (i : Fin n) : C.drop (C.diff i.succ) = C.tailChart.diff i := by
  rw [diff,map_sub,← AlgHom.comp_apply C.drop C.sectionMap,C.drop_section]
  have h := C.drop_keep (C.tailChart.j i)
  change C.drop (X (C.j i.succ)) = _ at h
  rw [h]
  unfold diff
  congr 1
  change C.liftRest _ = C.liftRest (f (rename Subtype.val (X (C.tailChart.j i))))
  rw [rename_X]
  rfl

theorem drop_ker (p : Poly σ) : C.drop p = 0 ↔ C.diff 0 ∣ p := by
  have hx (i : σ) : C.diff 0 ∣ X i - C.incl (C.drop (X i)) := by
    by_cases hi : i = C.j 0
    · subst i
      rw [drop_head,← AlgHom.comp_apply,C.incl_lift]
      exact dvd_rfl
    · have h := C.drop_keep ⟨i,hi⟩
      change C.drop (X i) = _ at h
      rw [h]
      simp [incl]
  have hm : C.diff 0 ∣ p - C.incl (C.drop p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul,map_mul]
      convert dvd_add (dvd_mul_of_dvd_left hp (X i))
        (dvd_mul_of_dvd_right (hx i) (C.incl (C.drop p))) using 1
      ring
  constructor
  · intro h; simpa [h] using hm
  · rintro ⟨r,rfl⟩
    rw [map_mul,diff,map_sub,drop_head,← AlgHom.comp_apply C.drop C.sectionMap,
      drop_section,sub_self,zero_mul]

def restPoint (a : σ → ℂ) : C.Rest → ℂ := fun s => a s.val

theorem compatible_rest (h : Compatible f a b) : Compatible C.restMap (C.restPoint a) b := by
  unfold Compatible restMap
  ext i : 1
  simp only [AlgHom.comp_apply,incl,rename_X]
  rw [show aeval b (f (X i.val)) = aeval a (X i.val) from DFunLike.congr_fun h _,aeval_X,aeval_X]
  rfl

theorem compatible_drop (h : Compatible f a b) : Compatible C.drop a (C.restPoint a) := by
  have hr := C.compatible_rest h
  unfold Compatible at *
  rw [← hr,AlgHom.comp_assoc,C.factor,h]

end Chart

theorem regular_coordinates (h : Compatible f a b) (C : Chart f n)
    (F : RowOver (Local a) n) (hx : ∀ i, F (unit _ i) = inc a (C.diff i)) :
    Regular F (localMap h) := by
  induction n generalizing σ with
  | zero =>
    have e : C.sectionMap.comp f = AlgHom.id ℂ _ := by
      ext i : 1
      exact C.fixed i (fun j => Fin.elim0 j)
    have hi : Function.Injective f :=
      Function.LeftInverse.injective (g := C.sectionMap) fun x => DFunLike.congr_fun e x
    rw [Regular]
    exact ⟨localMap_inj h hi,localMap_surj h C.surj⟩
  | succ n ih =>
    let q := localMap (C.compatible_drop h)
    let r := localMap (C.compatible_rest h)
    have he : localMap h = r.comp q := by
      apply IsLocalization.ringHom_ext (away a)
      apply RingHom.ext
      intro x
      change localMap h (inc a x) = r (q (inc a x))
      unfold q r
      rw [localMap_inc,localMap_inc,localMap_inc,← AlgHom.comp_apply,C.factor]
    have hn : inc a (C.diff 0) ≠ 0 := fun e =>
      C.diff_ne 0 (inc_inj a (e.trans (map_zero _).symm))
    rw [Regular,hx]
    refine ⟨fun u v huv => mul_left_cancel₀ hn huv,Local (C.restPoint a),inferInstance,
      q,r,localMap_surj _ C.drop_surj,localMap_ker _ C.drop_ker,he,?_⟩
    apply ih (C.compatible_rest h) C.tailChart
    intro i
    have ee : reduceRow q (tail F) (unit _ i) = q (tail F (unit _ i)) :=
      Module.Basis.constr_basis _ _ _ _
    rw [ee,tail_unit,hx]
    unfold q
    rw [localMap_inc,C.drop_diff]

abbrev Free (i j : I k) := {s : V k // s ≠ Sum.inl i ∧ s ≠ Sum.inr j}

def orderFree (i j : I k) : Fin (2*k) ≃ Free i j := by
  have hc : Fintype.card (Free i j) = 2*k := by
    have eq : Free i j ≃ {s : V k // ¬ (s ∈ ({Sum.inl i,Sum.inr j} : Finset (V k)))} := by
      exact Equiv.subtypeEquivRight fun s => by simp
    rw [Fintype.card_congr eq,Fintype.card_subtype_compl,Fintype.card_coe]
    simp [V,I]
    omega
  exact (Fintype.equivFinOfCardEq hc).symm

def pointChart (z : Point k) (i j : I k) (hi : z.q i ≠ 0) (hj : z.r j ≠ 0) :
    Chart (Bigraded.eval z) (2*k) where
  j := (orderFree i j).toEmbedding.trans (Function.Embedding.subtype _)
  pivot := Sum.elim (fun _ => Sum.inl i) (fun _ => Sum.inr j)
  scale := Sum.elim (fun _ => (z.q i)⁻¹) (fun _ => (z.r j)⁻¹)
  separate := by
    rintro (t|t) l
    · exact (orderFree i j l).property.1.symm
    · exact (orderFree i j l).property.2.symm
  right := by
    rintro (t|t) <;> obtain rfl : t = 0 := Fin.eq_zero t <;>
      simp [Bigraded.eval,s,t,smul_smul,hi,hj]
  fixed := by
    intro u hu
    have e : u = Sum.inl i ∨ u = Sum.inr j := by
      by_contra! hn
      obtain ⟨l,h⟩ := (orderFree i j).surjective ⟨u,hn⟩
      exact hu l (congrArg Subtype.val h).symm
    rcases e with rfl|rfl <;> simp [Bigraded.eval,s,t,smul_smul,hi,hj]

def scales (u v : ℂ) : V 0 → ℂ := Sum.elim (fun _ => u) (fun _ => v)

theorem compatible_eval (z : Point k) (a : V k → ℂ) (u v : ℂ)
    (hq : ∀ i, a (.inl i) = u * z.q i) (hr : ∀ i, a (.inr i) = v * z.r i) :
    Compatible (Bigraded.eval z) a (scales u v) := by
  unfold Compatible
  ext x
  cases x <;> simp [Bigraded.eval,s,t,scales,hq,hr,mul_comm]

def localRow (a : σ → ℂ) (C : Chart f n) : RowOver (Local a) n :=
  (Pi.basisFun (Local a) (Fin n)).constr (Local a) fun i => inc a (C.diff i)

theorem localRow_unit (a : σ → ℂ) (C : Chart f n) (i : Fin n) :
    localRow a C (unit _ i) = inc a (C.diff i) := Module.Basis.constr_basis _ _ _ _

theorem regular_point {z : Point k} {a : V k → ℂ} {b : V 0 → ℂ}
    (h : Compatible (Bigraded.eval z) a b) (i j : I k) (hi : z.q i ≠ 0) (hj : z.r j ≠ 0) :
    Regular (localRow a (pointChart z i j hi hj)) (localMap h) :=
  regular_coordinates h _ _ (localRow_unit _ _)

theorem regular_two {z : Point 1} {a : V 1 → ℂ} {b : V 0 → ℂ}
    (h : Compatible (Bigraded.eval z) a b) (i j : I 1) (hi : z.q i ≠ 0) (hj : z.r j ≠ 0) :
    ∃ x : RowOver (Local a) 2, Regular x (localMap h) :=
  ⟨_,regular_point h i j hi hj⟩

theorem pointChart_left (z : Point k) (i j : I k) (hi : z.q i ≠ 0) (hj : z.r j ≠ 0)
    (l : Fin (2*k)) (u : I k) (h : (orderFree i j l).val = Sum.inl u) :
    (pointChart z i j hi hj).diff l = X (.inl u) - (z.q u / z.q i) • X (.inl i) := by
  unfold Chart.diff
  rw [show (pointChart z i j hi hj).j l = Sum.inl u from h]
  simp [Chart.sectionMap,pointChart,Bigraded.eval,s,smul_smul,div_eq_mul_inv]

theorem pointChart_right (z : Point k) (i j : I k) (hi : z.q i ≠ 0) (hj : z.r j ≠ 0)
    (l : Fin (2*k)) (u : I k) (h : (orderFree i j l).val = Sum.inr u) :
    (pointChart z i j hi hj).diff l = X (.inr u) - (z.r u / z.r j) • X (.inr j) := by
  unfold Chart.diff
  rw [show (pointChart z i j hi hj).j l = Sum.inr u from h]
  simp [Chart.sectionMap,pointChart,Bigraded.eval,t,smul_smul,div_eq_mul_inv]

section Points
variable {Z : Type} [Finite Z] (z : Z → Point k) (d : ℕ) (a : V k → ℂ)

def Matches (a : V k → ℂ) (p : Point k) : Prop :=
  ∃ u v : ℂ, (∀ i, a (.inl i) = u * p.q i) ∧ (∀ i, a (.inr i) = v * p.r i)

theorem localized_support (x : GMod.points z d)
    (hx : ∀ j, Matches a (z j) → x j = 0) :
    LocalizedModule.mkLinearMap (atPoint a) (GMod.points z d) x = 0 := by
  classical
  let := Fintype.ofFinite Z
  have hs (v : Z → T) : v = ∑ j, (fun l => if l = j then v j else 0 : Z → T) := by
    funext i
    rw [Finset.sum_apply]
    simp
  let y : Z → GMod.points z d := fun j l => if l = j then x j else 0
  have e : x = ∑ j, y j := hs x
  rw [e,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : Matches a (z j)
  · have he : y j = 0 := by funext l; simp [y,hx j h]; rfl
    rw [he,map_zero]
  · exact ResidualSystem.localized_zero z d a j h _ (fun l hl => by simp [y,hl])

theorem no_points (h : ∀ j, ¬ Matches a (z j)) :
    Subsingleton (LocalizedModule (atPoint a) (GMod.points z d)) := by
  have zero (y : LocalizedModule (atPoint a) (GMod.points z d)) : y = 0 := by
    induction y with
    | h x u =>
      have hx := localized_support z d a x (fun j hj => (h j hj).elim)
      rw [IsLocalizedModule.eq_zero_iff (atPoint a)] at hx
      obtain ⟨r,hr⟩ := hx
      rw [← LocalizedModule.zero_mk u,LocalizedModule.mk_eq]
      exact ⟨r,by rw [smul_zero,smul_zero,smul_comm,hr,smul_zero]⟩
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

abbrev pointAction (p : Point k) (b : V 0 → ℂ) : Module (R k) (Local b) :=
  Module.compHom (Local b) ((inc b).comp (Bigraded.eval p).toRingHom)

def projectPoint (w : Z) (b : V 0 → ℂ) :
    letI := pointAction (z w) b
    GMod.points z d →ₗ[R k] Local b :=
  letI := pointAction (z w) b
  { toFun := fun x => inc b (x w)
    map_add' := fun x y => map_add _ (x w) (y w)
    map_smul' := fun r x => map_mul (inc b) (Bigraded.eval (z w) r) (x w) }

variable {a} {b : V 0 → ℂ} (w : Z)

theorem localized_point (h : Compatible (Bigraded.eval (z w)) a b)
    (hw : ∀ j, Matches a (z j) → j = w) :
    letI := pointAction (z w) b
    IsLocalizedModule (atPoint a) (projectPoint z d w b) := by
  let := pointAction (z w) b
  constructor
  · intro r
    apply (Module.End.isUnit_iff _).mpr
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp
      (IsLocalization.map_units (Local b) ⟨_,(h.mem r.val).mpr r.property⟩)
  · intro y
    obtain ⟨⟨x,u⟩,e⟩ := IsLocalization.surj (away b) y
    obtain ⟨l,hl⟩ := lift_den h (cyclic _) u
    refine ⟨⟨fun _ => x,l⟩,?_⟩
    change inc b (Bigraded.eval (z w) l.val) * y = inc b x
    rw [hl,mul_comm]
    exact e
  · intro x y e
    have he : x w = y w := inc_inj b e
    have hz := localized_support z d a (x-y) (fun j hj => by
      rw [hw j hj]; exact sub_eq_zero.mpr he)
    rw [IsLocalizedModule.eq_zero_iff (atPoint a)] at hz
    obtain ⟨r,hr⟩ := hz
    exact ⟨r,sub_eq_zero.mp (by rw [← smul_sub]; exact hr)⟩

def pointEquiv (h : Compatible (Bigraded.eval (z w)) a b)
    (hw : ∀ j, Matches a (z j) → j = w) :
    letI := pointAction (z w) b
    LocalizedModule (atPoint a) (GMod.points z d) ≃ₗ[R k] Local b :=
  letI := pointAction (z w) b
  letI := localized_point z d w h hw
  IsLocalizedModule.iso (atPoint a) (projectPoint z d w b)

theorem pointEquiv_mk (h : Compatible (Bigraded.eval (z w)) a b)
    (hw : ∀ j, Matches a (z j) → j = w) (x : GMod.points z d) :
    pointEquiv z d w h hw (LocalizedModule.mk x 1) = inc b (x w) := by
  let := pointAction (z w) b
  let := localized_point z d w h hw
  exact IsLocalizedModule.iso_mk_one (atPoint a) (projectPoint z d w b) x
end Points

section Evaluation
variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ}

def lastVector (μ : B) : (p : ℕ) → Fin (1+p) → B
  | 0 => fun _ => μ
  | p+1 => Fin.cons 0 (lastVector μ p)

theorem eval_last (π : A →+* B) (μ : B) (p : ℕ) (x : P A (1+p)) :
    eval₂ π (lastVector μ p) x =
      eval₂ π (fun _ => μ) (specialize (v := 1) p x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [specialize,← ih]
    have e : eval₂Hom π (lastVector μ (p+1)) =
        (eval₂Hom π (lastVector μ p)).comp (eraseVar A (1+p)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have hc : eraseVar A (1+p) (MvPolynomial.C r) = MvPolynomial.C r :=
          (eraseVar A (1+p)).commutes r
        simp [hc]
      · intro i
        cases i using Fin.cases with
        | zero => simp [erase_zero,lastVector]
        | succ j => simp [erase_succ,lastVector]
    exact DFunLike.congr_fun e x

theorem eval_last_coeff (π : A →+* B) (μ : B) (p : ℕ) (x : P A (1+p))
    (hx : x.IsHomogeneous d) :
    eval₂ π (lastVector μ p) x =
      μ^d * π ((specialize (v := 1) p x).coeff (powerIndex d)) := by
  rw [eval_last,last_power π μ (specialize_degree (v := 1) p x hx)]

theorem eval_augmentation (π : A →+* B) (μ : Bˣ) (p : ℕ)
    (x : KoszulDegree.Ext A (1+p) (n+p)) (hx : Term (grade A (1+p) d) 0 x) :
    (μ⁻¹).val^d * eval₂ π (lastVector μ.val p) ((coords _ _).repr x ∅) =
      lastAug (n := n) p π x := by
  have h := hx.2 ∅
  rw [grade,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at h
  rw [augmentation p π x hx,eval_last_coeff π μ.val p _ (d := d) h,
    ← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
end Evaluation

section Matrix
open Matrix Module IsLocalRing
variable {A K : Type} [CommRing A] [Field K] {r d v m l : ℕ}

theorem independent_cols (L : Matrix (Fin d) (Fin v) K) (h : L.rank = r) :
    ∃ e : Fin r ↪ Fin v, LinearIndependent K (L.submatrix id e).col := by
  obtain ⟨ι,f,hf,he,hi⟩ := exists_linearIndependent' K L.col
  have := Fintype.ofInjective f hf
  have hc : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hi,he,← rank_eq_finrank_span_cols,h]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨f ∘ e,hf.comp e.injective⟩,hi.comp e e.injective⟩

theorem rank_minor (L : Matrix (Fin d) (Fin v) K) (h : L.rank = r) :
    ∃ (i : Fin r ↪ Fin d) (j : Fin r ↪ Fin v), (L.submatrix i j).det ≠ 0 := by
  obtain ⟨j,hj⟩ := independent_cols L h
  have he : (L.submatrix id j)ᵀ.rank = r := by
    have ht : LinearIndependent K (L.submatrix id j)ᵀ.row := hj
    rw [ht.rank_matrix,Fintype.card_fin]
  obtain ⟨i,hi⟩ := independent_cols _ he
  refine ⟨i,j,?_⟩
  rw [← det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  exact hi

theorem extend_pivot (i : Fin r ↪ Fin d) (h : d = r+m) :
    ∃ e : Fin r ⊕ Fin m ≃ Fin d, ∀ a, e (.inl a) = i a := by
  classical
  let u := Equiv.ofInjective i i.injective
  have hc : Fintype.card (↥(Set.range i)ᶜ) = m := by
    rw [Fintype.card_compl_set,← Fintype.card_congr u,Fintype.card_fin,Fintype.card_fin,h]
    omega
  exact ⟨(Equiv.sumCongr u (Fintype.equivFinOfCardEq hc).symm).trans
    (Equiv.Set.sumCompl _),fun _ => rfl⟩

abbrev Block (A : Type) (r m l : ℕ) := Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin l) A

theorem unit_pivot [IsLocalRing A] (L : Matrix (Fin d) (Fin v) A)
    (hd : d = r+m) (hv : v = r+l) (hr : (L.map (residue A)).rank = r) :
    ∃ (i : Fin r ⊕ Fin m ≃ Fin d) (j : Fin r ⊕ Fin l ≃ Fin v),
      IsUnit (L.submatrix i j).toBlocks₁₁.det := by
  obtain ⟨u,w,h⟩ := rank_minor _ hr
  obtain ⟨i,hi⟩ := extend_pivot u hd
  obtain ⟨j,hj⟩ := extend_pivot w hv
  refine ⟨i,j,?_⟩
  rw [← residue_ne_zero_iff_isUnit,RingHom.map_det]
  have e : (residue A).mapMatrix (L.submatrix i j).toBlocks₁₁ =
      (L.map (residue A)).submatrix u w := by
    ext a b
    change residue A (L (i (.inl a)) (j (.inl b))) = _
    rw [hi,hj]
    rfl
  rwa [e]

variable (L : Block A r m l)

def schur := L.toBlocks₂₂ - L.toBlocks₂₁ * L.toBlocks₁₁⁻¹ * L.toBlocks₁₂

def rowChange (hu : IsUnit L.toBlocks₁₁.det) :
    (Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) A)ˣ where
  val := fromBlocks L.toBlocks₁₁⁻¹ 0 (-(L.toBlocks₂₁ * L.toBlocks₁₁⁻¹)) 1
  inv := fromBlocks L.toBlocks₁₁ 0 L.toBlocks₂₁ 1
  val_inv := by
    rw [fromBlocks_multiply]
    simp [Matrix.mul_assoc,nonsing_inv_mul _ hu,fromBlocks_one]
  inv_val := by
    rw [fromBlocks_multiply]
    simp [mul_nonsing_inv _ hu,fromBlocks_one]

def varChange : (Matrix (Fin r ⊕ Fin l) (Fin r ⊕ Fin l) A)ˣ where
  val := fromBlocks 1 (-(L.toBlocks₁₁⁻¹ * L.toBlocks₁₂)) 0 1
  inv := fromBlocks 1 (L.toBlocks₁₁⁻¹ * L.toBlocks₁₂) 0 1
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

theorem unit_eliminate (hu : IsUnit L.toBlocks₁₁.det) :
    (rowChange L hu).val * L * (varChange L).val =
      fromBlocks 1 0 0 (schur L) := by
  conv_lhs => lhs; rhs; rw [← fromBlocks_toBlocks L]
  unfold rowChange varChange
  simp only [fromBlocks_multiply]
  simp [Matrix.mul_assoc,nonsing_inv_mul _ hu,schur,sub_eq_neg_add]

theorem unit_restore (hu : IsUnit L.toBlocks₁₁.det) :
    ((rowChange L hu)⁻¹).val * fromBlocks 1 0 0 (schur L) * ((varChange L)⁻¹).val = L := by
  rw [← unit_eliminate L hu,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,
    Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

private theorem residual_zero (D : Matrix (Fin m) (Fin l) K)
    (hr : (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 D).rank = r) : D = 0 := by
  ext i j
  by_contra hn
  let u : Fin r ⊕ Fin 1 → Fin r ⊕ Fin m := Sum.map id (fun _ => i)
  let v : Fin r ⊕ Fin 1 → Fin r ⊕ Fin l := Sum.map id (fun _ => j)
  let M := fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 D
  have e : M.submatrix u v =
      fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 (Matrix.of fun _ _ : Fin 1 => D i j) := by
    ext a b
    cases a <;> cases b <;> rfl
  have hd : (M.submatrix u v).det ≠ 0 := by
    rw [e,det_fromBlocks_zero₁₂,det_one,one_mul,det_fin_one]
    exact hn
  have h := rank_submatrix_le M u v
  rw [rank_of_det_ne_zero hd,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  exact (Nat.not_succ_le_self r) (h.trans_eq hr)

theorem schur_residue [IsLocalRing A] (hu : IsUnit L.toBlocks₁₁.det)
    (hr : (L.map (residue A)).rank = r) : (schur L).map (residue A) = 0 := by
  let f := residue A
  have h (U : Type) [Fintype U] [DecidableEq U] (g : (Matrix U U A)ˣ) :
      IsUnit (g.val.map f).det := by
    have e : f g.val.det = (g.val.map f).det := f.map_det _
    rw [← e]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).map f
  have he := congrArg (fun M : Block A r m l => M.map f) (unit_eliminate L hu)
  have hm : (fromBlocks (1 : Matrix (Fin r) (Fin r) A) 0 0 (schur L)).map f =
      fromBlocks 1 0 0 ((schur L).map f) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite f]
  simp only [Matrix.map_mul,hm] at he
  apply residual_zero (r := r)
  rw [← he,rank_mul_eq_left_of_isUnit_det _ _ (h _ (varChange L)),
    rank_mul_eq_right_of_isUnit_det _ _ (h _ (rowChange L hu))]
  exact hr

theorem rank14_form [IsLocalRing A] (M : Matrix (Fin (14+m)) (Fin 15) A)
    (hr : (M.map (residue A)).rank = 14) :
    ∃ (i : Fin 14 ⊕ Fin m ≃ Fin (14+m)) (j : Fin 14 ⊕ Fin 1 ≃ Fin 15),
      let D := M.submatrix i j
      ∃ hu : IsUnit D.toBlocks₁₁.det,
        (rowChange D hu).val * D * (varChange D).val = fromBlocks 1 0 0 (schur D) ∧
        (schur D).map (residue A) = 0 := by
  obtain ⟨i,j,h⟩ := unit_pivot (m := m) (l := 1) M rfl rfl hr
  refine ⟨i,j,h,unit_eliminate _ h,schur_residue _ h ?_⟩
  exact (rank_submatrix (M.map (residue A)) i j).trans hr

theorem rank15_form [IsLocalRing A] (M : Matrix (Fin (15+m)) (Fin 15) A)
    (hr : (M.map (residue A)).rank = 15) :
    ∃ (i : Fin 15 ⊕ Fin m ≃ Fin (15+m)) (j : Fin 15 ⊕ Fin 0 ≃ Fin 15),
      let D := M.submatrix i j
      ∃ hu : IsUnit D.toBlocks₁₁.det,
        (rowChange D hu).val * D * (varChange D).val = fromBlocks 1 0 0 0 := by
  obtain ⟨i,j,h⟩ := unit_pivot (m := m) (l := 0) M rfl rfl hr
  refine ⟨i,j,h,?_⟩
  rw [unit_eliminate]
  congr 1
  ext _ t
  exact Fin.elim0 t

theorem rank15_kernel (M : Matrix (Fin d) (Fin 15) K) (hr : M.rank = 15)
    (x : Fin 15 → K) (hx : M *ᵥ x = 0) : x = 0 := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,hr,finrank_fin_fun] at h
  have e : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (LinearMap.ker_eq_bot.mp e) (show M.mulVecLin x = M.mulVecLin 0 by
    rw [map_zero]; exact hx)

theorem rank15_target_zero {Z : Type} [Finite Z] (z : Z → Point k) (a : V k → ℂ)
    (M : Matrix (Fin d) (Fin 15) K) (hr : M.rank = 15)
    (hk : ∀ w, Matches a (z w) → ∃ x, x ≠ 0 ∧ M *ᵥ x = 0) :
    Subsingleton (LocalizedModule (atPoint a) (GMod.points z d)) := by
  apply no_points
  intro w hw
  obtain ⟨x,hx,he⟩ := hk w hw
  exact hx (rank15_kernel M hr x he)

/-- The new kernel coordinate is obtained using the inverse variable change. -/
theorem kernel_change {B : Type} [CommRing B] (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin r ⊕ Fin l → B)
    (hx : L.map π *ᵥ x = 0) :
    let y := ((varChange L)⁻¹).val.map π *ᵥ x
    (∀ i, y (.inl i) = 0) ∧ (schur L).map π *ᵥ (y ∘ Sum.inr) = 0 := by
  intro y
  have he : fromBlocks (1 : Matrix (Fin r) (Fin r) B) 0 0 ((schur L).map π) *ᵥ y = 0 := by
    have hmap : fromBlocks (1 : Matrix (Fin r) (Fin r) B) 0 0 ((schur L).map π) =
        (fromBlocks (1 : Matrix (Fin r) (Fin r) A) 0 0 (schur L)).map π := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite π]
    rw [hmap,← unit_eliminate L hu]
    unfold y
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul,Matrix.mul_assoc,Units.mul_inv,
      Matrix.mul_one,Matrix.map_mul,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  rw [fromBlocks_mulVec,one_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add] at he
  exact ⟨fun i => congrFun he (.inl i),funext fun j => congrFun he (.inr j)⟩

end Matrix

/-- The two remaining variables are units at a representative with both blocks nonzero. -/
theorem scaled_point {a : V k → ℂ} {z : Point k} (h : Matches a z)
    (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    ∃ u v : ℂˣ, Compatible (Bigraded.eval z) a (scales u.val v.val) ∧
      IsUnit (inc (scales u.val v.val) s) ∧ IsUnit (inc (scales u.val v.val) t) := by
  obtain ⟨u,v,hq,he⟩ := h
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  rw [hq] at hi
  rw [he] at hj
  have hu := left_ne_zero_of_mul hi
  have hv := left_ne_zero_of_mul hj
  refine ⟨Units.mk0 u hu,Units.mk0 v hv,compatible_eval z a u v hq he,?_,?_⟩
  · exact IsLocalization.map_units (Local (scales u v)) ⟨s,(away_iff (scales u v) _).mpr (by simp [s,scales,hu])⟩
  · exact IsLocalization.map_units (Local (scales u v)) ⟨t,(away_iff (scales u v) _).mpr (by simp [t,scales,hv])⟩

theorem pointEquiv_smul {Z : Type} [Finite Z] (z : Z → Point k) (d : ℕ) (w : Z)
    {a : V k → ℂ} {b : V 0 → ℂ} (h : Compatible (Bigraded.eval (z w)) a b)
    (hw : ∀ j, Matches a (z j) → j = w)
    (r : Local a) (x : LocalizedModule (atPoint a) (GMod.points z d)) :
    pointEquiv z d w h hw (r • x) = localMap h r * pointEquiv z d w h hw x := by
  let := pointAction (z w) b
  let E := pointEquiv z d w h hw
  have key (p : R k) (y : LocalizedModule (atPoint a) (GMod.points z d)) :
      E (inc a p • y) = localMap h (inc a p) * E y := by
    rw [localMap_inc,inc,algebraMap_smul]
    exact E.map_smul p y
  obtain ⟨⟨p,u⟩,he⟩ := IsLocalization.surj (away a) r
  change r * inc a u.val = inc a p at he
  rw [mul_comm] at he
  have hu : IsUnit (localMap h (inc a u.val)) :=
    (IsLocalization.map_units (Local a) u).map (localMap h)
  apply hu.mul_right_inj.mp
  change _ * E (r • x) = _ * (_ * E x)
  rw [← key,← mul_smul,he,key,← mul_assoc,← map_mul,he]

section Last
open Matrix IsLocalRing KoszulDegree
variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}

theorem last_unit [IsLocalRing B] (L : Block A 14 m 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0) :
    let y := ((varChange L)⁻¹).val.map π *ᵥ x
    IsUnit (y (.inr 0)) ∧ (∀ i, y (.inl i) = 0) := by
  intro y
  have hy : ∀ i, y (.inl i) = 0 := (kernel_change L π hu x hx).1
  refine ⟨(residue_ne_zero_iff_isUnit _).mp ?_,hy⟩
  intro hz
  have he : residue B ∘ y = 0 := by
    funext i
    cases i with
    | inl i => simp [hy]
    | inr i => rw [Fin.eq_zero i]; exact hz
  have back : (varChange L).val.map π *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,← Matrix.map_mul,Units.mul_inv]
    have h1 : (1 : Matrix (Fin 14 ⊕ Fin 1) (Fin 14 ⊕ Fin 1) A).map π = 1 := by
      ext; simp [Matrix.one_apply,apply_ite π]
    rw [h1,one_mulVec]
  apply hn
  rw [← back]
  funext i
  rw [Function.comp_apply,RingHom.map_mulVec,he,mulVec_zero]

theorem lastVector_eq (y : Fin 14 ⊕ Fin 1 → B) (hy : ∀ i, y (.inl i) = 0) :
    y ∘ (finSumFinEquiv (m := 14) (n := 1)).symm = lastVector (y (.inr 0)) 14 := by
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := 14) (n := 1)).surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  cases i with
  | inl j => rw [hy]; fin_cases j <;> rfl
  | inr j => rw [Fin.eq_zero j]; rfl

theorem rank14_evaluation [IsLocalRing B] (L : Block A 14 m 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0) :
    let y := ((varChange L)⁻¹).val.map π *ᵥ x
    ∃ μ : Bˣ, μ.val = y (.inr 0) ∧ ∀ (d : ℕ) (p : P A 15), p.IsHomogeneous d →
      eval₂ π (y ∘ (finSumFinEquiv (m := 14) (n := 1)).symm) p =
        μ.val^d * π ((specialize (v := 1) 14 p).coeff (powerIndex d)) := by
  intro y
  obtain ⟨hμ,hy⟩ := last_unit L π hu x hx hn
  refine ⟨hμ.unit,rfl,fun d p hp => ?_⟩
  rw [lastVector_eq y hy]
  exact eval_last_coeff π _ 14 p hp

theorem rank15_zero_exact {Y : Type} [Zero Y] [Subsingleton Y]
    (F : Row A 15 (n+15)) (hp : Prefix (v := 0) (n := n) 15 F) (ε : Ext A 15 (n+15) → Y) :
    FixedExact F (15+n) ε := by
  have he := rank15Exact F hp
  constructor
  · exact fun y => ⟨0,term_fixed.mpr (Submodule.zero_mem _),Subsingleton.elim _ _⟩
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun t z hz hc _ => he.lift t z hz hc (fun _ => rfl)

end Last
end Unlabeled.ZeroCoordinates
