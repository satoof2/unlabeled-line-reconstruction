module

public import Unlabeled.ResidualSystem
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! Fixed-input charts for Proposition 11. The tensor, rather than its presentation,
is carried between frames, so the three kernel directions disappear. -/
@[expose] public noncomputable section
namespace Unlabeled.ResidualChart
open Bundle Bigraded ResidualSystem ResidualSystem.Restricted Filter
open scoped Topology LinearAlgebra.Projectivization

variable {k : ℕ} {J : Finset (Fin 9)} {x y : Tracks ℂ}
abbrev Vec (k : ℕ) := I k → ℂ
abbrev Vars (k : ℕ) := (Fin k → ℂ) × (Fin k → ℂ) × (Fin 14 → ℂ)
abbrev Chart (k : ℕ) := I k × I k × Pivot
abbrev Data (k : ℕ) := Vec k × Vec k × Ambient ℂ

def normAt {ι : Type} (i : ι) (v : ι → ℂ) := (v i)⁻¹ • v
def drop (i : I k) (v : Vec k) : Fin k → ℂ := normAt i v ∘ i.succAbove

theorem normAt_smul {ι : Type} (i : ι) (v : ι → ℂ) {a : ℂ} (ha : a ≠ 0) :
    normAt i (a • v) = normAt i v := by
  simp [normAt, smul_smul, ha]

theorem restore (i : I k) (v : Vec k) (h : v i ≠ 0) :
    homog i (drop i v) = normAt i v := by
  apply funext
  exact (Fin.forall_iff_succAbove i).2 ⟨by simp [normAt,h], fun j => by simp [drop]⟩

@[simp] theorem drop_homog (i : I k) (u : Fin k → ℂ) : drop i (homog i u) = u := by
  ext j
  simp [drop,normAt]

def row (e : Param k J x) : Vec k →ₗ[ℂ] Row ℂ where
  toFun a := rowOf (e a).val
  map_add' a b := by ext; simp [rowOf]
  map_smul' t a := by ext; simp [rowOf]

def write (P : Pivot) (q r : Row ℂ) (v : Vec 14) : Ambient ℂ :=
  fun l => present q r (liftFive P.2.1 (flat ℂ v l))

def read (P : Pivot) (r : Row ℂ) : Ambient ℂ →ₗ[ℂ] Vec 14 :=
  (flat ℂ).symm.toLinearMap.comp (LinearMap.pi fun l =>
    (readFive r P.1 P.2.1).comp (LinearMap.proj l))

theorem read_write (P : Pivot) {q r : Row ℂ} (hq : q P.1 = 1) (hr : r P.2.1 = 1)
    (v : Vec 14) : read P r (write P q r v) = v := by
  apply (flat ℂ).injective
  change flat ℂ ((flat ℂ).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact funext fun _ => read_lift hq hr _

theorem write_read (P : Pivot) {q r : Row ℂ} (hq : q P.1 = 1) (hr : r P.2.1 = 1)
    (T : Ambient ℂ) (h : ∀ l, T l ∈ W q r) : write P q r (read P r T) = T := by
  unfold write read
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact funext fun l => congrArg Subtype.val ((trivialW hq hr).apply_symm_apply ⟨T l,h l⟩)

variable (e : Param k J x) (f : Param k J y) (c : Chart k)
def left (c : Chart k) (u : Vars k) := homog c.1 u.1
def right (c : Chart k) (u : Vars k) := homog c.2.1 u.2.1
def Good (u : Vars k) := row e (left c u) c.2.2.1 ≠ 0 ∧
  row f (right c u) c.2.2.2.1 ≠ 0

def decode (u : Vars k) : Data k :=
  (left c u, right c u, write c.2.2 (normAt c.2.2.1 (row e (left c u)))
    (normAt c.2.2.2.1 (row f (right c u))) (homog c.2.2.2.2 u.2.2))

def fiber (D : Data k) := read c.2.2 (normAt c.2.2.2.1 (row f D.2.1)) D.2.2
def encode (D : Data k) : Vars k :=
  (drop c.1 D.1, drop c.2.1 D.2.1, drop c.2.2.2.2 (fiber f c D))

def Fits (D : Data k) := D.1 c.1 ≠ 0 ∧ D.2.1 c.2.1 ≠ 0 ∧
  row e D.1 c.2.2.1 ≠ 0 ∧ row f D.2.1 c.2.2.2.1 ≠ 0 ∧ fiber f c D c.2.2.2.2 ≠ 0

def InSpace (D : Data k) := ∀ l, D.2.2 l ∈ W (row e D.1) (row f D.2.1)

def scale (D : Data k) (a b t : ℂ) : Data k := (a • D.1,b • D.2.1,t • D.2.2)

theorem fiber_scale (D : Data k) (a b t : ℂ) (hb : b ≠ 0) :
    fiber f c (scale D a b t) = t • fiber f c D := by
  simp only [fiber,scale,map_smul,normAt_smul _ _ hb]

theorem encode_scale (D : Data k) {a b t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    encode f c (scale D a b t) = encode f c D := by
  unfold encode
  rw [fiber_scale _ _ _ _ _ _ hb]
  simp only [scale,drop,normAt_smul _ _ ha,normAt_smul _ _ hb,normAt_smul _ _ ht]

theorem fits_scale (D : Data k) {a b t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    Fits e f c (scale D a b t) ↔ Fits e f c D := by
  unfold Fits
  rw [fiber_scale _ _ _ _ _ _ hb]
  simp [scale,ha,hb,ht]

theorem space_scale (D : Data k) {a b t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : InSpace e f D) : InSpace e f (scale D a b t) := by
  intro l
  simp only [scale,map_smul,Pi.smul_apply]
  rw [show W (a • row e D.1) (b • row f D.2.1) = _ from
    W_scale _ _ (Units.mk0 a ha) (Units.mk0 b hb)]
  exact Submodule.smul_mem _ _ (h l)

theorem normW {q r : Row ℂ} {i j : Fin 3} (hq : q i ≠ 0) (hr : r j ≠ 0) :
    W (normAt i q) (normAt j r) = W q r :=
  W_scale q r (Units.mk0 _ (inv_ne_zero hq)) (Units.mk0 _ (inv_ne_zero hr))

theorem norm_one {ι : Type} {v : ι → ℂ} {i : ι} (h : v i ≠ 0) : normAt i v i = 1 :=
  inv_mul_cancel₀ h

variable {u : Vars k}
theorem decode_space (hu : Good e f c u) : InSpace e f (decode e f c u) := by
  intro l
  simp only [decode]
  rw [← normW hu.1 hu.2]
  exact ⟨_,rfl⟩

theorem fiber_decode (hu : Good e f c u) :
    fiber f c (decode e f c u) = homog c.2.2.2.2 u.2.2 :=
  read_write _ (norm_one hu.1) (norm_one hu.2) _

theorem fits_decode (hu : Good e f c u) : Fits e f c (decode e f c u) :=
  ⟨by simp [decode,left],by simp [decode,right],hu.1,hu.2,by rw [fiber_decode e f c hu]; simp⟩

theorem encode_decode (hu : Good e f c u) : encode f c (decode e f c u) = u := by
  unfold encode
  rw [fiber_decode e f c hu]
  simp [decode,left,right]

theorem decode_encode (D : Data k) (h : InSpace e f D) (hc : Fits e f c D) :
    decode e f c (encode f c D) =
    scale D (D.1 c.1)⁻¹ (D.2.1 c.2.1)⁻¹ (fiber f c D c.2.2.2.2)⁻¹ := by
  obtain ⟨ha,hb,hq,hr,ht⟩ := hc
  simp only [decode,left,right,encode,restore _ _ ha,restore _ _ hb,restore _ _ ht]
  unfold scale
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have eq (g : Param k J x) (v : Vec k) (i : I k) (j : Fin 3) (hv : v i ≠ 0) :
      normAt j (row g (normAt i v)) = normAt j (row g v) := by
    rw [show normAt i v = (v i)⁻¹ • v from rfl, map_smul,
      normAt_smul _ _ (inv_ne_zero hv)]
  have er : normAt c.2.2.2.1 (row f (normAt c.2.1 D.2.1)) =
      normAt c.2.2.2.1 (row f D.2.1) := by
    change normAt _ (row f ((D.2.1 c.2.1)⁻¹ • D.2.1)) = _
    rw [map_smul,normAt_smul _ _ (inv_ne_zero hb)]
  rw [eq e _ _ _ ha,er]
  rw [show normAt c.2.2.2.2 (fiber f c D) = read c.2.2 (normAt c.2.2.2.1 (row f D.2.1))
    ((fiber f c D c.2.2.2.2)⁻¹ • D.2.2) by rw [map_smul]; rfl]
  apply write_read _ (norm_one hq) (norm_one hr)
  rw [normW hq hr]
  exact fun l => Submodule.smul_mem _ _ (h l)


theorem good_encode {D : Data k} (hc : Fits e f c D) : Good e f c (encode f c D) := by
  obtain ⟨ha,hb,hq,hr,_⟩ := hc
  simp only [Good,left,right,encode,restore _ _ ha,restore _ _ hb]
  simp [normAt,ha,hb,hq,hr]

variable (z : Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)
abbrev Output (J : Finset (Fin 9)) := Fin (14 + 2 * (2-J.card)) → ℂ

def rows (x y : Tracks ℂ) : Ambient ℂ →ₗ[ℂ] Output J :=
  LinearMap.pi fun i =>
    let a := numbering J h i
    (LinearMap.proj a.2).comp ((project (z a.1) (p a.1)).comp (evaluate (x a.1) (y a.1)))

def residual (u : Vars k) := rows z p h x y (decode e f c u).2.2

theorem rows_zero (a : ProductBase k) (g : E (qrow e (point a)) (rrow f (point a))) :
    rows z p h x y (includeE _ _ g) = 0 ↔ g ∈ solution e f z p (point a) := by
  rw [solution,LinearMap.mem_ker,funext_iff (f := LinearMap.pi _ g)]
  change _ ↔ ∀ i, sectionMap _ _ (x i) (y i) (z i) (p i) g = 0
  refine Iff.trans ?_ (sectionMap_restrict J (e a.1.rep).property (f a.2.rep).property z p g)
  constructor
  · intro H i
    funext j
    obtain ⟨l,hl⟩ := (numbering J h).surjective (i,j)
    have he := congrFun H l
    simp only [rows,LinearMap.pi_apply,hl] at he
    exact he
  · intro H
    funext i
    exact congrFun (H (numbering J h i).1) (numbering J h i).2

def data (w : ZeroSet e f z p) : Data k :=
  (w.1.1.rep,w.1.2.rep,includeE _ _ w.2.rep.val)

theorem data_space (w : ZeroSet e f z p) : InSpace e f (data e f z p w) :=
  fun l => (w.2.rep.val l).property

theorem data_ne (w : ZeroSet e f z p) : (data e f z p w).2.2 ≠ 0 := by
  intro H
  exact w.2.rep_ne_zero (Subtype.ext (includeE_injective _ _ (H.trans (map_zero _).symm)))

theorem cover (w : ZeroSet e f z p) : ∃ c, Fits e f c (data e f z p w) := by
  obtain ⟨a,ha⟩ := (point w.1).hq
  obtain ⟨b,hb⟩ := (point w.1).hr
  obtain ⟨i,j,hi,hj⟩ := pivots e f (point w.1)
  let D := data e f z p w
  have hz : read (i,j,0) (normAt j (row f D.2.1)) D.2.2 ≠ 0 := by
    intro he
    have hw : ∀ l, D.2.2 l ∈ W (normAt i (row e D.1)) (normAt j (row f D.2.1)) := by
      rw [normW (show row e D.1 i ≠ 0 from hi) (show row f D.2.1 j ≠ 0 from hj)]
      exact data_space e f z p w
    have H := write_read (i,j,0) (norm_one (show row e D.1 i ≠ 0 from hi))
      (norm_one (show row f D.2.1 j ≠ 0 from hj)) D.2.2 hw
    rw [he] at H
    exact data_ne e f z p w (H.symm.trans (by unfold write; simp; rfl))
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hz
  exact ⟨(a,b,i,j,l),ha,hb,hi,hj,hl⟩

theorem zero_encode (w : ZeroSet e f z p) (hc : Fits e f c (data e f z p w)) :
    residual e f c z p h (encode f c (data e f z p w)) = 0 := by
  unfold residual
  rw [decode_encode e f c _ (data_space e f z p w) hc]
  simp only [scale,data,map_smul,(rows_zero e f z p h w.1 w.2.rep.val).2 w.2.rep.property,
    smul_zero]

theorem zero_to_point (hu : Good e f c u) (hz : residual e f c z p h u = 0) :
    ∃ w : ZeroSet e f z p, Fits e f c (data e f z p w) ∧ encode f c (data e f z p w) = u := by
  let D := decode e f c u
  have hd := fits_decode e f c hu
  have h1 : D.1 ≠ 0 := fun H => hd.1 (congrFun H c.1)
  have h2 : D.2.1 ≠ 0 := fun H => hd.2.1 (congrFun H c.2.1)
  let A : ProductBase k := (Projectivization.mk ℂ D.1 h1,Projectivization.mk ℂ D.2.1 h2)
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) _ h1
  obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) _ h2
  change (a : ℂ) • D.1 = A.1.rep at ha
  change (b : ℂ) • D.2.1 = A.2.rep at hb
  have hs : ∀ l, D.2.2 l ∈ W (qrow e (point A)) (rrow f (point A)) := by
    change ∀ l, D.2.2 l ∈ W (row e A.1.rep) (row f A.2.rep)
    rw [← ha,← hb,map_smul,map_smul]
    exact fun l => (show W ((a : ℂ) • row e D.1) ((b : ℂ) • row f D.2.1) = W _ _ from
      W_scale _ _ a b).symm ▸ decode_space e f c hu l
  let g : E (qrow e (point A)) (rrow f (point A)) := fun l => ⟨_,hs l⟩
  let v : Space e f z p A := ⟨g,(rows_zero e f z p h A g).1 hz⟩
  have hn : v ≠ 0 := by
    intro H
    have ht : D.2.2 = 0 := (congrArg (fun t : Space e f z p A => includeE _ _ t.val) H).trans
      (map_zero _)
    apply hd.2.2.2.2
    change fiber f c D _ = _
    simp [fiber,ht]
  let w : ZeroSet e f z p := ⟨A,Projectivization.mk ℂ v hn⟩
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) v hn
  have hw : data e f z p w = scale D a b t := by
    refine Prod.ext ha.symm (Prod.ext hb.symm ?_)
    change includeE _ _ (Projectivization.mk ℂ v hn).rep.val = (t : ℂ) • D.2.2
    rw [← ht]
    exact map_smul (includeE _ _) (t : ℂ) v.val
  refine ⟨w,?_⟩
  rw [hw,fits_scale e f c D a.ne_zero b.ne_zero t.ne_zero,
    encode_scale f c D a.ne_zero b.ne_zero t.ne_zero]
  exact ⟨hd,encode_decode e f c hu⟩


section Calculus
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {s : U}
theorem diff_linear {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →ₗ[ℂ] W) {g : U → V} (hg : DifferentiableAt ℂ g s) :
    DifferentiableAt ℂ (fun t => L (g t)) s :=
  L.toContinuousLinearMap.differentiableAt.comp s hg

theorem diff_homog (i : I k) {g : U → Fin k → ℂ} (hg : DifferentiableAt ℂ g s) :
    DifferentiableAt ℂ (fun t => homog i (g t)) s := by
  refine differentiableAt_pi.2 ((Fin.forall_iff_succAbove i).2 ⟨?_,fun j => ?_⟩)
  · simp only [homog_same]; exact differentiableAt_const _
  · simp only [homog_succAbove]; exact differentiableAt_pi.1 hg j

theorem diff_norm (i : I k) {g : U → Vec k} (hg : DifferentiableAt ℂ g s)
    (hi : g s i ≠ 0) : DifferentiableAt ℂ (fun t => normAt i (g t)) s :=
  ((differentiableAt_pi.1 hg i).inv hi).smul hg

theorem diff_drop (i : I k) {g : U → Vec k} (hg : DifferentiableAt ℂ g s)
    (hi : g s i ≠ 0) : DifferentiableAt ℂ (fun t => drop i (g t)) s :=
  differentiableAt_pi.2 fun _j => differentiableAt_pi.1 (diff_norm i hg hi) _

theorem diff_read (P : Pivot) {r : U → Row ℂ} {T : U → Ambient ℂ}
    (hr : DifferentiableAt ℂ r s) (ht : DifferentiableAt ℂ T s) :
    DifferentiableAt ℂ (fun t => read P (r t) (T t)) s := by
  apply diff_linear (flat ℂ).symm.toLinearMap
  refine differentiableAt_pi.2 fun l => ?_
  have H := differentiableAt_pi.1 (differentiableAt_pi.1 ht l)
  exact (differentiableAt_pi.2 fun j => differentiableAt_pi.1 (H j) P.2.1).prodMk
    (differentiableAt_pi.2 fun j =>
      ((differentiableAt_pi.1 (H P.1) P.2.1).mul (differentiableAt_pi.1 hr (P.2.1.succAbove j))).sub
        (differentiableAt_pi.1 (H P.1) (P.2.1.succAbove j)))

theorem diff_write (P : Pivot) {q r : U → Row ℂ} {v : U → Vec 14}
    (hq : DifferentiableAt ℂ q s) (hr : DifferentiableAt ℂ r s)
    (hv : DifferentiableAt ℂ v s) :
    DifferentiableAt ℂ (fun t => write P (q t) (r t) (v t)) s := by
  refine differentiableAt_pi.2 fun l => differentiableAt_pi.2 fun i =>
    differentiableAt_pi.2 fun j => ?_
  have H := diff_linear (liftFive P.2.1)
    (differentiableAt_pi.1 (diff_linear (flat ℂ).toLinearMap hv) l)
  exact ((differentiableAt_pi.1 H.fst i).mul (differentiableAt_pi.1 hr j)).sub
    ((differentiableAt_pi.1 hq i).mul (differentiableAt_pi.1 H.snd j))

end Calculus

theorem diff_left : DifferentiableAt ℂ (left c) u :=
  diff_homog _ (differentiableAt_id.fst)
theorem diff_right : DifferentiableAt ℂ (right c) u :=
  diff_homog _ (differentiableAt_id.snd.fst)

theorem good_open : IsOpen {u | Good e f c u} := by
  apply isOpen_iff_mem_nhds.2
  intro u hu
  exact Filter.inter_mem
    ((differentiableAt_pi.1 (diff_linear (row e) (diff_left c)) _).continuousAt.eventually_ne hu.1)
    ((differentiableAt_pi.1 (diff_linear (row f) (diff_right c)) _).continuousAt.eventually_ne hu.2)

theorem diff_decode (hu : Good e f c u) : DifferentiableAt ℂ (decode e f c) u :=
  (diff_left c).prodMk ((diff_right c).prodMk (diff_write _
    (diff_norm _ (diff_linear (row e) (diff_left c)) hu.1)
    (diff_norm _ (diff_linear (row f) (diff_right c)) hu.2)
    (diff_homog _ differentiableAt_id.snd.snd)))

theorem hasFDerivAt_residual (hu : Good e f c u) :
    HasFDerivAt (residual e f c z p h) (fderiv ℂ (residual e f c z p h) u) u :=
  (diff_linear (rows z p h x y) (diff_decode e f c hu).snd.snd).hasFDerivAt

variable {D : Data k}
theorem diff_fiber (hr : row f D.2.1 c.2.2.2.1 ≠ 0) : DifferentiableAt ℂ (fiber f c) D :=
  diff_read _ (diff_norm _ (diff_linear (row f) differentiableAt_id.snd.fst) hr)
    differentiableAt_id.snd.snd

theorem diff_encode (hc : Fits e f c D) : DifferentiableAt ℂ (encode f c) D :=
  (diff_drop _ differentiableAt_id.fst hc.1).prodMk
    ((diff_drop _ differentiableAt_id.snd.fst hc.2.1).prodMk
      (diff_drop _ (diff_fiber f c hc.2.2.2.1) hc.2.2.2.2))

theorem fits_open : IsOpen {D | Fits e f c D} := by
  apply isOpen_iff_mem_nhds.2
  intro D H
  have hd : DifferentiableAt ℂ id D := differentiableAt_id
  exact Filter.inter_mem ((differentiableAt_pi.1 hd.fst _).continuousAt.eventually_ne H.1)
    (Filter.inter_mem ((differentiableAt_pi.1 hd.snd.fst _).continuousAt.eventually_ne H.2.1)
    (Filter.inter_mem ((differentiableAt_pi.1 (diff_linear (row e) hd.fst) _).continuousAt.eventually_ne H.2.2.1)
    (Filter.inter_mem ((differentiableAt_pi.1 (diff_linear (row f) hd.snd.fst) _).continuousAt.eventually_ne H.2.2.2.1)
      ((differentiableAt_pi.1 (diff_fiber f c H.2.2.2.1) _).continuousAt.eventually_ne H.2.2.2.2))))


variable (b : Chart k)

def changeFrame : Vars k → Vars k := encode f b ∘ decode e f c

theorem change_encode (hs : InSpace e f D) (hc : Fits e f c D) :
    changeFrame e f c b (encode f c D) = encode f b D := by
  rw [changeFrame,Function.comp_apply,decode_encode e f c D hs hc]
  exact encode_scale f b D (inv_ne_zero hc.1) (inv_ne_zero hc.2.1) (inv_ne_zero hc.2.2.2.2)

theorem overlap (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    Fits e f b (decode e f c (encode f c D)) := by
  rw [decode_encode e f c D hs hc]
  exact (fits_scale e f b D (inv_ne_zero hc.1) (inv_ne_zero hc.2.1)
    (inv_ne_zero hc.2.2.2.2)).2 hb

theorem diff_change (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    DifferentiableAt ℂ (changeFrame e f c b) (encode f c D) :=
  (diff_encode e f b (overlap e f c b hs hc hb)).comp _
    (diff_decode e f c (good_encode e f c hc))

theorem near_overlap (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    ∀ᶠ v in 𝓝 (encode f c D), Good e f c v ∧ Fits e f b (decode e f c v) := by
  have hg := good_encode e f c hc
  exact Filter.inter_mem ((good_open e f c).mem_nhds hg)
    ((diff_decode e f c hg).continuousAt ((fits_open e f b).mem_nhds (overlap e f c b hs hc hb)))

theorem local_inverse (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    changeFrame e f b c ∘ changeFrame e f c b =ᶠ[𝓝 (encode f c D)] id := by
  filter_upwards [near_overlap e f c b hs hc hb] with v hv
  exact (change_encode e f b c (decode_space e f c hv.1) hv.2).trans
    (encode_decode e f c hv.1)

theorem change_bijective (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    Function.Bijective (fderiv ℂ (changeFrame e f c b) (encode f c D)) := by
  have hg := diff_change e f b c hs hb hc
  rw [← change_encode e f c b hs hc] at hg
  have H := (local_inverse e f c b hs hc hb).fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hg (diff_change e f c b hs hc hb),fderiv_id] at H
  have hi : Function.Injective (fderiv ℂ (changeFrame e f c b) (encode f c D)) :=
    Function.LeftInverse.injective (g := fderiv ℂ (changeFrame e f b c)
      (changeFrame e f c b (encode f c D))) fun v => DFunLike.congr_fun H v
  exact ⟨hi,LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℂ (changeFrame e f c b) (encode f c D)).toLinearMap from hi)⟩

def factor (v : Vars k) := (fiber f b (decode e f c v) b.2.2.2.2)⁻¹

theorem residual_change (hs : InSpace e f D) (hc : Fits e f c D) (hb : Fits e f b D) :
    residual e f b z p h ∘ changeFrame e f c b =ᶠ[𝓝 (encode f c D)]
      fun v => factor e f c b v • residual e f c z p h v := by
  filter_upwards [near_overlap e f c b hs hc hb] with v hv
  simp only [Function.comp_apply,changeFrame,residual,decode_encode e f b _
    (decode_space e f c hv.1) hv.2,scale,map_smul,factor]

section Invariance
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {s : U} {g : U → V}

theorem bijective_rows {A : U → V →L[ℂ] V} (hA : DifferentiableAt ℂ A s)
    (ha : Function.Bijective (A s)) (hg : DifferentiableAt ℂ g s) (hz : g s = 0) :
    Function.Bijective (fderiv ℂ (fun v => A v (g v)) s) ↔
    Function.Bijective (fderiv ℂ g s) := by
  rw [fderiv_clm_apply hA hg,hz,map_zero,add_zero]
  constructor
  · intro H
    exact ⟨fun _ _ he => H.1 (congrArg (A s) he),fun y => by
      obtain ⟨v,hv⟩ := H.2 (A s y)
      exact ⟨v,ha.1 hv⟩⟩
  · exact fun H => ha.comp H

theorem bijective_unit {a : U → ℂ} (ha : DifferentiableAt ℂ a s) (hn : a s ≠ 0)
    (hg : DifferentiableAt ℂ g s) (hz : g s = 0) :
    Function.Bijective (fderiv ℂ (fun v => a v • g v) s) ↔
    Function.Bijective (fderiv ℂ g s) := by
  apply bijective_rows (A := fun v => a v • ContinuousLinearMap.id ℂ V)
    (ha.smul (differentiableAt_const _)) _ hg hz
  exact (LinearEquiv.smulOfUnit (M := V) (Units.mk0 _ hn)).bijective

end Invariance

def SimpleAt (w : ZeroSet e f z p) : Prop :=
  ∀ a : Chart k, Fits e f a (data e f z p w) →
    Function.Bijective (fderiv ℂ (residual e f a z p h) (encode f a (data e f z p w)))

theorem simple_iff (w : ZeroSet e f z p) (hc : Fits e f c (data e f z p w)) :
    SimpleAt e f z p h w ↔
    Function.Bijective (fderiv ℂ (residual e f c z p h) (encode f c (data e f z p w))) := by
  refine ⟨fun H => H c hc,fun H b hb => ?_⟩
  have hs := data_space e f z p w
  have ho := overlap e f c b hs hc hb
  have hf : DifferentiableAt ℂ (factor e f c b) (encode f c (data e f z p w)) :=
    ((differentiableAt_pi.1 (diff_fiber f b ho.2.2.2.1) b.2.2.2.2).comp _
      (diff_decode e f c (good_encode e f c hc))).inv ho.2.2.2.2
  have H' := (bijective_unit hf (inv_ne_zero ho.2.2.2.2)
    (hasFDerivAt_residual e f c z p h (good_encode e f c hc)).differentiableAt
    (zero_encode e f c z p h w hc)).2 H
  have hg := (hasFDerivAt_residual e f b z p h (good_encode e f b hb)).differentiableAt
  rw [← change_encode e f c b hs hc] at hg
  rw [← (residual_change e f c z p h b hs hc hb).fderiv_eq,
    fderiv_comp _ hg (diff_change e f c b hs hc hb),change_encode e f c b hs hc] at H'
  have hi := (change_bijective e f c b hs hc hb).2
  constructor
  · intro v v' he
    obtain ⟨u,rfl⟩ := hi v
    obtain ⟨u',rfl⟩ := hi v'
    exact congrArg _ (H'.1 he)
  · intro t
    obtain ⟨v,hv⟩ := H'.2 t
    exact ⟨_,hv⟩

/-- The two inputs shared by the geometric and local algebra arguments. -/
def FiniteSimple : Prop := Finite (ZeroSet e f z p) ∧ ∀ w, SimpleAt e f z p h w

private theorem proj_eq {V : Type} [AddCommGroup V] [Module ℂ V] {P Q : ℙ ℂ V}
    {a b : ℂ} (ha : a ≠ 0) (he : a • P.rep = b • Q.rep) : P = Q := by
  refine P.mk_rep.symm.trans (Eq.trans ?_ Q.mk_rep)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨a⁻¹ * b,by rw [mul_smul,← he,inv_smul_smul₀ ha]⟩

theorem encode_injective {w v : ZeroSet e f z p}
    (hw : Fits e f c (data e f z p w)) (hv : Fits e f c (data e f z p v))
    (he : encode f c (data e f z p w) = encode f c (data e f z p v)) : w = v := by
  have H := congrArg (decode e f c) he
  rw [decode_encode e f c _ (data_space e f z p w) hw,
    decode_encode e f c _ (data_space e f z p v) hv] at H
  have hab : w.1 = v.1 := Prod.ext
    (proj_eq (inv_ne_zero hw.1) (congrArg Prod.fst H))
    (proj_eq (inv_ne_zero hw.2.1) (congrArg (fun t => t.2.1) H))
  obtain ⟨a,P⟩ := w
  obtain ⟨b,Q⟩ := v
  change a = b at hab
  subst b
  have ht := congrArg (fun t => t.2.2) H
  have hPQ : P = Q := by
    refine proj_eq (b := (fiber f c (data e f z p ⟨a,Q⟩) c.2.2.2.2)⁻¹)
      (inv_ne_zero hw.2.2.2.2) (Subtype.ext (includeE_injective _ _ ?_))
    simp only [Submodule.coe_smul_of_tower,map_smul]
    exact ht
  subst Q
  rfl

def localEquiv :
    {w : ZeroSet e f z p // Fits e f c (data e f z p w)} ≃
    {v : Vars k // Good e f c v ∧ residual e f c z p h v = 0} := by
  refine Equiv.ofBijective (fun w => ⟨encode f c (data e f z p w.val),
    good_encode e f c w.property,zero_encode e f c z p h w.val w.property⟩) ⟨?_,?_⟩
  · exact fun w v he => Subtype.ext (encode_injective e f c z p w.property v.property
      (congrArg Subtype.val he))
  · intro v
    obtain ⟨w,hw,he⟩ := zero_to_point e f c z p h v.property.1 v.property.2
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩

end Unlabeled.ResidualChart
