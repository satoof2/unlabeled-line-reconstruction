module

public import Unlabeled.Two
public import Unlabeled.RelativeFiber
public import Unlabeled.RelativeBound

/-! Partial observations, the free projective orbit and the two projections of (13). -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

namespace Unlabeled.PartialCost
open Zariski

variable {K : Type*} [Field K]

theorem generic_upper [Infinite K] {τ : Type*} [Finite τ] {V : Set (τ → K)}
    {I : Type*} [Finite I] {σ : I → Type*} [∀ i, Finite (σ i)]
    {S : ∀ i, Set (σ i → K)} {num den : ∀ i, τ → MvPolynomial (σ i) K}
    {N : ℕ} (hv : IsIrred V) (hn : ∀ i, zdim (S i) ≤ N)
    (hd : ∀ i x, x ∈ S i → ∀ j, eval x (den i j) ≠ 0) :
    GenericIn {y | ∀ i, y ∈ ratMap (num i) (den i) '' S i →
      zdim {x ∈ S i | ratMap (num i) (den i) x = y} + zdim V ≤ N} V := by
  simp only [Set.ofPred_forall]
  apply GenericIn.iInter hv
  intro i
  obtain ⟨B,_,hB,_,h⟩ := genericIn_upper_over_target (num := num i) (hd i) hv
  apply h.mono
  rintro y ⟨hy,_⟩ he
  obtain ⟨T,ht,_,_,hb⟩ := hy.2.2 he
  have sub : T ⊆ S i := by
    rw [(hB T ht).2]
    exact fun _ h => h.1.1
  exact hb.trans ((zdim_mono sub).trans (hn i))

section Projections
variable [IsAlgClosed K] {σ τ υ : Type*} [Finite σ] [Finite τ] [Finite υ]
    {S : Set (σ → K)} {a b : τ → MvPolynomial σ K} {c d : υ → MvPolynomial σ K}
    {n s r R q : ℕ}

theorem two_projections (hc : IsPolyConstructible S) (hne : S.Nonempty)
    (hb : ∀ x ∈ S, ∀ i, eval x (b i) ≠ 0) (hd : ∀ x ∈ S, ∀ i, eval x (d i) ≠ 0)
    (hf : zdim (ratMap a b '' S) + R ≤ 4*n + 11*s)
    (hi : ∀ y ∈ ratMap a b '' S, zdim {x ∈ S | ratMap a b x = y} ≤ 10*r)
    (ho : ∀ z ∈ ratMap c d '' S, 15 ≤ zdim {x ∈ S | ratMap c d x = z}) :
    zdim (ratMap c d '' S) + 15 + R ≤ 4*n + 11*s + 10*r ∧
    (4*n + 11*s < R + r + 15 → zdim (ratMap c d '' S) < 11*r) := by
  have := zdim_image_add_le_image_add hc hne hb hd hi ho
  constructor <;> omega

theorem fixed_coordinates (hc : IsPolyConstructible S)
    (hb : ∀ x ∈ S, ∀ i, eval x (b i) ≠ 0) (hd : ∀ x ∈ S, ∀ i, eval x (d i) ≠ 0)
    (hf : zdim (ratMap a b '' S) ≤ q)
    (hi : ∀ y ∈ ratMap a b '' S, zdim {x ∈ S | ratMap a b x = y} ≤ 10*r) :
    zdim (ratMap c d '' S) ≤ q + 10*r ∧ (q < r → zdim (ratMap c d '' S) < 11*r) := by
  have h := zdim_le_image_add_of_fiber_le hc hb hi
  have h' := zdim_image_le (num := c) hd
  constructor <;> omega

end Projections

section Orbit
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev idx : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

private def mat {R : Type*} [CommRing R] (t : Fin 15 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => homog (0 : Fin 16) t (idx (i,j))

private theorem mat_entry (t : Fin 15 → K) (k : Fin 16) :
    mat t (idx.symm k).1 (idx.symm k).2 = homog (0 : Fin 16) t k := by
  simp [mat]

private def origin (K : Type*) [Field K] (i : Fin 15) : K :=
  let p := idx.symm ((0 : Fin 16).succAbove i)
  (1 : Matrix (Fin 4) (Fin 4) K) p.1 p.2

private theorem mat_origin : mat (origin K) = 1 := by
  ext i j
  suffices h : ∀ k : Fin 16, mat (origin K) (idx.symm k).1 (idx.symm k).2 =
      (1 : Matrix (Fin 4) (Fin 4) K) (idx.symm k).1 (idx.symm k).2 by
    have e := h (idx (i,j))
    rw [Equiv.symm_apply_apply] at e
    exact e
  refine (Fin.forall_iff_succAbove 0).2 ⟨?_,fun k => ?_⟩
  · rw [mat_entry,homog_same]
    exact (Matrix.one_apply_eq (0 : Fin 4)).symm
  · rw [mat_entry,homog_succAbove]; rfl

private def action (t : Fin 15 → K) (h : (mat t).det ≠ 0) : PGL(4,K) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (mat t) h)

private theorem action_inj {x y : Fin 15 → K} {hx hy}
    (h : action x hx = action y hy) : x = y := by
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have e := congrArg Units.val hu
  rw [Units.val_mul,Matrix.GeneralLinearGroup.coe_scalar] at e
  change mat x * Matrix.scalar (Fin 4) (u : K) = mat y at e
  have he (k : Fin 16) : homog 0 x k * (u : K) = homog 0 y k := by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M (idx.symm k).1 (idx.symm k).2) e
    simpa [mat_entry] using this
  have hu1 : (u : K) = 1 := by simpa using he 0
  funext i
  simpa only [homog_succAbove,hu1,mul_one] using he ((0 : Fin 16).succAbove i)

private abbrev Pol (K : Type*) [Field K] := MvPolynomial (Fin 15) K
private abbrev Sq (K : Type*) := Matrix (Fin 4) (Fin 4) K
private abbrev Rect (K : Type*) := Matrix (Fin 3) (Fin 4) K

private theorem eval_mat (t : Fin 15 → K) :
    (eval t).mapMatrix (mat X) = mat t := by
  ext i j
  exact congrFun ((map_homog (eval t) (0 : Fin 16) X).trans (by rw [eval_comp_X])) (idx (i,j))

private def moved (v : Fin 4 → K) : Fin 4 → Pol K := mat X *ᵥ (C ∘ v)
private def movedCam (M : Rect K) : Rect (Pol K) :=
  M.map C * (mat X).adjugate

private theorem eval_moved (t : Fin 15 → K) (v : Fin 4 → K) :
    eval t ∘ moved v = mat t *ᵥ v := by
  funext i
  rw [Function.comp_apply, moved, RingHom.map_mulVec]
  have h : (mat X).map (eval t) = mat t := eval_mat t
  rw [h,show eval t ∘ (C ∘ v) = v by funext k; simp]

private theorem eval_cam (t : Fin 15 → K) (M : Rect K) :
    (movedCam M).map (eval t) = M * (mat t).adjugate := by
  have ha : (mat X).adjugate.map (eval t) = (mat t).adjugate :=
    ((eval t).map_adjugate (mat X)).trans (by rw [eval_mat])
  ext i j
  simp [movedCam,Matrix.mul_apply,← ha]

private def vec {R : Type*} (M : Rect R) (k : Fin 12) :=
  let p := (finProdFinEquiv (m := 3) (n := 4)).symm k
  M p.1 p.2

private theorem cam_action (g : GL (Fin 4) K) (M : Rect K) (hM : M.rank = 3)
    (r : Fin 12) (hr : vec (M * g.val.adjugate) r ≠ 0) :
    projChart (matEquiv K) r (fun k =>
      vec (M * g.val.adjugate) (r.succAbove k) / vec (M * g.val.adjugate) r) =
      (g • Camera.mk' M hM).point := by
  have hu : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have h : g.val.adjugate = g.val.det • (g⁻¹).val := by
    calc
      _ = (g⁻¹).val * (g.val * g.val.adjugate) := by rw [← Matrix.mul_assoc]; simp
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hn : matEquiv K (vec (M * g.val.adjugate)) ≠ 0 := by
    intro e
    apply hr
    exact congrFun ((matEquiv K).map_eq_zero_iff.mp e) r
  rw [projChart_div (matEquiv K) hn hr, Camera.smul_mk']
  apply (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr
  refine ⟨Units.mk0 _ hu,?_⟩
  change g.val.det • (M * (g⁻¹).val) = matEquiv K ((matEquiv K).symm (M * g.val.adjugate))
  rw [LinearEquiv.apply_symm_apply,h,Matrix.mul_smul]

variable (p : SourcePivot n ι) (x : SourceVar n ι → K)

private def u (i : Fin n) := lineU (p.1 i) fun k => x (.inl (i,k))
private def v (i : Fin n) := lineV (p.1 i) fun k => x (.inl (i,k))

private def num : SourceVar n ι → Pol K
  | .inl (i,k) => lineNum (moved (u p x i)) (moved (v p x i)) (p.1 i) k
  | .inr (j,k) => vec (movedCam (chartMat p x j)) ((p.2 j).succAbove k)

private def den : SourceVar n ι → Pol K
  | .inl (i,_) => minor (moved (u p x i)) (moved (v p x i)) (p.1 i 0) (p.1 i 1)
  | .inr (j,_) => vec (movedCam (chartMat p x j)) (p.2 j)

private theorem eval_vec (t : Fin 15 → K) (M : Rect K) (k : Fin 12) :
    eval t (vec (movedCam M) k) = vec (M * (mat t).adjugate) k := by
  rw [← eval_cam]; rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem den_origin (a) : eval (origin K) (den p x a) ≠ 0 := by
  rcases a with ⟨i,k⟩|⟨j,k⟩
  · rw [den,map_minor,eval_moved,eval_moved,mat_origin,Matrix.one_mulVec,Matrix.one_mulVec]
    exact (mem_range_lineChart_iff (lineChart_isBasis _ _) _).mp ⟨_,rfl⟩
  · rw [den,eval_vec,mat_origin,Matrix.adjugate_one,Matrix.mul_one]
    change (matEquiv K).symm (matEquiv K (homog (p.2 j) (fun a => x (.inr (j,a))))) (p.2 j) ≠ 0
    rw [LinearEquiv.symm_apply_apply,homog_same]
    exact one_ne_zero

private theorem chart_action (s : Scene K n ι)
    (hs : s.toSource = (sourceAtlas K n ι).chart p x)
    (t : Fin 15 → K) (ht : (mat t).det ≠ 0)
    (hd : ∀ a, eval t (den p x a) ≠ 0) :
    (sourceAtlas K n ι).chart p (ratMap (num p x) (den p x) t) =
      (action t ht • s).toSource := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (mat t) ht
  apply Prod.ext
  · funext i
    have hb : (s.world i).IsBasis (u p x i) (v p x i) := by
      have h := congrFun (congrArg Prod.fst hs) i
      change s.world i = _ at h
      rw [h]
      exact lineChart_isBasis _ _
    have hn := hd (.inl (i,(0,0)))
    rw [den,map_minor,eval_moved,eval_moved] at hn
    change lineChart (p.1 i) (fun k => ratMap (num p x) (den p x) t (.inl (i,k))) =
      g • s.world i
    simp only [ratMap,num,den,map_lineNum,map_minor,eval_moved]
    exact lineChart_lineNum (hb.smul g) _ hn
  · funext j
    have hj : (s.camera j).point = Projectivization.mk K (chartMat p x j)
        (chartMat_ne_zero p x j) := congrFun (congrArg Prod.snd hs) j
    have hr : (chartMat p x j).rank = 3 := by
      have e := (s.camera j).rank_eq
      rwa [hj] at e
    have hc : s.camera j = Camera.mk' (chartMat p x j) hr := Camera.ext hj
    have hn := hd (.inr (j,0))
    rw [den,eval_vec] at hn
    change projChart (matEquiv K) (p.2 j)
      (fun k => ratMap (num p x) (den p x) t (.inr (j,k))) = (g • s.camera j).point
    rw [hc]
    simp only [ratMap,num,den,eval_vec]
    exact cam_action g _ hr _ hn

/-- The locus of changes of coordinates which stay in the given source chart.
The identity belongs to it, independently of the chosen lift. -/
private def domain : Set (Fin 15 → K) :=
  {t | eval t (mat (X : Fin 15 → Pol K)).det ≠ 0} ∩
    ⋂ a, {t | eval t (den p x a) ≠ 0}

omit [DecidableEq ι] in
private theorem domain_constructible : IsPolyConstructible (domain p x) :=
  (IsPolyConstructible.setOf_ne_zero _).inter
    (IsPolyConstructible.iInter fun _ => IsPolyConstructible.setOf_ne_zero _)

omit [DecidableEq ι] in
private theorem domain_dim [Infinite K] : zdim (domain p x) = 15 := by
  let := zariski K (Fin 15)
  have ho : IsOpen (domain p x) := (isOpen_ne_zero _).inter
    (isOpen_iInter_of_finite fun _ => isOpen_ne_zero _)
  have he : origin K ∈ domain p x := by
    refine ⟨?_,Set.mem_iInter.mpr (den_origin p x)⟩
    change eval (origin K) (mat X).det ≠ 0
    rw [RingHom.map_det,eval_mat,mat_origin,Matrix.det_one]
    exact one_ne_zero
  have hg : GenericIn (domain p x) Set.univ :=
    genericOn_zariski_iff.mp (GenericOn.of_isOpen ho ⟨_,trivial,he⟩)
  have hd := hg.zdim_inter isIrred_univ
  simpa [zdim_univ,Nat.card_eq_fintype_card] using hd

omit [Fintype ι] [DecidableEq ι] in
private theorem domain_det {t : Fin 15 → K} (ht : t ∈ domain p x) : (mat t).det ≠ 0 := by
  have e : eval t (mat X).det ≠ 0 := ht.1
  rwa [RingHom.map_det,eval_mat] at e

/-- In *every* chart through the given point, an open part of the orbit
already has dimension at least 15. -/
theorem orbit_lower [IsAlgClosed K] (s : Scene K n ι)
    (hs : s.toSource = (sourceAtlas K n ι).chart p x)
    {j k : ι} (hd : (s.camera j).center ≠ (s.camera k).center)
    {F : Set (SourceVar n ι → K)}
    (hF : ∀ g : PGL(4,K), ∀ y, (sourceAtlas K n ι).chart p y = (g • s).toSource → y ∈ F) :
    15 ≤ zdim F := by
  let f := ratMap (num p x) (den p x)
  have he (t) (ht : t ∈ domain p x) :
      (sourceAtlas K n ι).chart p (f t) = (action t (domain_det p x ht) • s).toSource :=
    chart_action p x s hs t _ (Set.mem_iInter.mp ht.2)
  have hinj : Set.InjOn f (domain p x) := by
    intro t ht u hu e
    have eq := Scene.toSource_injective
      ((he t ht).symm.trans ((congrArg ((sourceAtlas K n ι).chart p) e).trans (he u hu)))
    apply action_inj (hx := domain_det p x ht) (hy := domain_det p x hu)
    exact smul_camera_pair_injective hd (congrArg (fun a : Scene K n ι => a.camera j) eq)
      (congrArg (fun a : Scene K n ι => a.camera k) eq)
  have hf : ∀ z ∈ f '' domain p x, zdim {t ∈ domain p x | f t = z} ≤ 0 := by
    intro z _
    have h : Set.Subsingleton {t ∈ domain p x | f t = z} :=
      fun _ ha _ hb => hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
    exact (zdim_of_finite h.finite).le
  have hle := zdim_le_image_add_of_fiber_le (num := num p x) (den := den p x)
    (domain_constructible p x) (fun _ h => Set.mem_iInter.mp h.2) hf
  rw [domain_dim,Nat.add_zero] at hle
  exact hle.trans (zdim_mono (Set.image_subset_iff.mpr fun t ht => hF _ _ (he t ht)))

end Orbit

section Incidence

variable {n : ℕ} {ι J τ : Type*} [Fintype ι] [DecidableEq ι] [Finite τ]

/-- A correspondence from competitor labels to true lines is not induced
by a single spatial projectivity. -/
def Unaligned {α : Type*} (w : World K n) (label : α → Fin n) (target : α → Line K) :=
  ¬ ∃ g : PGL(4,K), ∀ a, g • w (label a) = target a

omit [Fintype ι] [DecidableEq ι] [Finite τ] in
theorem Unaligned.smul {α : Type*} {w : World K n} {label : α → Fin n}
    {target : α → Line K} (h : Unaligned w label target) (g : PGL(4,K)) :
    Unaligned (g • w) label target := by
  rintro ⟨u,hu⟩
  exact h ⟨u*g,fun a => by rw [mul_smul]; exact hu a⟩

/-- The third argument of test is the ordered data of the extra witness
cameras. The coordinates z of the *true* cameras are kept fixed. -/
def Feasible (P : World K n → Prop)
    (test : (τ → K) → OrderedData K n ι → OrderedData K n J → Prop)
    (s : Scene K n ι) (z : τ → K) : Prop :=
  P s.world ∧ ∃ (d : J → Camera K) (h : ∀ j, Valid (d j) s.world),
    test z s.ordered (fun j => (h j).ordered)

variable {P : World K n → Prop}
    {test : (τ → K) → OrderedData K n ι → OrderedData K n J → Prop}

omit [Fintype ι] [DecidableEq ι] [Finite τ] in
theorem Feasible.smul {s : Scene K n ι} {z : τ → K}
    (h : Feasible P test s z) (hp : ∀ w, P w → ∀ g : PGL(4,K), P (g • w))
    (g : PGL(4,K)) : Feasible P test (g • s) z := by
  obtain ⟨hw,d,hv,ht⟩ := h
  refine ⟨hp _ hw g,fun j => g • d j,fun j => (hv j).smul g,?_⟩
  change test z (g • s).ordered (fun j => ((hv j).smul g).ordered)
  rw [Scene.ordered_smul, show (fun j => ((hv j).smul g).ordered) =
      (fun j => (hv j).ordered) from funext fun j => (hv j).ordered_smul g]
  exact ht

def incidence (p : SourcePivot n ι) (P : World K n → Prop)
    (test : (τ → K) → OrderedData K n ι → OrderedData K n J → Prop) :
    Set (SourceVar n ι ⊕ τ → K) :=
  {x | ∃ s : Scene K n ι,
    s.toSource = (sourceAtlas K n ι).chart p (x ∘ Sum.inl) ∧
      Feasible P test s (x ∘ Sum.inr)}

variable {p : SourcePivot n ι}

theorem incidence_orbit [IsAlgClosed K]
    (hp : ∀ w, P w → ∀ g : PGL(4,K), P (g • w))
    (hd : ∀ (s : Scene K n ι) z, Feasible P test s z →
      ∃ j k, (s.camera j).center ≠ (s.camera k).center)
    (z : τ → K) (hz : z ∈ (fun x => x ∘ Sum.inr) '' incidence p P test) :
    15 ≤ zdim {x ∈ incidence p P test | x ∘ Sum.inr = z} := by
  obtain ⟨x,⟨s,hs,hf⟩,rfl⟩ := hz
  obtain ⟨j,k,hjk⟩ := hd s _ hf
  let F := {y ∈ incidence p P test | y ∘ Sum.inr = x ∘ Sum.inr}
  let proj := fun y : SourceVar n ι ⊕ τ → K => y ∘ Sum.inl
  have hproj : zdim (proj '' F) ≤ zdim F := by
    have he : proj = polyMap (fun i => X (Sum.inl i)) := by
      funext y i
      simp [proj,polyMap]
    rw [he]
    exact zdim_image_polyMap_le _ _
  apply le_trans _ hproj
  apply orbit_lower p _ s hs hjk
  intro g y hy
  exact ⟨Sum.elim y (x ∘ Sum.inr),⟨⟨g • s,hy.symm,hf.smul hp g⟩,rfl⟩,rfl⟩

/-- Formula (13) in a source chart, with no hypothesis on the dimension
of the second fibers. The first projection may be bounded by inclusion in
the corresponding partial observation fiber. -/
theorem incidence_cost [IsAlgClosed K] {s r R : ℕ}
    (hp : ∀ w, P w → ∀ g : PGL(4,K), P (g • w))
    (hd : ∀ (u : Scene K n ι) z, Feasible P test u z →
      ∃ j k, (u.camera j).center ≠ (u.camera k).center)
    (hc : IsPolyConstructible (incidence p P test))
    (hne : (incidence p P test).Nonempty)
    {F : Set (SourceVar n ι → K)} (hF : zdim F + R ≤ 4*n + 11*s)
    (hsub : (fun x => x ∘ Sum.inl) '' incidence p P test ⊆ F)
    (hi : ∀ y ∈ F, zdim {x ∈ incidence p P test | x ∘ Sum.inl = y} ≤ 10*r) :
    let D := zdim ((fun x => x ∘ Sum.inr) '' incidence p P test)
    D + 15 + R ≤ 4*n + 11*s + 10*r ∧ (4*n + 11*s < R + r + 15 → D < 11*r) := by
  let a : SourceVar n ι → MvPolynomial (SourceVar n ι ⊕ τ) K := fun i => X (.inl i)
  let c : τ → MvPolynomial (SourceVar n ι ⊕ τ) K := fun i => X (.inr i)
  have el : ratMap a (fun _ => 1) = (fun x => x ∘ Sum.inl) := by
    funext x i
    simp [ratMap,a]
  have er : ratMap c (fun _ => 1) = (fun x => x ∘ Sum.inr) := by
    funext x i
    simp [ratMap,c]
  have h := two_projections (n := n) (s := s) (r := r) (R := R)
    (a := a) (c := c) (b := fun _ => 1) (d := fun _ => 1) hc hne (by simp) (by simp)
  rw [el,er] at h
  exact h ((Nat.add_le_add_right (zdim_mono hsub) R).trans hF)
    (fun y hy => hi y (hsub hy)) (incidence_orbit hp hd)

end Incidence

/-- For a fixed lift the first fiber costs only the varying camera coordinates. -/
theorem fixed_lift_fiber {σ τ : Type*} [Finite σ] [Finite τ]
    {S : Set (σ ⊕ τ → K)} (y : σ → K) {T : Set (τ → K)}
    (h : ∀ x ∈ S, x ∘ Sum.inl = y → x ∘ Sum.inr ∈ T) :
    zdim {x ∈ S | x ∘ Sum.inl = y} ≤ zdim T := by
  let f : σ ⊕ τ → MvPolynomial τ K := Sum.elim (fun i => C (y i)) X
  refine (zdim_mono ?_).trans (zdim_image_polyMap_le f T)
  rintro x ⟨hx,he⟩
  refine ⟨_,h x hx he,?_⟩
  funext k
  cases k with
  | inl i =>
    simp only [polyMap,f,Sum.elim_inl,eval_C]
    exact (congrFun he i).symm
  | inr j => simp [polyMap,f]

/-- Combine all source charts in one true-camera chart. Empty charts need
no additive bound, even if the cost offset exceeds the ambient dimension. -/
theorem finite_cost {I τ : Type*} [Finite I] [Finite τ]
    {T : I → Set (τ → K)} {b N : ℕ}
    (hn : (⋃ i, T i).Nonempty)
    (h : ∀ i, (T i).Nonempty → zdim (T i) + b ≤ N) :
    zdim (⋃ i, T i) + b ≤ N := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have hb := h i ⟨x,hi⟩
  have hh : zdim (⋃ i, T i) ≤ N - b := by
    apply zdim_le_of_subset_iUnion (T := T) Set.Subset.rfl
    intro j
    rcases (T j).eq_empty_or_nonempty with e|ne
    · rw [e,zdim_empty]; exact Nat.zero_le _
    · have := h j ne
      omega
  omega

end Unlabeled.PartialCost
