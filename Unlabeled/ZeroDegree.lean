module

public import Unlabeled.ZeroCoordinates
public import Unlabeled.ResidualChart
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local exactness of the augmented residual sequence (Proposition 11)

The comparison uses the grading in the fifteen quotient variables only.
At a matching point the two base scales remain in the localized target.
First derivatives are evaluated in the dual numbers to transport the
fixed-input simplicity condition through the local row and column operations.

The entry points are `finiteSimple_exactOn` and `finiteSimple_large`.
-/

@[expose] public noncomputable section
namespace Unlabeled.ZeroDegree
open Matrix IsLocalRing ZeroCoordinates KoszulNormal KoszulHead KoszulQuotient
  KoszulDegree KoszulSlice MvPolynomial
open scoped Matrix
open scoped Classical

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] {m n k v d : ℕ}

/-- The surviving coordinate is a unit over the two-scale ring itself. -/
theorem schur_zero [IsLocalRing B] (L : Block A 14 m 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0) :
    (schur L).map π = 0 := by
  have h := (kernel_change L π hu x hx).2
  have u := (last_unit L π hu x hx hn).1
  ext i j
  rw [Fin.eq_zero j]
  apply u.mul_left_inj.mp
  have e := congrFun h i
  simpa only [mulVec,dotProduct,Fin.sum_univ_one,Function.comp_apply,Matrix.zero_apply,
    Pi.zero_apply,zero_mul] using e

theorem factor_row (F : RowOver A m) (π : A →+* B) (hr : Regular F π)
    (g : Fin m → A) (hg : ∀ i, π (g i) = 0) :
    ∃ H : Matrix (Fin m) (Fin m) A, g = H *ᵥ (fun j => F (unit A j)) := by
  have h (i) : g i ∈ Ideal.span (Set.range fun j => F (unit A j)) := by
    rw [← (quotient_spec F π hr).2]
    exact hg i
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (h i)
  exact ⟨Matrix.of c,funext fun i => (hc i).symm⟩

theorem schur_factor [IsLocalRing B] (L : Block A 14 m 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0)
    (F : RowOver A m) (hr : Regular F π) :
    ∃ H : Matrix (Fin m) (Fin m) A,
      (fun i => schur L i 0) = H *ᵥ (fun j => F (unit A j)) :=
  factor_row F π hr _ fun i => congrFun (congrFun (schur_zero L π hu x hx hn) i) 0

/-- Differentiate the factorization at a zero. No choice of coefficients
in the ideal membership proof affects invertibility. -/
theorem unit_of_differential {T : Type} (ρ : A →+* K)
    (reflects : ∀ a, ρ a ≠ 0 → IsUnit a)
    (D : T → A →+ K)
    (prod : ∀ t a b, D t (a*b) = ρ a * D t b + D t a * ρ b)
    (H : Matrix (Fin m) (Fin m) A) (x g : Fin m → A)
    (hz : ∀ i, ρ (x i) = 0) (he : g = H *ᵥ x)
    (hs : Function.Surjective (fun t i => D t (g i))) : IsUnit H.det := by
  have surj : Function.Surjective (H.map ρ).mulVec := by
    intro y
    obtain ⟨t,rfl⟩ := hs y
    refine ⟨fun j => D t (x j),?_⟩
    funext i
    simp [he,mulVec,dotProduct,map_sum,prod,hz]
  apply reflects
  rw [ρ.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp surj)).ne_zero

variable {Y Z : Type} [Zero Y] [Zero Z]

theorem transport {F G : Row A v n} (hf : LinearRow F) (hg : LinearRow G)
    (e : ∀ t, fixedTerm A v n d t ≃ₗ[A] fixedTerm A v n d t)
    (chain : ∀ t z, e t (fixedBoundary F hf d t z) = fixedBoundary G hg d t (e (t+1) z))
    {ε : Ext A v n → Y} {δ : Ext A v n → Z} (b : Y ≃ Z) (bz : b 0 = 0)
    (comm : ∀ z : fixedTerm A v n d 0, b (ε z.val) = δ (e 0 z).val)
    (hex : FixedExact G d δ) : FixedExact F d ε := by
  constructor
  · intro y
    obtain ⟨w,hw,he⟩ := hex.onto (b y)
    obtain ⟨z,hz⟩ := (e 0).surjective ⟨w,term_fixed.mp hw⟩
    exact ⟨z.val,term_fixed.mpr z.property,b.injective (by rw [comm,hz]; exact he)⟩
  · intro w hw
    let z : fixedTerm A v n d 1 := ⟨w,term_fixed.mp hw⟩
    apply b.injective
    change b (ε (fixedBoundary F hf d 0 z).val) = _
    rw [comm,chain,bz]
    exact hex.kill _ (term_fixed.mpr (e 1 z).property)
  · intro t w hw hc ha
    let z : fixedTerm A v n d t := ⟨w,term_fixed.mp hw⟩
    have hz : boundary G (e t z).val = 0 := by
      cases t with
      | zero => exact boundary_fixed_zero G (e 0 z).property
      | succ t =>
        have hh : fixedBoundary F hf d t z = 0 := Subtype.ext hc
        change (fixedBoundary G hg d t (e (t+1) z)).val = _
        rw [← chain,hh,map_zero]; rfl
    have he : t = 0 → δ (e t z).val = 0 := by
      rintro rfl
      rw [← comm,show ε z.val = 0 from ha rfl,bz]
    obtain ⟨u,hu,heq⟩ := hex.lift t _ (term_fixed.mpr (e t z).property) hz he
    obtain ⟨q,hq⟩ := (e (t+1)).surjective ⟨u,term_fixed.mp hu⟩
    have h : fixedBoundary F hf d t q = z := by
      apply (e t).injective
      rw [chain,hq]
      exact Subtype.ext heq
    exact ⟨q.val,term_fixed.mpr q.property,congrArg Subtype.val h⟩

theorem transport_iff {F G : Row A v n} (hf : LinearRow F) (hg : LinearRow G)
    (e : ∀ t, fixedTerm A v n d t ≃ₗ[A] fixedTerm A v n d t)
    (chain : ∀ t z, e t (fixedBoundary F hf d t z) = fixedBoundary G hg d t (e (t+1) z))
    {ε : Ext A v n → Y} {δ : Ext A v n → Z} (b : Y ≃ Z) (bz : b 0 = 0)
    (comm : ∀ z : fixedTerm A v n d 0, b (ε z.val) = δ (e 0 z).val) :
    FixedExact F d ε ↔ FixedExact G d δ := by
  refine ⟨transport hg hf (fun t => (e t).symm) ?_ b.symm (b.symm_apply_eq.mpr bz.symm) ?_,
    transport hf hg e chain b bz comm⟩
  · intro t z
    apply (e t).injective
    rw [LinearEquiv.apply_symm_apply,chain,LinearEquiv.apply_symm_apply]
  · intro z
    apply b.injective
    rw [Equiv.apply_symm_apply,comm,LinearEquiv.apply_symm_apply]

def evaluation (π : A →+* B) (y : Fin v → B) (z : Ext A v n) :=
  eval₂ π y (coord ∅ z)

theorem rows_zero (e : (Fin n → A) ≃ₗ[A] (Fin n → A))
    (z : fixedTerm A v n d 0) : (fixedRows v e d 0 z).val = z.val := by
  obtain ⟨z,hz⟩ := z
  rw [fixedTerm_of_le (Nat.zero_le d)] at hz
  change KoszulSlice.rows (extendRows v e) z = z
  refine piece_induction (P := fun w => KoszulSlice.rows (extendRows v e) w = w)
    (map_zero _) (fun _ _ ha hb => by rw [map_add,ha,hb]) ?_ hz
  intro f p _
  rw [word_zero,map_smul,map_one]

theorem rows_exact (F : Row A v n) (hf : LinearRow F)
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) (ε : Ext A v n → Y) :
    FixedExact (F.comp (extendRows v e).toLinearMap) d ε ↔ FixedExact F d ε :=
  transport_iff (hf.rows e) hf (fixedRows v e d) (fixedRows_chain e F hf d)
    (Equiv.refl _) rfl (fun z => by rw [rows_zero]; rfl)

def pull (π : A →+* B) (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (y : Fin v → B) :=
  fun i => ∑ j, π (u (Pi.single i 1) j) * y j

theorem variables_eval (π : A →+* B) (u : (Fin v → A) ≃ₗ[A] (Fin v → A))
    (y : Fin v → B) (z : fixedTerm A v n d 0) :
    evaluation π (pull π u y) z.val = evaluation π y (fixedVars n u d 0 z).val := by
  have he : eval₂Hom π (pull π u y) =
      (eval₂Hom π y).comp (linearForms u.toLinearMap).toRingHom := by
    ext i
    · simp
    · simp [linearForms_X,pull]
  unfold evaluation
  rw [fixedVars_coe,coord_substitute]
  exact DFunLike.congr_fun he _

theorem variables_exact (F : Row A v n) (hf : LinearRow F) (π : A →+* B)
    (u : (Fin v → A) ≃ₗ[A] (Fin v → A)) (y : Fin v → B) :
    FixedExact F d (evaluation π (pull π u y)) ↔
    FixedExact (substituteRow (linearForms u.toLinearMap) F) d (evaluation π y) :=
  transport_iff hf (hf.substitute (linearForms_linear _)) (fixedVars n u d)
    (fixedVars_chain u F hf d) (Equiv.refl _) rfl (variables_eval π u y)

set_option maxRecDepth 4096 in
theorem rank14_scaled [IsLocalRing B] (L : Block A 14 (2*k) 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0)
    (F : Row A 15 (2*k+14)) (hf : LinearRow F)
    (hp : Prefix (v := 1) (n := 2*k) 14 F)
    (hl : LinearRow (residual (v := 1) (n := 2*k) 14 F))
    (hr : Regular (reduceRow (atOne A) (residual (v := 1) (n := 2*k) 14 F)) π) :
    let y := ((varChange L)⁻¹).val.map π *ᵥ x
    FixedExact F (14+2*k) (evaluation π (y ∘ (finSumFinEquiv (m := 14) (n := 1)).symm)) := by
  intro y
  obtain ⟨μ,_,he⟩ := rank14_evaluation L π hu x hx hn
  let b : B ≃ B := Units.mulLeft (μ ^ (14+2*k))
  refine transport hf hf (fun _ => LinearEquiv.refl _ _) (fun _ _ => rfl)
    b.symm ?_ ?_ (rank14Exact k F π hp hl hr)
  · apply b.symm_apply_eq.mpr
    change (0 : B) = (μ ^ (14+2*k)).val * 0
    rw [mul_zero]
  · intro z
    apply b.symm_apply_eq.mpr
    have hz := term_fixed.mpr z.property
    have hm := hz.2 ∅
    rw [grade,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at hm
    change evaluation π _ z.val = μ.val ^ (14+2*k) * lastAug (n := 2*k) 14 π z.val
    rw [augmentation 14 π z.val hz]
    exact he (14+2*k) ((coords (P A 15) (2*k+14)).repr z.val ∅) hm

def front (n : ℕ) {p : ℕ} (j : Fin p) : Fin (n+p) := ⟨j.val,by omega⟩
def back (p : ℕ) {n : ℕ} (j : Fin n) : Fin (n+p) := ⟨p+j.val,by omega⟩

theorem skip_unit {F : Row A (v+1) (n+1)} (j : Fin n) :
    skip F (unit _ j) = eraseVar A v (F (unit _ j.succ)) := by
  rw [← tail_unit]
  exact Module.Basis.constr_basis _ _ _ _

theorem skip_linear {F : Row A (v+1) (n+1)} (hf : LinearRow F) : LinearRow (skip F) := by
  have he : LinearSub (eraseVar A v) := by
    intro i
    cases i using Fin.cases with
    | zero => rw [erase_zero]; exact isHomogeneous_zero _ _ _
    | succ j => rw [erase_succ]; exact isHomogeneous_X _ _
  intro j
  have e := he.apply (hf j.succ)
  simpa [gen,unit,Pi.basisFun_apply] using (show IsHomogeneous (skip F (unit _ j)) 1 by
    rw [skip_unit]; simpa [gen,unit,Pi.basisFun_apply] using e)

theorem prefix_of_rows (p : ℕ) (F : Row A (v+p) (n+p)) (hf : LinearRow F)
    (h : ∀ j : Fin p, F (unit _ (front n j)) = X (front v j)) :
    Prefix (v := v) (n := n) p F ∧ LinearRow (residual (v := v) (n := n) p F) := by
  induction p with
  | zero => exact ⟨trivial,hf⟩
  | succ p ih =>
    have ht (j : Fin p) : skip F (unit _ (front n j)) = X (front v j) := by
      erw [skip_unit,show (front n j).succ = front n j.succ from rfl,h,show
        front v j.succ = (front v j).succ from rfl,erase_succ]
    obtain ⟨hp,hl⟩ := ih _ (skip_linear hf) ht
    exact ⟨⟨hf,h 0,hp⟩,hl⟩

theorem final_rows (p : ℕ) (F : Row A (1+p) (n+p)) (g : Fin n → A)
    (h : ∀ i, F (unit _ (back p i)) = C (g i) * X (back p (0 : Fin 1))) :
    ∀ i, reduceRow (atOne A) (residual (v := 1) (n := n) p F) (unit _ i) = g i := by
  induction p with
  | zero =>
    intro i
    have he : reduceRow (atOne A) F (unit _ i) = atOne A (F (unit _ i)) :=
      Module.Basis.constr_basis _ _ _ _
    erw [KoszulNormal.residual,he,← show back 0 i = i by ext; simp [back],h]
    simp [atOne,show back 0 i = i by ext; simp [back]]
  | succ p ih =>
    apply ih (skip F)
    intro i
    have hs {l : ℕ} (j : Fin l) : (back p j).succ = back (p+1) j := by
      ext; simp [back]; omega
    rw [skip_unit,hs]
    refine (congrArg (eraseVar A (1+p)) (h i)).trans ?_
    rw [map_mul,← hs (0 : Fin 1),erase_succ]
    exact congrArg (· * X (back p (0 : Fin 1))) ((eraseVar A (1+p)).commutes (g i))

section Terms
open Bigraded EventualExact KernelComplex ResidualSystem

variable (S : System k d) (a : V k → ℂ)
  (fr : Frame (over (Local a) S.cols.c) (Fin 15))

abbrev localKernel (m : ℕ) := ResidualSystem.K (over (Local a) S.cols.c) m

def extendTerm (m : ℕ) : S.term m →ₗ[R k] (System.Faces d m → localKernel S a m) :=
  LinearMap.pi fun i => (kernelExt (A := Local a) (m := m) S.cols.c).comp (LinearMap.proj i)

instance localizedTerm (m : ℕ) : IsLocalizedModule (atPoint a) (extendTerm S a m) :=
  IsLocalizedModule.pi (atPoint a) fun _ : System.Faces d m =>
    kernelExt (A := Local a) (m := m) S.cols.c

def localTerm (m : ℕ) :
    LocalizedModule (atPoint a) (S.term m) ≃ₗ[R k] (System.Faces d m → localKernel S a m) :=
  IsLocalizedModule.iso (atPoint a) (extendTerm S a m)

theorem localTerm_mk (m : ℕ) (x : S.term m) :
    localTerm S a m (LocalizedModule.mk x 1) = extendTerm S a m x :=
  IsLocalizedModule.iso_mk_one (atPoint a) (extendTerm S a m) x

def faces {m t : ℕ} (h : t+m=d) :
    System.Faces d m ≃ {s : Finset (Fin d) // s.card = t} :=
  Equiv.subtypeEquivRight fun _ => by omega

def polynomials (m : ℕ) : localKernel S a m ≃ₗ[Local a]
    homogeneousSubmodule (Fin 15) (Local a) m :=
  (fr.kernelEquiv (m := m) (Columns.isUnit_natCast (k := k) (Local a))).symm

/-- The localized face module in fiber degree m is the entire fixed term in exterior degree t. -/
def terms {m t : ℕ} (h : t+m=d) :
    LocalizedModule (atPoint a) (S.term m) ≃ₗ[R k] fixedTerm (Local a) 15 d d t :=
  let e := (polynomials S a fr m).trans (LinearEquiv.ofEq _ (homogeneousSubmodule
    (Fin 15) (Local a) (d-t)) (by rw [show d-t=m by omega]))
  (localTerm S a m).trans (((LinearEquiv.piCongrLeft' (R := Local a)
    (fun _ => localKernel S a m) (faces h)).trans
      ((LinearEquiv.piCongrRight (fun _ => e)).trans
        (fixedCoords (Local a) 15 d (show t ≤ d by omega)).symm)).restrictScalars (R k))

def forget : MvPolynomial (Fin 3 ⊕ Fin 15) A →ₐ[A] MvPolynomial (Fin 15) A :=
  aeval (Sum.elim (fun _ => 0) X)

theorem forget_rename (p : MvPolynomial (Fin 15) A) :
    forget (rename (Sum.inr : Fin 15 → Fin 3 ⊕ Fin 15) p) = p := by
  have he : (forget (A := A)).comp (rename Sum.inr) = AlgHom.id A _ := by
    ext i
    simp [forget]
  exact DFunLike.congr_fun he p

def express : MvPolynomial G (R k) →+* MvPolynomial (Fin 15) (Local a) :=
  forget.toRingHom.comp (fr.coords.toAlgHom.toRingHom.comp (MvPolynomial.map (inc a)))

theorem expressed (m : ℕ) (x : S.cols.kernel m) :
    (polynomials S a fr m (kernelExt (A := Local a) S.cols.c x)).val =
      express S a fr (S.decode m x) := by
  let y := kernelExt (m := m) (A := Local a) S.cols.c x
  have he := fr.read_kernelEquiv (Columns.isUnit_natCast (k := k) (Local a))
    (polynomials S a fr m y)
  rw [show fr.kernelEquiv _ (polynomials S a fr m y) = y from
    (polynomials S a fr m).symm_apply_apply y, Frame.read_apply] at he
  have hp : poly (Local a) m 0 y.val = MvPolynomial.map (inc a) (S.decode m x) := by
    ext l
    change _ = (MvPolynomial.map _ (poly (R k) m 0 x.val)).coeff l
    erw [coeff_map,coeff_poly,coeff_poly]
    split
    · rfl
    · rw [map_zero]
  rw [hp] at he
  exact (forget_rename _).symm.trans (congrArg forget he.symm)

theorem terms_mk {m t : ℕ} (h : t+m=d) (x : S.term m) :
    (terms S a fr h (LocalizedModule.mk x 1)).val =
      change (express S a fr) (S.exterior m x) := by
  apply (coords _ _).ext_elem
  intro r
  rw [change_coord,S.exterior_coord]
  let z := terms S a fr h (LocalizedModule.mk x 1)
  split
  next hr =>
    let s : {s : Finset (Fin d) // s.card = t} := ⟨r,by omega⟩
    have ht : t ≤ d := by omega
    change coord s.val z.val = _
    rw [← fixedCoords_apply ht z s]
    unfold z terms
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      LinearEquiv.apply_symm_apply,localTerm_mk]
    exact expressed S a fr m (x ⟨r,hr⟩)
  next hr =>
    rw [map_zero]
    have hz : z.val ∈ pieceAt (Local a) 15 d t (d-t) :=
      (fixedTerm_of_le (A := Local a) (v := 15) (n := d) (show t ≤ d by omega)) ▸ z.property
    exact hz.2 r (by omega)

def localRows : Row (Local a) 15 d := reduceRow (express S a fr) S.koszulRow

theorem step_mk {m t : ℕ} (h : t+1+m=d) (x : S.term m) :
    (terms S a fr (show t+(m+1)=d by omega) (LocalizedModule.mk (S.step m x) 1)).val =
      boundary (localRows S a fr) (terms S a fr h (LocalizedModule.mk x 1)).val := by
  rw [terms_mk,terms_mk,System.exterior_step,change_chain]
  rfl

def matrix : Matrix (Fin d) (Fin 15) (Local a) :=
  Matrix.of fun i j => ∑ g, inc a (S.L i (Pi.single g 1)) * fr.mat g (.inr j)

theorem row_formula (i : Fin d) :
    localRows S a fr (unit _ i) = ∑ j, C (matrix S a fr i j) * X j := by
  have e : localRows S a fr (unit _ i) = express S a fr (form (S.L i)) := by
    unfold localRows reduceRow System.koszulRow unit
    rw [Module.Basis.constr_basis,Module.Basis.constr_basis]
  rw [e]
  have hv (g : G) : express S a fr (X g) = ∑ j, C (fr.mat g (.inr j)) * X j := by
    change forget (fr.coords (MvPolynomial.map (inc a) (X g))) = _
    rw [map_X,Frame.coords_apply,subst_X,Fintype.sum_sum_type]
    simp [forget]
  have hc (u : R k) : express S a fr (C u) = C (inc a u) := by
    change forget (fr.coords (MvPolynomial.map (inc a) (C u))) = _
    rw [map_C,Frame.coords_apply,subst_C]
    simp [forget]
  simp only [form,smul_eq_C_mul,map_sum,map_mul,hc,hv,matrix,Matrix.of_apply,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem linearRows : LinearRow (localRows S a fr) := by
  intro i
  have h : IsHomogeneous (localRows S a fr (unit _ i)) 1 := by
    rw [row_formula]
    exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  simpa [unit,gen,Pi.basisFun_apply] using h

set_option maxHeartbeats 800000 in
/-- The face deletion sign is the contraction sign, also after localization. -/
theorem step {m t : ℕ} (h : t+1+m=d) (x : LocalizedModule (atPoint a) (S.term m)) :
    terms S a fr (show t+(m+1)=d by omega) (loc (atPoint a) (S.step m) x) =
      fixedBoundary _ (linearRows S a fr) d t (terms S a fr h x) := by
  let e := terms S a fr (show t+(m+1)=d by omega)
  let F := (fixedBoundary _ (linearRows S a fr) d t).restrictScalars (R k)
  let g := e.symm.toLinearMap.comp (F.comp (terms S a fr h).toLinearMap)
  have he : loc (atPoint a) (S.step m) = g := by
    refine IsLocalizedModule.linearMap_ext (atPoint a)
      (LocalizedModule.mkLinearMap _ _) (LocalizedModule.mkLinearMap _ _)
      (LinearMap.ext fun y => ?_)
    refine (IsLocalizedModule.map_apply (atPoint a) (LocalizedModule.mkLinearMap _ (S.term m)) (LocalizedModule.mkLinearMap _ (S.term (m+1))) (S.step m) y).trans ?_
    exact (e.eq_symm_apply.mpr (Subtype.ext (step_mk S a fr h y)))
  rw [he]
  exact e.apply_symm_apply _

variable {W : Type} [Finite W] (z : W → Point k) (u : W → G → ℂ)

abbrev target := LocalizedModule (atPoint a) (GMod.points z d)

def augLocal (p : Ext (Local a) 15 d) : target (d := d) a z :=
  if h : p ∈ fixedTerm (Local a) 15 d d 0 then
    loc (atPoint a) (S.augment z u) ((terms S a fr (Nat.zero_add d)).symm ⟨p,h⟩)
  else 0

theorem augLocal_apply (x : LocalizedModule (atPoint a) (S.term d)) :
    augLocal S a fr z u (terms S a fr (Nat.zero_add d) x).val =
      loc (atPoint a) (S.augment z u) x := by
  unfold augLocal
  rw [dite_eq_left (terms S a fr (Nat.zero_add d) x).property]
  exact congrArg _ ((terms S a fr (Nat.zero_add d)).symm_apply_apply x)

variable (hex : FixedExact (localRows S a fr) d (augLocal S a fr z u))
include hex

theorem onto : Function.Surjective (loc (atPoint a) (S.augment z u)) := by
  intro y
  obtain ⟨p,hp,rfl⟩ := hex.onto y
  obtain ⟨x,hx⟩ := (terms S a fr (Nat.zero_add d)).surjective ⟨p,term_fixed.mp hp⟩
  exact ⟨x,by simpa only [hx] using (augLocal_apply S a fr z u x).symm⟩

theorem initial {t : ℕ} (ht : t+1=d) :
    Function.Injective (loc (atPoint a) (S.step 0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let e := terms S a fr (show t+1+0=d from ht)
  have hc : boundary (localRows S a fr) (e x).val = 0 := by
    have he := step S a fr (show t+1+0=d from ht) x
    rw [hx,map_zero] at he
    exact congrArg Subtype.val he.symm
  obtain ⟨q,hq,h⟩ := hex.lift _ _ (term_fixed.mpr (e x).property) hc (by simp)
  have hm := term_fixed.mp hq
  rw [fixedTerm_of_card_lt d (by omega)] at hm
  rw [(Submodule.mem_bot _).mp hm,map_zero] at h
  apply e.injective
  rw [map_zero]
  exact Subtype.ext h.symm

theorem preceding {m t : ℕ} (h : t+(m+1)=d)
    (x : LocalizedModule (atPoint a) (S.term (m+1))) :
    x ∈ Set.range (loc (atPoint a) (S.step m)) ↔
      boundary (localRows S a fr) (terms S a fr h x).val = 0 ∧
      (t = 0 → augLocal S a fr z u (terms S a fr h x).val = 0) := by
  have ht : t+1+m=d := by omega
  constructor
  · rintro ⟨y,rfl⟩
    rw [step S a fr ht]
    exact ⟨square _ _,fun he => by subst t; exact hex.kill _ (term_fixed.mpr
      (terms S a fr ht y).property)⟩
  · rintro ⟨hc,ha⟩
    obtain ⟨q,hq,he⟩ := hex.lift t _ (term_fixed.mpr (terms S a fr h x).property) hc ha
    obtain ⟨y,hy⟩ := (terms S a fr ht).surjective ⟨q,term_fixed.mp hq⟩
    refine ⟨y,(terms S a fr h).injective ?_⟩
    rw [step S a fr ht,hy]
    exact Subtype.ext he

theorem middle {m t : ℕ} (h : t+1+(m+1)=d) :
    Function.Exact (loc (atPoint a) (S.step m)) (loc (atPoint a) (S.step (m+1))) := by
  intro x
  rw [preceding S a fr z u hex h,show (t+1=0 → _) ↔ True by simp,and_true]
  have he := congrArg Subtype.val (step S a fr h x)
  change _ = boundary (localRows S a fr) (terms S a fr h x).val at he
  rw [← he]
  exact ⟨fun hx => by rw [hx,map_zero]; rfl, fun hx =>
    (terms S a fr (show t+(m+1+1)=d by omega)).injective
      (by rw [map_zero]; exact Subtype.ext hx)⟩

omit hex in
theorem last_pair {m : ℕ} (T : System k (m+1))
    (f : Frame (over (Local a) T.cols.c) (Fin 15))
    (ht : FixedExact (localRows T a f) (m+1) (augLocal T a f z u)) :
    Function.Exact (loc (atPoint a) (T.step m)) (loc (atPoint a) (T.augment z u)) := by
  intro x
  rw [preceding T a f z u ht (Nat.zero_add (m+1)),augLocal_apply]
  simp [boundary_fixed_zero _ (terms T a f (Nat.zero_add (m+1)) x).property]

omit hex in
theorem arrow_step (i : Fin (d+1)) (h : i.val < d) :
    HEq (S.arrow z u i) (⟨S.step i.val,S.step_part i.val⟩ :
      {f : S.term i.val →ₗ[R k] S.term (i.val+1) // Homogeneous f}) := by
  unfold System.arrow
  rw [dite_eq_right h.ne]
  repeat first | exact HEq.rfl | refine HEq.trans (cast_heq _ _) ?_

omit hex in
theorem arrow_last (i : Fin (d+1)) (h : i.val = d) :
    HEq (S.arrow z u i) (⟨S.augment z u,S.augment_part z u⟩ :
      {f : S.term d →ₗ[R k] GMod.points z d // Homogeneous f}) := by
  unfold System.arrow
  rw [dite_eq_left h]
  repeat first | exact HEq.rfl | refine HEq.trans (cast_heq _ _) ?_

abbrev Arrow (M N : GMod k) := {f : M →ₗ[R k] N // Homogeneous f}

omit hex in
private theorem ends {M N M' N' : GMod k} (hm : M=M') (hn : N=N')
    {f : Arrow M N} {g : Arrow M' N'} (he : HEq f g) :
    (Function.Injective (loc (atPoint a) f.val) ↔ Function.Injective (loc (atPoint a) g.val)) ∧
    (Function.Surjective (loc (atPoint a) f.val) ↔ Function.Surjective (loc (atPoint a) g.val)) := by
  subst M' N'
  cases he
  exact ⟨Iff.rfl,Iff.rfl⟩

omit hex in
private theorem pair {M N P M' N' P' : GMod k} (hm : M=M') (hn : N=N') (hp : P=P')
    {f : Arrow M N} {g : Arrow M' N'} {f' : Arrow N P} {g' : Arrow N' P'}
    (he : HEq f g) (he' : HEq f' g') :
    Function.Exact (loc (atPoint a) f.val) (loc (atPoint a) f'.val) ↔
      Function.Exact (loc (atPoint a) g.val) (loc (atPoint a) g'.val) := by
  subst M' N' P'
  cases he
  cases he'
  rfl

theorem exactOn (hd : 0 < d) : (S.seq z u).ExactOn (atPoint a) := by
  have obj (i : ℕ) (hi : i ≤ d) : S.obj z i = S.term i := ite_eq_left hi
  have last : S.obj z (d+1) = GMod.points z d := ite_eq_right (by omega)
  constructor
  · exact (ends a (obj 0 (by omega)) (obj 1 hd) (arrow_step S z u 0 hd)).1.mpr
      (initial S a fr z u hex (t := d-1) (by omega))
  · intro i
    have hi := arrow_step S z u i.castSucc i.isLt
    by_cases h : i.val+1=d
    · obtain ⟨m,hm⟩ := i
      change m+1=d at h
      subst d
      exact (pair a (obj m hm.le) (obj (m+1) le_rfl) last hi
        (arrow_last S z u (Fin.succ (⟨m,hm⟩ : Fin (m+1))) rfl)).mpr
          (last_pair a z u S fr hex)
    · have hj : i.val+1 < d := by omega
      exact (pair a (obj i.val i.isLt.le) (obj _ hj.le) (obj _ hj) hi
        (arrow_step S z u i.succ hj)).mpr
          (middle S a fr z u hex (m := i.val) (t := d-(i.val+2)) (by omega))
  · exact (ends a (obj d le_rfl) last (arrow_last S z u (Fin.last d) rfl)).2.mpr
      (onto S a fr z u hex)
end Terms


def reindexUnit {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι A)ˣ) (e f : Fin n ≃ ι) : (Matrix (Fin n) (Fin n) A)ˣ where
  val := U.val.submatrix e f
  inv := U.inv.submatrix f e
  val_inv := by rw [submatrix_mul_equiv,Units.val_inv,submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv,Units.inv_val,submatrix_one_equiv]

def dualChange (U : (Matrix (Fin n) (Fin n) A)ˣ) : (Fin n → A) ≃ₗ[A] (Fin n → A) :=
  Matrix.toLin'OfInv (M := U.invᵀ) (M' := U.valᵀ)
    (by rw [← transpose_mul,Units.val_inv,transpose_one])
    (by rw [← transpose_mul,Units.inv_val,transpose_one])

theorem dualChange_apply (U : (Matrix (Fin n) (Fin n) A)ˣ) (i j : Fin n) :
    dualChange U (Pi.single i 1) j = U.val i j := by
  change Matrix.toLin' U.valᵀ (Pi.single i 1) j = _
  simp [Matrix.toLin'_apply]

def Presents (F : Row A v n) (M : Matrix (Fin n) (Fin v) A) :=
  ∀ i, F (unit _ i) = ∑ j, C (M i j) * X j

theorem Presents.rows {F : Row A v n} {M : Matrix (Fin n) (Fin v) A}
    (h : Presents F M) (U : (Matrix (Fin n) (Fin n) A)ˣ) :
    Presents (F.comp (extendRows v (dualChange U)).toLinearMap) (U.val * M) := by
  intro i
  have hh (j : Fin n) : F (gen A v j) = ∑ k, C (M j k) * X k := by
    simpa [unit,gen,Pi.basisFun_apply] using h j
  have hu : unit (P A v) i = gen A v i := by simp [unit,gen]
  rw [hu,LinearMap.comp_apply,LinearEquiv.coe_coe,vector_sum (extendRows v (dualChange U) (gen A v i)),map_sum]
  simp only [map_smul,extendRows_gen,dualChange_apply,hh,smul_eq_mul,Matrix.mul_apply,map_sum,
    map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem front_minor [IsLocalRing A] (M : Matrix (Fin (n+15)) (Fin 15) A)
    (hr : (M.map (residue A)).rank = 15) :
    ∃ U : (Matrix (Fin (n+15)) (Fin (n+15)) A)ˣ,
      ∀ (j l : Fin 15), (U.val * M) (front n j) l = if j = l then 1 else 0 := by
  obtain ⟨i,hi⟩ := independent_cols (M.map (residue A))ᵀ (by rw [rank_transpose,hr])
  obtain ⟨e,he⟩ := extend_pivot i (m := n) (Nat.add_comm _ _)
  let D : Block A 15 n 0 := M.submatrix e (Sum.elim id Fin.elim0)
  have hu : IsUnit D.toBlocks₁₁.det := by
    rw [← residue_ne_zero_iff_isUnit,(residue A).map_det,← det_transpose,
      ← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_col_iff_isUnit]
    convert hi using 1
    ext j l
    change residue A (M (e (.inl j)) l) = _
    rw [he]
    rfl
  let b := (finSumFinEquiv (m := 15) (n := n)).trans (finCongr (Nat.add_comm _ _))
  let U := reindexUnit (rowChange D hu) b.symm e.symm
  refine ⟨U,fun j l => ?_⟩
  have hb : b.symm (front n j) = .inl j := b.symm_apply_eq.mpr rfl
  have hh := unit_eliminate D hu
  have hv : (varChange D).val = 1 := by
    ext a c
    cases a with
    | inl a =>
      cases c with
      | inl c => simp [varChange,Matrix.one_apply]
      | inr c => exact Fin.elim0 c
    | inr a => exact Fin.elim0 a
  rw [hv,Matrix.mul_one] at hh
  have eq : U.val * M = ((rowChange D hu).val * D).submatrix b.symm Sum.inl := by
    have hc : M = D.submatrix e.symm Sum.inl := by ext; simp [D]
    conv_lhs => rhs; rw [hc]
    exact submatrix_mul_equiv _ _ _ _ _
  rw [eq,hh,submatrix_apply,hb,fromBlocks_apply₁₁,Matrix.one_apply]

theorem full_exact [IsLocalRing A] [Subsingleton Y]
    (M : Matrix (Fin (n+15)) (Fin 15) A) (hr : (M.map (residue A)).rank = 15)
    (F : Row A 15 (n+15)) (hf : LinearRow F) (hm : Presents F M) (ε : Ext A 15 (n+15) → Y) :
    FixedExact F (n+15) ε := by
  obtain ⟨U,hU⟩ := front_minor M hr
  apply (rows_exact F hf (dualChange U) ε).mp
  have hp := (prefix_of_rows (v := 0) (n := n) 15 _ (hf.rows (dualChange U))
    (fun j => by
      rw [(hm.rows U) (front n j)]
      simp [hU,apply_ite C]; rfl)).1
  have hh := rank15_zero_exact _ hp ε
  rwa [Nat.add_comm 15 n] at hh

open Bigraded EventualExact KernelComplex ResidualSystem

theorem full_exactOn {W : Type} [Finite W] (S : System k (n+15))
    (a : V k → ℂ) (fr : Frame (over (Local a) S.cols.c) (Fin 15))
    (z : W → Point k) (u : W → G → ℂ)
    (hr : ((matrix S a fr).map (residue (Local a))).rank = 15)
    (hk : ∀ w, Matches a (z w) → ∃ x, x ≠ 0 ∧
      (matrix S a fr).map (residue (Local a)) *ᵥ x = 0) :
    (S.seq z u).ExactOn (atPoint a) := by
  let := rank15_target_zero z a _ hr hk
  exact exactOn S a fr z u (full_exact _ hr _ (linearRows S a fr) (row_formula S a fr) _) (by omega)

section Scale
variable (S : System k d) (a : V k → ℂ)
  (fr : Frame (over (Local a) S.cols.c) (Fin 15))

def fiberCoords (π : Local a →+* B) (v : G → B) : Fin 15 → B :=
  (fr.inv.map π *ᵥ v) ∘ Sum.inr

theorem frame_eval (π : Local a →+* B) (v : G → B)
    (p : MvPolynomial G (Local a)) :
    eval₂Hom π (fr.inv.map π *ᵥ v) (fr.coords p) = eval₂Hom π v p := by
  have eq : (eval₂Hom π (fr.inv.map π *ᵥ v)).comp fr.coords.toAlgHom.toRingHom =
      eval₂Hom π v := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval₂Hom _ _ (fr.coords (C c)) = _
      rw [Frame.coords_apply,subst_C]
      simp
    · intro g
      change eval₂Hom _ _ (fr.coords (X g)) = _
      rw [Frame.coords_apply,subst_X]
      simp only [map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
      change (fr.mat.map π *ᵥ (fr.inv.map π *ᵥ v)) g = v g
      rw [mulVec_mulVec,← Matrix.map_mul,fr.mat_inv,Matrix.map_one _ (map_zero π)
        (map_one π),one_mulVec]
  exact DFunLike.congr_fun eq p

theorem frame_read (π : Local a →+* B) (v : G → B) (m : ℕ)
    (y : localKernel S a m) :
    eval₂Hom π (fiberCoords S a fr π v) (polynomials S a fr m y).val =
      eval₂Hom π v (poly (Local a) m 0 y.val) := by
  have he := fr.read_kernelEquiv (Columns.isUnit_natCast (k := k) (Local a))
    (polynomials S a fr m y)
  rw [show fr.kernelEquiv _ (polynomials S a fr m y) = y from
    (polynomials S a fr m).symm_apply_apply y, Frame.read_apply] at he
  rw [← frame_eval S a fr π v,he]
  exact (eval₂_rename _ _ _ _).symm

variable {a} {z : Point k} {b : V 0 → ℂ} (h : Compatible (Bigraded.eval z) a b)

theorem eval_map (u : G → ℂ) (p : MvPolynomial G (R k)) :
    eval₂Hom (localMap h) (inc b ∘ cleared u) (MvPolynomial.map (inc a) p) =
      inc b (value z u p) := by
  have he : (eval₂Hom (localMap h) (inc b ∘ cleared u)).comp (MvPolynomial.map (inc a)) =
      (inc b).comp (value z u) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [value_C]
    · intro g; simp [value_X]
  exact DFunLike.congr_fun he p

theorem scale_mk (u : G → ℂ) (m : ℕ) (x : S.cols.kernel m) :
    eval₂Hom (localMap h) (fiberCoords S a fr (localMap h) (inc b ∘ cleared u))
      (express S a fr (S.decode m x)) = inc b (value z u (S.decode m x)) := by
  rw [← expressed,frame_read,← eval_map h]
  congr 1
  ext l
  change _ = (MvPolynomial.map _ (poly (R k) m 0 x.val)).coeff l
  erw [coeff_map,coeff_poly,coeff_poly]
  split
  · rfl
  · rw [map_zero]

/-- The cleared lift solves the equations over the localized ring of both scales. -/
theorem scale_kernel (u : G → ℂ) (hk : ∀ i, value z u (form (S.L i)) = 0) :
    (matrix S a fr).map (localMap h) *ᵥ
      fiberCoords S a fr (localMap h) (inc b ∘ cleared u) = 0 := by
  let π := localMap h
  let v := inc b ∘ cleared u
  have he (g : G) : ∑ j, π (fr.mat g (.inr j)) * fiberCoords S a fr π v j =
      v g - ∑ l, π (over (Local a) S.cols.c l g) * (fr.inv.map π *ᵥ v) (.inl l) := by
    have e : fr.mat.map π *ᵥ (fr.inv.map π *ᵥ v) = v := by
      rw [mulVec_mulVec,← Matrix.map_mul,fr.mat_inv,Matrix.map_one _ (map_zero π)
        (map_one π),one_mulVec]
    have e' := congrFun e g
    rw [mulVec,dotProduct,Fintype.sum_sum_type] at e'
    simp only [Matrix.map_apply,fr.col] at e'
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact e')
  funext i
  change ∑ j, π (∑ g, inc a (S.L i (Pi.single g 1)) * fr.mat g (.inr j)) *
    fiberCoords S a fr π v j = 0
  simp only [map_sum,map_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,he,mul_sub]
  rw [Finset.sum_sub_distrib]
  have h0 := eval_map h u (form (S.L i))
  rw [hk,map_zero] at h0
  simp only [form,smul_eq_C_mul,map_sum,map_mul,map_C,map_X,eval₂Hom_C,eval₂Hom_X'] at h0
  rw [show ∑ g, π (inc a (S.L i (Pi.single g 1))) * v g = 0 from h0,zero_sub,neg_eq_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  have h1 := congrArg (π.comp (inc a)) ((expand (S.L i) (S.cols.c l)).trans (S.zero i l))
  simp only [map_sum,map_mul,map_zero,RingHom.comp_apply] at h1
  simp_rw [← mul_assoc,← Finset.sum_mul]
  exact (congrArg (· * (fr.inv.map π *ᵥ v) (.inl l)) h1).trans (zero_mul _)
end Scale

section Augmentation
variable {W : Type} [Finite W] (S : System k d) {a : V k → ℂ}
    (fr : Frame (over (Local a) S.cols.c) (Fin 15))
    (z : W → Point k) (u : W → G → ℂ) (w : W) {b : V 0 → ℂ}
    (h : Compatible (Bigraded.eval (z w)) a b) (hw : ∀ j, Matches a (z j) → j = w)

theorem augmentation_mk (x : S.term d) :
    pointEquiv z d w h hw (loc (atPoint a) (S.augment z u) (LocalizedModule.mk x 1)) =
      evaluation (localMap h) (fiberCoords S a fr (localMap h) (inc b ∘ cleared (u w)))
        (terms S a fr (Nat.zero_add d) (LocalizedModule.mk x 1)).val := by
  have he : loc (atPoint a) (S.augment z u) (LocalizedModule.mk x 1) =
      LocalizedModule.mk (S.augment z u x) 1 :=
    IsLocalizedModule.map_apply (atPoint a) (LocalizedModule.mkLinearMap _ (S.term d))
      (LocalizedModule.mkLinearMap _ _) (S.augment z u) x
  rw [he,pointEquiv_mk,terms_mk]
  unfold evaluation
  change _ = eval₂ _ _ ((KoszulHead.coords _ _).repr _ ∅)
  rw [change_coord,System.exterior_coord,dite_eq_left (by simp)]
  exact (scale_mk S fr h (u w) d (x (System.lastFace d))).symm

theorem evaluation_smul (π : Local a →+* B) (y : Fin 15 → B)
    (p : Ext (Local a) 15 d) (r : R k) :
    evaluation π y (inc a r • p) = π (inc a r) * evaluation π y p := by
  unfold evaluation
  rw [← algebraMap_smul (P (Local a) 15) (inc a r) p,map_smul,smul_eq_mul,
    eval₂_mul]
  change eval₂ π y (C _) * _ = _
  rw [eval₂_C]

/-- The shifted point module and homogeneous evaluation agree on all localized elements. -/
theorem augmentation_local (x : LocalizedModule (atPoint a) (S.term d)) :
    pointEquiv z d w h hw (loc (atPoint a) (S.augment z u) x) =
      evaluation (localMap h) (fiberCoords S a fr (localMap h) (inc b ∘ cleared (u w)))
        (terms S a fr (Nat.zero_add d) x).val := by
  obtain ⟨⟨p,r⟩,hr⟩ := IsLocalizedModule.surj (atPoint a)
    (LocalizedModule.mkLinearMap _ (S.term d)) x
  have hu := (IsLocalization.map_units (Local a) r).map (localMap h)
  apply hu.mul_right_inj.mp
  change localMap h (inc a r.val) * _ = localMap h (inc a r.val) * _
  rw [← pointEquiv_smul,← evaluation_smul,inc,algebraMap_smul,← map_smul]
  have eq : r.val • x = LocalizedModule.mk p 1 := hr
  rw [eq,augmentation_mk]
  rw [← eq,map_smul]
  congr 1

include hw in
theorem exactOn_of_eval (hd : 0 < d)
    (he : FixedExact (localRows S a fr) d
      (evaluation (localMap h) (fiberCoords S a fr (localMap h) (inc b ∘ cleared (u w))))) :
    (S.seq z u).ExactOn (atPoint a) := by
  apply exactOn S a fr z u _ hd
  refine transport (linearRows S a fr) (linearRows S a fr) (fun _ => LinearEquiv.refl _ _)
    (fun _ _ => rfl) (pointEquiv z d w h hw).toEquiv (map_zero (pointEquiv z d w h hw)) ?_ he
  intro p
  obtain ⟨x,rfl⟩ := (terms S a fr (Nat.zero_add d)).surjective p
  rw [augLocal_apply]
  exact augmentation_local S fr z u w h hw x
end Augmentation

theorem Presents.variables {F : Row A v n} {M : Matrix (Fin n) (Fin v) A}
    (h : Presents F M) (U : (Matrix (Fin v) (Fin v) A)ˣ) :
    Presents (substituteRow (linearForms (dualChange U).toLinearMap) F) (M * U.val) := by
  intro i
  rw [show unit (KoszulQuotient.P A v) i = gen A v i by simp [unit,gen],substituteRow_gen,
    ← show unit (KoszulQuotient.P A v) i = gen A v i by simp [unit,gen],h]
  have hc (x : A) : linearForms (dualChange U).toLinearMap (C x) = C x :=
    (linearForms (dualChange U).toLinearMap).commutes _
  simp only [map_sum,map_mul,hc,linearForms_X,LinearEquiv.coe_coe,dualChange_apply,
    Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem change_exact (M : Matrix (Fin n) (Fin v) A) (F : Row A v n)
    (hf : LinearRow F) (hm : Presents F M) (π : A →+* B) (x : Fin v → B)
    (U : (Matrix (Fin n) (Fin n) A)ˣ) (V : (Matrix (Fin v) (Fin v) A)ˣ)
    (h : ∀ G : Row A v n, LinearRow G → Presents G (U.val * M * V.val) →
      FixedExact G d (evaluation π (V.inv.map π *ᵥ x))) :
    FixedExact F d (evaluation π x) := by
  apply (rows_exact F hf (dualChange U) _).mp
  let y := V.inv.map π *ᵥ x
  have he : pull π (dualChange V) y = x := by
    have eq : pull π (dualChange V) y = V.val.map π *ᵥ y := by
      funext i
      simp only [pull,dualChange_apply]
      rfl
    rw [eq]
    unfold y
    rw [mulVec_mulVec,← Matrix.map_mul,Units.val_inv,Matrix.map_one _ (map_zero π)
      (map_one π),one_mulVec]
  rw [← he]
  exact (variables_exact _ (hf.rows (dualChange U)) π (dualChange V) y).mpr
    (h _ ((hf.rows _).substitute (linearForms_linear _)) ((hm.rows U).variables V))

def standard (r n : ℕ) : Fin r ⊕ Fin n ≃ Fin (n+r) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm _ _))

theorem standard_front (r n : ℕ) (i : Fin r) : (standard r n).symm (front n i) = .inl i :=
  (standard r n).symm_apply_eq.mpr rfl

theorem standard_back (r n : ℕ) (i : Fin n) : (standard r n).symm (back r i) = .inr i :=
  (standard r n).symm_apply_eq.mpr rfl

def lower (r : ℕ) (U : (Matrix (Fin m) (Fin m) A)ˣ) :
    (Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) A)ˣ where
  val := fromBlocks 1 0 0 U.val
  inv := fromBlocks 1 0 0 U.inv
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

theorem normalized (L : Block A 14 n 1) (hu : IsUnit L.toBlocks₁₁.det)
    (H : (Matrix (Fin n) (Fin n) A)ˣ) (x : Fin n → A)
    (hx : (fun i => schur L i 0) = H.val *ᵥ x) :
    (lower 14 H⁻¹ * rowChange L hu).val * L * (varChange L).val =
      fromBlocks 1 0 0 (Matrix.of (fun i (_ : Fin 1) => x i)) := by
  have hs : schur L = H.val * Matrix.of (fun i (_ : Fin 1) => x i) := by
    ext i j
    rw [Fin.eq_zero j]
    exact congrFun hx i
  rw [Units.val_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (rowChange L hu).val,unit_eliminate L hu,hs]
  rw [show (lower 14 H⁻¹).val = fromBlocks 1 0 0 H.inv from rfl]
  rw [fromBlocks_multiply]
  simp [← Matrix.mul_assoc]

def diagonal (x : Fin n → A) : Matrix (Fin (n+14)) (Fin 15) A :=
  (fromBlocks (1 : Matrix (Fin 14) (Fin 14) A) 0 0
    (Matrix.of (fun i (_ : Fin 1) => x i))).submatrix (standard 14 n).symm
      (standard 14 1).symm

theorem diagonal_head {F : Row A 15 (n+14)} {x : Fin n → A} (h : Presents F (diagonal x))
    (j : Fin 14) : F (unit _ (front n j)) = X (front 1 j) := by
  rw [h,← Equiv.sum_comp (standard 14 1),Fintype.sum_sum_type]
  simp [diagonal,standard_front,Matrix.one_apply,apply_ite C]
  rfl

theorem diagonal_tail {F : Row A 15 (n+14)} {x : Fin n → A} (h : Presents F (diagonal x))
    (j : Fin n) : F (unit _ (back 14 j)) = C (x j) * X (back 14 (0 : Fin 1)) := by
  rw [h,← Equiv.sum_comp (standard 14 1),Fintype.sum_sum_type]
  simp [diagonal,standard_back]
  rfl

theorem block_exact [IsLocalRing B] (L : Block A 14 (2*k) 1) (π : A →+* B)
    (hu : IsUnit L.toBlocks₁₁.det) (x : Fin 14 ⊕ Fin 1 → B)
    (hx : L.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0)
    (R : RowOver A (2*k)) (hr : Regular R π)
    (F : Row A 15 (2*k+14)) (hf : LinearRow F)
    (hm : Presents F (diagonal fun j => R (unit A j))) :
    FixedExact F (14+2*k) (evaluation π
      ((((varChange L)⁻¹).val.map π *ᵥ x) ∘ (standard 14 1).symm)) := by
  obtain ⟨hp,hl⟩ := prefix_of_rows (v := 1) (n := 2*k) 14 F hf (diagonal_head hm)
  have he : reduceRow (atOne A) (KoszulNormal.residual (v := 1) (n := 2*k) 14 F) = R := by
    apply (Pi.basisFun A (Fin (2*k))).ext
    exact final_rows 14 F _ (diagonal_tail hm)
  exact rank14_scaled L π hu x hx hn F hf hp hl (he.symm ▸ hr)

theorem reorder_mul {ι κ : Type} [Fintype κ] (M : Matrix ι κ A) (x : κ → A)
    (i : Fin n → ι) (j : Fin v ≃ κ) :
    M.submatrix i j *ᵥ (x ∘ j) = (M *ᵥ x) ∘ i := by
  funext l
  exact Equiv.sum_comp j (fun c => M (i l) c * x c)

theorem rank14_exact [IsLocalRing B]
    (M : Matrix (Fin (2*k+14)) (Fin 15) A) (π : A →+* B)
    (i : Fin 14 ⊕ Fin (2*k) ≃ Fin (2*k+14)) (j : Fin 14 ⊕ Fin 1 ≃ Fin 15)
    (hu : IsUnit (M.submatrix i j).toBlocks₁₁.det)
    (x : Fin 15 → B) (hx : M.map π *ᵥ x = 0) (hn : residue B ∘ x ≠ 0)
    (R : RowOver A (2*k)) (hr : Regular R π)
    (H : (Matrix (Fin (2*k)) (Fin (2*k)) A)ˣ)
    (he : (fun l => schur (M.submatrix i j) l 0) = H.val *ᵥ (fun l => R (unit A l)))
    (F : Row A 15 (2*k+14)) (hf : LinearRow F) (hm : Presents F M) :
    FixedExact F (2*k+14) (evaluation π x) := by
  let L := M.submatrix i j
  let U := lower 14 H⁻¹ * rowChange L hu
  let V := varChange L
  let e := (standard 14 (2*k)).symm
  let f := (standard 14 1).symm
  have hL : L.map π *ᵥ (x ∘ j) = 0 := by
    funext l
    exact (Equiv.sum_comp j (fun c => π (M (i l) c) * x c)).trans (congrFun hx (i l))
  have hn' : residue B ∘ (x ∘ j) ≠ 0 := by
    intro h
    apply hn
    funext c
    obtain ⟨l,rfl⟩ := j.surjective c
    exact congrFun h l
  apply change_exact M F hf hm π x (reindexUnit U e i.symm) (reindexUnit V j.symm f)
  intro G hg hG
  have eq : (reindexUnit U e i.symm).val * M * (reindexUnit V j.symm f).val =
      diagonal (fun l => R (unit A l)) := by
    have hm' : M = L.submatrix i.symm j.symm := by ext; simp [L]
    change U.val.submatrix e i.symm * M * V.val.submatrix j.symm f = _
    conv_lhs => lhs; rhs; rw [hm']
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    exact congrArg (fun N => N.submatrix e f) (normalized L hu H _ he)
  rw [eq] at hG
  have hy : (reindexUnit V j.symm f).inv.map π *ᵥ x =
      (V.inv.map π *ᵥ (x ∘ j)) ∘ f := by
    have ha := reorder_mul (V.inv.map π) (x ∘ j) f j.symm
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at ha
    exact ha
  rw [hy]
  have hh := block_exact L π hu (x ∘ j) hL hn' R hr G hg hG
  rwa [Nat.add_comm 14 (2*k)] at hh

section Specialization
variable {σ τ : Type} (a : σ → ℂ)

def spec : Local a →+* ℂ :=
  IsLocalization.lift (M := away a) (g := (aeval a).toRingHom)
    (fun y => isUnit_iff_ne_zero.mpr ((away_iff a _).mp y.property))

@[simp] theorem spec_inc (p : ZeroCoordinates.Poly σ) : spec a (inc a p) = aeval a p :=
  IsLocalization.lift_eq _ _

theorem spec_unit (x : Local a) : spec a x ≠ 0 ↔ IsUnit x := by
  refine ⟨fun h => ?_,fun h => (h.map (spec a)).ne_zero⟩
  obtain ⟨⟨p,r⟩,he⟩ := IsLocalization.surj (away a) x
  change x * inc a r.val = inc a p at he
  have hp : p ∈ away a := by
    rw [away_iff,← spec_inc,← he,map_mul]
    exact mul_ne_zero h ((IsLocalization.map_units (Local a) r).map (spec a)).ne_zero
  exact isUnit_of_mul_isUnit_left (he.symm ▸
    (show IsUnit (inc a p) from IsLocalization.map_units (Local a) ⟨p,hp⟩))

theorem spec_compat {b : τ → ℂ} {f : ZeroCoordinates.Poly σ →ₐ[ℂ] ZeroCoordinates.Poly τ}
    (h : Compatible f a b) (r : Local a) : spec b (localMap h r) = spec a r := by
  obtain ⟨⟨p,u⟩,he⟩ := IsLocalization.surj (away a) r
  change r * inc a u.val = inc a p at he
  have aux (q) : spec b (localMap h (inc a q)) = spec a (inc a q) := by
    rw [localMap_inc,spec_inc,spec_inc]
    exact DFunLike.congr_fun h q
  apply mul_right_cancel₀ ((spec_unit a _).mpr (IsLocalization.map_units (Local a) u))
  conv_lhs => rhs; rw [← aux]
  rw [← map_mul,← map_mul,he,aux,← map_mul,he]

theorem rank_spec (M : Matrix (Fin d) (Fin v) (Local a)) :
    (M.map (spec a)).rank = (M.map (residue (Local a))).rank := by
  have eq {r : ℕ} (i : Fin r ↪ Fin d) (j : Fin r ↪ Fin v) :
      ((M.map (spec a)).submatrix i j).det ≠ 0 ↔
      ((M.map (residue (Local a))).submatrix i j).det ≠ 0 := by
    change ((M.submatrix i j).map (spec a)).det ≠ 0 ↔
      ((M.submatrix i j).map (residue (Local a))).det ≠ 0
    erw [← (spec a).map_det,← (residue (Local a)).map_det,spec_unit,residue_ne_zero_iff_isUnit]
  apply le_antisymm
  · obtain ⟨i,j,h⟩ := rank_minor (M.map (spec a)) rfl
    exact (by rw [← Fintype.card_fin (M.map (spec a)).rank,← rank_of_det_ne_zero ((eq i j).mp h)]
              exact rank_submatrix_le _ _ _)
  · obtain ⟨i,j,h⟩ := rank_minor (M.map (residue (Local a))) rfl
    have ht := rank_submatrix_le (M.map (spec a)) i j
    rwa [rank_of_det_ne_zero ((eq i j).mpr h),Fintype.card_fin] at ht
end Specialization

section Geometry
open ResidualSystem.Restricted
open scoped LinearAlgebra.Projectivization

variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J x) (f : Param k J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)

abbrev system := (base e f).system J x y z p h
abbrev Split (a : V k → ℂ) := Frame (over (Local a) (base e f).cols.c) (Fin 15)

theorem split_at (a : V k → ℂ) (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    Nonempty (Split e f a) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨n,hn⟩ := hr
  have he : e (a ∘ Sum.inl) ≠ 0 := fun H => hl (congrFun (e.map_eq_zero_iff.mp H) l)
  have hf : f (a ∘ Sum.inr) ≠ 0 := fun H => hn (congrFun (f.map_eq_zero_iff.mp H) n)
  obtain ⟨i,j,hi,hj⟩ := Bundle.restricted_frame _ _ _ _ _ he hf
  apply (base e f).frame (Local a) (i := i) (j := j)
  · apply (spec_unit a _).mp
    rw [spec_inc,base,specialize]
    exact hi.ne_zero
  · apply (spec_unit a _).mp
    rw [spec_inc,base,specialize]
    exact hj.ne_zero

variable {a : V k → ℂ} (fr : Split e f a)

def atBase (a : V k → ℂ) (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    Point k := ⟨a ∘ Sum.inl,a ∘ Sum.inr,hl,hr⟩

def tensorAt (a : V k → ℂ) :=
  (Bundle.tensor (ResidualChart.row e (a ∘ Sum.inl)) (ResidualChart.row f (a ∘ Sum.inr))).comp
    (Bundle.packF ℂ).symm.toLinearMap

def lift15 : (Fin 15 → ℂ) →ₗ[ℂ] G → ℂ :=
  ((fr.mat.map (spec a)).submatrix id Sum.inr).mulVecLin

theorem geometry_matrix (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0)
    (w : Fin 15 → ℂ) :
    (matrix (system e f z p h) a fr).map (spec a) *ᵥ w =
      ResidualChart.rows z p h x y (tensorAt e f a (lift15 e f fr w)) := by
  let b := atBase a hl hr
  have ha : rep b = a := funext fun i => by cases i <;> rfl
  funext i
  refine Eq.trans ?_ (fiber_eq e f z p h b (lift15 e f fr w) i)
  simp only [System.fiber,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,ha]
  change ∑ j, spec a (∑ g, inc a ((system e f z p h).L i (Pi.single g 1)) *
    fr.mat g (.inr j)) * w j = _
  simp only [map_sum,map_mul,spec_inc,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.mul_sum]
  rfl

theorem column_at (i : Fin 3) (g : G) :
    spec a (fr.mat g (.inl i)) =
      Bundle.direction (ResidualChart.row e (a ∘ Sum.inl))
        (ResidualChart.row f (a ∘ Sum.inr)) i g := by
  rw [fr.col]
  change spec a (inc a (Bundle.direction (base e f).q (base e f).r i g)) = _
  rw [spec_inc]
  rcases g with l|l <;> obtain ⟨⟨j,n⟩,rfl⟩ := Bundle.ix.surjective l
  · rw [Bundle.direction_left,Bundle.direction_left]
    split <;> simp [base,specialize,ResidualChart.row]
  · rw [Bundle.direction_right,Bundle.direction_right]
    split <;> simp [base,specialize,ResidualChart.row]

def qAt (a : V k → ℂ) := ResidualChart.row e (a ∘ Sum.inl)
def rAt (a : V k → ℂ) := ResidualChart.row f (a ∘ Sum.inr)

def col3 (a : V k → ℂ) :=
  (Bundle.packF ℂ).toLinearMap.comp (Bundle.columns (qAt e a) (rAt f a))

def proj15 : (G → ℂ) →ₗ[ℂ] Fin 15 → ℂ :=
  ((fr.inv.map (spec a)).submatrix Sum.inr id).mulVecLin

theorem split_mul (v : Bundle.H → ℂ) :
    fr.mat.map (spec a) *ᵥ v =
      col3 e f a (v ∘ Sum.inl) + lift15 e f fr (v ∘ Sum.inr) := by
  have hv : ∑ i, v (.inl i) • (Pi.single i 1 : Fin 3 → ℂ) = v ∘ Sum.inl := by
    funext i; simp [Pi.single_apply]
  rw [← hv,map_sum]
  funext g
  rw [Pi.add_apply,Finset.sum_apply,mulVec,dotProduct,Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.map_apply,column_at,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem tensor_proj (v : G → ℂ) :
    tensorAt e f a (lift15 e f fr (proj15 e f fr v)) = tensorAt e f a v := by
  have he := split_mul e f fr (fr.inv.map (spec a) *ᵥ v)
  rw [mulVec_mulVec,← Matrix.map_mul,fr.mat_inv,Matrix.map_one _ (map_zero _)
    (map_one _),one_mulVec] at he
  have hz (w) : tensorAt e f a (col3 e f a w) = 0 := by
    change Bundle.tensor _ _ ((Bundle.packF ℂ).symm (Bundle.packF ℂ
      (Bundle.columns (qAt e a) (rAt f a) w))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact Bundle.tensor_columns _ _ _
  have hh := congrArg (tensorAt e f a) he
  rw [map_add,hz,zero_add] at hh
  exact hh.symm

theorem tensor_lift_injective (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    Function.Injective ((tensorAt e f a).comp (lift15 e f fr)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let b := atBase a hl hr
  obtain ⟨i,j,hi,hj⟩ := pivots e f b
  let v := (Bundle.packF ℂ).symm (lift15 e f fr w)
  have hv : Bundle.tensor (qrow e b) (rrow f b) v = 0 := hw
  have eq (l s t : Fin 3) : (v l).1 s * rrow f b t = qrow e b s * (v l).2 t :=
    sub_eq_zero.mp (congrFun (congrFun (congrFun hv l) s) t)
  let c := fun l => (v l).2 j / rrow f b j
  have he : v = Bundle.columns (qrow e b) (rrow f b) c := by
    funext l
    have left (s) : (v l).1 s = c l * qrow e b s := by
      unfold c
      field_simp
      linear_combination eq l s j
    refine Prod.ext (funext left) ?_
    funext t
    change (v l).2 t = c l * rrow f b t
    apply mul_left_cancel₀ hi
    rw [← eq,left]
    ring
  have hc : col3 e f a c = lift15 e f fr w :=
    (congrArg (Bundle.packF ℂ) he.symm).trans ((Bundle.packF ℂ).apply_symm_apply _)
  let t := Sum.elim (-c) w
  have ht : fr.mat.map (spec a) *ᵥ t = 0 := by
    rw [split_mul]
    change col3 e f a (-c) + lift15 e f fr w = 0
    rw [map_neg,hc,neg_add_cancel]
  have hh := congrArg (fun r => fr.inv.map (spec a) *ᵥ r) ht
  rw [mulVec_mulVec,← Matrix.map_mul,fr.inv_mat,Matrix.map_one _ (map_zero _)
    (map_one _),one_mulVec,mulVec_zero] at hh
  exact funext fun j => congrFun hh (.inr j)

abbrev specialized := (matrix (system e f z p h) a fr).map (spec a)

theorem kernel_point (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0)
    (w : Fin 15 → ℂ) (hw : w ≠ 0) (hk : specialized e f z p h fr *ᵥ w = 0) :
    ∃ (P : ZeroSet e f z p) (c : ℂˣ), Matches a (basePoint e f z p P) ∧
      (ResidualChart.data e f z p P).2.2 = c.val • tensorAt e f a (lift15 e f fr w) := by
  let b := atBase a hl hr
  have h1 : b.q ≠ 0 := fun e => hl.choose_spec (congrFun e hl.choose)
  have h2 : b.r ≠ 0 := fun e => hr.choose_spec (congrFun e hr.choose)
  let Q : ProductBase k := (Projectivization.mk ℂ b.q h1,Projectivization.mk ℂ b.r h2)
  obtain ⟨l,hl'⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) _ h1
  obtain ⟨r,hr'⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) _ h2
  change l.val • b.q = Q.1.rep at hl'
  change r.val • b.r = Q.2.rep at hr'
  let T := tensorAt e f a (lift15 e f fr w)
  have hs (j) : T j ∈ Bundle.W (qrow e (point Q)) (rrow f (point Q)) := by
    change T j ∈ Bundle.W (ResidualChart.row e Q.1.rep) (ResidualChart.row f Q.2.rep)
    rw [← hl',← hr',map_smul,map_smul]
    rw [show Bundle.W (l.val • ResidualChart.row e b.q) (r.val • ResidualChart.row f b.r) = _ from Bundle.W_scale _ _ l r]
    exact ⟨(Bundle.packF ℂ).symm (lift15 e f fr w) j,rfl⟩
  let g : Bundle.E (qrow e (point Q)) (rrow f (point Q)) := fun l => ⟨_,hs l⟩
  have hz : ResidualChart.rows z p h x y T = 0 :=
    (geometry_matrix e f z p h fr hl hr w).symm.trans hk
  let v : Space e f z p Q := ⟨g,(ResidualChart.rows_zero e f z p h Q g).mp hz⟩
  have hv : v ≠ 0 := by
    intro H
    apply hw
    apply tensor_lift_injective e f fr hl hr
    rw [map_zero]
    exact (congrArg (fun t : Space e f z p Q => Bundle.includeE _ _ t.val) H).trans
      (map_zero _)
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) v hv
  refine ⟨⟨Q,Projectivization.mk ℂ v hv⟩,c,⟨l.val⁻¹,r.val⁻¹,?_,?_⟩,?_⟩
  · intro i
    change b.q i = _ * Q.1.rep i
    simp [← hl']
  · intro i
    change b.r i = _ * Q.2.rep i
    simp [← hr']
  · exact (congrArg (fun t : Space e f z p Q => Bundle.includeE _ _ t.val) hc.symm).trans
      (map_smul (Bundle.includeE _ _) c.val g)

variable [Finite (ZeroSet e f z p)]

theorem unique_match (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0)
    {w v : ZeroSet e f z p} (hw : Matches a (basePoint e f z p w))
    (hv : Matches a (basePoint e f z p v)) : w = v := by
  obtain ⟨s,t,hq,hr'⟩ := hw
  obtain ⟨l,r,hl',hr''⟩ := hv
  have hs : s ≠ 0 := by intro h; exact hl.choose_spec (by rw [hq,h,zero_mul])
  have ht : t ≠ 0 := by intro h; exact hr.choose_spec (by rw [hr',h,zero_mul])
  by_contra hn
  apply separated e f z p w v hn
  refine ⟨s⁻¹*l,t⁻¹*r,fun i => ?_,fun i => ?_⟩
  · change (basePoint e f z p w).q i = _ * (basePoint e f z p v).q i
    rw [mul_assoc,← hl',hq,inv_mul_cancel_left₀ hs]
  · change (basePoint e f z p w).r i = _ * (basePoint e f z p v).r i
    rw [mul_assoc,← hr'',hr',inv_mul_cancel_left₀ ht]

theorem rank_lower (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    14 ≤ (specialized e f z p h fr).rank := by
  let M := specialized e f z p h fr
  let N := LinearMap.ker M.mulVecLin
  have hd : Module.finrank ℂ N ≤ 1 := by
    by_cases hn : ∃ v : N, v ≠ 0
    · obtain ⟨v,hv⟩ := hn
      obtain ⟨P,c,hp,hc⟩ := kernel_point e f z p h fr hl hr v.val
        (fun he => hv (Subtype.ext he)) v.property
      apply finrank_le_one v
      intro u
      by_cases hu : u = 0
      · exact ⟨0,by rw [hu,zero_smul]⟩
      obtain ⟨Q,l,hq,hl'⟩ := kernel_point e f z p h fr hl hr u.val
        (fun he => hu (Subtype.ext he)) u.property
      obtain rfl := unique_match e f z p hl hr hp hq
      refine ⟨l.val⁻¹*c.val,Subtype.ext (tensor_lift_injective e f fr hl hr ?_)⟩
      change tensorAt e f a (lift15 e f fr (_ • v.val)) = _
      rw [map_smul,map_smul,mul_smul,← hc,hl',inv_smul_smul₀ l.ne_zero]
      rfl
    · push Not at hn
      exact finrank_le_one (0 : N) fun v => ⟨0,by rw [zero_smul,hn v]⟩
  have he := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,Module.finrank_fin_fun] at he
  change 14 ≤ M.rank
  change Module.finrank ℂ M.mulVecLin.ker ≤ 1 at hd
  omega

omit [Finite (ZeroSet e f z p)] in
theorem scaled_tensor (w : ZeroSet e f z p) (l r : ℂ)
    (hl : ∀ i, a (.inl i) = l * (point w.1).q i)
    (hr : ∀ i, a (.inr i) = r * (point w.1).r i) :
    tensorAt e f a (spec (ZeroCoordinates.scales l r) ∘ inc (ZeroCoordinates.scales l r) ∘
      cleared (vector e f z p h w)) = (l*r) • (ResidualChart.data e f z p w).2.2 := by
  have hq : a ∘ Sum.inl = l • (point w.1).q := funext hl
  have ht : a ∘ Sum.inr = r • (point w.1).r := funext hr
  have he : (ResidualChart.data e f z p w).2.2 =
      Bundle.tensor (qrow e (point w.1)) (rrow f (point w.1)) (lift e f z p w h) :=
    (lift_spec e f z p h w).1.symm
  rw [he]
  have hh : spec (ZeroCoordinates.scales l r) ∘ inc (ZeroCoordinates.scales l r) ∘
      cleared (vector e f z p h w) = fun g => aeval (ZeroCoordinates.scales l r)
        (cleared (vector e f z p h w) g) := funext fun g => spec_inc _ _
  rw [hh]
  unfold tensorAt
  rw [hq,ht,map_smul,map_smul]
  funext i j k
  simp [LinearMap.comp_apply,Bundle.tensor,Bundle.present,Bundle.packF,cleared,vector,
    ResidualChart.row,qrow,rrow,s,t,ZeroCoordinates.scales]
  ring

omit [Finite (ZeroSet e f z p)] in
theorem scale_nonzero (w : ZeroSet e f z p) (l r : ℂˣ)
    (hl : ∀ i, a (.inl i) = l.val * (point w.1).q i)
    (hr : ∀ i, a (.inr i) = r.val * (point w.1).r i)
    (hc : Compatible (Bigraded.eval (basePoint e f z p w)) a
      (ZeroCoordinates.scales l.val r.val)) :
    let b := ZeroCoordinates.scales l.val r.val
    let v := fiberCoords (system e f z p h) a fr (localMap hc)
      (inc b ∘ cleared (vector e f z p h w))
    residue (Local b) ∘ v ≠ 0 := by
  intro b v hz
  have hv : spec b ∘ v = 0 := by
    funext i
    by_contra hn
    exact (residue_ne_zero_iff_isUnit _).mpr ((spec_unit b (v i)).mp hn) (congrFun hz i)
  let u := inc b ∘ cleared (vector e f z p h w)
  have he : spec b ∘ v = proj15 e f fr (spec b ∘ u) := by
    funext i
    change spec b (∑ g, localMap hc (fr.inv (.inr i) g) * u g) =
      ∑ g, spec a (fr.inv (.inr i) g) * spec b (u g)
    simp only [map_sum,map_mul,spec_compat]
  rw [he] at hv
  have ht := tensor_proj e f fr (spec b ∘ u)
  rw [hv,map_zero,map_zero] at ht
  exact smul_ne_zero (mul_ne_zero l.ne_zero r.ne_zero) (ResidualChart.data_ne e f z p w)
    ((scaled_tensor e f z p h w l.val r.val hl hr).symm.trans ht.symm)
end Geometry

section Jets
open TrivSqZeroExt
abbrev Jet := TrivSqZeroExt ℂ ℂ
abbrev valueJet : Jet →+* ℂ := (fstHom ℂ ℂ ℂ).toRingHom

def tangent (t : ℂ) : Jet := (0,t)

theorem jet_mul (x y : Jet) :
    (x*y).snd = x.fst * y.snd + y.fst * x.snd := by
  rw [snd_mul]
  change _ + x.snd * y.fst = _
  rw [mul_comm x.snd]; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s v : E)
def jet (f : E → ℂ) : Jet := (f s, fderiv ℂ f s v)

theorem jet_add {f g : E → ℂ} (hf : DifferentiableAt ℂ f s)
    (hg : DifferentiableAt ℂ g s) :
    jet s v (fun t => f t + g t) = jet s v f + jet s v g := by
  ext
  · rfl
  · simp [jet,fderiv_fun_add hf hg]; rfl

theorem jet_mul_fun {f g : E → ℂ} (hf : DifferentiableAt ℂ f s)
    (hg : DifferentiableAt ℂ g s) :
    jet s v (fun t => f t * g t) = jet s v f * jet s v g := by
  ext
  · rfl
  · rw [jet_mul]
    simp [jet,fderiv_fun_mul hf hg]

theorem jet_sum {ι : Type} [Fintype ι] (f : ι → E → ℂ)
    (hf : ∀ i, DifferentiableAt ℂ (f i) s) :
    jet s v (fun t => ∑ i, f i t) = ∑ i, jet s v (f i) := by
  ext
  · rw [fst_sum]; rfl
  · rw [snd_sum]
    simp [jet,fderiv_fun_sum (fun i _ => hf i)]

variable {σ : Type} (b : E → σ → ℂ)

theorem jet_poly (hb : ∀ i, DifferentiableAt ℂ (fun t => b t i) s)
    (p : ZeroCoordinates.Poly σ) :
    DifferentiableAt ℂ (fun t => aeval (b t) p) s ∧
    jet s v (fun t => aeval (b t) p) = aeval (fun i => jet s v (fun t => b t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact ⟨differentiableAt_const _,by ext <;> simp [jet] <;> rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,by rw [jet_add _ _ hp.1 hq.1,hp.2,hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    exact ⟨hp.1.mul (hb i),by rw [jet_mul_fun _ _ hp.1 (hb i),hp.2]⟩

theorem jet_lift {a : σ → ℂ} (ha : b s = a)
    (hb : ∀ i, DifferentiableAt ℂ (fun t => b t i) s) :
    ∃ φ : Local a →+* Jet, (∀ r, valueJet (φ r) = spec a r) ∧
      ∀ p, φ (inc a p) = jet s v (fun t => aeval (b t) p) := by
  subst a
  let ψ : ZeroCoordinates.Poly σ →+* Jet := (aeval (fun i => jet s v (fun t => b t i))).toRingHom
  have hu (r : away (b s)) : IsUnit (ψ r.val) := by
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    change (aeval (fun i => jet s v (fun t => b t i)) r.val : Jet).fst ≠ 0
    rw [← (jet_poly s v b hb r.val).2]
    exact (away_iff _ _).mp r.property
  let φ : Local (b s) →+* Jet := IsLocalization.lift hu
  have he (p) : φ (inc (b s) p) = jet s v (fun t => aeval (b t) p) :=
    (IsLocalization.lift_eq hu p).trans (jet_poly s v b hb p).2.symm
  refine ⟨φ,?_,he⟩
  have eq : valueJet.comp φ = spec (b s) := by
    apply IsLocalization.ringHom_ext (away (b s))
    apply RingHom.ext; intro p
    change valueJet (φ (inc _ p)) = spec _ (inc _ p)
    rw [he,spec_inc]
    rfl
  exact DFunLike.congr_fun eq
end Jets

/-- Every pure first-order output can be attained over some infinitesimal base change. -/
def Covers {ι κ : Type} [Fintype κ] (ρ : A →+* ℂ) (M : Matrix ι κ A) :=
  ∀ y : ι → ℂ, ∃ φ : A →+* Jet, (∀ r, valueJet (φ r) = ρ r) ∧
    ∃ v : κ → Jet, M.map φ *ᵥ v = tangent ∘ y

section Cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ρ : A →+* ℂ} {M : Matrix ι κ A}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem Covers.reindex {ι' κ' : Type} [Fintype κ'] (hc : Covers ρ M)
    (i : ι' ≃ ι) (j : κ' ≃ κ) : Covers ρ (M.submatrix i j) := by
  intro y
  obtain ⟨φ,hφ,x,hx⟩ := hc (y ∘ i.symm)
  refine ⟨φ,hφ,x ∘ j,?_⟩
  funext l
  refine (Equiv.sum_comp j (fun c => φ (M (i l) c) * x c)).trans ?_
  simpa only [mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,Equiv.symm_apply_apply] using congrFun hx (i l)

theorem Covers.change (hc : Covers ρ M) (U : (Matrix ι ι A)ˣ) (V : (Matrix κ κ A)ˣ) :
    Covers ρ (U.val * M * V.val) := by
  intro y
  obtain ⟨φ,hφ,x,hx⟩ := hc (U.inv.map ρ *ᵥ y)
  refine ⟨φ,hφ,V.inv.map φ *ᵥ x,?_⟩
  rw [Matrix.map_mul,Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec
    x (V.val.map φ),← Matrix.map_mul,Units.val_inv,
    Matrix.map_one _ (map_zero φ) (map_one φ),one_mulVec,hx]
  have he : U.val.map ρ *ᵥ (U.inv.map ρ *ᵥ y) = y := by
    rw [mulVec_mulVec,← Matrix.map_mul,Units.val_inv,
      Matrix.map_one _ (map_zero ρ) (map_one ρ),one_mulVec]
  generalize hu : U.inv.map ρ *ᵥ y = v at he ⊢
  rw [← he]
  funext i
  change ∑ j, φ (U.val i j) * tangent (v j) = tangent (∑ j, ρ (U.val i j) * v j)
  have hfst (r) : (φ r).fst = ρ r := hφ r
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [TrivSqZeroExt.fst_mul]; exact mul_zero _
  · rw [TrivSqZeroExt.snd_sum]
    change _ = ∑ j, ρ (U.val i j) * v j
    exact Finset.sum_congr rfl fun j _ => by rw [jet_mul,hfst]; simp [tangent]
end Cover

/-- After elimination the first-order outputs in the lower block lie in the image of the specialized coefficient matrix. -/
theorem unit_factor {ρ : A →+* ℂ} (reflects : ∀ a, ρ a ≠ 0 → IsUnit a)
    (L : Block A 14 m 1) (hu : IsUnit L.toBlocks₁₁.det) (hc : Covers ρ L)
    (H : Matrix (Fin m) (Fin m) A) (x : Fin m → A) (hz : ∀ j, ρ (x j) = 0)
    (he : (fun i => schur L i 0) = H *ᵥ x) : IsUnit H.det := by
  have hc' := hc.change (rowChange L hu) (varChange L)
  rw [unit_eliminate L hu] at hc'
  have hs : Function.Surjective (H.map ρ).mulVec := by
    intro y
    obtain ⟨φ,hφ,v,hv⟩ := hc' (Sum.elim 0 y)
    have hfst (r) : (φ r).fst = ρ r := hφ r
    let b := v (.inr 0)
    refine ⟨fun j => (φ (x j) * b).snd,?_⟩
    funext i
    have hi : φ (schur L i 0) * b = tangent (y i) := by
      have e := congrFun hv (.inr i)
      simpa [mulVec,dotProduct,Fintype.sum_sum_type,b] using e
    have hg : schur L i 0 = ∑ j, H i j * x j := congrFun he i
    rw [hg,map_sum,Finset.sum_mul] at hi
    have hi' := congrArg TrivSqZeroExt.snd hi
    rw [TrivSqZeroExt.snd_sum] at hi'
    refine Eq.trans ?_ hi'
    rw [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,mul_assoc,jet_mul (φ (H i j)),TrivSqZeroExt.fst_mul,hfst,hfst,hz,
      zero_mul,zero_mul,add_zero]
    rfl
  apply reflects
  rw [ρ.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)).ne_zero

def rawMatrix (S : System k d) : Matrix (Fin d) G (R k) :=
  Matrix.of fun i g => S.L i (Pi.single g 1)

theorem frame_rows (S : System k d) (a : V k → ℂ)
    (fr : Frame (over (Local a) S.cols.c) (Fin 15)) :
    matrix S a fr * fr.inv.submatrix Sum.inr id = (rawMatrix S).map (inc a) := by
  let M := (rawMatrix S).map (inc a)
  have hz (i l) : (M * fr.mat) i (.inl l) = 0 := by
    rw [Matrix.mul_apply]
    simp only [M,Matrix.map_apply,rawMatrix,Matrix.of_apply,fr.col,over]
    change ∑ g, inc a (S.L i (Pi.single g 1)) * inc a (S.cols.c l g) = 0
    simp_rw [← map_mul,← map_sum,expand,S.zero,map_zero]
  have he : M * fr.mat * fr.inv = M := by rw [Matrix.mul_assoc,fr.mat_inv,Matrix.mul_one]
  refine Eq.trans ?_ he
  ext i g
  conv_rhs => rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

theorem covers_of_raw (S : System k d) (a : V k → ℂ)
    (fr : Frame (over (Local a) S.cols.c) (Fin 15))
    (hc : Covers (spec a) ((rawMatrix S).map (inc a))) :
    Covers (spec a) (matrix S a fr) := by
  rw [← frame_rows S a fr] at hc
  intro y
  obtain ⟨φ,hφ,v,hv⟩ := hc y
  rw [Matrix.map_mul,← mulVec_mulVec] at hv
  exact ⟨φ,hφ,_,hv⟩

section ChartJet
open ResidualSystem.Restricted ResidualChart
variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J x) (f : Param k J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)

theorem raw_apply (a : V k → ℂ) (u : G → ℂ) :
    ((rawMatrix (system e f z p h)).map (aeval a)) *ᵥ u =
      ResidualChart.rows z p h x y (tensorAt e f a u) := by
  funext i
  let L : ResidualSystem.Dual ℂ := (LinearMap.proj i).comp
    ((ResidualChart.rows z p h x y).comp (tensorAt e f a))
  change _ = L u
  rw [← expand L]
  rw [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  change aeval a ((base e f).row J (Base.tracks x) (Base.tracks y) (Base.tracks z)
    p (numbering J h i) (Pi.single g 1)) = _
  simp only [Base.row,Bundle.linearResidual,LinearMap.comp_apply,LinearMap.proj_apply,
    Bundle.restricted,LinearMap.pi_apply,Bundle.equations,Bundle.project,Bundle.evaluate,
    Bundle.tensor,Bundle.present,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_coe,
    Bundle.packF,Base.tracks,dotProduct,L,ResidualChart.rows,tensorAt]
  simp only [map_sum,map_sub,map_mul,base,specialize,aeval_C]
  have hh (j : Bundle.G) : MvPolynomial.eval a ((Pi.single g 1 : Bundle.G → R k) j) =
      (Pi.single g 1 : Bundle.G → ℂ) j := by
    by_cases e : j = g <;> simp [e]
  simp [hh,ResidualChart.row]

variable (c : ResidualChart.Chart k) (l r : ℂ)

def input (v : Vars k) : V k → ℂ :=
  Sum.elim (l • ResidualChart.left c v) (r • ResidualChart.right c v)

def coefficients (v : Vars k) : Bundle.Eighteen ℂ :=
  fun i => Bundle.liftFive c.2.2.2.1 (Bundle.flat ℂ (homog c.2.2.2.2 v.2.2) i)

def presentation (v : Vars k) : G → ℂ :=
  Bundle.packF ℂ fun i =>
    ((r * ResidualChart.row f (ResidualChart.right c v) c.2.2.2.1)⁻¹ • (coefficients c v i).1,
     (l * ResidualChart.row e (ResidualChart.left c v) c.2.2.1)⁻¹ • (coefficients c v i).2)

theorem present_eq (hl : l ≠ 0) (hr : r ≠ 0) (v : Vars k) :
    tensorAt e f (input c l r v) (presentation e f c l r v) =
      (ResidualChart.decode e f c v).2.2 := by
  have hq : input c l r v ∘ Sum.inl = l • ResidualChart.left c v := rfl
  have ht : input c l r v ∘ Sum.inr = r • ResidualChart.right c v := rfl
  unfold tensorAt presentation
  rw [hq,ht,map_smul,map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  funext i j k
  simp only [Bundle.tensor,Bundle.present,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
    smul_eq_mul,decode,write,normAt,coefficients,_root_.mul_inv_rev]
  field_simp

theorem diff_input (s : Vars k) (i : V k) :
    DifferentiableAt ℂ (fun v => input c l r v i) s := by
  cases i with
  | inl i => exact differentiableAt_pi.mp ((diff_left c (u := s)).const_smul l) i
  | inr i => exact differentiableAt_pi.mp ((diff_right c (u := s)).const_smul r) i

theorem diff_presentation (hl : l ≠ 0) (hr : r ≠ 0) (s : Vars k)
    (hs : Good e f c s) (g : G) :
    DifferentiableAt ℂ (fun v => presentation e f c l r v g) s := by
  have hq := differentiableAt_pi.mp (diff_linear (ResidualChart.row e)
    (diff_left c (u := s))) c.2.2.1
  have ht := differentiableAt_pi.mp (diff_linear (ResidualChart.row f)
    (diff_right c (u := s))) c.2.2.2.1
  apply differentiableAt_pi.mp _ g
  apply diff_linear (Bundle.packF ℂ).toLinearMap
  apply differentiableAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℂ (fun v => coefficients c v i) s :=
    diff_linear (Bundle.liftFive _) (differentiableAt_pi.mp
      (diff_linear (Bundle.flat ℂ).toLinearMap
        (diff_homog _ differentiableAt_id.snd.snd)) i)
  exact (((differentiableAt_const r).mul ht).inv (mul_ne_zero hr hs.2) |>.smul hd.fst).prodMk
    ((((differentiableAt_const l).mul hq).inv (mul_ne_zero hl hs.1)).smul hd.snd)

/-- A chart lift of the differential gives all pure first-order outputs for the original eighteen variables. -/
theorem chart_covers {a : V k → ℂ} (s : Vars k) (ha : input c l r s = a)
    (hl : l ≠ 0) (hr : r ≠ 0) (hs : Good e f c s)
    (hz : ResidualChart.residual e f c z p h s = 0)
    (hd : Function.Surjective (fderiv ℂ (ResidualChart.residual e f c z p h) s)) :
    Covers (spec a) ((rawMatrix (system e f z p h)).map (inc a)) := by
  intro y
  obtain ⟨v,hv⟩ := hd y
  obtain ⟨φ,hφ,he⟩ := jet_lift s v _ ha (diff_input c l r s)
  let M := rawMatrix (system e f z p h)
  let u := presentation e f c l r
  refine ⟨φ,hφ,fun g => jet s v (fun t => u t g),?_⟩
  funext i
  let q (g : G) (t : Vars k) := aeval (input c l r t) (M i g)
  have hq (g) := jet_poly s v _ (diff_input c l r s) (M i g)
  have hu (g) := diff_presentation e f c l r hl hr s hs g
  let R := ResidualChart.residual e f c z p h
  have eq : (fun t => ∑ g, q g t * u t g) = fun t => R t i := by
    funext t
    have hh := raw_apply e f z p h (input c l r t) (u t)
    rw [present_eq e f c l r hl hr] at hh
    exact congrFun hh i
  have hd' := hasFDerivAt_pi'.mp (hasFDerivAt_residual e f c z p h hs) i
  change ∑ g, φ (inc a (M i g)) * jet s v (fun t => u t g) = tangent (y i)
  simp_rw [he]
  have hj := jet_sum s v (fun g t => q g t * u t g)
    (fun g => (hq g).1.mul (hu g))
  rw [eq] at hj
  simp_rw [show ∀ g, jet s v (fun t => q g t * u t g) =
      jet s v (q g) * jet s v (fun t => u t g) from fun g =>
      jet_mul_fun s v (hq g).1 (hu g)] at hj
  refine hj.symm.trans ?_
  apply TrivSqZeroExt.ext
  · exact congrFun hz i
  · change fderiv ℂ (fun t => R t i) s v = y i
    rw [hd'.fderiv]
    exact congrFun hv i

theorem simple_covers {a : V k → ℂ} (fr : Split e f a) (w : ZeroSet e f z p)
    (hw : SimpleAt e f z p h w) (hl : l ≠ 0) (hr : r ≠ 0)
    (hl' : ∀ i, a (.inl i) = l * (point w.1).q i)
    (hr' : ∀ i, a (.inr i) = r * (point w.1).r i) :
    Covers (spec a) (matrix (system e f z p h) a fr) := by
  obtain ⟨c,hc⟩ := cover e f z p w
  let D := data e f z p w
  apply covers_of_raw
  apply chart_covers e f z p h c (l * D.1 c.1) (r * D.2.1 c.2.1) (encode f c D) _
    (mul_ne_zero hl hc.1) (mul_ne_zero hr hc.2.1) (good_encode e f c hc)
    (zero_encode e f c z p h w hc) (hw c hc).2
  have hq : left c (encode f c D) = normAt c.1 D.1 := restore _ _ hc.1
  have ht : right c (encode f c D) = normAt c.2.1 D.2.1 := restore _ _ hc.2.1
  unfold input
  rw [hq,ht,normAt,normAt,smul_smul,smul_smul,mul_inv_cancel_right₀ hc.1,
    mul_inv_cancel_right₀ hc.2.1]
  funext i
  cases i with
  | inl i => exact (hl' i).symm
  | inr i => exact (hr' i).symm
end ChartJet

section Assembly
variable {a : V k → ℂ} {b : V 0 → ℂ} {q : Point k}

theorem rank_le_of_lift (M : Matrix (Fin d) (Fin 15) (Local a))
    (hc : Compatible (Bigraded.eval q) a b) (v : Fin 15 → Local b)
    (hv : M.map (localMap hc) *ᵥ v = 0) (hn : residue (Local b) ∘ v ≠ 0) :
    (M.map (spec a)).rank ≠ 15 := by
  intro he
  have hz : M.map (spec a) *ᵥ (spec b ∘ v) = 0 := by
    funext i
    have h := congrArg (spec b) (congrFun hv i)
    simpa only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,spec_compat,
      Pi.zero_apply,map_zero,Function.comp_apply] using h
  have ht := rank15_kernel _ he _ hz
  apply hn
  funext i
  by_contra h
  exact (spec_unit b (v i)).mpr ((residue_ne_zero_iff_isUnit _).mp h) (congrFun ht i)

set_option maxHeartbeats 600000 in
theorem simple_exact (M : Matrix (Fin d) (Fin 15) (Local a))
    (hd : d = 14+2*k) (hc : Compatible (Bigraded.eval q) a b)
    (v : Fin 15 → Local b) (hv : M.map (localMap hc) *ᵥ v = 0)
    (hn : residue (Local b) ∘ v ≠ 0)
    (hr : 14 ≤ (M.map (spec a)).rank) (hs : Covers (spec a) M)
    (F : Row (Local a) 15 d) (hf : LinearRow F) (hm : Presents F M) :
    FixedExact F d (evaluation (localMap hc) v) := by
  have he : d = 2*k+14 := by omega
  clear hd
  subst d
  have h14 : (M.map (residue (Local a))).rank = 14 := by
    rw [← rank_spec]
    have hne := rank_le_of_lift M hc v hv hn
    have hle := (M.map (spec a)).rank_le_card_width
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨i,j,hu⟩ := unit_pivot (m := 2*k) (l := 1) M (Nat.add_comm _ _) rfl h14
  let L := M.submatrix i j
  have hv' : L.map (localMap hc) *ᵥ (v ∘ j) = 0 := by
    funext t
    exact (Equiv.sum_comp j (fun c => localMap hc (M (i t) c) * v c)).trans
      (congrFun hv (i t))
  have hn' : residue (Local b) ∘ (v ∘ j) ≠ 0 := by
    intro h
    apply hn
    funext c
    obtain ⟨l,rfl⟩ := j.surjective c
    exact congrFun h l
  obtain ⟨s,hs'⟩ := q.hq
  obtain ⟨t,ht⟩ := q.hr
  let R := localRow a (pointChart q s t hs' ht)
  have reg : Regular R (localMap hc) := regular_point hc _ _ _ _
  obtain ⟨H,hH⟩ := schur_factor L (localMap hc) hu (v ∘ j) hv' hn' R reg
  have hz (l) : spec a (R (unit _ l)) = 0 := by
    have h : R (unit _ l) ∈ RingHom.ker (localMap hc) := by
      rw [(quotient_spec R _ reg).2]
      exact Ideal.subset_span ⟨l,rfl⟩
    rw [← spec_compat a hc,RingHom.mem_ker.mp h,map_zero]
  have hU := unit_factor (fun r => (spec_unit a r).mp) L hu (hs.reindex i j) H _ hz hH
  exact rank14_exact M _ i j hu v hv hn R reg
    ((Matrix.isUnit_iff_isUnit_det _).mpr hU).unit hH F hf hm

theorem empty_exact [Subsingleton Y] (M : Matrix (Fin d) (Fin 15) (Local a))
    (ht : ∀ v, M.map (spec a) *ᵥ v = 0 → v = 0)
    (F : Row (Local a) 15 d) (hf : LinearRow F) (hm : Presents F M) (ε : Ext (Local a) 15 d → Y) :
    FixedExact F d ε := by
  have hr : (M.map (residue (Local a))).rank = 15 := by
    rw [← rank_spec]
    have h0 : LinearMap.ker (M.map (spec a)).mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr ((injective_iff_map_eq_zero _).mpr ht)
    have he := (M.map (spec a)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank,h0,finrank_bot,Nat.add_zero,Module.finrank_fin_fun] at he
    exact he
  have hd : 15 ≤ d := by
    have hh := (M.map (residue (Local a)))ᵀ.rank_le_width
    rwa [rank_transpose,hr] at hh
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at he
  subst d
  exact full_exact M hr F hf hm ε

end Assembly

section Second
open ResidualSystem.Restricted
variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param k J x) (f : Param k J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)
    [Finite (ZeroSet e f z p)]

/-- The specialization has full column rank away from projected zeros, including the empty system. -/
theorem no_match {a : V k → ℂ} (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0)
    (hn : ∀ w, ¬ Matches a (basePoint e f z p w)) :
    (second e f z p h).ExactOn (atPoint a) := by
  obtain ⟨fr⟩ := split_at e f a hl hr
  let S := system e f z p h
  let M := matrix S a fr
  have ht (v) (hv : M.map (spec a) *ᵥ v = 0) : v = 0 := by
    by_contra hne
    obtain ⟨w,_,hw,_⟩ := kernel_point e f z p h fr hl hr v hne hv
    exact hn w hw
  let h0 := no_points (basePoint e f z p) (14+2*(2-J.card)) a hn
  exact exactOn S a fr (basePoint e f z p) (vector e f z p h)
    (empty_exact M ht _ (linearRows S a fr) (row_formula S a fr) _) (by omega)

set_option maxHeartbeats 600000 in
theorem at_match (hk : k = 2-J.card) {a : V k → ℂ}
    (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0)
    (w : ZeroSet e f z p) (hw : Matches a (basePoint e f z p w))
    (hs : ResidualChart.SimpleAt e f z p h w) :
    (second e f z p h).ExactOn (atPoint a) := by
  obtain ⟨fr⟩ := split_at e f a hl hr
  let S := system e f z p h
  let M := matrix S a fr
  have hu : ∀ j, Matches a (basePoint e f z p j) → j = w :=
    fun _ hj => unique_match e f z p hl hr hj hw
  obtain ⟨l,r,hq,ht⟩ := hw
  have hn : l ≠ 0 := by intro H; exact hl.choose_spec (by rw [hq,H,zero_mul])
  have hm : r ≠ 0 := by intro H; exact hr.choose_spec (by rw [ht,H,zero_mul])
  have hc := compatible_eval (basePoint e f z p w) a l r hq ht
  have hv := scale_kernel S fr hc (vector e f z p h w) (eval_zero e f z p h w)
  have hnz := scale_nonzero e f z p h fr w (Units.mk0 l hn) (Units.mk0 r hm) hq ht hc
  have hd := simple_covers e f z p h l r fr w hs hn hm hq ht
  exact exactOn_of_eval S fr (basePoint e f z p) (vector e f z p h) w hc hu (by omega)
    (simple_exact M (by omega) hc _ hv hnz (rank_lower e f z p h fr hl hr) hd _
      (linearRows S a fr) (row_formula S a fr))

theorem second_exactOn (hk : k = 2-J.card)
    (hs : ∀ w, ResidualChart.SimpleAt e f z p h w)
    (a : V k → ℂ) (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    (second e f z p h).ExactOn (atPoint a) := by
  by_cases he : ∃ w, Matches a (basePoint e f z p w)
  · obtain ⟨w,hw⟩ := he
    exact at_match e f z p h hk hl hr w hw (hs w)
  · exact no_match e f z p h hl hr (not_exists.mp he)

theorem second_large (hk : k = 2-J.card)
    (hs : ∀ w, ResidualChart.SimpleAt e f z p h w) :
    Large (second e f z p h).ExactIn :=
  Seq.large_of_points _ (second_exactOn e f z p h hk hs)

end Second

open ResidualSystem.Restricted

variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param (2-J.card) J x) (f : Param (2-J.card) J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)

/-- Exactness at every point with both homogeneous coordinate blocks nonzero. -/
theorem finiteSimple_exactOn (hs : ResidualChart.FiniteSimple e f z p h)
    (a : V (2-J.card) → ℂ) (hl : ∃ i, a (.inl i) ≠ 0) (hr : ∃ j, a (.inr j) ≠ 0) :
    letI := hs.1
    (second e f z p h).ExactOn (atPoint a) := by
  let := hs.1
  exact second_exactOn e f z p h rfl hs.2 a hl hr

/-- The second sequence in all sufficiently large base bidegrees. -/
theorem finiteSimple_large (hs : ResidualChart.FiniteSimple e f z p h) :
    letI := hs.1
    Large (second e f z p h).ExactIn := by
  let := hs.1
  exact second_large e f z p h rfl hs.2

end Unlabeled.ZeroDegree
