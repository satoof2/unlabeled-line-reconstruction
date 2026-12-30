module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace Unlabeled.Bigraded
open MvPolynomial Module

abbrev D := ℤ × ℤ
abbrev I (k : ℕ) := Fin (k+1)
abbrev V (k : ℕ) := I k ⊕ I k
abbrev R (k : ℕ) := MvPolynomial (V k) ℂ
abbrev T := R 0
variable {k : ℕ}

structure Point (k : ℕ) where
  q : I k → ℂ
  r : I k → ℂ
  hq : ∃ i, q i ≠ 0
  hr : ∃ i, r i ≠ 0

def s : T := X (.inl 0)
def t : T := X (.inr 0)

def eval (z : Point k) : R k →ₐ[ℂ] T :=
  aeval (Sum.elim (fun i => z.q i • s) (fun i => z.r i • t))

theorem cyclic (z : Point k) : Function.Surjective (eval z) := by
  obtain ⟨i, hi⟩ := z.hq
  obtain ⟨j, hj⟩ := z.hr
  let g : T →ₐ[ℂ] R k := aeval (Sum.elim (fun _ => (z.q i)⁻¹ • X (.inl i))
    (fun _ => (z.r j)⁻¹ • X (.inr j)))
  have h : (eval z).comp g = AlgHom.id ℂ T := by
    ext a
    rcases a with a | a
    · obtain rfl : a = 0 := Fin.eq_zero a
      simp [g, eval, hi, s, smul_smul]
    · obtain rfl : a = 0 := Fin.eq_zero a
      simp [g, eval, hj, t, smul_smul]
  exact fun p => ⟨g p, DFunLike.congr_fun h p⟩

abbrev Exp (k : ℕ) := V k →₀ ℕ
def deg (e : Exp k) : D :=
  let p := Finsupp.sumFinsuppEquivProdFinsupp e
  (↑(p.1.sum (fun _ => id) : ℕ), ↑(p.2.sum (fun _ => id) : ℕ))

def indices (k n m : ℕ) :
    Sym (I k) n × Sym (I k) m ≃ {e : Exp k // deg e = (↑n,↑m)} :=
  (Equiv.prodCongr (Sym.equivNatSum _ _) (Sym.equivNatSum _ _)).trans
    (Equiv.subtypeProdEquivProd.symm.trans
      (Finsupp.sumFinsuppEquivProdFinsupp.subtypeEquiv (by
        intro e
        simp only [deg, Prod.mk.injEq, Nat.cast_inj])).symm)

def piece (k : ℕ) (u : D) : Submodule ℂ (R k) :=
  Submodule.span ℂ (Set.range ((basisMonomials (V k) ℂ) ∘ (Subtype.val : {e : Exp k // deg e = u} → Exp k)))

def H (k n : ℕ) := (n+k).choose k

theorem dim_piece (k n m : ℕ) :
    finrank ℂ (piece k (↑n,↑m)) = H k n * H k m := by
  let inst := Fintype.ofEquiv _ (indices k n m)
  unfold piece
  rw [finrank_span_eq_card ((basisMonomials (V k) ℂ).linearIndependent.comp
    _ Subtype.val_injective), ← Fintype.card_congr (indices k n m),
    Fintype.card_prod, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose]
  simp [I, H, show k+1+n-1 = n+k by omega, show k+1+m-1 = m+k by omega,
    Nat.choose_symm_add]

def shift (k : ℕ) (a u : D) := piece k (u+a)
def pointPiece (d : ℕ) := shift 0 (d,d)

theorem dim_point (d n m : ℕ) : finrank ℂ (pointPiece d (n,m)) = 1 := by
  have h := dim_piece 0 (n+d) (m+d)
  rw [Nat.cast_add, Nat.cast_add] at h
  exact h.trans (by simp [H])

example : finrank ℂ (pointPiece 1 (-1,-1)) = 1 := by
  exact dim_point 0 0 0

theorem negative (k : ℕ) (u : D) (h : u.1 < 0 ∨ u.2 < 0) : piece k u = ⊥ := by
  have he : IsEmpty {e : Exp k // deg e = u} := by
    constructor
    rintro ⟨e,rfl⟩
    unfold deg at h; dsimp only at h; omega
  simp [piece]

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

structure Grading (E : Type) [AddCommGroup E] [Module ℂ E] where
  part : D → Submodule ℂ E
  proj : D → E →ₗ[ℂ] E
  mem : ∀ u x, proj u x ∈ part u
  fix : ∀ u x, x ∈ part u → proj u x = x

def ZeroMap (G : Grading A) (L : Grading B) (f : A →ₗ[ℂ] B) :=
  ∀ u x, f (G.proj u x) = L.proj u (f x)

def kernel (G : Grading A) (f : A →ₗ[ℂ] B) (u : D) := G.part u ⊓ LinearMap.ker f
def image (L : Grading B) (f : A →ₗ[ℂ] B) (u : D) := L.part u ⊓ LinearMap.range f
def quotient (G : Grading A) (S : Submodule ℂ A) (u : D) := (G.part u).map S.mkQ

theorem preimage {G : Grading A} {L : Grading B} {f : A →ₗ[ℂ] B}
    (hf : ZeroMap G L f) {u : D} {y : B} (hy : y ∈ image L f u) :
    ∃ x ∈ G.part u, f x = y := by
  obtain ⟨h, x, rfl⟩ := hy
  exact ⟨_, G.mem u x, (hf u x).trans (L.fix u _ h)⟩

def gradedShift (k : ℕ) (a : D) : Grading (R k) where
  part := shift k a
  proj u := (basisMonomials (V k) ℂ).constr ℂ fun e =>
    if deg e = u+a then basisMonomials (V k) ℂ e else 0
  mem u x := by
    have hx : x ∈ Submodule.span ℂ (Set.range (basisMonomials (V k) ℂ)) := by
      rw [Basis.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      rw [Basis.constr_basis]
      split
      next h => exact Submodule.subset_span ⟨⟨i,h⟩, rfl⟩
      next => exact Submodule.zero_mem _
  fix u x hx := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨e,h⟩,rfl⟩ := hy
      simp only [Function.comp_apply, Basis.constr_basis, ite_eq_left h]
    | zero => exact map_zero _
    | add _ _ _ _ h g => rw [map_add, h, g]
    | smul _ _ _ h => rw [map_smul, h]

variable {J : Type}

def free (k : ℕ) (a : J → D) : Grading (J → R k) where
  part u := Submodule.pi Set.univ fun j => shift k (a j) u
  proj u := LinearMap.pi fun j =>
    ((gradedShift k (a j)).proj u).comp (LinearMap.proj j)
  mem u x j _ := (gradedShift k (a j)).mem u (x j)
  fix u _ h := funext fun j => (gradedShift k (a j)).fix u _ (h j trivial)

def components (k : ℕ) (a : J → D) (u : D) :
    (free k a).part u ≃ₗ[ℂ] ((j : J) → shift k (a j) u) where
  toFun x j := ⟨x.val j, x.property j trivial⟩
  invFun y := ⟨fun j => y j, fun j _ => (y j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_points (J : Type) [Fintype J] (d n m : ℕ) :
    finrank ℂ ((free 0 (fun _ : J => (d,d))).part (n,m)) = Fintype.card J := by
  have h : 0 < finrank ℂ (pointPiece d (n,m)) := by rw [dim_point]; exact Nat.one_pos
  let inst := Module.finite_of_finrank_pos h
  rw [(components _ _ _).finrank_eq]
  change finrank ℂ (J → pointPiece d (n,m)) = _
  rw [Module.finrank_pi_fintype]
  simp [dim_point]

/-- The polynomial 1 represents the formal generator s^(-d)t^(-d).
The shift lives in pointPiece, so restriction of scalars is independent of d. -/
abbrev pointModule (z : Point k) : Module (R k) T :=
  Module.compHom T (eval z).toRingHom

theorem generator (z : Point k) (x : T) :
    letI := pointModule z
    ∃ p : R k, p • (1 : T) = x := by
  obtain ⟨p,rfl⟩ := cyclic z x
  exact ⟨p, mul_one (eval z p)⟩

theorem dim_shift (k : ℕ) (a u : D) (n m : ℕ) (h : u+a = (↑n,↑m)) :
    finrank ℂ (shift k a u) = H k n * H k m := by
  unfold shift
  rw [h]
  exact dim_piece k n m

theorem dim_free [Fintype J] (k : ℕ) (a : J → D) (u : D) (n m : J → ℕ)
    (h : ∀ j, u+a j = (↑(n j),↑(m j))) :
    finrank ℂ ((free k a).part u) = ∑ j, H k (n j) * H k (m j) := by
  have hf (j : J) : 0 < finrank ℂ (shift k (a j) u) := by
    rw [dim_shift k _ _ _ _ (h j)]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_add_left _ _))
      (Nat.choose_pos (Nat.le_add_left _ _))
  let inst : ∀ j, Module.Finite ℂ (shift k (a j) u) :=
    fun j => Module.finite_of_finrank_pos (hf j)
  rw [(components _ _ _).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ => dim_shift k _ _ _ _ (h j)

theorem eval_Q (z : Point k) (i : I k) :
    eval z (X (.inl i)) = z.q i • s := by simp [eval]

theorem eval_R (z : Point k) (i : I k) :
    eval z (X (.inr i)) = z.r i • t := by simp [eval]

/-- For finite J the product realizes the direct sum. -/
abbrev pointsModule (z : J → Point k) : Module (R k) (J → T) :=
  Module.compHom (J → T) (RingHom.pi fun j => (eval (z j)).toRingHom)

theorem points_smul (z : J → Point k) (p : R k) (x : J → T) (j : J) :
    letI := pointsModule z
    (p • x) j = eval (z j) p * x j := rfl

end Unlabeled.Bigraded
