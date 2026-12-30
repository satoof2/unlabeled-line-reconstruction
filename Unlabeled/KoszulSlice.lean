module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Unlabeled.KoszulSlice

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

open Polynomial

theorem twoRows (x y a b : R) :
    C x * X * (C a * X^15) + C y * X * (C b * X^15) =
      C (x*a+y*b) * X^16 := by
  simp only [map_add, map_mul]
  ring

def strand (d t : ℕ) (a : R) : R[X] := C a * X^(d-t)

theorem strand_coeff (d t : ℕ) (a : R) :
    (strand d t a).coeff (d-t) = a := by simp [strand]

theorem absorb (k t : ℕ) (ht : t < 2*k) (x a : R) :
    C x * X * strand (14+2*k) (t+1) a = strand (14+2*k) t (x*a) := by
  unfold strand
  rw [show 14+2*k-t = 14+2*k-(t+1)+1 by omega, pow_succ, map_mul]
  ring

def subsets {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    Module.Basis (Finset I) R (ExteriorAlgebra R M) := b.ExteriorAlgebra

open CliffordAlgebra

abbrev boundary (f : Module.Dual R M) : Module.End R (ExteriorAlgebra R M) :=
  contractLeft (Q := 0) f

theorem sign (f : Module.Dual R M) (v : M) (a : ExteriorAlgebra R M) :
    boundary f (ι 0 v * a) = f v • a - ι 0 v * boundary f a :=
  contractLeft_ι_mul _ _ _

theorem square (f : Module.Dual R M) (a : ExteriorAlgebra R M) :
    boundary f (boundary f a) = 0 := contractLeft_contractLeft _ _

def rows (e : M ≃ₗ[R] M) : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M :=
  equivOfIsometry (Q₁ := (0 : QuadraticForm R M)) (Q₂ := 0) ⟨e, fun _ => rfl⟩

theorem rows_generator (e : M ≃ₗ[R] M) (v : M) :
    rows e (ι 0 v) = ι 0 (e v) := by
  change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.ι R v) = _
  exact ExteriorAlgebra.map_apply_ι _ _

theorem rows_chain (e : M ≃ₗ[R] M) (f : Module.Dual R M) (a : ExteriorAlgebra R M) :
    rows e (boundary (f.comp e.toLinearMap) a) = boundary f (rows e a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap => simp [boundary, contractLeft_algebraMap]
  | add _ _ h g => rw [map_add, map_add, map_add, map_add, h, g]
  | ι_mul v a h =>
    rw [sign, map_sub, map_smul, map_mul, map_mul, rows_generator, sign, h]
    rfl

def cone (D : Module.End R M) (f : R) (p : M × M) : M × M :=
  (D p.1 + f • p.2, -D p.2)

theorem cone_square (D : Module.End R M) (h : ∀ a, D (D a) = 0) (f : R) (p : M × M) :
    cone D f (cone D f p) = 0 := by simp [cone, h]

def embed (f : R) (p : M × M) : M × M := (f • p.1, p.2)

theorem embed_injective (f : R) (hf : Function.Injective (fun a : M => f • a)) :
    Function.Injective (embed (M := M) f) :=
  fun a b h => Prod.ext (hf (congrArg Prod.fst h)) (show (embed f a).2 = (embed f b).2 from congrArg Prod.snd h)

theorem kernel_chain (D : Module.End R M) (f : R) (p : M × M) :
    cone D f (embed f p) = embed f (cone D 1 p) := by simp [cone, embed, smul_add]

def homotopy (p : M × M) : M × M := (0, p.1)

theorem contract (D : Module.End R M) (p : M × M) :
    cone D 1 (homotopy p) + homotopy (cone D 1 p) = p := by
  ext <;> simp [cone, homotopy]

theorem zeroRow (D : Module.End R M) (p : M × M) :
    cone D 0 p = (D p.1, -D p.2) := by simp [cone]

/-- Lifting a boundary modulo the first row. The witness c records division
of the difference by f. The returned pair has the shifted exterior degrees. -/
theorem liftBoundary (D : Module.End R M) (h : ∀ a, D (D a) = 0)
    (f : R) (hf : Function.Injective (fun a : M => f • a))
    (a b u c : M) (cycle : D a + f • b = 0) (div : a - D u = f • c) :
    cone D f (u,c) = (a,b) := by
  have ha := sub_eq_iff_eq_add.mp div
  apply Prod.ext
  · exact (add_comm _ _).trans ha.symm
  · change -D c = b
    rw [ha, map_add, h, add_zero, map_smul] at cycle
    apply hf
    change f • (-D c) = f • b
    rw [smul_neg]
    exact (neg_eq_of_add_eq_zero_right cycle)

def slice (P : ℕ → ℕ → AddSubgroup M) (t m : ℕ) (p : M × M) : Prop :=
  p.1 ∈ P (t+1) m ∧ p.2 ∈ P t m

theorem cone_degree (P : ℕ → ℕ → AddSubgroup M) (D : Module.End R M) (f : R)
    (hD : ∀ i j a, a ∈ P (i+1) j → D a ∈ P i (j+1))
    (hf : ∀ i j a, a ∈ P i j → f • a ∈ P i (j+1))
    (t m : ℕ) (p : M × M) (hp : slice P (t+1) m p) :
    slice P t (m+1) (cone D f p) :=
  ⟨AddSubgroup.add_mem _ (hD _ _ _ hp.1) (hf _ _ _ hp.2),
   AddSubgroup.neg_mem _ (hD _ _ _ hp.2)⟩

theorem contraction_degree (P : ℕ → ℕ → AddSubgroup M) (f : R)
    (divide : ∀ i j a, f • a ∈ P i (j+1) → a ∈ P i j)
    (t m : ℕ) (p : M × M) (hp : slice P t (m+1) (embed f p)) :
    slice P (t+1) m (homotopy p) :=
  ⟨AddSubgroup.zero_mem _, divide _ _ _ hp.1⟩

theorem extraRows (d n : ℕ) (hd : 15+n = d) (s : Finset (Fin n)) :
    0 < d - s.card := by
  have h : s.card ≤ n := by simpa using Finset.card_le_univ s
  omega

variable {I : Type*}

theorem regularX : Function.Injective (fun a : I → R[X] => (X : R[X]) • a) := by
  intro a b h
  funext i
  apply Polynomial.ext
  intro n
  have eq : X * a i = X * b i := congrFun h i
  simpa [mul_comm, coeff_mul_X] using congrArg (fun p : R[X] => p.coeff (n+1)) eq

/-- Take the coefficient ring to be the polynomial ring in the remaining
variables. The quotient map on free coordinates takes constant terms. -/
theorem eliminateX (D : Module.End R[X] (I → R[X])) (h : ∀ a, D (D a) = 0)
    (a b u : I → R[X]) (cycle : D a + (X : R[X]) • b = 0)
    (modX : ∀ i, (a i).coeff 0 = (D u i).coeff 0) :
    ∃ c, cone D X (u,c) = (a,b) := by
  have hd : ∀ i, X ∣ (a - D u) i := by
    intro i
    rw [X_dvd_iff, Pi.sub_apply, coeff_sub, modX, sub_self]
  choose c hc using hd
  exact ⟨c, liftBoundary D h X regularX a b u c cycle (funext hc)⟩

end Unlabeled.KoszulSlice
