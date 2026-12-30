module

public import Unlabeled.Two
public import Unlabeled.OpenBox

@[expose] public noncomputable section

open MvPolynomial Matrix
open scoped MatrixGroups ComplexConjugate

namespace Unlabeled.RealLocus
open Zariski OpenBox

variable {σ τ : Type*}

/-- Equality of vanishing ideals also handles charts whose image is only locally closed. -/
theorem rationalChart [Finite τ] {S : Set (σ → ℂ)} {U : Set (σ → ℝ)}
    {num den : τ → MvPolynomial σ ℂ}
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (ho : IsOpen U) (hne : U.Nonempty) (hs : ofRealPi '' U ⊆ S) :
    vanishingIdeal ℂ (ratMap num den '' (ofRealPi '' U)) =
      vanishingIdeal ℂ (ratMap num den '' S) := by
  refine le_antisymm ?_ (vanishingIdeal_anti_mono (Set.image_mono hs))
  intro p hp
  obtain ⟨q,hq⟩ := pullsBackZeros_ratMap (num := num) hd p
  have hz : q = 0 := eq_zero_of_eval_ofRealPi_eq_zero_on_open ho hne fun x hx =>
    (hq _ (hs ⟨x,hx,rfl⟩)).2 (mem_vanishingIdeal.1 hp _ ⟨_,⟨x,hx,rfl⟩,rfl⟩)
  apply mem_vanishingIdeal.2
  rintro _ ⟨x,hx,rfl⟩
  exact (hq x hx).1 (by simp [hz])

def conjugate (x : σ → ℂ) := fun i => conj (x i)

def realPart (V : Set (σ → ℂ)) := {x ∈ V | conjugate x = x}

/-- Smooth graph coordinates at a real point. A local analytic graph over a coordinate
projection has these properties by restriction of its local homeomorphism. -/
structure GraphChart (V : Set (σ → ℂ)) (a : σ → ℂ) where
  coord : Fin (zdim V) → σ
  patch : Set (σ → ℂ)
  isOpen_patch : IsOpen patch
  mem : a ∈ patch
  inj : Set.InjOn (fun x => x ∘ coord) (V ∩ patch)
  open_image : ∀ W : Set (σ → ℂ), IsOpen W → W ⊆ patch →
    IsOpen ((fun x => x ∘ coord) '' (V ∩ W))

/-- Construct the chart directly from a local coordinate embedding. -/
def GraphChart.ofEmbedding {V P : Set (σ → ℂ)} {a : σ → ℂ}
    (e : Fin (zdim V) → σ) (hop : IsOpen P) (ha : a ∈ P)
    (he : Topology.IsOpenEmbedding (fun x : ↥(V ∩ P) => x.val ∘ e)) :
    GraphChart V a where
  coord := e
  patch := P
  isOpen_patch := hop
  mem := ha
  inj := by
    intro x hx y hy h
    have eq : (⟨x,hx⟩ : ↥(V ∩ P)) = ⟨y,hy⟩ := he.injective h
    exact congrArg Subtype.val eq
  open_image := by
    intro W hw hs
    have eq : (fun x => x ∘ e) '' (V ∩ W) =
        (fun x : ↥(V ∩ P) => x.val ∘ e) '' (Subtype.val ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨x,⟨hx,h⟩,rfl⟩
        exact ⟨⟨x,hx,hs h⟩,h,rfl⟩
      · rintro ⟨x,h,rfl⟩
        exact ⟨x.val,⟨x.property.1,h⟩,rfl⟩
    rw [eq]
    exact he.isOpenMap _ (hw.preimage continuous_subtype_val)

/-- The real locus in every ordinary neighborhood of a smooth real point is
Zariski dense in its irreducible component. -/
theorem smoothDense [Finite σ] {V W : Set (σ → ℂ)} {a : σ → ℂ}
    (hV : IsIrred V) (hc : Set.MapsTo conjugate V V)
    (ha : a ∈ realPart V) (g : GraphChart V a) (ho : IsOpen W) (hw : a ∈ W) :
    vanishingIdeal ℂ (realPart V ∩ W) = vanishingIdeal ℂ V := by
  have hcont : Continuous (conjugate (σ := σ)) :=
    continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
  let T := W ∩ (g.patch ∩ conjugate ⁻¹' g.patch)
  have ht : IsOpen T := ho.inter (g.isOpen_patch.inter (g.isOpen_patch.preimage hcont))
  let U := ofRealPi ⁻¹' ((fun x => x ∘ g.coord) '' (V ∩ T))
  have hu : IsOpen U := (g.open_image T ht (fun _ h => h.2.1)).preimage continuous_ofRealPi
  have hn : U.Nonempty := by
    refine ⟨fun i => (a (g.coord i)).re, a, ⟨ha.1, hw, g.mem, ?_⟩, ?_⟩
    · change conjugate a ∈ g.patch
      rw [ha.2]
      exact g.mem
    funext i
    have he : conj (a (g.coord i)) = a (g.coord i) := congrFun ha.2 _
    exact (Complex.conj_eq_iff_re.mp he).symm
  have ne : (realPart V ∩ W).Nonempty := ⟨a,ha,hw⟩
  refine (vanishingIdeal_eq_of_zdim_le hV ne
    (vanishingIdeal_anti_mono (fun _ h => h.1.1)) ((le_zdim_iff ne).2 ?_)).symm
  refine ⟨fun i => X (g.coord i), fun p hp =>
    eq_zero_of_eval_ofRealPi_eq_zero_on_open hu hn ?_⟩
  rintro y ⟨x,⟨hx,hxt⟩,he⟩
  change x ∘ g.coord = ofRealPi y at he
  have hf : conjugate x = x := by
    apply g.inj ⟨hc hx,hxt.2.2⟩ ⟨hx,hxt.2.1⟩
    funext i
    change conj ((x ∘ g.coord) i) = (x ∘ g.coord) i
    rw [he]
    simp [ofRealPi]
  rw [← he]
  have ep : polyMap (fun i => (X (g.coord i) : MvPolynomial σ ℂ)) x = x ∘ g.coord := by
    funext i
    exact eval_X _
  rw [← ep]
  exact hp x ⟨⟨hx,hf⟩,hxt.1⟩

abbrev cc : ℂ →+* ℂ := (starRingEnd ℂ)

def RealCamera (c : Camera ℂ) : Prop :=
  ∃ (M : Matrix (Fin 3) (Fin 4) ℂ) (h : M.rank = 3), Camera.mk' M h = c ∧ M.map cc = M

theorem realCamera_of_matrix (M : Matrix (Fin 3) (Fin 4) ℝ)
    (h : (M.map Complex.ofRealHom).rank = 3) :
    RealCamera (Camera.mk' (M.map Complex.ofRealHom) h) := by
  refine ⟨_,h,rfl,?_⟩
  ext i j
  exact Complex.conj_ofReal _

open Matrix.ProjGenLinGroup

theorem conjugate_camera {c d : Camera ℂ} (hc : RealCamera c) (hd : RealCamera d)
    (G : GL (Fin 4) ℂ) (h : mk G • c = d) :
    mk (GeneralLinearGroup.map cc G) • c = d := by
  obtain ⟨M,hM,rfl,eM⟩ := hc
  obtain ⟨N,hN,rfl,eN⟩ := hd
  rw [mk_smul_camera, Camera.smul_mk', Camera.mk'_eq_iff] at h ⊢
  obtain ⟨u,hu⟩ := h
  refine ⟨Units.map cc.toMonoidHom u, ?_⟩
  rw [← map_inv]
  change _ = M * (G⁻¹).val.map cc
  have eq := congrArg (fun A : Matrix (Fin 3) (Fin 4) ℂ => A.map cc) hu
  change (u • N).map cc = (M * (G⁻¹).val).map cc at eq
  rw [Matrix.map_mul, eM] at eq
  rw [← eq]
  ext i j
  change cc u.val * N i j = cc (u.val * N i j)
  rw [map_mul, show cc (N i j) = N i j from congrArg (fun A => A i j) eN]

theorem realRepresentative (G : GL (Fin 4) ℂ)
    (h : mk G = mk (GeneralLinearGroup.map cc G)) :
    ∃ H : GL (Fin 4) ℝ, mk (GeneralLinearGroup.map Complex.ofRealHom H) = mk G := by
  obtain ⟨u,hu⟩ := mk_eq_mk_iff.mp h
  have he (i j : Fin 4) : G.val i j * u.val = cc (G.val i j) := by
    have e := congrArg (fun A : GL (Fin 4) ℂ => A.val i j) hu
    change (G.val * Matrix.scalar (Fin 4) u.val) i j = cc (G.val i j) at e
    simpa using e
  obtain ⟨i,j,hij⟩ : ∃ i j, G.val i j ≠ 0 := by
    by_contra! hn
    exact G.det_ne_zero (by rw [show G.val = 0 by ext i j; exact hn i j, Matrix.det_zero])
  let v := (Units.mk0 _ hij)⁻¹
  let A := G * GeneralLinearGroup.scalar (Fin 4) v
  have ha (k l : Fin 4) : A.val k l = G.val k l / G.val i j := by
    change (G.val * Matrix.scalar (Fin 4) v.val) k l = _
    rw [div_eq_mul_inv]
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal]
    rfl
  let R := A.val.map Complex.re
  have er : R.map Complex.ofRealHom = A.val := by
    ext k l
    change ((A.val k l).re : ℂ) = A.val k l
    apply Complex.conj_eq_iff_re.mp
    change cc (A.val k l) = _
    rw [ha, map_div₀, ← he, ← he, mul_div_mul_right _ _ u.ne_zero]
  have hr : R.det ≠ 0 := by
    intro h0
    apply A.det_ne_zero
    rw [← er]
    exact (Complex.ofRealHom.map_det R).symm.trans (by rw [h0, map_zero])
  let H := GeneralLinearGroup.mkOfDetNeZero R hr
  have e : GeneralLinearGroup.map Complex.ofRealHom H = A := Units.ext er
  exact ⟨H, by rw [e]; simp [A, mk_scalar]⟩

/-- A real change of coordinates on the entire complexified scene, including the lines. -/
theorem descend {n : ℕ} {ι : Type*} {s t : Scene ℂ n ι} {i j : ι}
    (hd : (s.camera i).center ≠ (s.camera j).center)
    (si : RealCamera (s.camera i)) (sj : RealCamera (s.camera j))
    (ti : RealCamera (t.camera i)) (tj : RealCamera (t.camera j))
    {g : PGL(4, ℂ)} (h : g • s = t) :
    ∃ r : PGL(4, ℝ), ProjGenLinGroup.map Complex.ofRealHom r = g ∧
      ProjGenLinGroup.map Complex.ofRealHom r • s = t := by
  induction g using ProjGenLinGroup.induction_on with
  | mk G =>
    have e (k : ι) : mk G • s.camera k = t.camera k := congrFun (congrArg Scene.camera h) k
    obtain ⟨H,hH⟩ := realRepresentative G (smul_camera_pair_injective hd
      ((e i).trans (conjugate_camera si ti G (e i)).symm)
      ((e j).trans (conjugate_camera sj tj G (e j)).symm))
    exact ⟨mk H, by rw [map_mk,hH], by rw [map_mk,hH,h]⟩

end Unlabeled.RealLocus
