module

public import Unlabeled.Gram
public import Unlabeled.Lifts
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Ordered worlds, relabeling and camera recovery (Proposition 5) -/
@[expose] public noncomputable section
namespace Unlabeled.World
open Matrix GramChart Det Zariski MvPolynomial Topology
open scoped MatrixGroups LinearAlgebra.Projectivization Classical

variable {n m : ℕ}

theorem continuous_select {X A σ : Type*} (T : Atlas ℂ X A σ) (e : Fin m ↪ Fin n) :
    @Continuous _ _ (T.pi (Fin n)).topology (T.pi (Fin m)).topology
      (fun w : Fin n → X => w ∘ e) := by
  let := (T.pi (Fin n)).topology
  let := (T.pi (Fin m)).topology
  refine continuous_def.mpr fun U hU => (T.pi (Fin n)).isOpen_iff.mpr fun a => ?_
  let f : Fin m × σ → MvPolynomial (Fin n × σ) ℂ := fun k => MvPolynomial.X (e k.1,k.2)
  have eq : (T.pi (Fin n)).chart a ⁻¹' ((fun w : Fin n → X => w ∘ e) ⁻¹' U) =
      polyMap f ⁻¹' ((T.pi (Fin m)).chart (a ∘ e) ⁻¹' U) := by
    have h (x : Fin n × σ → ℂ) : polyMap f x = fun k => x (e k.1,k.2) := by
      ext; simp [polyMap,f]
    ext x
    simp only [Set.mem_preimage,h]
    rfl
  rw [eq]
  obtain ⟨S,he⟩ := isOpen_zariski_iff.mp ((T.pi (Fin m)).isOpen_iff.mp hU (a ∘ e))
  rw [he]
  refine isOpen_zariski_iff.mpr ⟨(aeval f) '' S,?_⟩
  ext x
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← eval_polyMap]

theorem generic_select (e : Fin m ↪ Fin n) {U : Set (World ℂ m)}
    (h : GenericOn ((lineAtlas ℂ).pi (Fin m)).topology U Set.univ) :
    GenericOn ((lineAtlas ℂ).pi (Fin n)).topology {w | w ∘ e ∈ U} Set.univ := by
  apply h.preimage_of_dominant (continuous_select (lineAtlas ℂ) e) (Set.subset_univ _)
  apply Set.Subset.trans _ (@subset_closure _ ((lineAtlas ℂ).pi (Fin m)).topology _)
  intro w _
  exact ⟨Function.extend e w (fun _ => exampleLine (0 : ℂ)),Set.mem_univ _,funext fun i =>
    e.injective.extend_apply _ _ i⟩

private theorem commutes {L : Line ℂ} {A : M ℂ}
    (hb : L.IsBasis ((graph A).col 0) ((graph A).col 1))
    {G : GL (Fin 4) ℂ} {S : GL (Fin 2) ℂ} (he : G.val = diag2 S.val S.val)
    (h : G • L = L) : A * S.val = S.val * A := by
  obtain ⟨B,hB⟩ := restrict_frame (P := graph A) hb G h
  rw [he,graph,diag_stack,stack_mul,mul_one,one_mul] at hB
  have eq := congrArg up hB
  simp only [up_stack] at eq
  simpa only [low_stack,← eq] using (congrArg low hB).symm

private theorem scalar_diag {G : GL (Fin 4) ℂ} {c : ℂ}
    (he : G.val = diag2 (c • 1) (c • 1)) :
    Matrix.ProjGenLinGroup.mk G = 1 := by
  have eq : G.val = c • (1 : W ℂ) := by
    rw [he]
    ext i j
    obtain ⟨i,rfl⟩ := split.surjective i
    obtain ⟨j,rfl⟩ := split.surjective j
    cases i <;> cases j <;> simp [diag2,join,Matrix.one_apply]
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at eq
    exact G.ne_zero eq
  have h : G = Matrix.GeneralLinearGroup.scalar (Fin 4) (Units.mk0 c hc) := by
    apply Units.ext
    rw [eq,Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [h,Matrix.ProjGenLinGroup.mk_scalar]

theorem five_stabilizer {w : World ℂ 5} (hw : Good (Function.Embedding.refl _) w)
    (g : PGL(4,ℂ)) (h : ∀ i, g • w i = w i) : g = 1 := by
  obtain ⟨x,N,hb,hr⟩ := hw
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  let D := N.G * G * N.G⁻¹
  have fix (i : Fin 5) : D • (N.G • w i) = N.G • w i := by
    have hi : G • w i = w i := h i
    rw [show D = N.G * G * N.G⁻¹ from rfl,mul_smul,inv_smul_smul,mul_smul,hi]
  have b (i : Fin 5) : (N.G • w i).IsBasis ((N.shape i).col 0) ((N.shape i).col 1) :=
    N.basis hb i
  have b' (i : Fin 5) (hi : i ≠ 0) :
      (N.G • w i).IsBasis ((graph (N.A i)).col 0) ((graph (N.A i)).col 1) := by
    simpa [Normalized.shape,hi] using b i
  have b1 := b' 1 (by decide)
  have b2 := b' 2 (by decide)
  rw [show N.A 1 = 0 from N.second] at b1
  rw [show N.A 2 = 1 from N.third] at b2
  obtain ⟨S,he⟩ := stabilizer_three (L₀ := N.G • w 0) (by
    simpa [Normalized.shape] using b 0) b1 b2 D (fix 0) (fix 1) (fix 2)
  obtain ⟨c,hc⟩ := GramConjugacy.scalar_of_commute_pair (N.A 3) (N.A 4) S.val hr.1 hr.2
    (commutes (b' 3 (by decide)) he (fix 3)) (commutes (b' 4 (by decide)) he (fix 4))
  rw [hc] at he
  have hD := scalar_diag he
  unfold D at hD
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at hD
  exact mul_left_cancel (hD.trans (mul_one _).symm)

abbrev VA (n : ℕ) := viewAtlas ℂ n
abbrev WA (n : ℕ) := (lineAtlas ℂ).pi (Fin n)
abbrev View (n : ℕ) := Fin n → ImageLine ℂ

def selectView (e : Fin m ↪ Fin n) (p : View n) : View m := p ∘ e

theorem continuous_view (e : Fin m ↪ Fin n) :
    @Continuous _ _ (VA n).topology (VA m).topology (selectView e) :=
  continuous_select (projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ))) e

theorem project_world {w : World ℂ n} (hw : (validCameras w).Nonempty)
    (e : Fin m ↪ Fin n) :
    @closure _ (VA m).topology (selectView e '' worldVariety w) =
      worldVariety (w ∘ e) := by
  have eq : selectView e '' worldViewImage w = worldViewImageOn (w ∘ e) (validCameras w) := by
    ext v
    constructor
    · rintro ⟨_,⟨c,hv,rfl⟩,rfl⟩
      exact ⟨c,hv.select e,⟨c,rfl,hv⟩,rfl⟩
    · rintro ⟨c,_,⟨d,hd,hv⟩,rfl⟩
      obtain rfl : d = c := Camera.ext hd
      exact ⟨hv.ordered,⟨_,hv,rfl⟩,rfl⟩
  rw [← closure_image_of_dense (continuous_view e)
    (subset_worldViewImage_worldVariety w) (show worldVariety w ⊆
      @closure _ (VA n).topology (worldViewImage w) from subset_rfl),eq]
  exact closure_worldViewImageOn _ (isOpen_validCameras _) hw

def FiveGood (w : World ℂ n) := ∀ e : Fin 5 ↪ Fin n, Good (Function.Embedding.refl _) (w ∘ e)
def SixGood (w : World ℂ n) := ∀ e : Fin 6 ↪ Fin n, w ∘ e ∈ Gram.U

theorem generic_five (n : ℕ) :
    GenericOn (WA n).topology {w | FiveGood w} Set.univ :=
  (GenericOn.iInter irreducible_world (fun e : Fin 5 ↪ Fin n =>
    generic_select e generic_normalized_five)).mono fun _ h e => Set.mem_iInter.mp h.2 e

theorem generic_six (n : ℕ) :
    GenericOn (WA n).topology {w | SixGood w} Set.univ :=
  (GenericOn.iInter irreducible_world (fun e : Fin 6 ↪ Fin n =>
    generic_select e Gram.generic_gram_world)).mono fun _ h e => Set.mem_iInter.mp h.2 e

theorem glue {w w' : World ℂ n} (hn : 6 ≤ n) (hw : FiveGood w)
    (h : ∀ e : Fin 6 ↪ Fin n, ∃ g : PGL(4,ℂ), ∀ i, g • w (e i) = w' (e i)) :
    ∃ g : PGL(4,ℂ), ∀ i, g • w i = w' i := by
  let f : Fin 5 ↪ Fin n := Fin.castLEEmb (by omega)
  let a : Fin n := ⟨5,hn⟩
  have ha : a ∉ Set.range f := by
    rintro ⟨i,hi⟩
    have he : i.val = 5 := congrArg Fin.val hi
    omega
  obtain ⟨g,hg⟩ := h (Fin.Embedding.snoc f ha)
  have base (i : Fin 5) : g • w (f i) = w' (f i) := by
    simpa only [Fin.Embedding.snoc_castSucc] using hg i.castSucc
  refine ⟨g,fun j => ?_⟩
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    exact base i
  obtain ⟨k,hk⟩ := h (Fin.Embedding.snoc f hj)
  have he : k⁻¹ * g = 1 := by
    apply five_stabilizer (hw f)
    intro i
    rw [mul_smul,inv_smul_eq_iff]
    change g • w (f i) = k • w (f i)
    rw [base]
    simpa only [Fin.Embedding.snoc_castSucc] using (hk i.castSucc).symm
  obtain rfl : k = g := inv_mul_eq_one.mp he
  simpa only [Fin.Embedding.snoc_last] using hk (Fin.last 5)

/-! Two evaluations share the last edge. Cancellation gives a four-position
invariant, so no finite-order multiplier needs to be chosen. -/
section Ratio
variable {R : Type*} [CommRing R]

def first (x : Frames R) := edge x 0 1 * edge x 2 3
def second (x : Frames R) := edge x 0 2 * edge x 1 3
def delta (x y : Frames R) := first x * second y - second x * first y

private theorem two_matchings (x : Frames ℂ) :
    (SixPerm.cameraMatrix (standard (K := ℂ)) x).det = first x * edge x 4 5 ∧
    (SixPerm.cameraMatrix (standard ∘ (Equiv.swap (1 : Fin 6) 2).symm) x).det =
      second x * edge x 4 5 := by
  constructor
  · have h := matching x 1
    rw [Fin.prod_univ_three] at h
    exact h
  · have h := matching x (Equiv.swap 1 2)
    rw [Fin.prod_univ_three] at h
    exact h

theorem delta_zero {w v : World ℂ 6} {x y : Frames ℂ}
    (hw : SixPosition w) (hv : SixPosition v)
    (hx : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hy : ∀ i, (v i).IsBasis (y i 0) (y i 1))
    (he : worldVariety w = worldVariety v) : delta x y = 0 := by
  obtain ⟨c,_,hc⟩ := det_proportional hw hv hx hy he
  have evals (h : Reps6 ℂ) : (SixPerm.cameraMatrix h y).det =
      (SixPerm.cameraMatrix h x).det * c := by
    have t := congrArg (eval (fun j : DetHypersurface.Block => h j.1 j.2)) hc
    rw [eval_detPoly,map_mul,eval_detPoly,eval_C] at t
    exact t
  have ha := evals standard
  have hb := evals (standard ∘ (Equiv.swap (1 : Fin 6) 2).symm)
  rw [(two_matchings y).1,(two_matchings x).1] at ha
  rw [(two_matchings y).2,(two_matchings x).2] at hb
  apply mul_right_cancel₀ (hv.skew hy 4 5 (by decide))
  rw [delta,sub_mul,mul_assoc,mul_assoc (second x),ha,hb,zero_mul]
  ring

def affine (v : Vars n → R) : Family R n :=
  fun i => ![lineU 1 (fun k => v (i,k)),lineV 1 (fun k => v (i,k))]

private theorem map_edge {S : Type*} [CommRing S] (f : R →+* S) (e : Fin 6 ↪ Fin n)
    (v : Vars n → R) (i j : Fin 6) :
    f (edge (affine v ∘ e) i j) = edge (affine (f ∘ v) ∘ e) i j := by
  have ev (l : Fin n) (s : Fin 2) : f ∘ affine v l s = affine (f ∘ v) l s := by
    fin_cases s
    · exact map_lineU f 1 (fun k => v (l,k))
    · exact map_lineV f 1 (fun k => v (l,k))
  rw [edge,edge,RingHom.map_det]
  apply congrArg Matrix.det
  ext r k
  exact congrFun (ev (e (if (bases.symm r).1 = 0 then i else j)) (bases.symm r).2) k

private def sampleVars (z : Fin n → ℂ) (t : Vars n) := if t.2.1 = t.2.2 then z t.1 else 0

private theorem sample_edge (z : Fin n → ℂ) (e : Fin 6 ↪ Fin n) (i j : Fin 6) :
    edge (affine (sampleVars z) ∘ e) i j = (z (e i) - z (e j))^2 := by
  let A : GramEvaluation.Triple ℂ := ![z (e i) • 1,z (e j) • 1,0]
  have ei : (affine (sampleVars z) ∘ e) i = GramEvaluation.graphFrames A 3 := by
    ext s l
    fin_cases s <;> fin_cases l <;>
      simp [affine,sampleVars,lineU,lineV,GramEvaluation.graphFrames,
        GramEvaluation.upper,GramEvaluation.lower,A,Matrix.one_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  have ej : (affine (sampleVars z) ∘ e) j = GramEvaluation.graphFrames A 4 := by
    ext s l
    fin_cases s <;> fin_cases l <;>
      simp [affine,sampleVars,lineU,lineV,GramEvaluation.graphFrames,
        GramEvaluation.upper,GramEvaluation.lower,A,Matrix.one_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  rw [edge_join,ei,ej,← edge_join,GramEvaluation.edge_graph _ _ _ (by decide) (by decide)]
  simp [GramEvaluation.lower,A,det_fin_two,sq]

/-- Position zero on the left does not enter the four-position invariant on the right. -/
def Outside (e f : Fin 6 ↪ Fin n) :=
  ∀ i : Fin 6, i.val < 4 → f i ≠ e 0

private theorem delta_witness {e f : Fin 6 ↪ Fin n} (ho : Outside e f) :
    ∃ v : Vars n → ℂ, delta (affine v ∘ e) (affine v ∘ f) ≠ 0 := by
  let z (i : Fin n) : ℂ := if i = e 0 then (e 1).val else i.val
  have ze (i : Fin 6) (hi : i ≠ 0) : z (e i) = (e i).val := by
    simp [z,e.injective.eq_iff,hi]
  have zf (i : Fin 6) (hi : i.val < 4) : z (f i) = (f i).val := by simp [z,ho i hi]
  have same : z (e 0) = z (e 1) := by simp [z]
  have nz (a : Fin 6 ↪ Fin n) (i j : Fin 6) (h : i ≠ j) :
      ((a i).val : ℂ) - (a j).val ≠ 0 := by
    rw [sub_ne_zero]
    exact fun he => h (a.injective (Fin.ext (Nat.cast_injective he)))
  refine ⟨sampleVars z,?_⟩
  simp only [delta,first,second,sample_edge,same,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_sub,neg_ne_zero]
  rw [ze 1 (by decide),ze 2 (by decide),ze 3 (by decide),
    zf 0 (by decide),zf 1 (by decide),zf 2 (by decide),zf 3 (by decide)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nz e 1 2 (by decide)))
    (pow_ne_zero _ (nz e 1 3 (by decide)))) (mul_ne_zero
      (pow_ne_zero _ (nz f 0 1 (by decide))) (pow_ne_zero _ (nz f 2 3 (by decide))))

def Distinguishes (w : World ℂ n) (e f : Fin 6 ↪ Fin n) :=
  ∃ x : Family ℂ n, (∀ i, (w i).IsBasis (x i 0) (x i 1)) ∧ delta (x ∘ e) (x ∘ f) ≠ 0

theorem generic_distinguishes {e f : Fin 6 ↪ Fin n} (ho : Outside e f) :
    GenericOn (WA n).topology {w | Distinguishes w e f} Set.univ := by
  apply (WA n).genericOn_of_chart_genericIn (fun _ => 1)
  let p : MvPolynomial (Vars n) ℂ := delta (affine X ∘ e) (affine X ∘ f)
  have ev (v : Vars n → ℂ) : eval v p = delta (affine v ∘ e) (affine v ∘ f) := by
    simp only [p,delta,first,second,map_sub,map_mul,map_edge,eval_comp_X]
  obtain ⟨v,hv⟩ := delta_witness ho
  refine ⟨p,notMem_vanishingIdeal.mpr ⟨v,Set.mem_univ _,by rwa [ev]⟩,?_⟩
  intro u _ hu
  exact ⟨affine u,fun i => lineChart_isBasis 1 (fun k => u (i,k)),by rwa [ev] at hu⟩

end Ratio

def Separates (w : World ℂ n) := ∀ e f : Fin 6 ↪ Fin n, Outside e f → Distinguishes w e f

theorem generic_separates (n : ℕ) :
    GenericOn (WA n).topology {w | Separates w} Set.univ := by
  let I := {t : (Fin 6 ↪ Fin n) × (Fin 6 ↪ Fin n) // Outside t.1 t.2}
  have h := GenericOn.iInter irreducible_world fun t : I => generic_distinguishes t.property
  exact h.mono fun _ hw e f he => Set.mem_iInter.mp hw.2 ⟨(e,f),he⟩

def General (w : World ℂ n) := FiveGood w ∧ SixGood w ∧ Separates w

theorem generic_world (n : ℕ) : GenericOn (WA n).topology {w | General w} Set.univ :=
  GenericOn.inter irreducible_world (generic_five n)
    (GenericOn.inter irreducible_world (generic_six n) (generic_separates n))

theorem General.injective {w : World ℂ n} (hw : General w) (hn : 6 ≤ n) : Function.Injective w := by
  intro i j he
  by_contra hij
  let e : Fin 6 ↪ Fin n := Fin.castLEEmb hn
  let a := e.trans (Equiv.swap (e 0) i).toEmbedding
  have ha : a 0 = i := by simp [a]
  let b := a.trans (Equiv.swap (a 1) j).toEmbedding
  have hb : b 0 = i := by
    change Equiv.swap (a 1) j (a 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (a.injective.ne (by decide)) (ha ▸ hij : a 0 ≠ j),ha]
  have hc : b 1 = j := by simp [b]
  have eq : (w ∘ b) 0 = (w ∘ b) 1 := by simp [hb,hc,he]
  exact (by decide : (0 : Fin 6) ≠ 1) ((hw.2.1 b).1.injective eq)

theorem General.cameras {w : World ℂ n} (hw : General w) (hn : 6 ≤ n) :
    (validCameras w).Nonempty := (validCameras_nonempty_iff w).mpr (hw.injective hn)

theorem ordered_equiv {w v : World ℂ n} (hn : 6 ≤ n) (hw : General w) (hv : General v)
    (he : worldVariety w = worldVariety v) : ∃ g : PGL(4,ℂ), ∀ i, g • w i = v i := by
  refine glue hn hw.1 fun e =>
    Gram.ordered_six_equiv_of_worldVariety_eq (hw.2.1 e) (hv.2.1 e) ?_
  change worldVariety (w ∘ e) = worldVariety (v ∘ e)
  rw [← project_world (hw.cameras hn),← project_world (hv.cameras hn),he]

private theorem reorder_outside {e f : Fin 6 ↪ Fin n} (hne : e ≠ f) :
    ∃ p : Equiv.Perm (Fin 6), Outside (p.toEmbedding.trans e) (p.toEmbedding.trans f) := by
  obtain ⟨j,hj⟩ : ∃ j, f j ≠ e j := by
    by_contra! h
    exact hne (Function.Embedding.ext fun i => (h i).symm)
  let a := Equiv.swap (0 : Fin 6) j
  have ha : a 0 = j := Equiv.swap_apply_left _ _
  by_cases hex : ∃ k, f (a k) = e j
  · obtain ⟨k,hk⟩ := hex
    have hk0 : k ≠ 0 := by rintro rfl; rw [ha] at hk; contradiction
    let b := Equiv.swap k (5 : Fin 6)
    have hb : b 0 = 0 := Equiv.swap_apply_of_ne_of_ne hk0.symm (by decide)
    refine ⟨b.trans a,?_⟩
    intro i hi
    change f (a (b i)) ≠ e (a (b 0))
    rw [hb,ha,← hk]
    intro he
    have h5 : b i = b 5 := (a.injective (f.injective he)).trans (Equiv.swap_apply_right k 5).symm
    have := b.injective h5
    omega
  · refine ⟨a,fun i _ => ?_⟩
    change f (a i) ≠ e (a 0)
    rw [ha]
    exact fun h => hex ⟨i,h⟩

theorem distinct_six {w : World ℂ n} (hw : General w) {e f : Fin 6 ↪ Fin n}
    (hne : e ≠ f) : worldVariety (w ∘ e) ≠ worldVariety (w ∘ f) := by
  intro he
  obtain ⟨p,ho⟩ := reorder_outside hne
  let a := p.toEmbedding.trans e
  let b := p.toEmbedding.trans f
  obtain ⟨x,hx,hd⟩ := hw.2.2 a b ho
  apply hd
  refine delta_zero (hw.2.1 a).1 (hw.2.1 b).1 (fun i => hx (a i)) (fun i => hx (b i)) ?_
  change worldVariety ((w ∘ e) ∘ p.toEmbedding) = worldVariety ((w ∘ f) ∘ p.toEmbedding)
  rw [← project_world (camera_nonempty (hw.2.1 e).1),
    ← project_world (camera_nonempty (hw.2.1 f).1),he]

theorem perm_trivial {w : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    (σ : LinePerm n) (hs : ∀ p ∈ worldVariety w, p ∘ σ ∈ worldVariety w) : σ = 1 := by
  have eq : selectView σ.toEmbedding '' worldVariety w = worldVariety w := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact hs p hp
    · intro p hp
      have recMem (j : ℕ) : p ∘ (σ ^ j) ∈ worldVariety w := by
        induction j with
        | zero => simpa
        | succ j ih => rw [pow_succ]; exact hs _ ih
      refine ⟨_,recMem (orderOf σ - 1),?_⟩
      change p ∘ ⇑(σ ^ (orderOf σ - 1) * σ) = p
      rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos σ),pow_orderOf_eq_one]
      rfl
  ext i
  let a : Fin 6 ↪ Fin n := Fin.castLEEmb hn
  let e := a.trans (Equiv.swap (a 0) i).toEmbedding
  have he : e 0 = i := by simp [e]
  have es : e = e.trans σ.toEmbedding := by
    by_contra h
    apply distinct_six hw h
    rw [← project_world (hw.cameras hn),← project_world (hw.cameras hn)]
    have im : selectView (e.trans σ.toEmbedding) '' worldVariety w =
        selectView e '' (selectView σ.toEmbedding '' worldVariety w) := by
      rw [Set.image_image]; rfl
    rw [im,eq]
  have hi : e 0 = σ (e 0) := DFunLike.congr_fun es 0
  rw [he] at hi
  exact congrArg Fin.val hi.symm

theorem generic_assignment {w : World ℂ n} (hn : 6 ≤ n) (hw : General w) :
    GenericOn (VA n).topology {p | ∀ σ : LinePerm n, p ∘ σ ∈ worldVariety w → σ = 1}
      (worldVariety w) := by
  let := (VA n).topology
  have key (σ : LinePerm n) : GenericOn (VA n).topology
      {p | p ∘ σ ∈ worldVariety w → σ = 1} (worldVariety w) := by
    by_cases h : σ = 1
    · exact (GenericOn.self (isIrreducible_worldVariety (hw.cameras hn)).nonempty).mono
        fun _ _ _ => h
    have hc := (isClosed_worldVariety w).preimage (continuous_view σ.toEmbedding)
    exact (GenericOn.of_isClosed_not_subset hc
      (V := worldVariety w) (fun hsub => h (perm_trivial hn hw σ (fun _ hp => hsub hp)))).mono
        fun _ hp hh => (hp.2 hh).elim
  exact (GenericOn.iInter (isIrreducible_worldVariety (hw.cameras hn)) key).mono
    fun _ hp σ => Set.mem_iInter.mp hp.2 σ

theorem generic_unique {w : World ℂ n} (hn : 6 ≤ n) (hw : General w) :
    GenericOn (VA n).topology
      {p | ∃ (c : Camera ℂ) (v : Valid c w), v.ordered = p ∧
        ∀ (d : Camera ℂ) (u : Valid d w) (σ : LinePerm n), u.ordered = p ∘ σ →
          σ = 1 ∧ d = c} (worldVariety w) := by
  let e : Fin 6 ↪ Fin n := Fin.castLEEmb hn
  have hs := (hw.2.1 e).1
  obtain ⟨_,_,_,hb⟩ := hs
  have h := generic_rank_eleven_unique (hw.2.1 e).1 hb
  rw [← project_world (hw.cameras hn)] at h
  have ir := isIrreducible_worldVariety (hw.cameras hn)
  refine ((genericOn_worldViewImage (hw.cameras hn)).inter ir
    ((generic_assignment hn hw).inter ir (h.preimage_of_closure (continuous_view e)))).mono ?_
  rintro p ⟨_,⟨c,v,hv⟩,ha,hp⟩
  refine ⟨c,v,hv,fun d u σ he => ?_⟩
  have hσ := ha σ (subset_worldViewImage_worldVariety w ⟨d,u,he⟩)
  subst σ
  exact ⟨rfl,hp.2.unique ⟨u.select e,congrArg (selectView e) he⟩
    ⟨v.select e,congrArg (selectView e) hv⟩⟩

/-- The twelve possible camera pivots suffice even for exceptional worlds. -/
theorem world_patch_upper (w : World ℂ n) (q : Fin n → Fin 3) :
    zdim ((VA n).chart q ⁻¹' worldVariety w) ≤ 11 := by
  choose u v hb using fun i => (w i).exists_isBasis
  let x : Family ℂ n := fun i => ![u i,v i]
  let P (r : Fin 12) (i : Fin n) := lineVec (matOf (homog (d := 11) r X))
    (fun s k => C (σ := Fin 11) (x i s k))
  have ev (r : Fin 12) (i : Fin n) (z : Fin 11 → ℂ) (a : Fin 3) :
      eval z (P r i a) = lineVec (matOf (homog (d := 11) r z)) (x i) a := by
    unfold P
    rw [map_lineVec,map_matOf,map_homog]
    simp [Function.comp_def]
  let num (r : Fin 12) (t : Fin n × Fin 2) := P r t.1 ((q t.1).succAbove t.2)
  let den (r : Fin 12) (t : Fin n × Fin 2) := P r t.1 (q t.1)
  let S (r : Fin 12) := {z : Fin 11 → ℂ | ∀ t, eval z (den r t) ≠ 0}
  rw [worldVariety,← (VA n).zClosure_preimage_chart,zdim_zClosure]
  refine zdim_le_of_subset_iUnion (T := fun r => ratMap (num r) (den r) '' S r) ?_ ?_
  · rintro y ⟨c,hv,ho⟩
    obtain ⟨r,z,hz⟩ := (matAtlas ℂ).cover c.point
    let D := matOf (homog (d := 11) r z)
    have hr : D.rank = 3 := (congrArg projRank hz).trans c.rank_eq
    have hc : c = Camera.mk' D hr := Camera.ext hz.symm
    subst c
    have hh (i : Fin n) : lineVec D (x i) (q i) ≠ 0 ∧
        ∀ k, y (i,k) * lineVec D (x i) (q i) = lineVec D (x i) ((q i).succAbove k) := by
      have h := congrFun ho i
      unfold Valid.ordered at h
      rw [imageLine_mk hr (hb i)] at h
      exact (mk_eq_projChart_iff (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ))
        (v := lineVec D (x i)) ((visible_mk'_iff hr (hb i)).mp (hv.visible i))
        (q i) (fun k => y (i,k))).mp h
    refine Set.mem_iUnion.mpr ⟨r,z,?_,?_⟩
    · intro t
      simp only [den,ev]
      exact (hh t.1).1
    · funext t
      simp only [ratMap,num,den,ev]
      exact (div_eq_iff (hh t.1).1).mpr ((hh t.1).2 t.2).symm
  · intro r
    exact (zdim_image_le (S := S r) (num := num r) (den := den r) (fun _ h => h)).trans
      ((zdim_le_card _).trans (by simp))

private theorem select_chart (q : Fin n → Fin 3) (e : Fin m ↪ Fin n)
    (x : Fin n × Fin 2 → ℂ) :
    selectView e ((VA n).chart q x) =
      (VA m).chart (q ∘ e) (fun k => x (e k.1,k.2)) := rfl

theorem world_patch_dim {w : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    (q : Fin n → Fin 3) (hne : ((VA n).chart q ⁻¹' worldVariety w).Nonempty) :
    zdim ((VA n).chart q ⁻¹' worldVariety w) = 11 := by
  let := (VA n).topology
  let := (VA 6).topology
  let e : Fin 6 ↪ Fin n := Fin.castLEEmb hn
  let S := (VA n).chart q ⁻¹' worldVariety w
  let U := worldVariety w ∩ Set.range ((VA n).chart q)
  let P : Fin 6 × Fin 2 → MvPolynomial (Fin n × Fin 2) ℂ := fun k => X (e k.1,k.2)
  obtain ⟨x,hx⟩ := hne
  have hu : U.Nonempty := ⟨_,hx,x,rfl⟩
  have hd : worldVariety w ⊆ closure U := by
    have h := (GenericOn.of_isOpen ((VA n).isOpen_range_chart q) hu).closure_inter_eq
      (isIrreducible_worldVariety (hw.cameras hn))
    exact (subset_closure (s := worldVariety w)).trans_eq h.symm
  have he : closure (selectView e '' U) = worldVariety (w ∘ e) :=
    (closure_image_of_dense (continuous_view e) (show U ⊆ worldVariety w from Set.inter_subset_left)
      hd).trans (project_world (hw.cameras hn) e)
  have hp : (VA 6).chart (q ∘ e) ⁻¹' (selectView e '' U) = polyMap P '' S := by
    ext y
    have hchart (z : Fin n × Fin 2 → ℂ) :
        selectView e ((VA n).chart q z) = (VA 6).chart (q ∘ e) (polyMap P z) := by
      rw [select_chart]
      congr 1
      ext; simp [polyMap,P]
    constructor
    · rintro ⟨_,⟨hv,z,rfl⟩,hy⟩
      exact ⟨z,hv,(VA 6).injective _ ((hchart z).symm.trans hy)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨hz,z,rfl⟩,hchart z⟩
  have h6 : ((VA 6).chart (q ∘ e) ⁻¹' worldVariety (w ∘ e)).Nonempty := by
    rw [← he]
    exact ⟨(fun k : Fin 6 × Fin 2 => x (e k.1,k.2)),subset_closure (show selectView e ((VA n).chart q x) ∈ selectView e '' U from
      ⟨_,⟨hx,x,rfl⟩,rfl⟩)⟩
  obtain ⟨_,_,_,hb⟩ := (hw.2.1 e).1
  have dim := Det.world_patch_dim (hw.2.1 e).1 hb (q ∘ e) h6
  rw [← he,← (VA 6).zClosure_preimage_chart,hp,zdim_zClosure] at dim
  exact le_antisymm (world_patch_upper w q) (dim ▸ zdim_image_polyMap_le P S)

theorem dim_worldVariety {w : World ℂ n} (hn : 6 ≤ n) (hw : General w) :
    (VA n).zdim (worldVariety w) = 11 := by
  let := (VA n).topology
  have ir := isIrreducible_worldVariety (hw.cameras hn)
  obtain ⟨q,hq⟩ := (VA n).exists_chart_nonempty ir.nonempty
  rw [(VA n).zdim_eq_chart_zdim ir hq]
  exact world_patch_dim hn hw q hq

/-- No genericity condition on the competing camera. -/
theorem generic_unordered_camera {w : World ℂ n} (hn : 6 ≤ n) (hw : General w) :
    GenericOn (matAtlas ℂ).topology
      {p | ∀ (c : Camera ℂ) (v : Valid c w), c.point = p →
        ∀ (d : Camera ℂ) (u : Valid d w), u.observation = v.observation →
          d = c ∧ ∃! σ : LinePerm n, ∀ i, u.ordered i = v.ordered (σ i)}
      (validCameras w) := by
  refine (generic_unique hn hw).preimage_worldView.mono ?_
  rintro p ⟨_,c,v,hc,b,hb,he,hu⟩ c' v' hc' d u hobs
  obtain rfl : c' = c := Camera.ext (hc'.trans hc.symm)
  have hσ := (v'.observation_eq_iff u).mp hobs
  obtain ⟨σ,hs,_⟩ := hσ
  have hd := (hu d u σ (funext hs)).2
  have hc' := (hu c' v' 1 rfl).2
  exact ⟨hd.trans hc'.symm,(v'.observation_eq_iff u).mp hobs⟩

section Matching
open GramEvaluation

/-- An edge of p is absent from the unordered pairs of q. -/
def Exclusive (p q : LinePerm 6) : Prop :=
  ∃ k : Fin 3, ∀ l : Fin 3,
    ¬ ((q (pairIndex (l,0)) = p (pairIndex (k,0)) ∧ q (pairIndex (l,1)) = p (pairIndex (k,1))) ∨
       (q (pairIndex (l,0)) = p (pairIndex (k,1)) ∧ q (pairIndex (l,1)) = p (pairIndex (k,0))))

def edgeProduct {R : Type*} [CommRing R] (g : Fin 6 → Fin 6 → R) (p : LinePerm 6) :=
  ∏ k : Fin 3, g (p (pairIndex (k,0))) (p (pairIndex (k,1)))

def powerDiff {R : Type*} [CommRing R] (p q : LinePerm 6) (x : Frames R) :=
  edgeProduct (edge x) p ^ 720 - edgeProduct (edge x) q ^ 720

theorem powerDiff_change {x y : Frames ℂ} (p q : LinePerm 6)
    (G : GL (Fin 4) ℂ) (B : Fin 6 → GL (Fin 2) ℂ)
    (h : ∀ i, G.val * frame (x i) * (B i).val = frame (y i)) :
    let μ := G.val.det ^ 3 * ∏ i, (B i).val.det
    μ ≠ 0 ∧ powerDiff p q y = μ ^ 720 * powerDiff p q x := by
  intro μ
  have ev (σ : LinePerm 6) : edgeProduct (edge y) σ = μ * edgeProduct (edge x) σ := by
    have t := det_eval_normalize x y G.val (fun i => (B i).val) h (standard ∘ σ.symm)
    rw [matching,matching] at t
    exact t
  refine ⟨mul_ne_zero (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit).ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun i _ =>
      ((Matrix.isUnit_iff_isUnit_det _).mp (B i).isUnit).ne_zero),?_⟩
  rw [powerDiff,ev,ev,mul_pow μ (edgeProduct (edge x) p),mul_pow μ (edgeProduct (edge x) q),← mul_sub,powerDiff]

private theorem power_witness {p q : LinePerm 6} (h : Exclusive p q) :
    ∃ v : Vars 6 → ℂ, powerDiff p q (affine v) ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  let a := p (pairIndex (k,0))
  let b := p (pairIndex (k,1))
  let f (i : Fin 6) := if i = a then b else i
  let z (i : Fin 6) := ((f i).val : ℂ)
  let x := affine (sampleVars z)
  have ev (i j : Fin 6) : edge x i j = (z i - z j)^2 :=
    sample_edge z (Function.Embedding.refl _) _ _
  have hp : edgeProduct (edge x) p = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    change edge x a b = 0
    rw [ev,show z a = z b by simp [z,f],sub_self,zero_pow (by decide : 2 ≠ 0)]
  have hq : edgeProduct (edge x) q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    rw [ev]
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro he
    let i := q (pairIndex (l,0))
    let j := q (pairIndex (l,1))
    have ne : i ≠ j := q.injective.ne (pairIndex.injective.ne (by simp))
    have eq : f i = f j := Fin.ext (Nat.cast_injective he)
    apply hk l
    change (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    unfold f at eq
    split at eq <;> split at eq <;> grind
  refine ⟨sampleVars z,?_⟩
  change powerDiff p q x ≠ 0
  rw [powerDiff,hp,zero_pow (by decide : 720 ≠ 0),zero_sub]
  exact neg_ne_zero.mpr (pow_ne_zero _ hq)

def PowerSeparated (w : World ℂ 6) (p q : LinePerm 6) :=
  ∃ x : Frames ℂ, (∀ i, (w i).IsBasis (x i 0) (x i 1)) ∧ powerDiff p q x ≠ 0

theorem generic_power {p q : LinePerm 6} (h : Exclusive p q) :
    GenericOn (WA 6).topology {w | PowerSeparated w p q} Set.univ := by
  apply (WA 6).genericOn_of_chart_genericIn (fun _ => 1)
  let P : MvPolynomial (Vars 6) ℂ := powerDiff p q (affine X)
  have ev (v : Vars 6 → ℂ) : eval v P = powerDiff p q (affine v) := by
    have e (i j : Fin 6) : eval v (edge (affine X) i j) = edge (affine v) i j := by
      have he := map_edge (eval v) (Function.Embedding.refl (Fin 6)) X i j
      rw [eval_comp_X] at he
      exact he
    simp only [P,powerDiff,edgeProduct,map_sub,map_pow,map_prod,e]
  obtain ⟨v,hv⟩ := power_witness h
  refine ⟨P,notMem_vanishingIdeal.mpr ⟨v,Set.mem_univ _,by rwa [ev]⟩,?_⟩
  intro u _ hu
  exact ⟨affine u,fun i => lineChart_isBasis 1 (fun k => u (i,k)),by rwa [ev] at hu⟩

end Matching

def GoodWorld (w : World ℂ n) : Prop :=
  General w ∧ ∀ (e : Fin 6 ↪ Fin n) (p q : LinePerm 6), Exclusive p q → PowerSeparated (w ∘ e) p q

theorem generic_goodWorld (n : ℕ) :
    GenericOn (WA n).topology {w | GoodWorld w} Set.univ := by
  let I := (Fin 6 ↪ Fin n) × {t : LinePerm 6 × LinePerm 6 // Exclusive t.1 t.2}
  have h := GenericOn.iInter irreducible_world fun t : I =>
    generic_select t.1 (generic_power t.2.property)
  exact ((generic_world n).inter irreducible_world h).mono fun _ hw =>
    ⟨hw.2.1,fun e p q he => Set.mem_iInter.mp hw.2.2 (e,⟨(p,q),he⟩)⟩

/-- All comparisons and all generic-camera statements use a single open set
of worlds. The competitor in the last assertion is only required to be valid. -/
theorem proposition_five (hn : 6 ≤ n) :
    ∃ U : Set (World ℂ n), IsOpen[(WA n).topology] U ∧ U.Nonempty ∧
      @closure _ (WA n).topology U = Set.univ ∧ U ⊆ {w | GoodWorld w} ∧
      ∀ w ∈ U, (VA n).zdim (worldVariety w) = 11 ∧
        (∀ σ : LinePerm n, (∀ p ∈ worldVariety w, p ∘ σ ∈ worldVariety w) → σ = 1) ∧
        (∀ w' ∈ U, worldVariety w = worldVariety w' → ∃ g : PGL(4,ℂ), ∀ i, g • w i = w' i) ∧
        GenericOn (VA n).topology
          {p | ∃ (c : Camera ℂ) (v : Valid c w), v.ordered = p ∧
            ∀ (d : Camera ℂ) (u : Valid d w) (σ : LinePerm n), u.ordered = p ∘ σ →
              σ = 1 ∧ d = c} (worldVariety w) := by
  obtain ⟨U,ho,hne,hd,hu⟩ := (generic_goodWorld n).exists_dense_open irreducible_world
  rw [Set.univ_inter] at hne hd hu
  refine ⟨U,ho,hne,Set.eq_univ_of_univ_subset hd,hu,fun w h => ?_⟩
  have hw := (hu h).1
  exact ⟨dim_worldVariety hn hw,perm_trivial hn hw,
    fun _ hv => ordered_equiv hn hw (hu hv).1,generic_unique hn hw⟩

end Unlabeled.World
