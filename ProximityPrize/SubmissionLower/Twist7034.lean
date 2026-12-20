import ProximityPrize.SubmissionLower.Weight7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

abbrev PA := Polynomial SeedPoly

def plane (x : Box) : Box := ⟨x.d,x.r,0,0⟩
def axis (a b : ℕ) : Box := ⟨0,0,a,b⟩
def sw (w : Idx2) := axis (w 0) (w 1)
def widen (x : Box) (w : Idx2) := x + (x.d+x.r) • sw w

lemma rect_mono {x y : Box} {P : Source2} (h : P ∈ Rect x) (hxy : x ≤ y) : P ∈ Rect y :=
  rect_iff.mpr ⟨(rect_iff.mp h).1,(rect_iff.mp h).2.trans hxy⟩

lemma rect_mul {x y : Box} {P Q : Source2} (hp : P ∈ Rect x) (hq : Q ∈ Rect y) :
    P*Q ∈ Rect (x+y) := by
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  obtain ⟨fp,bp⟩ := rect_iff.mp hp
  obtain ⟨fq,bq⟩ := rect_iff.mp hq
  refine rect_iff.mpr ⟨fp.mul fq,?_⟩
  rw [map_mul,box_mul (toBase_ne fp hP) (toBase_ne fq hQ)]
  simp only [Box.le_iff,Box.add_eq] at bp bq ⊢
  omega

lemma rect_one (x : Box) : (1 : Source2) ∈ Rect x := by
  refine rect_iff.mpr ⟨Flat.C 1,?_⟩
  simp [box_one,Box.le_iff]

lemma rect_pow {x : Box} {P : Source2} (hp : P ∈ Rect x) (n : ℕ) :
    P^n ∈ Rect (n • x) := by
  induction n with
  | zero => rw [pow_zero];exact rect_one _
  | succ n ih =>
    rw [pow_succ]
    simpa [Nat.succ_mul] using rect_mul ih hp

lemma rect_mono_exp {e : Idx3} {x : Box} (he : e 2 = 0)
    (hd : e 0 + e 1 ≤ x.d) (hr : e 1 ≤ x.r) :
    (monomial e 1 : Source2) ∈ Rect x := by
  intro m a s h
  by_contra hn
  rw [coeffAt2,coeff_monomial] at hn
  by_cases hm : e = m
  · subst m
    rw [ite_eq_left rfl,Polynomial.coeff_one] at hn
    split at hn
    · have hs : s = 0 := by
        exact mem_singleton.mp (support_C_subset (r := (1 : L)) (mem_support_iff.mpr hn))
      apply h
      simp [TriSupport,RectParam,hs,he,hd,hr]
    · simp at hn
  · simp [hm] at hn

abbrev yr : Source2 := MvPolynomial.X 0
abbrev zr : Source2 := MvPolynomial.X 1

lemma rect_y : yr ∈ Rect ⟨1,0,0,0⟩ :=
  rect_mono_exp (e := Finsupp.single 0 1) (by simp) (by simp) (by simp)
lemma rect_z : zr ∈ Rect ⟨1,1,0,0⟩ :=
  rect_mono_exp (e := Finsupp.single 1 1) (by simp) (by simp) (by simp)

def SeedBound (w : Idx2) (f : PA) : Prop :=
  ∀ i m, (f.coeff i).coeff m ≠ 0 → ∀ j : Fin 2, m j ≤ w j

lemma SeedBound.deriv {w : Idx2} {f : PA} (hf : SeedBound w f) :
    SeedBound w f.derivative := by
  intro i m h
  apply hf (i+1)
  rw [Polynomial.coeff_derivative] at h
  contrapose h
  rw [show (↑i+1 : SeedPoly) = MvPolynomial.C (↑i+1 : L) by simp,mul_comm,MvPolynomial.coeff_C_mul,h,mul_zero]

lemma SeedBound.mem {w : Idx2} {f : PA} (hf : SeedBound w f) :
    (MvPolynomial.C f : Source2) ∈ Rect (sw w) := by
  intro e i m h
  by_cases he : e = 0
  · subst e
    simp only [coeffAt2,MvPolynomial.coeff_C,↓reduceIte]
    by_contra hn
    exact h ⟨by simp [TriSupport],hf i m hn 0,hf i m hn 1⟩
  · rw [coeffAt2,notMem_support_iff.mp (fun hm => he (mem_singleton.mp (support_C_subset hm)))]
    simp

lemma coeff_rect {x : Box} {P : Source2} (hp : P ∈ Rect x) (e : Idx3) :
    (MvPolynomial.C (P.coeff e) : Source2) ∈ Rect (axis x.a x.b) := by
  let w : Idx2 := Finsupp.equivFunOnFinite.symm ![x.a,x.b]
  suffices SeedBound w (P.coeff e) from this.mem
  intro i m hn j
  have hb : TriSupport x.d x.r x.r 0 e ∧ RectParam x.a x.b m :=
    of_not_not fun h => hn (hp e i m h)
  fin_cases j
  · exact hb.2.1
  · exact hb.2.2

lemma supp_rect {x : Box} {P : Source2} (hp : P ∈ Rect x) {e : Idx3} (he : e ∈ P.support) :
    e 2 = 0 ∧ e 0 + e 1 ≤ x.d ∧ e 1 ≤ x.r := by
  have hs : TriSupport x.d x.r x.r 0 e := by
    by_contra hn
    apply mem_support_iff.mp he
    apply Polynomial.ext;intro i; apply MvPolynomial.ext;intro m
    exact hp e i m (fun h => hn h.1)
  simp only [TriSupport] at hs
  omega

/-- Change of coordinates and its inverse with denominators cleared. -/
def tw (l b : PA) : Source2 →ₐ[PA] Source2 :=
  aeval ![MvPolynomial.C l * yr + MvPolynomial.C b,
    MvPolynomial.C l * zr + MvPolynomial.C l.derivative * yr + MvPolynomial.C b.derivative,
    (0 : Source2)]

@[simp] lemma tw_C (l b a : PA) : tw l b (MvPolynomial.C a) = MvPolynomial.C a := by simp [tw]
@[simp] lemma tw_y (l b : PA) :
    tw l b yr = MvPolynomial.C l * yr + MvPolynomial.C b := by simp [tw,yr]
@[simp] lemma tw_z (l b : PA) :
    tw l b zr = MvPolynomial.C l * zr + MvPolynomial.C l.derivative * yr + MvPolynomial.C b.derivative := by
  simp [tw,yr,zr]

def first (b : PA) : Source2 := yr - MvPolynomial.C b
def second (l b : PA) : Source2 :=
  MvPolynomial.C l * (zr - MvPolynomial.C b.derivative) - MvPolynomial.C l.derivative * first b

lemma tw_first (l b : PA) : tw l b (first b) = MvPolynomial.C l * yr := by
  rw [first,map_sub,tw_y,tw_C];ring

lemma tw_second (l b : PA) : tw l b (second l b) = MvPolynomial.C l ^ 2 * zr := by
  rw [second,map_sub,map_mul,map_mul,tw_C,tw_C,map_sub,tw_z,tw_C,tw_first]
  ring

lemma rect_sub {x : Box} {P Q : Source2} (hp : P ∈ Rect x) (hq : Q ∈ Rect x) :
    P-Q ∈ Rect x := by
  intro e i m hn
  have h1 := hp e i m hn
  have h2 := hq e i m hn
  simp [coeffAt2] at h1 h2 ⊢
  rw [h1,h2,sub_zero]

lemma first_cap {b : PA} {w : Idx2} (hb : SeedBound w b) :
    first b ∈ Rect ⟨1,0,w 0,w 1⟩ := by
  unfold first
  refine rect_sub ?_ ?_
  · exact rect_mono rect_y (by simp [Box.le_iff])
  · exact rect_mono hb.mem (by simp [Box.le_iff,sw,axis])

lemma second_cap {l b : PA} {w : Idx2} (hl : SeedBound w l) (hb : SeedBound w b) :
    second l b ∈ Rect ⟨1,1,2*w 0,2*w 1⟩ := by
  have hz : zr - MvPolynomial.C b.derivative ∈ Rect ⟨1,1,w 0,w 1⟩ :=
    rect_sub (rect_mono rect_z (by simp [Box.le_iff]))
      (rect_mono hb.deriv.mem (by simp [Box.le_iff,sw,axis]))
  unfold second
  refine rect_sub ?_ ?_
  · exact rect_mono (rect_mul hl.mem hz) (by simp [Box.le_iff,sw,axis,two_mul])
  · exact rect_mono (rect_mul hl.deriv.mem (first_cap hb)) (by simp [Box.le_iff,sw,axis,two_mul])

end
end Koala7034
