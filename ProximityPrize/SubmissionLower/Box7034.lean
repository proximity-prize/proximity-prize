import ProximityPrize.SubmissionLower.Plane7034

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

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7000.Cascade26A (exactClass4 chamber4_exactClass4 hasCap4_exactClass4
  leClass4_exactClass4_of_hasCap4 exactClass4_mul exactClass4_le_of_dvd)

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4)

/-- Spatial total degree, slope degree, and the two seed degrees before specialization. -/
@[ext] structure Box where
  d : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq, Repr

instance : LE Box := ⟨fun x y => x.d ≤ y.d ∧ x.r ≤ y.r ∧ x.a ≤ y.a ∧ x.b ≤ y.b⟩
instance : Add Box := ⟨fun x y => ⟨x.d+y.d,x.r+y.r,x.a+y.a,x.b+y.b⟩⟩
instance : Sub Box := ⟨fun x y => ⟨x.d-y.d,x.r-y.r,x.a-y.a,x.b-y.b⟩⟩
instance : SMul ℕ Box := ⟨fun n x => ⟨n*x.d,n*x.r,n*x.a,n*x.b⟩⟩

lemma Box.le_iff {x y : Box} : x ≤ y ↔
    x.d ≤ y.d ∧ x.r ≤ y.r ∧ x.a ≤ y.a ∧ x.b ≤ y.b := Iff.rfl

instance : PartialOrder Box where
  le_refl x := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,h.2.2.2.trans k.2.2.2⟩
  le_antisymm _ _ h k := Box.ext (le_antisymm h.1 k.1) (le_antisymm h.2.1 k.2.1)
    (le_antisymm h.2.2.1 k.2.2.1) (le_antisymm h.2.2.2 k.2.2.2)

@[simp] lemma Box.add_eq (x y : Box) : x + y = ⟨x.d+y.d,x.r+y.r,x.a+y.a,x.b+y.b⟩ := rfl
@[simp] lemma Box.sub_eq (x y : Box) : x - y = ⟨x.d-y.d,x.r-y.r,x.a-y.a,x.b-y.b⟩ := rfl
@[simp] lemma Box.smul_eq (n : ℕ) (x : Box) : n • x = ⟨n*x.d,n*x.r,n*x.a,n*x.b⟩ := rfl

def box (f : Poly4) : Box :=
  ⟨(exactClass4 f).1.2.1,(exactClass4 f).1.2.2.1,f.degreeOf 3,f.degreeOf 0⟩

lemma Box.rd (f : Poly4) : (box f).r ≤ (box f).d := (chamber4_exactClass4 f).1

lemma box_mem {f : Poly4} {m : Fin 4 →₀ ℕ} (hm : m ∈ f.support) :
    m 1 + m 2 ≤ (box f).d ∧ m 2 ≤ (box f).r ∧ m 3 ≤ (box f).a ∧ m 0 ≤ (box f).b := by
  have h := hasCap4_exactClass4 f m hm
  refine ⟨h.2.2.1,h.2.1,h.1,?_⟩
  change m 0 ≤ degreeOf 0 f
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t 0) hm

lemma box_le {f : Poly4} {x : Box}
    (h : ∀ m ∈ f.support, m 1 + m 2 ≤ x.d ∧ m 2 ≤ x.r ∧ m 3 ≤ x.a ∧ m 0 ≤ x.b) :
    box f ≤ x := by
  refine ⟨Finset.sup_le fun _ hm => (h _ hm).1,Finset.sup_le fun _ hm => (h _ hm).2.1,?_,?_⟩
  · change f.degreeOf 3 ≤ _
    rw [degreeOf_eq_sup]; exact Finset.sup_le fun _ hm => (h _ hm).2.2.1
  · change f.degreeOf 0 ≤ _
    rw [degreeOf_eq_sup]; exact Finset.sup_le fun _ hm => (h _ hm).2.2.2

lemma box_mul {f g : Poly4} (hf : f ≠ 0) (hg : g ≠ 0) :
    box (f*g) = box f + box g := by
  simp only [box,exactClass4_mul hf hg,degreeOf_mul_eq hf hg,addClass4,addCap4,Box.add_eq]

lemma box_one : box 1 = ⟨0,0,0,0⟩ := by
  simp [box,Koala7000.Cascade26A.exactClass4_one]

lemma box_pow {f : Poly4} (hf : f ≠ 0) (n : ℕ) :
    box (f^n) = n • box f := by
  induction n with
  | zero => simp [box_one]
  | succ n ih => rw [pow_succ,box_mul (pow_ne_zero _ hf) hf,ih];simp [Nat.succ_mul]

lemma box_prod {ι : Type*} (S : Finset ι) (f : ι → Poly4) (hn : ∀ i ∈ S, f i ≠ 0) :
    box (∏ i ∈ S, f i) =
      ⟨∑ i ∈ S, (box (f i)).d,∑ i ∈ S, (box (f i)).r,∑ i ∈ S, (box (f i)).a,∑ i ∈ S, (box (f i)).b⟩ := by
  induction S using Finset.induction_on with
  | empty => simp [box_one]
  | insert i s hi ih =>
    have ht (j) (hj : j ∈ s) := hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, box_mul (hn i (mem_insert_self i s)) (prod_ne_zero_iff.mpr ht),ih ht]
    simp only [sum_insert hi,Box.add_eq]

lemma box_dvd {f g : Poly4} (hg : g ≠ 0) (hd : f ∣ g) : box f ≤ box g := by
  obtain ⟨u,rfl⟩ := hd
  rw [box_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  simp [Box.le_iff]

lemma box_hasse (i : ℕ) (f : Poly4) : box (hasseZ4 i f) ≤ box f := by
  apply box_le
  intro m hm
  rw [mem_support_iff,coeff_hasseZ4] at hm
  have h := box_mem (mem_support_iff.mpr (right_ne_zero_of_mul hm))
  simp only [Finsupp.add_apply,Finsupp.single_apply] at h
  norm_num at h
  omega

lemma box_deg (f : Poly4) (i : Fin 2) : f.degreeOf i.castSucc.succ ≤ (box f).d := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  have h := (box_mem hm).1
  fin_cases i
  · exact (Nat.le_add_right _ _).trans h
  · exact (Nat.le_add_left _ _).trans h

def Box.cls (x : Box) : Class4 := (planeCap x.d x.r,x.a + p7000*x.b)

lemma post_cap {f : Poly4} {x : Box} (h : box f ≤ x) : HasCap4 (post f) x.cls := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := post_support hm
  obtain ⟨hd,hr,ha,hb⟩ := box_mem hn
  change p7000 * n 0 + n 3 ≤ x.a + p7000 * x.b ∧ 0 ≤ 0 ∧
    n 2 + 0 ≤ x.r ∧ n 2 + 2*0 ≤ x.r ∧ n 1 + n 2 + 0 ≤ x.d
  rw [Nat.add_comm _ (n 3)]
  exact ⟨Nat.add_le_add (ha.trans h.2.2.1) (Nat.mul_le_mul_left _ (hb.trans h.2.2.2)),
    le_rfl,hr.trans h.2.1,hr.trans h.2.1,hd.trans h.1⟩


def zht (x : Box) : ℤ := x.a + 2130706433 * (x.b : ℤ)
def mix (x : Box) (s u : ℕ) : ℤ := x.d * (u : ℤ) + x.r * ((s : ℤ) - u)

/-- Units are tenths of one point. The last z-only contribution is linear in x. -/
def fee (x y : Box) (s u : ℕ) : ℤ :=
  10 * (zht x * (y.d + 1 : ℤ) + zht y * (x.d : ℤ) + mix x y.d y.r) +
  89 * (zht x * mix y s u + zht y * mix x s u)

lemma fee_eq (x y : Box) (s u : ℕ) :
    charge x.cls y.cls (planeCap s u) + 10*x.cls.2 = fee x y s u := by
  simp only [charge,Box.cls,I4,M4,M4Z,cap4Z,J0Class4,UClass4,planeCap,
    fee,zht,mix,p7000,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
  ring

lemma mix_eq (x y : Box) : I4 x.cls y.cls J0Class4 UClass4 = mix x y.d y.r := by
  simp only [Box.cls,I4,M4,M4Z,cap4Z,J0Class4,UClass4,planeCap,
    mix,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
  ring

lemma fee_mono_left {x x1 y : Box} {s u : ℕ} (h : x ≤ x1) (hy : y.r ≤ y.d) (hs : u ≤ s) :
    fee x y s u ≤ fee x1 y s u := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hz : zht x ≤ zht x1 := by unfold zht;omega
  have hv : 0 ≤ zht y := by unfold zht;positivity
  have hw : 0 ≤ mix y s u := by unfold mix; have : 0 ≤ (s : ℤ) - u := (by omega); positivity
  have hm (a b : ℕ) (hab : b ≤ a) : mix x a b ≤ mix x1 a b := by
    unfold mix
    gcongr
    all_goals omega
  unfold fee
  have h5 := hm y.d y.r hy
  have h6 := hm s u hs
  gcongr <;> assumption

lemma fee_mono_right {x y y1 : Box} {s u : ℕ} (h : y ≤ y1) (hx : x.r ≤ x.d) (hs : u ≤ s) :
    fee x y s u ≤ fee x y1 s u := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hz : zht y ≤ zht y1 := by unfold zht;omega
  have hv : 0 ≤ zht x := by unfold zht;positivity
  have hw : 0 ≤ mix x s u := by unfold mix; have : 0 ≤ (s : ℤ) - u := (by omega); positivity
  have hm : mix y s u ≤ mix y1 s u := by unfold mix;gcongr <;> omega
  have hn : mix x y.d y.r ≤ mix x y1.d y1.r := by
    unfold mix
    nlinarith only [mul_nonneg (show 0 ≤ (x.d : ℤ) - x.r by omega) (show 0 ≤ (y1.r : ℤ) - y.r by omega),
      mul_nonneg (show 0 ≤ (x.r : ℤ) by omega) (show 0 ≤ (y1.d : ℤ) - y.d by omega)]
  unfold fee
  gcongr <;> assumption

lemma fee_nonneg {x y : Box} {s u : ℕ} (hx : x.r ≤ x.d) (hy : y.r ≤ y.d) (hs : u ≤ s) :
    0 ≤ fee x y s u := by
  rw [← fee_eq]
  exact add_nonneg (charge_nonneg (plane_ch hx) (plane_ch hy) (plane_ch hs)) (by positivity)

lemma fee_add (x w y : Box) (s u : ℕ) :
    fee (x+w) y s u = fee x y s u + fee w y s u := by
  simp only [fee,mix,zht,Box.add_eq,Nat.cast_add]
  ring

theorem pair_count {u del} (M : P1.ModelAt 35095 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179060 M Γ) (hlo : 3350 ≤ M.overhead) (hhi : M.overhead ≤ 3934)
    {f g : Poly4} (hf : Irreducible f) (hnd : ¬ f ∣ g)
    {x y : Box} (hx : box f ≤ x) (hy : box g ≤ y) (hxrd : x.r ≤ x.d)
    {s t : ℕ} (ht : t ≤ s) (hs : s ≤ 280) (ht' : t ≤ 66) (hpos : 1 ≤ s)
    (h1 : x.d + y.d ≤ s+2) (h2 : x.r + y.r ≤ t+1)
    (hp : x.a < p7000) (hsep : y.d * x.a + x.d * y.a < p7000)
    {Δ : Finset K} (hsub : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (labelJet M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (labelJet M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ fee x y s t := by
  have ha : f.degreeOf 3 < p7000 := hx.2.2.1.trans_lt hp
  have hc (P : Poly4) (hP : P ∣ post f) (hP' : P ∣ post g) :=
    post_common hf hnd ha (fun i => (box_deg f i).trans hx.1)
      (fun i => (box_deg g i).trans hy.1)
      ((Nat.add_le_add (Nat.mul_le_mul_left _ hx.2.2.1)
        (Nat.mul_le_mul_left _ hy.2.2.1)).trans_lt hsep) hP hP'
  have hm : I4 (box f).cls (box g).cls J0Class4 UClass4 < (p7000 : ℤ) := by
    rw [mix_eq]
    have h1d := hx.1
    have h1r := hx.2.1
    have h2d := hy.1
    have h2r := hy.2.1
    have h3 := Box.rd g
    change _ < (2130706433 : ℤ)
    unfold mix
    have h4 : ((box f).d : ℤ) * (box g).r ≤ 282 * 67 := by gcongr <;> omega
    have h5 : ((box f).r : ℤ) * ((box g).d - (box g).r : ℤ) ≤ 67 * 282 := by gcongr <;> omega
    omega
  refine le_trans ?_ ((fee_mono_left hx (Box.rd g) ht).trans (fee_mono_right hy hxrd ht))
  rw [← fee_eq]
  have hfd := hx.1
  have hfr := hx.2.1
  have hgd := hy.1
  have hgr := hy.2.1
  have hd : (box f).d + (box g).d ≤ s+2 := by omega
  have hr : (box f).r + (box g).r ≤ t+1 := by omega
  refine plane_count M F hlo hhi (post_ne hf.ne_zero ha) hc (plane_ch (Box.rd g))
    (post_cap le_rfl) (post_cap le_rfl) ht hs ht' hpos hd hr rfl hr hm hsub ?_ ?_
  · intro γ hγ;rw [post_eval]; exact hvf _ hγ
  · intro γ hγ;rw [post_eval]; exact hvg _ hγ

end
end Koala7034
