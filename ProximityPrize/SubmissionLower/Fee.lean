import ProximityPrize.SubmissionLower.WideFifteenRaise
import ProximityPrize.SubmissionLower.NoElevenLow
import ProximityPrize.SubmissionLower.WideGradeFourUnconditional
import ProximityPrize.SubmissionLower.WideNineRise
import ProximityPrize.SubmissionLower.FibreTwenty
import ProximityPrize.SubmissionLower.FibreNine
import ProximityPrize.SubmissionLower.FibreGrants
import ProximityPrize.SubmissionLower.FibreTall
import ProximityPrize.SubmissionLower.WideFourGrant
import ProximityPrize.SubmissionLower.WidePlainGrant
import ProximityPrize.SubmissionLower.FibreTripleTrace
import ProximityPrize.SubmissionLower.CrestFourteen

import ProximityPrize.SubmissionLower.QuadraticComplete
import ProximityPrize.SubmissionLower.Deck

import ProximityPrize.SubmissionLower.QFinal

import ProximityPrize.SubmissionLower.Slateord7_10

import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Paid

import ProximityPrize.SubmissionLower.Gate7101
import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.BevelCards
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem slope_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

theorem slope_strong_5 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+5 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤12) (hm : b≤m+2) (d : ℕ) (hd : d≤262144) :
    262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  by_cases hdeg : b ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-7)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree+1 by omega,mul_add,mul_one]
  omega

theorem slope_strong_6 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+6 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤11) (hm : b≤m+1) (d : ℕ) (hd : d≤262144) :
    2*262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-6)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree by omega]
  omega

end

theorem pure_iter {F : Form k} (hi : Raw.index F≤0)
    (he : F.totalDegree=n) (hn : F≠0) (hj : j≤n) (hc : n<2130706433) :
    iter 0 j F ≠ 0 := by
  obtain ⟨x,hx,he'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hdeg : x.degree=n := he'.symm.trans he
  have hw := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at hw
  rw [deg_eq] at hdeg
  have hx' : x = Finsupp.single 0 (n-j) + Finsupp.single 0 j := by
    ext i
    fin_cases i <;> simp <;> omega
  have hh := mem_support_iff.mp hx
  rw [hx'] at hh
  have hd := nonzero_after 0 (by rw [Finsupp.single_eq_same];omega) hh
  intro hz
  exact hd (by simp [hz])

theorem iter_eight_short {F : Form k} (hs : topSlope F≤7) : iter 0 8 F=0 := by
  have ha := iter_slope 0 7 F
  rw [show Bevel.slope 0=1 by decide] at ha
  have hb := (degreeOf_le_totalDegree (iter 0 7 F) 0).trans (slope_range _).1
  rw [iter_more]
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem fourth_top_short (hs : topSlope H≤14) (hz : fourth H=0) :
    iter 0 10 (pd 3 (pd 3 H))=0 := by
  have he := congrArg (iter 0 8) hz
  have hcut (a b c d : Coord)
      (ht : 7 ≤ Bevel.slope a + Bevel.slope b + Bevel.slope c + Bevel.slope d) :
      iter 0 8 (pd a (pd b (pd c (pd d H))))=0 := by
    apply iter_eight_short
    have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
    have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
    have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
    have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
    unfold topSlope at hs ⊢
    omega
  simp only [Aster71.Contact.Triple.fourth,iter_plus,iter_scalar,iter_null,
    hcut 1 1 2 2 (by decide),hcut 0 2 2 2 (by decide),
    hcut 1 1 1 3 (by decide),hcut 0 1 2 3 (by decide),mul_zero,zero_add] at he
  have h216 : (216 : Form k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (small_unit (k:=k) (n:=216) (by decide) (by decide)).ne_zero
  rw [iter_next,iter_next]
  exact (mul_eq_zero.mp he).resolve_left h216

theorem Trace.fourth_twelve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=12)
    (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hs : 15 ≤ topSlope H
  · exact τ.slope_three g hh hu hb hp hs
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := twice_ne ht
  have hi : Raw.index F≤0 := index_lo 3 (index_lo 3 hu.le)
  have hd : F.totalDegree ≤ 10 := degree_step 3 (degree_step 3 hb.le)
  have hx : F.totalDegree≠10 :=
    fun he => pure_iter hi he hn le_rfl (by decide) (fourth_top_short (by omega) hz)
  have hsz := τ.short
  by_cases hl : F.totalDegree≤7
  · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hl hp)
  let d := 131071+D.natDegree
  by_cases hr : F.totalDegree=9
  · have hv := fourth_high (grid_inj ρ) IRSProfile.card_index hp hu ht hz hr (by decide) (by decide) d
    exact le_trans (by unfold d;omega) hv
  have hf : F.totalDegree=8 := by omega
  have hne := pure_iter (j:=7) hi hf hn (by decide) (by decide)
  apply τ.linear_reserve g hh hu hp hne
  · have ha := iter_slope 0 7 F
    rw [show Bevel.slope 0=1 by decide] at ha
    have := (slope_range F).2
    omega
  · have ha := iter_cost 0 hne d
    have hc : altitude d F+2*d≤altitude d H := twice_height hn d
    change altitude d _ + 9*d ≤ altitude d H
    omega
  · intro α β m h hm j _
    have hdiv : lineX α^1 ∣ F := by
      rw [pow_one]
      exact fourth_flat h hm (by omega) (by decide) hu.le hz hf.le
    simpa only [pow_one] using carries (tube α β) (iter_clean 0 j (iter_clean 0 7 hdiv))
  · exact fun h hm => fourth_row9 hu.le h hm hz

def Affine.LegacyUses (b χ : ℕ) :=
  if b=11 then χ=10 ∨ χ=11 ∨ χ=13 ∨ χ=20 ∨ χ=21 ∨ χ=23 ∨ χ=15 ∨ χ=25 else if b=12 then χ=15 ∨ χ=20 ∨ χ=25 else χ=15 ∨ χ=25

def Affine.Uses (b χ : ℕ) :=
  if b=10 then χ=15 ∨ χ=26 ∨ χ=27 ∨ ((χ=28 ∨ χ=29) ∧ b=10) else Affine.LegacyUses b χ


structure Affine.License (b r χ L g h : ℕ) (Q : ℕ → ℕ) : Prop where
  ten : b≤10 → b+g≤16 → 1710978 ≤ Q 9 + 9*(1007-h) ∨
    1503832 ≤ Q 8 + 8*(1007-h) ∨
    1950000 ≤ Q 10 + 10*(1007-h)
  high : b≤12 → b+g≤14 → 1681000 ≤ Q 9 + 9*(1007-h) ∨
    1793000 ≤ Q 10 + 10*(1007-h)
  low : b≤12 → b+g≤14 → 1635910 ≤ Q 9 + 9*(1007-h) ∨
    1849776 ≤ Q 10 + 10*(1007-h)
  stair : b≤12 → b+g≤14 → 1681000 ≤ Q 9 + 9*(1007-h) ∨
    (1670000 ≤ Q 9 + 9*(1007-h) ∧
      1793000 ≤ Q 10 + 10*(1007-h)) ∨
    (1650000 ≤ Q 9 + 9*(1007-h) ∧
      1815000 ≤ Q 10 + 10*(1007-h)) ∨
    (1646000 ≤ Q 9 + 9*(1007-h) ∧
      1821800 ≤ Q 10 + 10*(1007-h)) ∨
    (1640000 ≤ Q 9 + 9*(1007-h) ∧
      1826000 ≤ Q 10 + 10*(1007-h)) ∨
    (1635910 ≤ Q 9 + 9*(1007-h) ∧
      1828500 ≤ Q 10 + 10*(1007-h)) ∨
    1846000 ≤ Q 10 + 10*(1007-h)
  eleven : b≤11 → b+g≤15 → 1673444 ≤ Q 9 + 9*(1007-h) ∨
    1842000 ≤ Q 10 + 10*(1007-h)
  tall : b≤13 → b+g≤16 → 1805000 ≤ Q 10 + 10*(1007-h) ∨
    1800000 ≤ Q 9 + 9*(1007-h) ∨
    (1785000 ≤ Q 9 + 9*(1007-h) ∧
      2000000 ≤ Q 11 + 11*(1007-h)) ∨
    (1770000 ≤ Q 9 + 9*(1007-h) ∧
      2006000 ≤ Q 11 + 11*(1007-h)) ∨
    (1760000 ≤ Q 9 + 9*(1007-h) ∧
      2013000 ≤ Q 11 + 11*(1007-h)) ∨
    (1747000 ≤ Q 9 + 9*(1007-h) ∧
      2017500 ≤ Q 11 + 11*(1007-h)) ∨
    (1733000 ≤ Q 9 + 9*(1007-h) ∧
      2022000 ≤ Q 11 + 11*(1007-h)) ∨
    2026000 ≤ Q 11 + 11*(1007-h)
  four : b≤11 → b+g≤14 → 1580900 ≤ Q 8 + 8*(1007-h) ∨
    1673444 ≤ Q 9 + 9*(1007-h) ∨
    1889322 ≤ Q 10 + 10*(1007-h) ∨
    2111920 ≤ Q 11 + 11*(1007-h)
  plain : b≤11 → b+g≤14 → 1580900 ≤ Q 8 + 8*(1007-h) ∨
    1635910 ≤ Q 9 + 9*(1007-h)
  early : b≤11 → b+g≤14 → 1441781≤L → 1541366 ≤ Q 8 + 8*(1007-h) ∨
    1673444 ≤ Q 9 + 9*(1007-h) ∨
    1912300 ≤ Q 10 + 10*(1007-h)
  late : b≤11 → b+g≤14 → 1441781≤L → 1620000 ≤ Q 8 + 8*(1007-h) ∨
    1673444 ≤ Q 9 + 9*(1007-h) ∨
    1849776 ≤ Q 10 + 10*(1007-h)
  spare : b≤10 → b+g≤16 → 1580900 ≤ Q 8 + 8*(1007-h) ∨ 1682176 ≤ Q 9 + 9*(1007-h)
  crest : b=14 → 4≤g → 262144+13*(131071+h) ≤ Q 9 ∨ 524286+12*(131071+h) ≤ Q 11
  diff : Q 11≤Q 10+262144
  twenty : b≤12 → b+g≤16 → (1700000 ≤ Q 9 + 9*(1007-h) ∨
    1781000 ≤ Q 10 + 10*(1007-h)) ∧
    (1730000 ≤ Q 9 + 9*(1007-h) ∨
    1778500 ≤ Q 10 + 10*(1007-h) ∨
    2026000 ≤ Q 11 + 11*(1007-h)) ∧
    (1775000 ≤ Q 10 + 10*(1007-h) ∨
    2023412 ≤ Q 11 + 11*(1007-h))
  ninth : b≤12 → b+g≤14 → 1586625 ≤ Q 9 + 9*(1007-h)
  triple : b=12 → g=3 → 1712988 ≤ Q 9 + 9*(1007-h) ∨ 1845066 ≤ Q 10 + 10*(1007-h)
  peak : b=12 → 4≤g → 1712988 ≤ Q 9 + 9*(1007-h)
  light : b=11 → (χ%10=0 ∨ χ%10=3) → g≤3
  dark : b=11 → χ%10=5 → 4≤g
  full : b=11 → χ%10=1 → 2≤g ∧ 1858508 ≤ Q 10 + 10*(1007-h)
  rise : b≤9 → b+g≤15 → 1580900 ≤ Q 8 + 8*(1007-h) ∨ 1710978 ≤ Q 9 + 9*(1007-h)
  cap : χ=15 → b=12 → g≤2

def Affine.Permit (χ κ h : ℕ) (Q : ℕ → ℕ) : Prop :=
  κ%100=χ ∧ (κ<100 ∨ ∀ M, optLine κ M/16 + (optLine κ M%16)*h ≤ Q M)

def Affine.Ticket (b r χ L g h : ℕ) (Q : ℕ → ℕ) : Prop :=
  ∃ κ, Affine.Permit χ κ h Q ∧ Affine.GradeCell b 6 r κ L (L+1) g g

def Affine.Route (b r χ : ℕ) : Prop :=
  ∀ (L g h : ℕ) (Q : ℕ → ℕ), 131071*b≤L → L≤(b+6)*178344 →
    Affine.gradeFloor χ (L+1)≤g → g≤6 → h≤1007 →
    Affine.License b r χ L g h Q → Affine.Ticket b r χ L g h Q

theorem Affine.GradePlan.route {b r χ : ℕ} (p : Affine.GradePlan b 6 r χ)
    (hχ : χ<100) : Affine.Route b r χ :=
  fun L g h Q hl hu hg h6 _ _ => ⟨χ,⟨Nat.mod_eq_of_lt hχ,Or.inl hχ⟩,p L g hl hu hg h6⟩

theorem Affine.Permit.pay {χ κ b u L h L₁ x y : ℕ} {μ : I → ℕ}
    (p : Affine.Permit χ κ h (fun M => (∑ i,(M-μ i))+L)) (hχ : χ<30)
    (h₀ : Savings χ b u L h L₁ x y μ) : Savings κ b u L h L₁ x y μ := by
  obtain ⟨he,hp⟩ := p
  by_cases hk : κ<100
  · rwa [← he,Nat.mod_eq_of_lt hk] at h₀
  refine ⟨fun M => ?_,by intro h;omega⟩
  have h := h₀.1 M
  rw [Bevel.credit,if_pos (by omega : χ<100)] at h
  rw [Bevel.credit,if_neg hk,he]
  exact max_le h ((hp.resolve_left hk) M)

def Affine.All : Prop := Affine.GradePlan 12 6 2 14 ∧ Affine.GradePlan 12 6 2 16 ∧ Affine.GradePlan 12 6 3 14 ∧ Affine.GradePlan 12 6 3 16 ∧ ∀ b r χ, 8 ≤ b → b ≤ 15 → (r=2 ∨ r=3) → Affine.Uses b χ → Affine.Route b r χ

theorem Trace.takeRoute {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu₆ : Raw.index H=6) (htop : Clipped.endWeight H=2)
    (hl : 8 ≤ H.totalDegree) (hr : H.totalDegree≤15)
    (ha : (χ=10 ∨ χ=20) → fourth H≠0) (hχ : χ<30) (hχbad : χ≠17 ∧ χ≠18)
    (h14' : (χ=14 ∨ χ=16) → H.totalDegree+3 ≤ topSlope H)
    (h28' : χ=28 → H.totalDegree+4 ≤ topSlope H)
    (he₀ : H.totalDegree=11 → (χ%10=0 ∨ χ%10=3) → topSlope H≤14)
    (he₅ : H.totalDegree=11 → χ%10=5 → 15≤topSlope H)
    (he₁ : H.totalDegree=11 → χ%10=1 → fourth H=0 ∧ (pd 3 (pd 3 H)).totalDegree=8)
    (hlow : χ=15 → H.totalDegree=12 → topSlope H≤14)
    (hlow15 : DoubleCut.topPair H=2 → (χ=14 ∨ χ=15) → H.totalDegree=12 → topSlope H≤15)
    (hplus : χ<20 ∨ 250219999999999999 < (hits fam jets H).card)
    (μ : I → ℕ) (hμ : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hc : Affine.Route H.totalDegree (DoubleCut.topPair H) χ)
    (fund : ∀ L₀ L₁ y, topSlope H≤L₁ → (topSlope H=L₁ ∨ y≤L₀-L₁) →
      Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
        D.natDegree L₁ (L₀-L₁) y μ) : False := by
  let d := 131071+D.natDegree
  let count := fun M => (∑ i,(M-μ i))+altitude d H
  have hdeg := altitude_degree d hh.prime.ne_zero
  have hL : altitude d H ≤ (H.totalDegree+6)*178344 := by
    rw [←hu₆]
    by_contra! he
    have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hf : Affine.gradeFloor χ (altitude d H+1) ≤ topSlope H-H.totalDegree := by
    unfold Affine.gradeFloor
    split
    next h => have := h28' h;omega
    unfold Bevel.Tilt.firstSlope
    split
    next h => have := h14' h;omega
    exact Nat.zero_le _
  have hg6 := (slope_range H).2
  rw [hu₆] at hg6
  have lic : Affine.License H.totalDegree (DoubleCut.topPair H) χ (altitude d H)
      (topSlope H-H.totalDegree) D.natDegree count := by
    unfold count d
    constructor
    · intro hb hs
      exact τ.fibreTen g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreHigh g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreLow g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreStair g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreFifteenRaise g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreTall g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreFour g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibrePlain g hh hu₆ htop hb (by omega) hμ
    · intro hb hs hL
      exact τ.elevenEarlyGrant g hh hu₆ htop hb (by omega) τ.tight hL hμ
    · intro hb hs hL
      exact τ.elevenLateGrant g hh hu₆ htop hb (by omega) τ.tight hL hμ
    · intro hb hs
      by_contra! hn
      exact second_ne htop (τ.wideSpare g hh hu₆ hb (by omega) hμ hn.1 hn.2)
    · intro hb hs
      exact crest_fourteen (grid_inj ρ) IRSProfile.card_index hμ hb hu₆ (by omega) (by omega)
    · have h10 : (∑ i,(11-μ i)) ≤ (∑ i,(10-μ i))+262144 := by
        have hn : (∑ _ : I,(1:ℕ))=262144 := by simp [IRSProfile.card_index]
        rw [←hn,←sum_add_distrib]
        exact sum_le_sum (fun i _ => by omega)
      omega
    · intro hb hs
      exact τ.fibreTwenty g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      exact τ.fibreNine g hh hu₆ htop hb (by omega) hμ
    · intro hb hs
      have hd := τ.tight
      by_cases hn : Nine H
      · left
        have h := nine_budget (d:=131071+D.natDegree) hμ hu₆ hb (by omega) (by omega) hn
        omega
      right
      have h := ten_budget (d:=131071+D.natDegree) hμ hu₆ hb (by omega) (by omega) hn
      omega
    · intro hb hs
      have hd := τ.tight
      have h := slope_four (m:=9) (grid_inj ρ) IRSProfile.card_index hμ hb hu₆ (by omega)
        (by omega) (by omega) (by omega) (131071+D.natDegree) (by omega)
      change 262144+(131071+D.natDegree)*(12-1) ≤ (∑ i,(9-μ i))+altitude (131071+D.natDegree) H at h
      omega
    · intro hb hm;have := he₀ hb hm;omega
    · intro hb hm;have := he₅ hb hm;omega
    · intro hb hm
      obtain ⟨hz,hf⟩ := he₁ hb hm
      constructor
      · by_contra! hn
        exact noElevenLow hu₆ (by omega) hz hf
      by_contra! hn
      exact second_ne htop (τ.wideGradeFourUnconditional g hh hu₆ hb.le hμ hz hf.le hn)
    · intro hb hs
      exact τ.fibreNineRise g hh hu₆ htop hb (by omega) hμ
    · intro hm hb;have := hlow hm hb;omega
  obtain ⟨κ,hpκ,cell⟩ := hc _ _ _ count
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hdeg) hL hf (by omega) τ.tight lic
  have he := hpκ.1
  have hk : Affine.cardKind κ=χ := by clear * - he hχbad; unfold Affine.cardKind; split <;> omega
  have p : κ%100<20 ∨ 250219999999999999 < (hits fam jets H).card := by rwa [he]
  have payment : ∀ L₀ L₁ y, topSlope H≤L₁ → (topSlope H=L₁ ∨ y≤L₀-L₁) →
      Savings κ H.totalDegree (Raw.index H) (altitude d H) D.natDegree L₁ (L₀-L₁) y μ := by
    intro L₀ L₁ y hLtop hS
    exact Affine.Permit.pay (χ:=χ) (κ:=κ) (μ:=μ) (L:=altitude d H) (h:=D.natDegree)
      (b:=H.totalDegree) (u:=Raw.index H) (x:=L₀-L₁) (y:=y) (L₁:=L₁)
      hpκ hχ (fund L₀ L₁ y hLtop hS)
  have lim : DoubleCut.topPair H=2 → (Affine.cardKind κ=14 ∨ Affine.cardKind κ=15) →
      H.totalDegree=12 → topSlope H≤15 := by rw [hk];exact hlow15
  refine τ.affineGrade (χ:=κ) (r₂:=DoubleCut.topPair H) g hh (by omega) hu₆ htop rfl hl hr
    (fun h => ha (by rwa [he] at h)) (by rwa [he]) (fun h => h14' (by clear * - he h; omega))
    (fun h => h28' (by clear * - he h; omega)) lim p μ hμ payment ?_
  intro L a _ _ _ _ h1 h2
  rw [h1,h2,hu₆]
  exact cell

theorem Trace.reject_affine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (plans : Affine.All) : False := by
  obtain ⟨hu₆,hl,hr,htop⟩ := τ.quadratic_center g hh
  have hp := topPair_cases hu₆ htop
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  let d := 131071+D.natDegree
  let count := fun M => (∑ i,(M-μ i)) + altitude d H
  let tenCredit := 10*d+524288≤count 10 ∧ 8*d+524286≤count 8
  let spareCredit := 10*d+524288≤count 10 ∧ 8*d+3*178344+83800≤count 9 ∧ 6*178344+3*d≤count 8
  let nineCredit := 9*d+524288≤count 9
  let F := pd 3 (pd 3 H)
  let corner := H.totalDegree=12 ∧ (DoubleCut.topPair H=2 ∨ DoubleCut.topPair H=3) ∧ 15≤topSlope H
  let baseMode : ℕ := if H.totalDegree=11 then
    (if fourth H≠0 then (if 15≤topSlope H then 5 else 0) else if F.totalDegree=8 then 1 else if 15≤topSlope H then 5 else 3) else if corner then (if Nine H then 6 else 4) else 5
  let gap := ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  let mode₀ := if H.totalDegree=12 ∧ ¬gap ∧ fourth H≠0 then 0 else if ¬gap ∧ corner then 5 else baseMode
  let χ₀ := if gap then 10+mode₀ else 20+mode₀
  let band := H.totalDegree=10
  let cut := ¬gap ∧ band
  let pick := if H.totalDegree=10 then (if tenCredit then 6 else if nineCredit then 7 else if spareCredit then 9 else 8)
    else if Affine.WeakFloor H then 7 else 6
  let mode := if cut then pick else mode₀
  let χ := if cut then 20+pick else χ₀
  have hpick : 6≤pick ∧ pick≤9 := by
    unfold pick
    split_ifs <;> decide
  have hmode₀ : mode₀≤6 := by unfold mode₀ baseMode; split_ifs <;> decide
  have hmode : mode≤9 := by
    unfold mode
    split
    · exact hpick.2
    exact hmode₀.trans (by decide)
  have hnoGap (hn : ¬gap) : mode₀≤5 := by
    by_cases hC : corner
    · simp [mode₀,hn,hC] <;> split_ifs <;> decide
    simp [mode₀,baseMode,hn,hC] <;> split_ifs <;> decide
  have hEq : χ=(if gap then 10+mode else 20+mode) := by
    by_cases hx : cut
    · have hg := hx.1
      simp [χ,mode,hx,hg]
    simp [χ,mode,χ₀,hx]
  have h14₀ (ht : χ₀=14) : corner ∧ ¬Nine H := by
    unfold χ₀ mode₀ baseMode at ht
    split_ifs at ht <;> first | omega | exact ⟨by assumption,by assumption⟩
  have h16₀ (ht : χ₀=16) : corner ∧ Nine H := by
    unfold χ₀ mode₀ baseMode at ht
    split_ifs at ht <;> first | omega | exact ⟨by assumption,by assumption⟩
  have h14 (ht : χ=14) : corner ∧ ¬Nine H := by
    by_cases hx : cut
    · simp [χ,hx] at ht <;> omega
    exact h14₀ (by simpa [χ,hx] using ht)
  have h16 (ht : χ=16) : corner ∧ Nine H := by
    by_cases hx : cut
    · simp [χ,hx] at ht <;> omega
    exact h16₀ (by simpa [χ,hx] using ht)
  have hCutMode (ht : 26≤χ) : cut := by
    by_contra hn
    have ht' : 26≤χ₀ := by simpa [χ,hn] using ht
    by_cases hg : gap
    · simp [χ₀,hg] at ht'
      omega
    simp [χ₀,hg] at ht'
    have := hnoGap hg
    omega
  have h26 (hb : H.totalDegree=9) (ht : χ=26) : ¬Affine.WeakFloor H := by
    have hx := hCutMode (by omega)
    intro hw
    simp [χ,hx,pick,hb,hw] at ht
  have h27 (hb : H.totalDegree=9) (ht : χ=27) : Affine.WeakFloor H := by
    have hx := hCutMode (by omega)
    by_contra hw
    simp [χ,hx,pick,hb,hw] at ht
  have h26ten (hb : H.totalDegree=10) (ht : χ=26) : tenCredit := by
    have hx := hCutMode (by omega)
    by_contra hn
    by_cases h9 : nineCredit <;> by_cases hS : spareCredit <;> simp [χ,hx,pick,hb,hn,h9,hS] at ht
  have h27ten (hb : H.totalDegree=10) (ht : χ=27) : nineCredit := by
    have hx := hCutMode (by omega)
    by_contra hn
    by_cases h10 : tenCredit <;> by_cases hS : spareCredit <;> simp [χ,hx,pick,hb,hn,h10,hS] at ht
  have h29ten (hb : H.totalDegree=10) (ht : χ=29) : spareCredit := by
    have hx := hCutMode (by omega)
    by_contra hn
    by_cases h10 : tenCredit <;> by_cases h9 : nineCredit <;> simp [χ,hx,pick,hb,hn,h10,h9] at ht
  have h28 (ht : χ=28) :
      H.totalDegree=10 ∧ 14≤topSlope H ∧ 10*d+262144≤count 8 ∧ 8*d+3*178344+83800≤count 9 := by
    have hx := hCutMode (by omega)
    have hb : H.totalDegree=10 := by
      by_contra hn
      by_cases hw : Affine.WeakFloor H <;> simp [χ,hx,pick,hn,hw] at ht
    have hn₀ : ¬tenCredit := by
      intro he
      simp [χ,hx,pick,hb,he] at ht
    have hn₁ : ¬nineCredit := by
      intro he
      simp [χ,hx,pick,hb,hn₀,he] at ht
    have hn₂ : ¬spareCredit := by
      intro he
      simp [χ,hx,pick,hb,hn₀,hn₁,he] at ht
    have hn : ¬(tenCredit ∨ spareCredit) := fun h => h.elim hn₀ hn₂
    have ht' : (tenCredit ∨ spareCredit) ∨ nineCredit ∨
        (14≤topSlope H ∧ 10*d+262144≤count 8 ∧ 8*d+3*178344+83800≤count 9) :=
      τ.quad_ten g hh hu₆ htop hb hμ
    exact ⟨hb,(ht'.resolve_left hn).resolve_left hn₁⟩
  have h15 : χ=14 → topSlope H=15 := by
    intro h
    obtain ⟨⟨_,_,h₀⟩,hn⟩ := h14 h
    have h₁ : ¬16≤topSlope H := fun he => hn (Or.inl he)
    omega
  have hlow : χ=15 → H.totalDegree=12 → topSlope H≤14 := by
    intro hb hc
    by_contra! hd
    have hx : corner := ⟨hc,hp,hd⟩
    have hc' : ¬cut := by unfold cut band; omega
    have hb' : χ₀=15 := by simpa [χ,hc'] using hb
    by_cases hg : gap <;> simp [χ₀,mode₀,baseMode,hg,hc,hx] at hb' <;> split_ifs at hb' <;> omega
  have hLegacy (hx : χ₀≠14) (hy : χ₀≠16) : Affine.LegacyUses H.totalDegree χ₀ := by
    unfold Affine.LegacyUses
    by_cases hb11 : H.totalDegree=11
    · have hc : ¬corner := by unfold corner; omega
      by_cases hg : gap <;> by_cases h4 : fourth H≠0 <;> by_cases hF : F.totalDegree=8 <;> by_cases hs : 15≤topSlope H <;>
        simp [χ₀,mode₀,baseMode,hb11,hg,h4,hF,hc,hs]
    by_cases hb12 : H.totalDegree=12
    · by_cases hg : gap <;> by_cases hc : corner <;> by_cases h4 : fourth H≠0 <;> by_cases hN : Nine H <;>
        simp [χ₀,mode₀,baseMode,hb11,hb12,hg,hc,h4,hN] at hx hy ⊢
    have hc : ¬corner := by unfold corner; omega
    by_cases hg : gap <;> simp [χ₀,mode₀,baseMode,hb11,hb12,hg,hc]
  have hc : Affine.Route H.totalDegree (DoubleCut.topPair H) χ := by
    by_cases hx : χ=14
    · obtain ⟨hb,hr,_⟩ := (h14 hx).1
      rcases hr with hr|hr <;> rw [hb,hr,hx]
      · exact plans.1.route (by decide)
      exact plans.2.2.1.route (by decide)
    by_cases hy : χ=16
    · obtain ⟨hb,hr,_⟩ := (h16 hy).1
      rcases hr with hr|hr <;> rw [hb,hr,hy]
      · exact plans.2.1.route (by decide)
      exact plans.2.2.2.1.route (by decide)
    apply plans.2.2.2.2 _ _ _ hl hr hp
    by_cases hB : band
    · rw [Affine.Uses,if_pos hB]
      by_cases hC : cut
      · by_cases h10 : H.totalDegree=10
        · by_cases he : tenCredit <;> by_cases hn : nineCredit <;> by_cases hS : spareCredit <;> simp [χ,hC,pick,h10,he,hn,hS]
        · by_cases hw : Affine.WeakFloor H <;> simp [χ,hC,pick,h10,hw]
      have hg : gap := by
        by_contra hn
        exact hC ⟨hn,hB⟩
      have h11 : H.totalDegree≠11 := by unfold band at hB; omega
      have hcorner : ¬corner := by unfold band at hB; unfold corner; omega
      simp [χ,χ₀,hC,hg,mode₀,baseMode,h11,hcorner]
    have hn : ¬cut := fun h => hB h.2
    have h := hLegacy (by simpa [χ,hn] using hx) (by simpa [χ,hn] using hy)
    have hB' : ¬(H.totalDegree=10) := hB
    simpa [Affine.Uses,hB',χ,hn] using h
  have hs : 10≤χ ∧ χ%10=mode ∧ (χ<20 ↔ gap) := by
    rw [hEq]
    by_cases h : gap
    · rw [if_pos h];exact ⟨by omega,by omega,iff_of_true (by omega) h⟩
    rw [if_neg h];exact ⟨by omega,by omega,iff_of_false (by omega) h⟩
  have ha₀ : mode₀=0 → fourth H≠0 := by
    intro he hn
    by_cases hC : corner <;> by_cases h₀ : gap <;> by_cases h₁ : H.totalDegree=11 <;> by_cases h₂ : F.totalDegree=8 <;> simp [mode₀,baseMode,hC,h₀,h₁,h₂,hn] at he <;> split_ifs at he <;> omega
  have ha : mode=0 → fourth H≠0 := by
    intro he
    by_cases hx : cut
    · simp [mode,hx] at he <;> omega
    exact ha₀ (by simpa [mode,hx] using he)
  have hχ : χ<30 := by rw [hEq]; split <;> omega

  have hlow15 : DoubleCut.topPair H=2 → (χ=14 ∨ χ=15) → H.totalDegree=12 → topSlope H≤15 := by
    intro hr hm hb
    rcases hm with he|he
    · exact (h15 he).le
    exact (hlow he hb).trans (by decide)
  have hχbad : χ≠17 ∧ χ≠18 := by
    have he : χ≤16 ∨ 20≤χ := by
      by_cases hg : gap
      · have hn : ¬cut := fun h => h.1 hg
        left
        rw [hEq,if_pos hg,show mode=mode₀ from if_neg hn]
        exact Nat.add_le_add_left hmode₀ 10
      right
      rw [hEq,if_neg hg]
      exact Nat.le_add_right ..
    clear * - he
    omega
  have h14' : (χ=14 ∨ χ=16) → H.totalDegree+3 ≤ topSlope H := by
    intro h
    have hh : corner := h.elim (fun h => (h14 h).1) (fun h => (h16 h).1)
    obtain ⟨h₁,_,h₂⟩ := hh
    omega
  have h28' : χ=28 → H.totalDegree+4 ≤ topSlope H := by
    intro ht;have hh := h28 ht;omega
  have heB (hb : H.totalDegree=11) : χ%10=baseMode := by
    have hn : ¬cut := by unfold cut band; omega
    rw [hs.2.1]
    simp [mode,hn,mode₀,hb,show ¬corner by unfold corner;omega]
  have he₀ (hb : H.totalDegree=11) (hc : χ%10=0 ∨ χ%10=3) : topSlope H≤14 := by
    rw [heB hb] at hc
    clear * - hb hc
    by_contra! hn
    have ht : 15≤topSlope H := by omega
    by_cases h4 : fourth H≠0 <;> by_cases hF : F.totalDegree=8 <;> simp [baseMode,hb,h4,hF,ht] at hc
  have he₅ (hb : H.totalDegree=11) (hc : χ%10=5) : 15≤topSlope H := by
    rw [heB hb] at hc
    clear * - hb hc
    simp only [baseMode,if_pos hb] at hc
    split_ifs at hc <;> omega
  have he₁ (hb : H.totalDegree=11) (hc : χ%10=1) : fourth H=0 ∧ F.totalDegree=8 := by
    rw [heB hb] at hc
    clear * - hb hc
    simp only [baseMode,if_pos hb] at hc
    split_ifs at hc <;> first | omega | exact ⟨not_ne_iff.mp (by assumption),by assumption⟩
  refine τ.takeRoute (χ:=χ) g hh hu₆ htop hl hr (fun h => ha (by omega)) hχ hχbad
    h14' h28' he₀ he₅ he₁ hlow hlow15 ?_ μ hμ hc ?_
  · by_cases hg : gap
    · exact Or.inl (hs.2.2.mpr hg)
    unfold gap at hg
    push Not at hg
    right
    refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  intro L₀ L₁ y hLtop hS
  refine ⟨?_,by intro he;omega⟩
  intro M
  have hd : d≤262144 := by have := τ.short;unfold d;omega
  have hv : ∀ n : ℕ, 1 ≤ n → n ≤ (if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hx
    split at hx <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (by omega : ¬ χ<10),if_neg (Nat.not_le_of_lt hχ),enhanced]
  try dsimp only
  simp only [hχbad.1,hχbad.2,false_and,if_false,Nat.max_zero,Nat.zero_max]
  rw [show χ%10=mode from hs.2.1]
  generalize hG : (if L₀-L₁<y then L₁-H.totalDegree else 0) = G at hv ⊢
  simp only [max_le_iff]
  have hg3 (hb : H.totalDegree=12) (hg : G=3) : topSlope H=15 := by
    have hl : L₀-L₁<y := by
      by_contra! he
      rw [if_neg (Nat.not_lt_of_ge he)] at hG
      omega
    have hs' := hS.resolve_right (Nat.not_le_of_lt hl)
    rw [if_pos hl] at hG
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · split
    next h =>
      obtain ⟨hb,hm,hℓ,rfl⟩ := h
      simpa only [Nat.add_comm (8*(131071+D.natDegree))] using τ.middleFourth g hh hu₆ hb (ha hm) (by omega) hμ
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hm,hℓ,rfl⟩ := h
      exact τ.lowFourth g hh hu₆ (ha hm) (by omega) hμ
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,rfl⟩ := h
      apply τ.strongFloor_eight g hh hu₆ htop hμ (by omega)
      intro hf
      have hv := degree_step 3 (degree_step 3 hb.le)
      have := hf.2
      omega
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      exact τ.strongFloor_eight g hh hu₆ htop hμ (by omega) (h26 hb hc)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      exact weakFloor_seven hu₆ htop hμ (h27 hb hc)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      change 524288+10*d≤count 10
      rw [Nat.add_comm 524288 (10*d)]
      exact (h26ten hb hc).1
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      change 524286+8*d≤count 8
      rw [Nat.add_comm 524286 (8*d)]
      exact (h26ten hb hc).2
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      change 524288+9*d≤count 9
      rw [Nat.add_comm 524288 (9*d)]
      exact (h27ten hb hc)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨_,hc,rfl⟩ := h
      change 262144+10*d≤count 8
      rw [Nat.add_comm 262144 (10*d)]
      exact (h28 hc).2.2.1
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨_,hc,rfl⟩ := h
      change 3*178344+83800+8*d≤count 9
      rw [Nat.add_comm (3*178344+83800) (8*d), ←Nat.add_assoc]
      exact (h28 hc).2.2.2
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      change 524288+10*d≤count 10
      rw [Nat.add_comm 524288 (10*d)]
      exact (h29ten hb hc).1
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      change 3*178344+83800+8*d≤count 9
      rw [Nat.add_comm (3*178344+83800) (8*d), ←Nat.add_assoc]
      exact (h29ten hb hc).2.1
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hc,rfl⟩ := h
      exact (h29ten hb hc).2.2
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hg,hc,rfl⟩ := h
      exact ten_budget hμ hu₆ hb (hg3 hb hg) (by omega) (h14 hc).2
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hb,hg,hc,rfl⟩ := h
      exact nine_budget hμ hu₆ hb (hg3 hb hg) (by omega) (h16 hc).2
    exact Nat.zero_le _
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hs.2.2.mp ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hμ (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := τ.second_reserve g hh hu₆ htop hμ M h.2
      exact le_trans (by omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb⟩ := h
      have hin := τ.floor_reserve g hh hu₆ htop hμ 8 (by decide) (by decide) hb
      norm_num at hin
      exact le_trans (by unfold d at *;omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hs',hm,hb⟩ := h
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆
        (hv 4 (by decide) hs') (by omega) hb (by omega) d hd
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb,hs'⟩ := h
      rcases hs' with hs'|hc'
      · have h₃ := hv 3 (by decide) hs'
        exact τ.slope_three g hh hu₆ hb hμ (by omega)
      have hn : fourth H=0 := by
        by_contra hn
        have hng : ¬gap := fun he => by have := hs.2.2.mpr he;omega
        have hcut : ¬cut := by unfold cut band; omega
        have hm : mode=0 := by simp [mode,mode₀,hcut,hb,hng,hn]
        omega
      exact τ.fourth_twelve g hh hu₆ hb htop hn hμ
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree=8 := by
        have he : baseMode=1 := by
          unfold mode mode₀ at hm
          split_ifs at hm <;> omega
        unfold baseMode at he
        split_ifs at he <;> first | exact ⟨not_ne_iff.mp (by assumption),by assumption⟩ | contradiction | omega
      exact le_trans (by unfold d; omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        ha'.2 (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree≠8 ∧ H.totalDegree=11 := by
        have he : baseMode=3 := by
          unfold mode mode₀ at hm
          split_ifs at hm <;> omega
        unfold baseMode at he
        split_ifs at he <;> first | exact ⟨not_ne_iff.mp (by assumption),by assumption,by assumption⟩ | contradiction | omega
      have hdeg : F.totalDegree ≤ 9 := degree_step 3 (degree_step 3 ha'.2.2.le)
      by_cases hmin : F.totalDegree ≤ 7
      · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu₆ htop ha'.1 hmin hμ)
      have he : F.totalDegree=9 := by omega
      exact le_trans (by unfold d;omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        he (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      exact le_trans (by omega) (τ.fourth_reserve g hh hu₆ (ha hm) hμ 9 (by decide))
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=5) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+5-6=H.totalDegree-1 by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=6) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+6-6=H.totalDegree by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) (by omega)
      exact slope_strong_5 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) (by omega)
      exact slope_strong_6 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
end Aster71.Swell
end
end
end

section
set_option linter.all false
set_option Elab.async false
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+1007) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end BevelChordProof
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Affine7111
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132078 ∧
    First fam (sitesK fam) R H ∧ ShortPick fam (sitesK fam) R H ∧
    5 ≤ Raw.index H ∧ Raw.index H ≤ 12 ∧ wideGarden H.totalDegree (Raw.index H)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 1007 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132078 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have hs : Fits fam 132078 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_max q hit
  rcases routes cap high with hg|hg|hg
  · have hlo := Inlet.beyond_four src fit rich pick hg
    have hh : First f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    exact inside ⟨f,D,_,R,H,τ',src,fit,hh,pick,hlo,high,reduce_pairs hg hlo⟩
  · exact rich.reject q src.seed (graph_sound hg)
  exact inlet.grid_reject rich hg le_rfl fit

theorem lower (plans : Swell.Affine.All) : GoalPacket7101.ExcludeAt 250220000000000000 1 1007 := by
  apply low
  rintro ⟨f,D,S,R,H,τ,src,fit,first,pick,lo,hi,hg⟩
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨G,hh⟩ := settle src fit τ first pick hg
  have g : Inlet embedK f R extK := ⟨src.seed,fit,src.table⟩
  exact τ.reject_affine g hh plans

end Affine7111
end

section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option autoImplicit false
namespace Aster71.Swell.Affine
open Bevel
variable {b r χ κ i j g₀ g₁ L g h : ℕ} {Q : ℕ → ℕ}
def fee (κ M h : ℕ) := optLine κ M/16+optLine κ M%16*h

theorem GradeRegion.buy (c : GradeRegion b 6 r κ i j g₀ g₁) (hl : i≤L) (hu : L<j)
    (gl : g₀≤g) (gu : g≤g₁) (he : κ%100=χ)
    (a : fee κ 8 h ≤ Q 8) (d : fee κ 9 h ≤ Q 9)
    (e : fee κ 10 h ≤ Q 10) (f : fee κ 11 h ≤ Q 11) :
    Ticket b r χ L g h Q := by
  refine ⟨κ,⟨he,Or.inr ?_⟩,c L g hl hu gl gu⟩
  intro M
  by_cases h8 : M=8
  · subst M;exact a
  by_cases h9 : M=9
  · subst M;exact d
  by_cases h10 : M=10
  · subst M;exact e
  by_cases h11 : M=11
  · subst M;exact f
  simp [optLine,h8,h9,h10,h11]

end Aster71.Swell.Affine
end
