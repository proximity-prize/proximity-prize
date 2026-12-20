import ProximityPrize.SubmissionLower.Early7034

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

open Koala7024.Contact (Factors factors_exist Leading leading_zero leading_mul)
open Koala7000.FloorBeforeFrob (hasseZ4_mul)

set_option maxHeartbeats 5000000

/-- In tenths of a point, with a separate allowance for the last two slope degrees. -/
def tariff (x : Box) : ℤ := 100000000000000 * (210*(x.d : ℤ)+810*x.r+27*x.b)
def premium (r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 then 275000000000000000 else 459000000000000000

def bound1 : Box := ⟨118,26,117000,428⟩
def bound2 : Box := ⟨132,29,119000,505⟩
def bound6 : Box := ⟨199,45,60000,711⟩
def unsave (x : Box) : Box := ⟨x.d,x.r,0,x.b⟩
def cost1 (x : Box) : ℤ :=
  fee (bound1 - unsave x) (bound2 - (2:ℕ) • unsave x) (250-3*x.d) (55-3*x.r)
def cost2 (x z : Box) : ℤ :=
  fee ⟨x.d-z.d,x.r-z.r,60000,x.b-z.b⟩ (bound6 - (6:ℕ) • unsave z) 263 58

private def Lin (f : ℤ → ℤ → ℤ) :=
  ∀ a b, f a b = f 0 0 + a * (f 1 0 - f 0 0) + b * (f 0 1 - f 0 0)

private def Four (a b : ℤ) (p : ℤ → ℤ → Prop) :=
  p 0 0 ∧ p a 0 ∧ p b b ∧ p a b

private lemma check_four {f : ℤ → ℤ → ℤ} {a b x y K0 : ℤ} (hf : Lin f)
    (hx : x ≤ a) (hy : y ≤ b) (h0 : 0 ≤ y) (hle : y ≤ x)
    (h : Four a b (fun u v => f u v ≤ K0)) : f x y ≤ K0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [hf a 0] at h₂
  rw [hf b b] at h₃
  rw [hf a b] at h₄
  rw [hf x y]
  set m := f 1 0 - f 0 0
  set n := f 0 1 - f 0 0
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · exact le_trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hx hm) _)
        (mul_le_mul_of_nonneg_right hy hn)) h₄
    · have hny := mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hn)
      have hmx := mul_le_mul_of_nonneg_right hx hm
      simp only [zero_mul,add_zero] at h₂
      omega
  · have hmx := mul_le_mul_of_nonpos_right hle (le_of_not_ge hm)
    by_cases hn : 0 ≤ m+n
    · have hny := mul_le_mul_of_nonneg_right hy hn
      rw [mul_add,mul_add] at hny
      omega
    · have hny := mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hn)
      rw [mul_add] at hny
      omega

/-- Polarization in the two slope degrees. The diagonal identity and the
four affine identities below verify this expansion. -/
private def bill (d m b e r u l w : ℤ) : ℤ :=
  let mix1 := (118-d)*(55-3*l)+(26-r)*(195-3*d+3*l)
  let mix2 := (132-2*d)*(55-3*l)+(29-2*r)*(195-3*d+3*l)
  let f0 := 57000+18*2130706433
  let f1 := 59000+24*2130706433
  let first := 10*(f0*(133-2*d)+f1*(118-d))+89*(f0*mix2+f1*mix1)
  let opp := 60000+2130706433*(b-e)
  let partner := 60000+2130706433*(711-6*e)
  let last := 10*(3*opp+(2*2130706433+2)*(d-m)+(r-u))+
    89*(opp*(780-6*m)+2*2130706433*(57*(d-m)+205*(r-u))+partner*(d-m))
  (8243732009700907640
    - 139492434281439584 * l
    + 106875604956416410 * w
    - 139492434281439584 * r
    - 2960548598287724 * r * l
    + 120 * r * w
    + 106875604956416410 * u
    + 120 * u * l
    - 240 * u * w
    - 12187572614154144 * b
    + 622375087666434 * b * l
    - 466496866441020 * b * w
    + 622375087666434 * b * r
    + 9102377881776 * b * r * l
    - 466496866441020 * b * u
    - 4377558860280116 * e
    - 466496866441020 * e * l
    + 932993732882040 * e * w
    - 466496866441020 * e * r
    + 932993732882040 * e * u
    - 79188051331555800 * d
    + 2960548598287724 * d * l
    - 120 * d * w
    + 2960548598287724 * d * r
    - 120 * d * u
    + 351540992967804 * d * b
    - 9102377881776 * d * b * l
    - 9102377881776 * d * b * r
    - 259929139174536 * d * e
    + 53285031514767276 * m
    - 120 * m * l
    + 240 * m * w
    - 120 * m * r
    + 240 * m * u
    - 259929139174536 * m * b
    + 519858278349072 * m * e) + 4*(first+last)

private lemma bill_d (b e r u l w : ℤ) : Lin (fun d m => bill d m b e r u l w) := by
  intro a b; unfold bill;ring

private lemma bill_b (d m r u l w : ℤ) : Lin (fun b e => bill d m b e r u l w) := by
  intro a b; unfold bill;ring

private lemma bill_r (d m b e l w : ℤ) : Lin (fun r u => bill d m b e r u l w) := by
  intro a b; unfold bill;ring

private lemma bill_l (d m b e r u : ℤ) : Lin (fun l w => bill d m b e r u l w) := by
  intro a b; unfold bill;ring

set_option maxHeartbeats 400000 in
private lemma bill_ok {d m b e r u : ℤ}
    (hd : d ≤ 66) (hm : m ≤ 33) (hmd : m ≤ d) (hm0 : 0 ≤ m)
    (hb : b ≤ 252) (he : e ≤ 118) (heb : e ≤ b) (he0 : 0 ≤ e)
    (hr : r ≤ 14) (hu : u ≤ 7) (hur : u ≤ r) (hu0 : 0 ≤ u) :
    bill d m b e r u r u ≤ 8632000000000000000 := by
  have h0 (r u l w : ℤ) (h : Four 252 118 (fun b e => Four 66 33
      (fun d m => bill d m b e r u l w ≤ 8632000000000000000))) :
      bill d m b e r u l w ≤ 8632000000000000000 := by
    have h1 (b e : ℤ) (h : Four 66 33 (fun d m => bill d m b e r u l w ≤ 8632000000000000000)) :
        bill d m b e r u l w ≤ 8632000000000000000 :=
      @check_four (fun d m => bill d m b e r u l w) 66 33 d m 8632000000000000000 (bill_d b e r u l w) hd hm hm0 hmd h
    exact @check_four (fun b e => bill d m b e r u l w) 252 118 b e 8632000000000000000 (bill_b d m r u l w) hb he he0 heb
      ⟨h1 0 0 h.1,h1 252 0 h.2.1,h1 118 118 h.2.2.1,h1 252 118 h.2.2.2⟩
  have corner (l w : ℤ) (h : Four 14 7 fun r u => Four 252 118 (fun b e => Four 66 33
      (fun d m => bill d m b e r u l w ≤ 8632000000000000000))) :
      bill d m b e r u l w ≤ 8632000000000000000 :=
    @check_four (fun r u => bill d m b e r u l w) 14 7 r u 8632000000000000000 (bill_r d m b e l w) hr hu hu0 hur
      ⟨h0 0 0 l w h.1,h0 14 0 l w h.2.1,h0 7 7 l w h.2.2.1,h0 14 7 l w h.2.2.2⟩
  exact @check_four (fun l w => bill d m b e r u l w) 14 7 r u 8632000000000000000 (bill_l d m b e r u) hr hu hu0 hur
    ⟨corner 0 0 (by unfold Four;decide +kernel),corner 14 0 (by unfold Four;decide +kernel),
     corner 7 7 (by unfold Four;decide +kernel),corner 14 7 (by unfold Four;decide +kernel)⟩

structure Ledger (x z : Box) : Prop where
  xsmall : x ≤ ⟨66,14,59500,252⟩
  zsmall : z ≤ ⟨33,7,10000,118⟩
  sub : z ≤ x
  valid : x.r ≤ x.d
  gap : x.d ≤ 65 + x.r

lemma ledger_ok {x z : Box} (h : Ledger x z) :
    cost1 x + cost2 x z + tariff z ≤ 2158000000000000000 := by
  rcases h with ⟨⟨h1,h2,h3,h4⟩,⟨g1,g2,g3,g4⟩,⟨t1,t2,t3,t4⟩,h5,h6⟩
  dsimp only at h1 h2 h3 h4 g1 g2 g3 g4
  have hu := bill_ok (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := z.r)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have he : bill x.d z.d x.b z.b x.r z.r x.r z.r = 4 * (cost1 x + cost2 x z + tariff z) := by
    simp only [bill,cost1,cost2,tariff,fee,mix,zht,bound1,bound2,bound6,unsave,
      Box.smul_eq,Box.sub_eq,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show x.d ≤ 118 by omega),Nat.cast_sub (show x.r ≤ 26 by omega),
      Nat.cast_sub (show x.b ≤ 428 by omega),Nat.cast_sub (show 2*x.d ≤ 132 by omega),
      Nat.cast_sub (show 2*x.r ≤ 29 by omega),Nat.cast_sub (show 2*x.b ≤ 505 by omega),
      Nat.cast_sub (show 3*x.d ≤ 250 by omega),Nat.cast_sub (show 3*x.r ≤ 55 by omega),
      Nat.cast_sub (show 6*z.d ≤ 199 by omega),Nat.cast_sub (show 6*z.r ≤ 45 by omega),
      Nat.cast_sub (show 6*z.b ≤ 711 by omega),Nat.cast_sub t1,Nat.cast_sub t2,Nat.cast_sub t4]
    ring
  omega

end
end Koala7034
