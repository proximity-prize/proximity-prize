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
def tariff (x : Box) : ℤ := 100000000000000 * (225*(x.d : ℤ)+850*x.r+31*x.b)
def premium (d r : ℕ) : ℤ :=
  if r = 0 then 0
  else if r = 1 then
    if d ≤ 1 then 180000000000000000
    else if d = 2 then 210000000000000000
    else 250000000000000000
  else if r = 2 then 385000000000000000 else if r = 3 then 393000000000000000
  else if r = 4 then 404000000000000000 else 408000000000000000
def extra (d j : ℕ) : ℤ :=
  if j = 1 then
    if d ≤ 1 then 180000000000000000
    else if d = 2 then 210000000000000000
    else 250000000000000000
  else if j = 2 then 135000000000000000
  else if j = 3 then 8000000000000000 else if j = 4 then 11000000000000000
  else if j = 5 then 4000000000000000 else 0

def bound1 : Box := ⟨118,26,1400000,477⟩
def bound2 : Box := ⟨132,29,1400000,565⟩
def bound7 : Box := ⟨216,48,70000,842⟩
def small : Box := ⟨30,6,10000,120⟩
def side (x : Box) : ℤ := fee x small 60 12
def sideMax (x : Box) : ℤ := fee ⟨x.d,x.r,10000,x.b⟩ small 60 12
def baseBill (x : Box) : ℤ := tariff x + 1000000000000000 * (x.d : ℤ)
def lateBill (x : Box) : ℤ := baseBill x + 2 * side x + premium x.d x.r

def unsave (x : Box) : Box := ⟨x.d,x.r,0,x.b⟩
def cost1 (x : Box) : ℤ :=
  fee (bound1 - unsave x) (bound2 - (2:ℕ) • unsave x) (250-3*x.d) (55-3*x.r)
def cost2 (x z : Box) : ℤ :=
  fee ⟨x.d-z.d,x.r-z.r,700000,x.b-z.b⟩ (bound7 - (7:ℕ) • unsave z) (216+x.d-6*z.d) (48+x.r-7*z.r)

private def Lin (f : ℤ → ℤ → ℤ) :=
  ∀ a b, f a b = f 0 0 + a * (f 1 0 - f 0 0) + b * (f 0 1 - f 0 0)

private def Lin1 (f : ℤ → ℤ) :=
  ∀ a, f a = f 0 + a * (f 1 - f 0)

private def Four (c a b : ℤ) (p : ℤ → ℤ → Prop) :=
  p c c ∧ p a c ∧ p b b ∧ p a b

private lemma check_four {f : ℤ → ℤ → ℤ} {c a b x y K0 : ℤ} (hf : Lin f)
    (hx : x ≤ a) (hy : y ≤ b) (h0 : c ≤ y) (hle : y ≤ x)
    (h : Four c a b (fun u v => f u v ≤ K0)) : f x y ≤ K0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [hf c c] at h₁
  rw [hf a c] at h₂
  rw [hf b b] at h₃
  rw [hf a b] at h₄
  rw [hf x y]
  set m := f 1 0 - f 0 0
  set n := f 0 1 - f 0 0
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · have hmx := mul_le_mul_of_nonneg_right hx hm
      have hny := mul_le_mul_of_nonneg_right hy hn
      omega
    · have hny := mul_le_mul_of_nonpos_right h0 (le_of_not_ge hn)
      have hmx := mul_le_mul_of_nonneg_right hx hm
      omega
  · have hmx := mul_le_mul_of_nonpos_right hle (le_of_not_ge hm)
    by_cases hn : 0 ≤ m+n
    · have hny := mul_le_mul_of_nonneg_right hy hn
      rw [mul_add,mul_add] at hny
      omega
    · have hny := mul_le_mul_of_nonpos_right h0 (le_of_not_ge hn)
      rw [mul_add,mul_add] at hny
      omega

private lemma check_seg {f : ℤ → ℤ} {a b x K0 : ℤ} (hf : Lin1 f)
    (hl : a ≤ x) (hu : x ≤ b) (ha : f a ≤ K0) (hb : f b ≤ K0) : f x ≤ K0 := by
  rw [hf a] at ha
  rw [hf b] at hb
  rw [hf x]
  set m := f 1 - f 0
  by_cases hm : 0 ≤ m
  · have h1 := mul_le_mul_of_nonneg_right hu hm
    omega
  · have h1 := mul_le_mul_of_nonpos_right hl (le_of_not_ge hm)
    omega

/-- Coupled polarization in the slope degree r, for fixed u = z.r in 0..6.
Equals 2 * (cost1 x + cost2 x z + baseBill z + 2 * sideMax z) on the diagonal l = r. -/
private def bill (d m b e r u l : ℤ) : ℤ :=
    4819138818022855530
    - 86867539786455224 * l
    + 120719431166462336 * u
    + 1277367515349302 * u * l
    - 2235398494086296 * u^2
    - 86867539786455224 * r
    - 2047658012914566 * r * l
    + 1277367515349302 * r * u
    - 305702997530364 * e
    - 254866580689728 * e * l
    + 1338049548621072 * e * u
    - 11946870969831 * e * u * l
    + 37168043017252 * e * u^2
    - 254866580689728 * e * r
    + 2654860215518 * e * r * l
    - 11946870969831 * e * r * u
    - 6682692258093942 * b
    + 343045866419433 * b * l
    - 892033032414048 * b * u
    + 1327430107759 * b * u * l
    - 18584021508626 * b * u^2
    + 343045866419433 * b * r
    + 4551188940888 * b * r * l
    + 1327430107759 * b * r * u
    + 32738148882688296 * m
    - 1117696630443148 * m * l
    + 4151454346160284 * m * u
    - 1117696630443148 * m * r
    + 364691713072280 * m * e
    + 10619440862072 * m * e * l
    - 69026365603468 * m * e * u
    + 10619440862072 * m * e * r
    - 236960123826796 * m * b
    - 1327430107759 * m * b * l
    + 34513182801734 * m * b * u
    - 1327430107759 * m * b * r
    - 48839668364357132 * d
    + 2047658012914566 * d * l
    - 2554735030698604 * d * u
    + 2047658012914566 * d * r
    - 145936345009036 * d * e
    - 2654860215518 * d * e * l
    + 23893741939662 * d * e * u
    - 2654860215518 * d * e * r
    + 193975252247454 * d * b
    - 4551188940888 * d * b * l
    - 2654860215518 * d * b * u
    - 4551188940888 * d * b * r

private lemma bill_d (b e r u l : ℤ) : Lin (fun d m => bill d m b e r u l) := by
  intro a c; unfold bill; ring

private lemma bill_b (d m r u l : ℤ) : Lin (fun b e => bill d m b e r u l) := by
  intro a c; unfold bill; ring

private lemma bill_r (d m b e u l : ℤ) : Lin1 (fun r => bill d m b e r u l) := by
  intro a; unfold bill; ring

private lemma bill_l (d m b e r u : ℤ) : Lin1 (fun l => bill d m b e r u l) := by
  intro a; unfold bill; ring

private lemma bill_at_u {d m b e r : ℤ} {u K0 : ℤ}
    (hd : d ≤ 66) (hm : m ≤ 30) (hmd : m ≤ d) (hmu : u ≤ m)
    (hb : b ≤ 282) (he : e ≤ 120) (heb : e ≤ b) (he0 : 0 ≤ e)
    (hl : u ≤ r) (hr : r ≤ 14)
    (hc00 : Four 0 282 120 (fun b e => Four u 66 30 (fun d m => bill d m b e u u u ≤ K0)))
    (hc01 : Four 0 282 120 (fun b e => Four u 66 30 (fun d m => bill d m b e u u 14 ≤ K0)))
    (hc10 : Four 0 282 120 (fun b e => Four u 66 30 (fun d m => bill d m b e 14 u u ≤ K0)))
    (hc11 : Four 0 282 120 (fun b e => Four u 66 30 (fun d m => bill d m b e 14 u 14 ≤ K0))) :
    bill d m b e r u r ≤ K0 := by
  have h0 (rv lv : ℤ) (h : Four 0 282 120 (fun b e => Four u 66 30 (fun d m => bill d m b e rv u lv ≤ K0))) :
      bill d m b e rv u lv ≤ K0 := by
    have h1 (bv ev : ℤ) (h' : Four u 66 30 (fun d m => bill d m bv ev rv u lv ≤ K0)) :
        bill d m bv ev rv u lv ≤ K0 :=
      @check_four (fun d m => bill d m bv ev rv u lv) u 66 30 d m K0 (bill_d bv ev rv u lv) hd hm hmu hmd h'
    exact @check_four (fun b e => bill d m b e rv u lv) 0 282 120 b e K0 (bill_b d m rv u lv) hb he he0 heb
      ⟨h1 0 0 h.1, h1 282 0 h.2.1, h1 120 120 h.2.2.1, h1 282 120 h.2.2.2⟩
  have hlu : bill d m b e r u u ≤ K0 :=
    @check_seg (fun rv => bill d m b e rv u u) u 14 r K0 (bill_r d m b e u u) hl hr (h0 u u hc00) (h0 14 u hc10)
  have hl14 : bill d m b e r u 14 ≤ K0 :=
    @check_seg (fun rv => bill d m b e rv u 14) u 14 r K0 (bill_r d m b e u 14) hl hr (h0 u 14 hc01) (h0 14 14 hc11)
  exact @check_seg (fun lv => bill d m b e r u lv) u 14 r K0 (bill_l d m b e r u) hl hr hlu hl14

structure Ledger (x z : Box) : Prop where
  xsmall : x ≤ ⟨66,14,700000,282⟩
  zsmall : z ≤ small
  sub : z ≤ x
  valid : x.r ≤ x.d
  zvalid : z.r ≤ z.d
  gap : x.d ≤ 65 + x.r

lemma ledger_ok {x z : Box} (h : Ledger x z) :
    cost1 x + cost2 x z + lateBill z ≤ 2730000000000000000 := by
  rcases h with ⟨⟨h1,h2,h3,h4⟩,⟨g1,g2,g3,g4⟩,⟨t1,t2,t3,t4⟩,h5,h5z,h6⟩
  dsimp only [small] at g1 g2 g3 g4
  dsimp only at h1 h2 h3 h4
  have hside : side z ≤ sideMax z :=
    fee_mono_left ⟨le_rfl, le_rfl, g3, le_rfl⟩ (by decide : small.r ≤ small.d) (by decide)
  have he : bill x.d z.d x.b z.b x.r z.r x.r = 2 * (cost1 x + cost2 x z + baseBill z + 2 * sideMax z) := by
    simp only [bill,cost1,cost2,baseBill,sideMax,tariff,fee,mix,zht,bound1,bound2,bound7,small,unsave,
      Box.smul_eq,Box.sub_eq,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show x.d ≤ 118 by omega),Nat.cast_sub (show x.r ≤ 26 by omega),
      Nat.cast_sub (show x.b ≤ 477 by omega),Nat.cast_sub (show 2*x.d ≤ 132 by omega),
      Nat.cast_sub (show 2*x.r ≤ 29 by omega),Nat.cast_sub (show 2*x.b ≤ 565 by omega),
      Nat.cast_sub (show 3*x.d ≤ 250 by omega),Nat.cast_sub (show 3*x.r ≤ 55 by omega),
      Nat.cast_sub (show 7*z.d ≤ 216 by omega),Nat.cast_sub (show 7*z.r ≤ 48 by omega),
      Nat.cast_sub (show 7*z.b ≤ 842 by omega),
      Nat.cast_sub (show 6*z.d ≤ 216+x.d by omega),Nat.cast_sub (show 7*z.r ≤ 48+x.r by omega),
      Nat.cast_sub t1,Nat.cast_sub t2,Nat.cast_sub t4]
    ring
  have hb : bill x.d z.d x.b z.b x.r z.r x.r + 2 * premium z.d z.r ≤ 5460000000000000000 := by
    have hzr : z.r ≤ 6 := g2
    interval_cases hu : z.r
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 0) (K0 := 5460000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 0 = 0 := by unfold premium; simp
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 1) (K0 := 4960000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 1 ≤ 250000000000000000 := by unfold premium; split_ifs <;> omega
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 2) (K0 := 4690000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 2 = 385000000000000000 := by unfold premium; simp
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 3) (K0 := 4674000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 3 = 393000000000000000 := by unfold premium; simp
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 4) (K0 := 4652000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 4 = 404000000000000000 := by unfold premium; simp
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 5) (K0 := 4644000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 5 = 408000000000000000 := by unfold premium; simp
      push_cast; omega
    · have hc := bill_at_u (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := 6) (K0 := 4644000000000000000)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
        (by unfold Four; decide +kernel) (by unfold Four; decide +kernel)
      have hp : premium z.d 6 = 408000000000000000 := by unfold premium; simp
      push_cast; omega
  unfold lateBill
  omega

end
end Koala7034
