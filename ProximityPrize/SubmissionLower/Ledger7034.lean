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
  if r = 0 then 0 else if r = 1 then 396000000000000000 else 606000000000000000

def bound1 : Box := ⟨114,25,60000,406⟩
def bound2 : Box := ⟨131,29,60000,465⟩
def bound6 : Box := ⟨191,43,60000,769⟩
def unsave (x : Box) : Box := ⟨x.d,x.r,0,x.b⟩
def cost1 (x : Box) : ℤ :=
  fee (bound1 - unsave x) (bound2 - (2:ℕ) • unsave x) (246-3*x.d) (54-3*x.r)
def cost2 (x z : Box) : ℤ :=
  fee ⟨x.d-z.d,x.r-z.r,60000,x.b-z.b⟩ (bound6 - (6:ℕ) • unsave z) 256 57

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
    7766733610905085296
    - 72348040366527656 * d
    + 50685740123021916 * m
    - 11475729163366040 * b
    - 3965250119843152 * e
    - 129156684036482896 * r
    + 103960568888337746 * u
    - 129156684036482896 * l
    + 103960568888337746 * w
    + 343955678066324 * d * b
    - 259929139174536 * d * e
    + 2905934330997068 * d * r
    - 120 * d * u
    + 2905934330997068 * d * l
    - 120 * d * w
    - 259929139174536 * m * b
    + 519858278349072 * m * e
    - 120 * m * r
    + 240 * m * u
    - 120 * m * l
    + 240 * m * w
    + 609859318078992 * b * r
    - 452843299618356 * b * u
    + 609859318078992 * b * l
    - 452843299618356 * b * w
    - 452843299618356 * e * r
    + 905686599236712 * e * u
    - 452843299618356 * e * l
    + 905686599236712 * e * w
    - 2905934330997068 * r * l
    + 120 * r * w
    + 120 * u * l
    - 240 * u * w
    - 9102377881776 * d * b * r
    - 9102377881776 * d * b * l
    + 9102377881776 * b * r * l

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
    (hd : d ≤ 65) (hm : m ≤ 31) (hmd : m ≤ d) (hm0 : 0 ≤ m)
    (hb : b ≤ 232) (he : e ≤ 128) (heb : e ≤ b) (he0 : 0 ≤ e)
    (hr : r ≤ 14) (hu : u ≤ 7) (hur : u ≤ r) (hu0 : 0 ≤ u) :
    bill d m b e r u r u ≤ 7896000000000000000 := by
  have h0 (r u l w : ℤ) (h : Four 232 128 (fun b e => Four 65 31
      (fun d m => bill d m b e r u l w ≤ 7896000000000000000))) :
      bill d m b e r u l w ≤ 7896000000000000000 := by
    have h1 (b e : ℤ) (h : Four 65 31 (fun d m => bill d m b e r u l w ≤ 7896000000000000000)) :
        bill d m b e r u l w ≤ 7896000000000000000 :=
      @check_four (fun d m => bill d m b e r u l w) 65 31 d m 7896000000000000000 (bill_d b e r u l w) hd hm hm0 hmd h
    exact @check_four (fun b e => bill d m b e r u l w) 232 128 b e 7896000000000000000 (bill_b d m r u l w) hb he he0 heb
      ⟨h1 0 0 h.1,h1 232 0 h.2.1,h1 128 128 h.2.2.1,h1 232 128 h.2.2.2⟩
  have corner (l w : ℤ) (h : Four 14 7 fun r u => Four 232 128 (fun b e => Four 65 31
      (fun d m => bill d m b e r u l w ≤ 7896000000000000000))) :
      bill d m b e r u l w ≤ 7896000000000000000 :=
    @check_four (fun r u => bill d m b e r u l w) 14 7 r u 7896000000000000000 (bill_r d m b e l w) hr hu hu0 hur
      ⟨h0 0 0 l w h.1,h0 14 0 l w h.2.1,h0 7 7 l w h.2.2.1,h0 14 7 l w h.2.2.2⟩
  exact @check_four (fun l w => bill d m b e r u l w) 14 7 r u 7896000000000000000 (bill_l d m b e r u) hr hu hu0 hur
    ⟨corner 0 0 (by unfold Four;decide +kernel),corner 14 0 (by unfold Four;decide +kernel),
     corner 7 7 (by unfold Four;decide +kernel),corner 14 7 (by unfold Four;decide +kernel)⟩

structure Ledger (x z : Box) : Prop where
  xsmall : x ≤ ⟨65,14,30000,232⟩
  zsmall : z ≤ ⟨31,7,10000,128⟩
  sub : z ≤ x
  valid : x.r ≤ x.d
  gap : x.d ≤ 64 + x.r

lemma ledger_ok {x z : Box} (h : Ledger x z) :
    cost1 x + cost2 x z + tariff z ≤ 1974000000000000000 := by
  rcases h with ⟨⟨h1,h2,h3,h4⟩,⟨g1,g2,g3,g4⟩,⟨t1,t2,t3,t4⟩,h5,h6⟩
  dsimp only at h1 h2 h3 h4 g1 g2 g3 g4
  have hu := bill_ok (d := x.d) (m := z.d) (b := x.b) (e := z.b) (r := x.r) (u := z.r)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have he : bill x.d z.d x.b z.b x.r z.r x.r z.r = 4 * (cost1 x + cost2 x z + tariff z) := by
    simp only [bill,cost1,cost2,tariff,fee,mix,zht,bound1,bound2,bound6,unsave,
      Box.smul_eq,Box.sub_eq,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show x.d ≤ 114 by omega),Nat.cast_sub (show x.r ≤ 25 by omega),
      Nat.cast_sub (show x.b ≤ 406 by omega),Nat.cast_sub (show 2*x.d ≤ 131 by omega),
      Nat.cast_sub (show 2*x.r ≤ 29 by omega),Nat.cast_sub (show 2*x.b ≤ 465 by omega),
      Nat.cast_sub (show 3*x.d ≤ 246 by omega),Nat.cast_sub (show 3*x.r ≤ 54 by omega),
      Nat.cast_sub (show 6*z.d ≤ 191 by omega),Nat.cast_sub (show 6*z.r ≤ 43 by omega),
      Nat.cast_sub (show 6*z.b ≤ 769 by omega),Nat.cast_sub t1,Nat.cast_sub t2,Nat.cast_sub t4]
    ring
  omega

end
end Koala7034
