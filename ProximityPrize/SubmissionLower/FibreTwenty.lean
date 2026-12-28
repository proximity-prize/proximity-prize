import ProximityPrize.SubmissionLower.FibreTables










import ProximityPrize.SubmissionLower.StrongTwelve
import ProximityPrize.SubmissionLower.FibreTall
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre

open Finset Polynomial
open Contact (localX)
open scoped Classical

variable {k : Type} [Field k] {F : B k}

private def quadraticDiscriminant (F : B k) : Polynomial k :=
  F.coeff 1 ^ 2 - 4 * F.coeff 2 * F.coeff 0

private theorem discriminant_shift (β : k) (hd : F.natDegree = 2) :
    quadraticDiscriminant (shift β F) = quadraticDiscriminant F := by
  have h0 : (shift β F).coeff 0 =
      F.coeff 0 + F.coeff 1 * C β + F.coeff 2 * (C β)^2 := by
    rw [shift, taylor_coeff_zero, eval_eq_sum_range, hd]
    simp [sum_range_succ]
  have h1 : (shift β F).coeff 1 = F.coeff 1 + 2 * F.coeff 2 * C β := by
    have hder := natDegree_derivative_le F
    rw [shift, taylor_coeff_one, eval_eq_sum_range' (n := 2) (by omega)]
    simp only [sum_range_succ, range_zero, sum_empty, coeff_derivative, pow_zero, pow_one]
    norm_num1 <;> ring
  have h2 : (shift β F).coeff 2 = F.coeff 2 := by
    rw [shift, ← hd, coeff_taylor_natDegree, coeff_natDegree]
  rw [quadraticDiscriminant, h0, h1, h2, quadraticDiscriminant]
  ring

private theorem quadratic_resultant (F : B k) :
    resultant F F.derivative 2 1 = -(F.coeff 2) * quadraticDiscriminant F := by
  rw [resultant, Matrix.det_fin_three, quadraticDiscriminant]
  norm_num [sylvester, Matrix.of_apply, Fin.addCases, Set.mem_Icc, coeff_derivative]
  ring

private theorem quadratic_discriminant_ne (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hd : F.natDegree = 2) : quadraticDiscriminant F ≠ 0 := by
  have hder := natDegree_derivative_le F
  have hne := resultant_relPrime_ne hf hc (show F.derivative.natDegree ≤ 1 by omega)
  rw [hd, quadratic_resultant] at hne
  exact right_ne_zero_of_mul hne

private theorem quadratic_discriminant_degree {d c : ℕ} (hx : Cap d (2 * d + c) F) :
    (quadraticDiscriminant F).natDegree ≤ 2 * d + 2 * c := by
  have hb (j : ℕ) (hj : j ≤ 2) : (F.coeff j).natDegree + d * j ≤ 2 * d + c := by
    by_cases he : F.coeff j = 0
    · rw [he, natDegree_zero, zero_add]
      exact (Nat.mul_le_mul_left d hj).trans (by omega)
    · exact hx j he
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  unfold quadraticDiscriminant
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_pow_le (p := F.coeff 1) (n := 2)).trans (by omega)
  · calc
      _ ≤ ((4 : Polynomial k) * F.coeff 2).natDegree + (F.coeff 0).natDegree := natDegree_mul_le
      _ ≤ (4 : Polynomial k).natDegree + (F.coeff 2).natDegree + (F.coeff 0).natDegree :=
        Nat.add_le_add_right natDegree_mul_le _
      _ ≤ _ := by simp; omega

private theorem quadratic_contact_exponents {r z : ℕ}
    (hr : r ≤ 2) (hz : z ≤ r) (hfull : r = 2 → z = 2) :
    r^2 - z ≤ r ∧ r^2 - z ≤ (if z < 1 then r + 1 - 1 else r - 1) * 2 := by
  interval_cases r <;> interval_cases z <;> norm_num at *

private theorem quadratic_discriminant_order {α β : k} (hf : F ≠ 0)
    (hc : IsRelPrime F F.derivative) (hd : F.natDegree = 2) :
    localX α ^ (ord α β F ^ 2 - top α β F) ∣ quadraticDiscriminant F := by
  let r := ord α β F
  let z := top α β F
  have h := ord_degree (α := α) (β := β) hf hc
  rw [hd] at h
  obtain ⟨hlo, hhi⟩ := quadratic_contact_exponents h.1 (top_le hf) h.2
  have ht : Touch α β r z F := ord_touch hf
  have h0 : localX α ^ r ∣ (shift β F).coeff 0 := by simpa using ht 0
  have h1 := pow_dvd_pow_of_dvd (ht 1) 2
  rw [← pow_mul] at h1
  rw [← discriminant_shift β hd, quadraticDiscriminant]
  exact dvd_sub ((pow_dvd_pow _ hhi).trans h1)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ hlo).trans h0) _)

/-- The quadratic discriminant bounds the sum of the local polar contact orders. -/
theorem quad [CharP k 2130706433] {ι : Type} [Fintype ι] {pin msg : ι → k} {d c : ℕ}
    (hi : Function.Injective pin) (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hd : F.natDegree = 2) (hx : Cap d (2 * d + c) F) :
    (∑ i, (ord (pin i) (msg i) F ^ 2 - top (pin i) (msg i) F)) ≤ 2 * d + 2 * c := by
  exact (roots_order hi (quadratic_discriminant_ne hf hc hd)
    (fun i => quadratic_discriminant_order (α := pin i) (β := msg i) hf hc hd)).trans
      (quadratic_discriminant_degree hx)

end Aster71.Fibre
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre
open Finset Polynomial Contact
open scoped Classical

variable {k : Type} [Field k] {F : B k}

private theorem discr_ne (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hd : 0 < F.natDegree) : F.discr ≠ 0 := by
  have hr := resultant_relPrime_ne hf hc (natDegree_derivative_le F)
  intro hz
  apply hr
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hz, mul_zero]

private theorem discr_shift (hf : F ≠ 0) (β : k) (hd : 0 < F.natDegree) :
    (shift β F).discr = F.discr := by
  have hdegree : (shift β F).natDegree = F.natDegree := natDegree_taylor F (C β)
  have hlead : (shift β F).leadingCoeff = F.leadingCoeff := leadingCoeff_taylor _ _
  have hder : (shift β F).derivative = shift β F.derivative := (taylor_derivative _ _).symm
  have hr : resultant (shift β F) (shift β F).derivative
      (shift β F).natDegree ((shift β F).natDegree-1) =
      resultant F F.derivative F.natDegree (F.natDegree-1) := by
    rw [hdegree, hder, shift_resultant β (natDegree_derivative_le F)]
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (hdegree.symm ▸ hd)),
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hdegree, hlead] at hr
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (leadingCoeff_ne_zero.mpr hf)) hr

private theorem discr_height {d c : ℕ} (hf : F ≠ 0) (hd : F.natDegree = 3)
    (hx : Cap d (3*d+c) F) : F.discr.natDegree ≤ 6*d+4*c := by
  let p := F.coeff
  have hweight (j : ℕ) (hj : j ≤ 3) : (p j).natDegree ≤ (3-j)*d+c := by
    by_cases hne : p j ≠ 0
    · have hb := hx j hne
      have he : (3-j)*d+d*j = 3*d := by
        rw [Nat.mul_comm d j, ← Nat.add_mul, Nat.sub_add_cancel hj]
      change (p j).natDegree+d*j ≤ _ at hb
      omega
    · simp [not_ne_iff.mp hne]
  have h0 : (p 0).natDegree ≤ 3*d+c := by simpa using hweight 0 (by decide)
  have h1 : (p 1).natDegree ≤ 2*d+c := hweight 1 (by decide)
  have h2 : (p 2).natDegree ≤ d+c := by simpa using hweight 2 (by decide)
  have h3 : (p 3).natDegree ≤ c := by simpa using hweight 3 (by decide)
  have scalar (m : ℕ) (P : Polynomial k) :
      ((m : Polynomial k)*P).natDegree ≤ P.natDegree := by
    rw [show (m : Polynomial k) = C (m : k) by simp]
    exact natDegree_C_mul_le _ _
  have hterm₁ : (p 2^2*p 1^2).natDegree ≤ 6*d+4*c := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 h2)
      (natDegree_pow_le_of_le 2 h1)).trans ?_
    omega
  have hterm₂ : (4*p 3*p 1^3).natDegree ≤ 6*d+4*c := by
    rw [mul_assoc]
    refine (scalar 4 _).trans ((natDegree_mul_le_of_le h3 (natDegree_pow_le_of_le 3 h1)).trans ?_)
    omega
  have hterm₃ : (4*p 2^3*p 0).natDegree ≤ 6*d+4*c := by
    rw [mul_assoc]
    refine (scalar 4 _).trans ((natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 h2) h0).trans ?_)
    omega
  have hterm₄ : (27*p 3^2*p 0^2).natDegree ≤ 6*d+4*c := by
    rw [mul_assoc]
    refine (scalar 27 _).trans ((natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 h3)
      (natDegree_pow_le_of_le 2 h0)).trans ?_)
    omega
  have hterm₅ : (18*p 3*p 2*p 1*p 0).natDegree ≤ 6*d+4*c := by
    rw [show 18*p 3*p 2*p 1*p 0 = 18*(p 3*p 2*p 1*p 0) by ac_rfl]
    refine (scalar 18 _).trans ((natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 h2) h1) h0).trans ?_)
    omega
  rw [discr_of_degree_eq_three (show F.degree = 3 by rw [degree_eq_natDegree hf, hd]; rfl)]
  exact natDegree_add_le_of_degree_le
    ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le hterm₁ hterm₂)) hterm₃)) hterm₄)) hterm₅

private def exponent (r z j : ℕ) : ℕ :=
  if z < j then r+1-j else r-j

private theorem discr_exponents {r z : ℕ} (hr : r ≤ 3) (hz : z ≤ r) (h3 : r = 3 → z = 3) :
    r^2-z ≤ exponent r z 2*2 + exponent r z 1*2 ∧
    r^2-z ≤ exponent r z 3 + exponent r z 1*3 ∧
    r^2-z ≤ exponent r z 2*3 + exponent r z 0 ∧
    r^2-z ≤ exponent r z 3*2 + exponent r z 0*2 ∧
    r^2-z ≤ exponent r z 3 + exponent r z 2 + exponent r z 1 + exponent r z 0 := by
  interval_cases r <;> interval_cases z <;> norm_num [exponent] at *

private theorem discr_order {α β : k} (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hd : F.natDegree = 3) : localX α^(ord α β F ^ 2 - top α β F) ∣ F.discr := by
  have hshift : (shift β F).natDegree = 3 := (natDegree_taylor F (C β)).trans hd
  have hshift_ne : shift β F ≠ 0 := mt (taylor_eq_zero (C β) F).mp hf
  rw [← discr_shift hf β (by omega), discr_of_degree_eq_three
    (show (shift β F).degree = 3 by rw [degree_eq_natDegree hshift_ne, hshift]; rfl)]
  let r := ord α β F
  let z := top α β F
  let e := exponent r z
  let x := localX α
  let p := (shift β F).coeff
  have hD := ord_degree (α := α) (β := β) hf hc
  have hz : z ≤ r := top_le hf
  have hr : r ≤ 3 := hD.1.trans hd.le
  have h3 : r = 3 → z = 3 := fun h => (hD.2 (h.trans hd.symm)).trans hd
  have ⟨h₁,h₂,h₃,h₄,h₅⟩ := discr_exponents hr hz h3
  have ht (j : ℕ) : x^e j ∣ p j := ord_touch hf j
  have hm₁ : x^(e 2*2+e 1*2) ∣ p 2^2*p 1^2 := by
    rw [pow_add, pow_mul, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (ht 2) 2) (pow_dvd_pow_of_dvd (ht 1) 2)
  have hm₂ : x^(e 3+e 1*3) ∣ p 3*p 1^3 := by
    rw [pow_add, pow_mul]
    exact mul_dvd_mul (ht 3) (pow_dvd_pow_of_dvd (ht 1) 3)
  have hm₃ : x^(e 2*3+e 0) ∣ p 2^3*p 0 := by
    rw [pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (ht 2) 3) (ht 0)
  have hm₄ : x^(e 3*2+e 0*2) ∣ p 3^2*p 0^2 := by
    rw [pow_add, pow_mul, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (ht 3) 2) (pow_dvd_pow_of_dvd (ht 0) 2)
  have hm₅ : x^(e 3+e 2+e 1+e 0) ∣ p 3*p 2*p 1*p 0 := by
    simp only [pow_add]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (ht 3) (ht 2)) (ht 1)) (ht 0)
  change x^(r^2-z) ∣ p 2^2*p 1^2 - 4*p 3*p 1^3 - 4*p 2^3*p 0 -
    27*p 3^2*p 0^2 + 18*p 3*p 2*p 1*p 0
  refine dvd_add (dvd_sub (dvd_sub (dvd_sub ?_ ?_) ?_) ?_) ?_
  · exact (pow_dvd_pow x h₁).trans hm₁
  · simpa only [← mul_assoc] using
      dvd_mul_of_dvd_right ((pow_dvd_pow x h₂).trans hm₂) (4 : Polynomial k)
  · simpa only [← mul_assoc] using
      dvd_mul_of_dvd_right ((pow_dvd_pow x h₃).trans hm₃) (4 : Polynomial k)
  · simpa only [← mul_assoc] using
      dvd_mul_of_dvd_right ((pow_dvd_pow x h₄).trans hm₄) (27 : Polynomial k)
  · simpa only [← mul_assoc] using
      dvd_mul_of_dvd_right ((pow_dvd_pow x h₅).trans hm₅) (18 : Polynomial k)

theorem cubic {ι : Type} [Fintype ι] {pin msg : ι → k} {d c : ℕ}
    (hi : Function.Injective pin) (hf : F ≠ 0) (hc : IsRelPrime F F.derivative)
    (hd : F.natDegree = 3) (hx : Cap d (3*d+c) F) :
    (∑ i, (ord (pin i) (msg i) F ^ 2 - top (pin i) (msg i) F)) ≤ 6*d+4*c :=
  (roots_order hi (discr_ne hf hc (by omega)) (fun _ => discr_order hf hc hd)).trans
    (discr_height hf hd hx)

end Aster71.Fibre
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


def factorCost (m : ℕ) : ℕ :=
  if m=2 ∨ m=3 then 2*m-2 else 2*m-1

def Disc (d m c : ℕ) (r z : ι → ℕ) : Prop :=
  (∑ i, (r i*r i-z i)) ≤ (m*m-m)*d + factorCost m*c

structure Sharpened (d : ℕ) (m c : V) (r z : ι → V) : Prop where
  an : Disc d m.a c.a (fun i => (r i).a) (fun i => (z i).a)
  bn : Disc d m.b c.b (fun i => (r i).b) (fun i => (z i).b)
  cn : Disc d m.c c.c (fun i => (r i).c) (fun i => (z i).c)
  dn : Disc d m.d c.d (fun i => (r i).d) (fun i => (z i).d)

def outlay (m : V) (w : Dual) : V :=
  ⟨w.hit.a + w.disc.a * (factorCost m.a) + w.mix.ab*m.b + w.mix.ac*m.c + w.mix.ad*m.d,
   w.hit.b + w.disc.b * (factorCost m.b) + w.mix.ab*m.a + w.mix.bc*m.c + w.mix.bd*m.d,
   w.hit.c + w.disc.c * (factorCost m.c) + w.mix.ac*m.a + w.mix.bc*m.b + w.mix.cd*m.d,
   w.hit.d + w.disc.d * (factorCost m.d) + w.mix.ad*m.a + w.mix.bd*m.b + w.mix.cd*m.c⟩

def sharpCost (e m : V) (w : Dual) : Bool :=
  let z := outlay m w
  let k := w.x + w.y
  decide (0 < k) && decide (z.a ≤ k * e.a) && decide (z.b ≤ k * e.b) &&
    decide (z.c ≤ k * e.c) && decide (z.d ≤ k * e.d)

def admitSharp (a b p q : ℕ) (ts : List Rate) (e m : V) (w : Dual) : Bool :=
  sharpCost e m w && (ts.all fun t => decide (meets e m w t 0) && decide (meets e m w t 1007)) &&
    (rows m).all (eligible a b p q e w)

def sharpCheck (a b p q : ℕ) (ts : List Rate) : List (V × V) → List Dual → Bool
  | [],_ => true
  | _::_,[] => false
  | (e,m)::s,w::ws => admitSharp a b p q ts e m w && sharpCheck a b p q ts s ws

theorem getSharp {a b p q : ℕ} {ts : List Rate} {s : List (V × V)} {ws : List Dual}
    {e m : V} (h : sharpCheck a b p q ts s ws = true) (hm : (e,m) ∈ s) :
    ∃ w, admitSharp a b p q ts e m w = true := by
  induction s generalizing ws with
  | nil => simp at hm
  | cons a s ih =>
    rcases a with ⟨e',m'⟩
    cases ws with
    | nil => simp [sharpCheck] at h
    | cons w ws =>
      rw [sharpCheck,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he|he
      · cases he
        exact ⟨w,h.1⟩
      · exact ih h.2 he

variable {a b p q h Q₁ Q₂ : ℕ} {ts : List Rate} {e m c : V} {w : Dual}
    {r z : ι → V}

theorem Totals.sumSharp (ht : Totals d t m c r z) (hu : Sharpened d m c r z) (hw : (rows m).all (eligible a b p q e w) = true) :
    83800*w.off + 178344*w.on ≤
    w.x * Charge a p e r z + w.y * Charge b q e r z + fixed m w * d + dot (outlay m w) c := by
  have term (i : ι) :
      (1-t i)*w.off + t i*w.on ≤
      localPay a b p q e w (r i) (z i) + dot w.hit ((r i).map (t i * ·)) := by
    have hv : fits m (r i) (z i) := ⟨ht.sa.1 i,ht.sb.1 i,ht.sc.1 i,ht.sd.1 i⟩
    have hl := List.all_eq_true.mp hw _ (in_rows hv)
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hl
    rcases ht.bits i with hh|hh
    · simpa [hh,V.map,dot] using hl.1
    · simpa [hh,V.map,dot] using hl.2
  have net := sum_le_sum (s := univ) (fun i _ => term i)
  simp only [sum_add_distrib,← sum_mul,ht.on,ht.off] at net
  apply net.trans
  simp only [localPay, dot, polarTerm, pairCost, V.map, sum_add_distrib, ← mul_sum, Charge]
  have cert := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (le_refl (w.x * Charge a p e r z + w.y * Charge b q e r z))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.disc.a hu.an) (Nat.mul_le_mul_left w.disc.b hu.bn)) (Nat.mul_le_mul_left w.disc.c hu.cn)) (Nat.mul_le_mul_left w.disc.d hu.dn)))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.mix.ab ht.ab) (Nat.mul_le_mul_left w.mix.ac ht.ac)) (Nat.mul_le_mul_left w.mix.ad ht.ad)) (Nat.mul_le_mul_left w.mix.bc ht.bc)) (Nat.mul_le_mul_left w.mix.bd ht.bd)) (Nat.mul_le_mul_left w.mix.cd ht.cd)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.hit.a ht.sa.2.1) (Nat.mul_le_mul_left w.hit.b ht.sb.2.1)) (Nat.mul_le_mul_left w.hit.c ht.sc.2.1)) (Nat.mul_le_mul_left w.hit.d ht.sd.2.1))
  refine le_trans cert ?_
  unfold fixed outlay pairCost polarTerm dot
  ring_nf
  exact le_rfl

theorem enoughSharp (hw : sharpCost e m w = true) :
    0 < w.x+w.y ∧ dot (outlay m w) c ≤ (w.x+w.y)*dot e c := by
  simp only [sharpCost,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h,h1⟩,h2⟩,h3⟩,h4⟩ := hw
  refine ⟨h,?_⟩
  unfold dot
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,
    ← Nat.mul_assoc]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right c.a h1) (Nat.mul_le_mul_right c.b h2)) (Nat.mul_le_mul_right c.c h3)) (Nat.mul_le_mul_right c.d h4))

theorem Totals.settleSharp (ht : Totals (131071+h) t m c r z)
    (hu : Sharpened (131071+h) m c r z) (hh : h ≤ 1007)
    (hA : Credit (131071+h) a p e m c r z Q₁) (hB : Credit (131071+h) b q e m c r z Q₂)
    (hw : admitSharp a b p q ts e m w = true) {s : Rate} (hs : s ∈ ts) :
    w.x*s.nine h + w.y*s.ten h ≤ w.x*Q₁ + w.y*Q₂ := by
  simp only [admitSharp,Bool.and_eq_true] at hw
  have hc := List.all_eq_true.mp hw.1.2 s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have h0 := interpolate hh hc.1 hc.2
  unfold meets at h0
  have h1 := ht.sumSharp hu hw.2
  have h2 := (enoughSharp (c := c) hw.1.1).2
  unfold Credit at hA hB
  have h3 := Nat.mul_le_mul_left w.x hA
  have h4 := Nat.mul_le_mul_left w.y hB
  linarith only [h0,h1,h2,h3,h4]

theorem Totals.sharpClaim (ht : Totals (131071+h) t m c r z)
    (hu : Sharpened (131071+h) m c r z) (hh : h ≤ 1007)
    (hA : Credit (131071+h) a p e m c r z Q₁) (hB : Credit (131071+h) b q e m c r z Q₂)
    {catalog : List (V × V)} {ws : List Dual} (hw : sharpCheck a b p q ts catalog ws = true)
    (hm : (e,m) ∈ catalog) {s : Rate} (hs : s ∈ ts) :
    s.nine h ≤ Q₁ ∨ s.ten h ≤ Q₂ := by
  obtain ⟨w,hw⟩ := getSharp hw hm
  have h1 := ht.settleSharp hu hh hA hB hw hs
  simp only [admitSharp,Bool.and_eq_true] at hw
  have h2 := (enoughSharp (c := c) hw.1.1).1
  by_contra! hn
  have h3 := Nat.mul_le_mul_left w.x hn.1
  have h4 := Nat.mul_le_mul_left w.y hn.2
  simp only [Nat.mul_succ] at h3 h4
  omega

end Aster71.Fibre.Ledger
end
end

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

-- Low nibble gives the width of each subsequent coefficient in bits.
private def unpackFibreSharpTable (n : ℕ) : Dual :=
  let b := n % 16
  let u := fun i : ℕ => (n >>> (4+i*b)) % (1 <<< b)
  ⟨u 0,u 1,u 2,u 3,⟨u 4,u 5,u 6,u 7⟩,⟨u 8,u 9,u 10,u 11⟩,⟨u 12,u 13,u 14,u 15,u 16,u 17⟩⟩

def ratesTwelve : List Rate := [
  ⟨1690937, 9, 1770930, 10⟩]

def tableTwelve : List Dual := [
  0x88104,0x187104,0x1000008f883,0x408000000b483,0x19200000000b503,0x200403000000ee404,0x200000080ac83,0x208000080ac83,
  0x201000100c883,0x200000100a483,0x20006000000b58805,0x301100000000bb214,0x10100010030085114,0x80080c0a883,0x4000140000000db61c56,0x100a000040010009bc625,
  0x100100000ee314,0x1000010f483,0x4080000009083,0x4080000408c83,0x4000000808883,0x2000e000000d68445,0x100200000cc224,0x1000010d013,
  0x800010e12,0x18000d823,0x1000018cc13,0x28e883,0x1000028e883,0x1000030e483,0x30c013,0x10000ee204,
  0x1000000d883,0x30100000000088114,0x1802101400000009cca25,0x4080000009013,0x1000100c883,0x20100000050083114,0x100100000aa114,0x208008000d893,
  0x201000110300a7124,0x6400000f78a35,0x107000000aaa2846,0x1000008d483,0x603100000000ee404,0x808000040d493,0xa200000840425,0x1000008b013,
  0x510000aa044,0x20c883,0x100a0d3114,0x1000020c883,0x28a013,0x100000d68805,0x7000001000000f3c2816,0x480200000100800acc625,
  0x5001c00000010000009a60896,0x408000080d093,0x60000381000000091204877,0x300a00006100000f78e45,0x2000101000000a281856,0x1000000b483,0xa00400000100000d68865,0x510000ee224,
  0x10000009013,0x10000088c13,0x100280c10425,0x1000018a883,0x1000000a281816,0x70000001000000089105837,0x800400000100000f78c35,0x5001400000010000008a208a6,
  0x10000000088114,0x1420000009a61c76,0x1400000010000000f1e0c037,0x400a42,0x10000009013,0x10000088c13,0x208013,0x1000000bef1c26,
  0x110000000300000000c0c023098,0x740040000000030000000d5a8d097,0x2000201000000bae2836,0x190000000200000000a9a925068,0x1c00000010000000fdf81237,0xcc12,0x1000000d342036,0x5000001000000fbe3436,
  0x2410000008202036,0xa0000001000000091208057,0x10000000100000009d381197,0x1000000e382836,0x1a0000000050000000009e4f084199,0x33000000005000000000b6db4a2269,0x1000000eba3036,0x16000000005000000000924907c239,
  0x1000000eba3056,0x1000000eba3076,0x286104,0x2000008d483,0x840000f12,0x840000f42,0x10080009013,0x2000008b013,
  0x400a12,0x1000018cc83,0x1000020c883,0x2000020c883,0x1000028c483,0x1000d883,0x10000009083,0xe400000948825,
  0x20000009013,0x1020c883,0x208013,0x10000aa114,0x10050a5114,0xe0000020000008a20896,0x200000d68645,0x200000d68475,
  0x385104,0x2000008b083,0x2000010ac83,0x20000108813,0x2000018a883,0x30000aa204,0x10108883,0x1000d893,
  0x3f013,0x30000088c13,0x20000108813,0x3000088204,0x4ec13,0x3000d823,0x5e813,0x682104,
  0x781104,0x7e013,0x7e013].map unpackFibreSharpTable

theorem checkTwelve : sharpCheck 7 8 3 6 ratesTwelve (shapes 10) tableTwelve = true := by decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


theorem Model.sharp [CharP k 2130706433] (M : Model d n L pin msg t A)
    (hi : Function.Injective pin) : Sharpened d M.m M.c M.r M.z := by
  have q (j : ℕ) (h : Single d (M.groupsAt j).natDegree (excess d (M.groupsAt j)) t
      (fun i => ord (pin i) (msg i) (M.groupsAt j))
      (fun i => top (pin i) (msg i) (M.groupsAt j))) :
      Disc d (M.groupsAt j).natDegree (excess d (M.groupsAt j))
        (fun i => ord (pin i) (msg i) (M.groupsAt j))
        (fun i => top (pin i) (msg i) (M.groupsAt j)) := by
    have hx := excess_cap d (M.nz j)
    by_cases h2 : (M.groupsAt j).natDegree = 2
    · rw [h2] at hx ⊢
      norm_num [Disc, factorCost, pow_two]
      simpa [pow_two] using quad (msg := msg) hi (M.nz j) (M.rel j) h2 hx
    by_cases h3 : (M.groupsAt j).natDegree = 3
    · rw [h3] at hx ⊢
      norm_num [Disc, factorCost, pow_two]
      simpa [pow_two] using cubic (msg := msg) hi (M.nz j) (M.rel j) h3 hx
    unfold Disc factorCost
    rw [if_neg (by omega)]
    exact h.2.2
  have hs := M.totals
  rw [M.degs,M.extras,funext M.vals,funext M.peaks] at hs ⊢
  exact ⟨q M.e.a hs.sa,q M.e.b hs.sb,q M.e.c hs.sc,q M.e.d hs.sd⟩

end Aster71.Fibre.Ledger
end
end

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

-- Low nibble gives the width of each subsequent coefficient in bits.
private def unpackFibreLateTable (n : ℕ) : Dual :=
  let b := n % 16
  let u := fun i : ℕ => (n >>> (4+i*b)) % (1 <<< b)
  ⟨u 0,u 1,u 2,u 3,⟨u 4,u 5,u 6,u 7⟩,⟨u 8,u 9,u 10,u 11⟩,⟨u 12,u 13,u 14,u 15,u 16,u 17⟩⟩

def ratesLateA : List Rate := [
  ⟨1720937, 9, 1768430, 10⟩]

def tableLateA : List Dual := [
  0x88104,0x187104,0x1000008f883,0x208000000b483,0x4200000000111196204,0x20100100000088204,0x201000080d083,0x408000040b083,
  0x408000080ac83,0x200000100a483,0x100000aa204,0x102000100200a8204,0x4000000009083,0x4080000009083,0x10002000001944805,0x103000100300c9304,
  0x100100000ff404,0x1000010f483,0x401000040b083,0x6080000009083,0x4000000808883,0x20006000000948805,0x40001c0000000aaa2056,0x18f083,
  0x6000000408c83,0x100100040c4204,0x1000018f083,0x1000020ec83,0x1000028e883,0x1000030e483,0x30c013,0x186104,
  0x1000000d883,0x1000080d083,0x1800201c0000000b59005,0x10000c0cc83,0x4080000009083,0x4080000408c83,0x210000ee214,0x10200010000088204,
  0x10100010030085204,0x10004100000c60825,0x700003000000000b568a877,0x10d083,0x4080000009083,0x6080000009083,0x100100010a8204,0x1001209a8415,
  0x40000088214,0x1000010d083,0x1000018cc83,0x1000020c883,0x28a013,0x100000ffca05,0x100000011da204,0x100610000000000948805,
  0x2080000009083,0x4080000009083,0x6100020b50625,0x208008000d903,0x4100000948815,0x1000000b483,0x808000000d903,0x10010000088204,
  0x1001e0eb8625,0x1000008b083,0x1000010ac83,0x1000018a883,0x1000000a281816,0x60000001000000081006017,0x2100000000cc304,0x180a10000000000ad4c05,
  0x8100040e60835,0x142000000aaa2c36,0x1200000010000000e1c0c017,0xa00006810000000b970d017,0x10000009013,0x10000009083,0x10000088c83,0x1000000c302016,
  0x60000001000000089107017,0x150b00000001000000008c8c28018,0xc100000e70855,0x1b0000000200000000b7b72b028,0x240000000100000000a0a00c218,0x10000009083,0x1000000db62816,0xb000000020000000086861f028,
  0xb030000000b970a0d7,0xb000000100000009f3c9837,0x1600000010000000d1a08117,0x1000000eba3016,0x1a000000005000000000a3518980f9,0x90000001000018091148857,0x1000000f3c3816,0x50000001000000081009027,
  0x1000000f3c3836,0x1000000f3c3856,0x286104,0x1000008d483,0x409000040b083,0x4080000408c83,0x200100010a8204,0x1000010d083,
  0x10020001086204,0x2000010d083,0x2000018cc83,0x2000020c883,0x1000028c483,0x200000840225,0x100010020a8204,0x11000d903,
  0x100010040a6204,0x20000009083,0x10000108883,0x100000948805,0x40000020002408171c06,0x100010080e6214,0x200000e70a25,0x200000e70855,
  0x385104,0x2000008b083,0x3000008b083,0x3000010ac83,0x2000018a883,0x1000b483,0x1018a883,0x300000948815,
  0x3f013,0x40000009083,0x30000088c83,0x1001ac83,0x484104,0x50000aa124,0x583104,0x682104,
  0x781104,0x7e013,0x7e013].map unpackFibreLateTable

theorem checkLateA : checkList 7 8 3 4 ratesLateA (shapes 10) tableLateA = true := by decide +kernel

def ratesLateB : List Rate := [
  ⟨1790937, 9, 1764930, 10⟩]

def tableLateB : List Dual := [
  0x88104,0x187104,0x1000008f883,0x208000000b483,0x4200000000111196204,0x20100100000088204,0x201000080d083,0x408000040b083,
  0x408000080ac83,0x200000100a483,0x100000aa204,0x102000100200a8204,0x4000000009083,0x4080000009083,0x10002000001944805,0x103000100300c9304,
  0x100100000ff404,0x1000010f483,0x401000040b083,0x6080000009083,0x4000000808883,0x20006000000948805,0x40001c0000000aaa3406,0x18f083,
  0x6000000408c83,0x100100040c4204,0x1000018f083,0x1000020ec83,0x1000028e883,0x1000030e483,0x38e083,0x186104,
  0x1000000d883,0x1000080d083,0x1800201c0000000b59005,0x10000c0cc83,0x4080000009083,0x4080000408c83,0x210000ee304,0x10200010000088204,
  0x10100010030085204,0x4100003d50c05,0x20004000001f71205,0x10d083,0x4080000009083,0x6080000009083,0x100100010a8204,0x100140a28605,
  0x80088883,0x1000010d083,0x1000018cc83,0x1000020c883,0x30c083,0x100000ffca05,0x100000011da204,0x100610000000000948805,
  0x2080000009083,0x4080000009083,0x4100080d48a05,0x208008000d903,0x4100000948a05,0x1000000b483,0x808000000d903,0x10010000088204,
  0x100220fb8a05,0x1000008b083,0x1000010ac83,0x1000018a883,0x1000000a281c06,0x60000001000000081006807,0x2100000000cc304,0x180a10000000000ad4c05,
  0x810002009141c06,0x142000000aaa3806,0x1200000010000000e1c0c807,0xa00006810000000b970d807,0x1000600a101c06,0x10000009083,0x10000088c83,0x1000000c302406,
  0x60000001000000089107807,0x150b00000001000000008c8c29008,0x81000300b142406,0x1b0000000200000000b7b72d008,0x40000001000100080806807,0x10000009083,0x1000000db62c06,0xb0000000200000000868621008,
  0x101000280b182c06,0xb000000100000009f3cb007,0x60000001000100090a08807,0x1000000eba3406,0x1a000000005000000000a3518b6009,0x2700000000400000000091c8cb6009,0x1000000f3c3c06,0x5000000100000008100a007,
  0x1000000f3c4406,0x1000000f3c4c06,0x286104,0x1000008d483,0x409000040b083,0x4080000408c83,0x200100010a8204,0x1000010d083,
  0x10020001086204,0x2000010d083,0x2000018cc83,0x2000020c883,0x1000028c483,0x284104,0x100010020a8204,0x11000d903,
  0x100010040a6204,0x20000009083,0x10000108883,0x100000948805,0x40000020002408171c06,0x40000020004008101c06,0x200000e70e05,0x200000e71205,
  0x385104,0x2000008b083,0x3000008b083,0x3000010ac83,0x2000018a883,0x1000b483,0x1018a883,0x300000948a05,
  0x484104,0x40000009083,0x30000088c83,0x1001ac83,0x484104,0x1002c883,0x583104,0x682104,
  0x781104,0x880104,0x880104].map unpackFibreLateTable

theorem checkLateB : checkList 7 8 3 4 ratesLateB (shapes 10) tableLateB = true := by decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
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
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger


theorem Trace.fibreTwentyA (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1700000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1781000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.strongTwelve g hh hu hb hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 6) hu (by omega) hp hb')
  have hr := M.totals.sharpClaim (M.sharp (grid_inj ρ)) h0 ca cb checkTwelve M.key
    (s := ⟨1690937,9,1770930,10⟩) (by simp [ratesTwelve])
  change 1690937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1770930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreTwentyB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1730000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1778500 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    2026000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy,hz⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb',_⟩ := τ.tallLow g hh hu (by omega) hs hp (by omega) (by omega) hz
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkLateA M.key
    (s := ⟨1720937,9,1768430,10⟩) (by simp [ratesLateA])
  change 1720937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1768430+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreTwentyC (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1775000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    2023412 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hy,hz⟩ := he
  have hsum : (∑ i,(9-μ i)) ≤ (∑ i,(10-μ i)) := sum_le_sum fun i _ => by omega
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb',_⟩ := τ.tallHigh g hh hu (by omega) hs hp (by omega) (by omega) hz
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkLateB M.key
    (s := ⟨1790937,9,1764930,10⟩) (by simp [ratesLateB])
  change 1790937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1764930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreTwenty (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (1700000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1781000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∧
    (1730000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1778500 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    2026000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∧
    (1775000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    2023412 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) :=
  ⟨τ.fibreTwentyA g hh hu ht hb hs hp, τ.fibreTwentyB g hh hu ht hb hs hp,
    τ.fibreTwentyC g hh hu ht hb hs hp⟩


end Aster71.Swell
end
end
