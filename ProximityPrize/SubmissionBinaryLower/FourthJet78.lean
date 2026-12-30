import ProximityPrize.SubmissionBinaryLower.FourthMass73
import Mathlib.Data.Nat.Choose.Lucas
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
def j1 (p:F[X]) := hasseDeriv 2 p
def j2 (c:F) (p:F[X]) := hasseDeriv 4 p + C (c^2) * j1 p
def j3 (p:F[X]) := hasseDeriv 6 p
def j4 (c d:F) (p:F[X]) := hasseDeriv 8 p + C (c^2)*j3 p + C (c^4)*hasseDeriv 4 p + C ((d+c^3)^2)*j1 p
def n1 (U V:F[X]) := U*j1 V+V*j1 U
def n2 (c:F) (U V:F[X]) := U^2*j2 c V + U*V*j2 c U + j1 U*n1 U V
def n3 (c:F) (U V:F[X]) := U^3*j3 V + U^2*V*j3 U + U*j2 c U*n1 U V + j1 U*n2 c U V
def n4 (c d:F) (U V:F[X]) := U^4*j4 c d V + U^3*V*j4 c d U + U^2*j3 U*n1 U V + U*j2 c U*n2 c U V + j1 U*n3 c U V
def hank (c d:F) (U V:F[X]) := n2 c U V*n4 c d U V + (n3 c U V)^2
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
def floor78 (x:F) (p:F[X]) (v:ℤ) := p≠0 → v≤mult x p
variable {x:F} {p q:F[X]} {a b:ℤ}
theorem floor78.refl (x:F) (p:F[X]):floor78 x p (mult x p):=fun _=>le_rfl
theorem floor78.le (h:floor78 x p a) (ab:b≤a):floor78 x p b:=fun n=>ab.trans (h n)
theorem floor78.add (h:floor78 x p a) (g:floor78 x q a):floor78 x (p+q) a:=by
 intro n
 by_cases pn:p=0
 .rw[pn,zero_add] at n ⊢;exact g n
 by_cases qn:q=0
 .rw[qn,add_zero] at n ⊢;exact h n
 exact (le_min (h pn) (g qn)).trans (uA9H x n pn qn rfl).1
theorem floor78.mul (h:floor78 x p a) (g:floor78 x q b):floor78 x (p*q) (a+b):=by
 intro n
 have pn:=left_ne_zero_of_mul n
 have qn:=right_ne_zero_of_mul n
 rw[mult_mul x pn qn]
 exact add_le_add (h pn) (g qn)
theorem floor78.sq (h:floor78 x p a):floor78 x (p^2) (2*a):=by
 rw[pow_two,two_mul]; exact h.mul h
theorem floor78.scal (r:F[X]) (h:floor78 x p a):floor78 x (r*p) a:=
 ((floor78.refl x r).mul h).le (by have:=uABH x r;omega)
theorem floor78.hd (h:floor78 x p a) (i:ℕ):floor78 x (hasseDeriv i p) (a-i):=by
 intro n
 have pn:p≠0:=by intro z;rw[z,map_zero] at n;contradiction
 by_cases s:a≤ i
 . have:=uABH x (hasseDeriv i p);omega
 have:=h pn
 have:=orddiv x n (a-i).toNat (hdiv x p _ i (by omega))
 omega
def c78 (x:F) (p:F[X]) (n:ℕ):F:=(taylor x p).coeff n
theorem c78_mul (x:F) (p q:F[X]) (n:ℕ):
 c78 x (p*q) n = ∑ i∈Finset.range (n+1),c78 x p i * c78 x q (n-i):=by
 simp only[c78,taylor_mul,coeff_mul]
 rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=> (taylor x p).coeff i * (taylor x q).coeff j)]
theorem c78_add (x:F) (p q:F[X]) (n:ℕ):c78 x (p+q) n=c78 x p n+c78 x q n:=by
 simp only[c78,map_add,coeff_add]
theorem c78_hd (x:F) (p:F[X]) (n k:ℕ):
 c78 x (hasseDeriv k p) n=(↑((n+k).choose k):F)*c78 x p (n+k):=by
 rw[c78,c78,taylor_coeff,taylor_coeff,←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,
   Nat.choose_symm_add,nsmul_eq_mul,eval_mul,eval_natCast]
theorem c78_zero {n:ℕ} (v:(n:ℤ)<mult x p):c78 x p n=0:=by
 obtain ⟨z,h⟩:=hdiv x p 1 n (by omega)
 rw[c78,taylor_coeff,h,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,pow_one,zero_mul] <;> simp
theorem c78_ne {n:ℕ} (pn:p≠0) (v:(n:ℤ)=mult x p):c78 x p n≠0:=by
 obtain ⟨z,h⟩:=divord x (A:=p) n v.le
 have zn:=right_ne_zero_of_mul (show (X-C x)^n*z≠0 by rw[←h];exact pn)
 have z0:z.eval x≠0:=by
  intro bad
  have dv:(X-C x)^(n+1)∣p:=by
   rw[h,pow_succ]
   exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr bad)
  have:=orddiv x pn (n+1) dv;omega
 rw[c78,h,taylor_mul,taylor_pow]
 simp [taylor_apply,coeff_X_pow_mul',coeff_zero_eq_eval_zero,eval_comp,z0]
theorem floor78.plus {n:ℕ} (h:floor78 x p n) (z:c78 x p n=0):floor78 x p (n+1:ℤ):=by
 intro pn
 have:=h pn
 have nh:(n:ℤ)≠mult x p:=fun eq=> c78_ne pn eq z
 omega
theorem floor78.exactly {n:ℕ} (h:floor78 x p n) (z:c78 x p n≠0):
 p≠0 ∧ mult x p=n:=by
 have pn:p≠0:=by intro eq;simp[c78,eq] at z
 exact ⟨pn,le_antisymm (le_of_not_gt fun lt=>z (c78_zero lt)) (h pn)⟩
theorem bite (n k:ℕ) (lt:k<16):
 (↑(n.choose k):F)=↑((n%16).choose k%2):=by
 have recu (a b:ℕ):a.choose b%2=( (a%2).choose (b%2)*(a/2).choose (b/2))%2:=
  Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
 have aux (a b:ℕ):a.choose b%2=( (a%2).choose (b%2)*((a/2).choose (b/2)%2))%2:=by
  rw[recu,Nat.mul_mod_mod]
 have eq:n.choose k%2=(n%16).choose k%2:=by
  rw[aux,aux (n%16),aux (n/2),aux (n%16/2),aux (n/2/2),aux (n%16/2/2),aux (n/2/2/2),aux (n%16/2/2/2)]
  rw[show k/2/2/2/2=0 by omega,Nat.choose_zero_right,Nat.choose_zero_right]
  congr 1 <;> repeat' first | omega | congr 1
 rw[←eq]
 have h:=Nat.mod_add_div (n.choose k) 2
 exact (by simpa [CharTwo.two_eq_zero] using (congrArg (fun z:ℕ=>(z:F)) h).symm)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {x:F} {p q:F[X]} {n m:ℕ}
theorem c78_k (r:F) (x:F) (p:F[X]) (n:ℕ):
 c78 x (C r*p) n=r*c78 x p n:=by simp [c78,taylor_mul]
theorem c78_low {a:ℤ} (f:floor78 x p a) (lt:(n:ℤ)<a):c78 x p n=0:=by
 by_cases pn:p=0
 .simp [pn,c78]
 exact c78_zero (lt.trans_le (f pn))
theorem c78_prod (h:floor78 x p n) (g:floor78 x q m):
 c78 x (p*q) (n+m) = c78 x p n * c78 x q m:=by
 rw[c78_mul,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
 intro j hj jn;have jmem:=Finset.mem_range.mp hj
 rcases lt_or_gt_of_ne jn with e|e
 .rw[c78_low h (by omega),zero_mul]
 .rw[c78_low g (by omega),mul_zero]
theorem floor1 (x:F) (p:F[X]):floor78 x (j1 p) (mult x p-2):=by
 simpa only [j1,Nat.cast_ofNat] using (floor78.refl x p).hd 2
theorem floor2 (x:F) (p:F[X]) (c:F):floor78 x (j2 c p) (mult x p-4):=by
 apply floor78.add
 .exact ((floor78.refl x p).hd 4).le (by omega)
 .exact floor78.scal _ ((floor1 x p).le (by omega))
theorem floor3 (x:F) (p:F[X]):floor78 x (j3 p) (mult x p-6):=
 ((floor78.refl x p).hd 6).le (by omega)
theorem floor4 (x:F) (p:F[X]) (c d:F):floor78 x (j4 c d p) (mult x p-8):=by
 unfold j4
 refine (((((floor78.refl x p).hd 8).le (by omega)).add ?_).add ?_).add ?_
 .exact floor78.scal _ ((floor3 x p).le (by omega))
 .exact floor78.scal _ (((floor78.refl x p).hd 4).le (by omega))
 .exact floor78.scal _ ((floor1 x p).le (by omega))
theorem lead1 (x:F) (p:F[X]) (n:ℕ):
 c78 x (j1 p) n=(↑(((n+2)%16).choose 2%2):F)*c78 x p (n+2):=by
 rw[j1,c78_hd,bite _ _ (by decide)]
theorem lead2 (x:F) (p:F[X]) (c:F) (n:ℕ) (h:(n:ℤ)+4≤mult x p):
 c78 x (j2 c p) n=(↑(((n+4)%16).choose 4%2):F)*c78 x p (n+4):=by
 rw[j2,c78_add,c78_k,c78_low (floor1 x p) (by omega),mul_zero,add_zero,c78_hd,bite _ _ (by decide)]
theorem lead3 (x:F) (p:F[X]) (n:ℕ):
 c78 x (j3 p) n=(↑(((n+6)%16).choose 6%2):F)*c78 x p (n+6):=by
 rw[j3,c78_hd,bite _ _ (by decide)]
theorem lead4 (x:F) (p:F[X]) (c d:F) (n:ℕ) (h:(n:ℤ)+8≤mult x p):
 c78 x (j4 c d p) n=(↑(((n+8)%16).choose 8%2):F)*c78 x p (n+8):=by
 simp only [j4,c78_add,c78_k,c78_low (floor1 x p) (n:=n) (by omega),
   c78_low (floor3 x p) (n:=n) (by omega),
   c78_low ((floor78.refl x p).hd 4) (n:=n) (by omega),mul_zero,add_zero]
 rw[c78_hd,bite _ _ (by decide)]
theorem test_even (x:F) (p:F[X]) (pn:p≠0) (dp:p.derivative=0):mult x p%2=0:=by
 have h:hasseD 1 p 1=0:=by simp[hasseD,hasseDeriv_one,dp]
 have t:=pair x pn one_ne_zero h;rw[show mult x (1:F[X])=0 by simpa only[map_one] using (mult_C x 1),add_zero] at t;exact t
theorem ordj2 (x:F) (c:F) {p:F[X]} (pn:p≠0)
 (hp:mult x p%16=14):j2 c p≠0 ∧ mult x (j2 c p)=mult x p-4:=by
 let n:ℕ:=(mult x p-4).toNat
 have hh:(n:ℤ)+4=mult x p:=by dsimp[n];have:=uABH x p;omega
 have fc:=lead2 x p c n hh.le
 rw[show (n+4)%16=14 by omega,show (14:ℕ).choose 4%2=1 by decide,Nat.cast_one,one_mul] at fc
 have hs:=((floor2 x p c).le (b:=(n:ℤ)) (by omega)).exactly (by rw[fc];exact c78_ne pn (by omega))
 exact ⟨hs.1,by rw[hs.2];omega⟩
theorem ordj3 (x:F) {p:F[X]} (pn:p≠0)
 (hp:mult x p%16=14):j3 p≠0 ∧ mult x (j3 p)=mult x p-6:=by
 let n:ℕ:=(mult x p-6).toNat
 have hh:(n:ℤ)+6=mult x p:=by dsimp[n];have:=uABH x p;omega
 have fc:=lead3 x p n
 rw[show (n+6)%16=14 by omega,show (14:ℕ).choose 6%2=1 by decide,Nat.cast_one,one_mul] at fc
 have hs:=((floor3 x p).le (b:=(n:ℤ)) (by omega)).exactly (by rw[fc];exact c78_ne pn (by omega))
 exact ⟨hs.1,by rw[hs.2];omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def wedge78 (c d:F) (p:F[X]):F[X]:=j2 c p*j4 c d p+j3 p^2
theorem hflat78 (p:F[X]) (dp:p.derivative=0) (j:ℕ):
 (hasseDeriv j p).derivative=0:=by
 rw[←hasseDeriv_one,←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply]
 rw[Nat.add_comm,←Nat.choose_symm_add]
 rw[←LinearMap.smul_apply,←hasseDeriv_comp,LinearMap.comp_apply,hasseDeriv_one,dp,map_zero]
theorem wedgeUpper (x c d:F) (p:F[X]):
 floor78 x (wedge78 c d p) (2*mult x p-12):=
 (((floor2 x p c).mul (floor4 x p c d)).le (by omega)).add ((floor3 x p).sq.le (by omega))
theorem factorH16 (r q:F[X]) (i:ℕ) (hi:i<16) :
 hasseDeriv i (r^16*q)=r^16*hasseDeriv i q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b=>hasseDeriv a (r^16)*hasseDeriv b q) i,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
 .rw[hasseDeriv_zero,Nat.sub_zero];rfl
 intro a ha h
 have:=Finset.mem_range.mp ha
 rw[show (16:ℕ)=2^4 by decide,unl 4 a (Nat.not_dvd_of_pos_of_lt (by omega) (by norm_num;omega)),zero_mul]
theorem wedgeScale (r q:F[X]) (c d:F):
 wedge78 c d (r^16*q)=r^32*wedge78 c d q:=by
 unfold wedge78 j2 j4 j3 j1
 rw[factorH16 _ _ 4 (by decide),factorH16 _ _ 2 (by decide),factorH16 _ _ 6 (by decide),
  factorH16 _ _ 8 (by decide)]
 ring
theorem wedge16 (x c d:F) {p:F[X]} (n:ℕ) (v:16*(n:ℤ)≤mult x p):
 floor78 x (wedge78 c d p) (32*(n:ℤ)):=by
 obtain ⟨q,rfl⟩:=divord x (A:=p) (n*16) (by omega)
 rw[pow_mul,wedgeScale,←pow_mul]
 exact fun wn=>by
  have h:=orddiv x wn (n*32) (dvd_mul_right _ _)
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

private lemma poly_two : (2 : F[X]) = 0 := CharTwo.two_eq_zero
private lemma poly_four : (4 : F[X]) = 0 := by
  rw [show (4 : F[X]) = 2 * 2 by norm_num, poly_two, mul_zero]
private lemma field_two : (2 : F) = 0 := CharTwo.two_eq_zero
private lemma field_four : (4 : F) = 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num, field_two, mul_zero]

private lemma even_choose_odd : ∀ (a k : ℕ), (2 * a).choose (2 * k + 1) % 2 = 0 := by
  intro a
  induction a with
  | zero => intro k; simp
  | succ a ih =>
    intro k
    have h2 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
    rw [h2, Nat.choose_succ_succ]
    cases k with
    | zero =>
      simp [Nat.choose_one_right]
      omega
    | succ k =>
      have hk1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hk2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [hk1, Nat.choose_succ_succ, Nat.choose_succ_succ]
      have ih1 := ih k
      have ih2 := ih (k + 1)
      rw [show (2 * k + 1).succ = 2 * k + 2 by omega,
        show (2 * k + 2).succ = 2 * (k + 1) + 1 by omega]
      omega

lemma hasseDeriv_odd_eq_zero_of_one (p : F[X]) (h1 : hasseDeriv 1 p = 0) (k : ℕ) :
    hasseDeriv (2 * k + 1) p = 0 := by
  ext n
  rw [hasseDeriv_coeff, coeff_zero]
  by_cases hn : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n + (2 * k + 1) = 2 * m + 1 := ⟨(n + 2 * k + 1) / 2, by omega⟩
    have hc := congr_arg (fun q : F[X] => q.coeff (2 * m)) h1
    rw [hasseDeriv_coeff, coeff_zero] at hc
    have hch : (((2 * m + 1).choose 1 : ℕ) : F) = 1 := by
      rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, field_two,
        zero_mul, zero_add, Nat.cast_one]
    rw [hch, one_mul] at hc
    rw [hm, hc, mul_zero]
  · obtain ⟨a, ha⟩ : ∃ a, n + (2 * k + 1) = 2 * a := ⟨(n + 2 * k + 1) / 2, by omega⟩
    have hev := even_choose_odd a k
    obtain ⟨t, ht⟩ : ∃ t, (2 * a).choose (2 * k + 1) = 2 * t := ⟨(2 * a).choose (2 * k + 1) / 2, by omega⟩
    rw [ha, ht, Nat.cast_mul, Nat.cast_ofNat, field_two, zero_mul, zero_mul]

private lemma hasseDeriv_mul_range (k : ℕ) (p q : F[X]) :
    hasseDeriv k (p * q) =
      ∑ i ∈ Finset.range (k + 1), hasseDeriv i p * hasseDeriv (k - i) q := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => hasseDeriv i p * hasseDeriv j q)]

private lemma hasseDeriv_one_mul (p q : F[X]) :
    hasseDeriv 1 (p * q) = p * hasseDeriv 1 q + hasseDeriv 1 p * q := by
  rw [hasseDeriv_mul_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    hasseDeriv_zero, LinearMap.id_apply]

private lemma hasseDeriv_two_mul_even {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    hasseDeriv 2 (p * q) = p * hasseDeriv 2 q + hasseDeriv 2 p * q := by
  rw [hasseDeriv_mul_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only
  simp only [hasseDeriv_zero, LinearMap.id_apply, hp, hq, mul_zero, zero_mul, add_zero]

private lemma hasseDeriv_four_mul_even {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    hasseDeriv 4 (p * q) =
      p * hasseDeriv 4 q + hasseDeriv 2 p * hasseDeriv 2 q + hasseDeriv 4 p * q := by
  have hp3 : hasseDeriv 3 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 1
  have hq3 : hasseDeriv 3 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 1
  rw [hasseDeriv_mul_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only
  simp only [hasseDeriv_zero, LinearMap.id_apply, hp, hq, hp3, hq3, mul_zero, zero_mul, add_zero]

private lemma hasseDeriv_six_mul_even {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    hasseDeriv 6 (p * q) =
      p * hasseDeriv 6 q + hasseDeriv 2 p * hasseDeriv 4 q +
        hasseDeriv 4 p * hasseDeriv 2 q + hasseDeriv 6 p * q := by
  have hp3 : hasseDeriv 3 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 1
  have hq3 : hasseDeriv 3 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 1
  have hp5 : hasseDeriv 5 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 2
  have hq5 : hasseDeriv 5 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 2
  rw [hasseDeriv_mul_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only
  simp only [hasseDeriv_zero, LinearMap.id_apply, hp, hq, hp3, hq3, hp5, hq5, mul_zero, zero_mul, add_zero]

private lemma hasseDeriv_eight_mul_even {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    hasseDeriv 8 (p * q) =
      p * hasseDeriv 8 q + hasseDeriv 2 p * hasseDeriv 6 q +
        hasseDeriv 4 p * hasseDeriv 4 q + hasseDeriv 6 p * hasseDeriv 2 q +
        hasseDeriv 8 p * q := by
  have hp3 : hasseDeriv 3 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 1
  have hq3 : hasseDeriv 3 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 1
  have hp5 : hasseDeriv 5 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 2
  have hq5 : hasseDeriv 5 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 2
  have hp7 : hasseDeriv 7 p = 0 := hasseDeriv_odd_eq_zero_of_one p hp 3
  have hq7 : hasseDeriv 7 q = 0 := hasseDeriv_odd_eq_zero_of_one q hq 3
  rw [hasseDeriv_mul_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only
  simp only [hasseDeriv_zero, LinearMap.id_apply, hp, hq, hp3, hq3, hp5, hq5, hp7, hq7,
    mul_zero, zero_mul, add_zero]

lemma j1_mul_even {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    j1 (p * q) = p * j1 q + j1 p * q :=
  hasseDeriv_two_mul_even hp hq

lemma j2_mul_even (c : F) {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    j2 c (p * q) = p * j2 c q + j1 p * j1 q + j2 c p * q := by
  unfold j2 j1
  rw [hasseDeriv_four_mul_even hp hq, hasseDeriv_two_mul_even hp hq]
  ring

lemma j3_mul_even (c : F) {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    j3 (p * q) = p * j3 q + j1 p * j2 c q + j2 c p * j1 q + j3 p * q := by
  unfold j3 j2 j1
  rw [hasseDeriv_six_mul_even hp hq]
  apply sub_eq_zero.mp; ring_nf
  simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

lemma j4_mul_even (c d : F) {p q : F[X]} (hp : hasseDeriv 1 p = 0) (hq : hasseDeriv 1 q = 0) :
    j4 c d (p * q) =
      p * j4 c d q + j1 p * j3 q + j2 c p * j2 c q + j3 p * j1 q + j4 c d p * q := by
  unfold j4 j3 j2 j1
  rw [hasseDeriv_eight_mul_even hp hq, hasseDeriv_six_mul_even hp hq,
    hasseDeriv_four_mul_even hp hq, hasseDeriv_two_mul_even hp hq]
  have hc4 : (C (c ^ 2) : F[X]) ^ 2 = C (c ^ 4) := by rw [← map_pow]; congr 1; ring
  apply sub_eq_zero.mp; ring_nf
  rw [hc4]; ring_nf
  try simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

lemma n1_mul_common {P Q S : F[X]}
    (hP : hasseDeriv 1 P = 0) (hQ : hasseDeriv 1 Q = 0) (hS : hasseDeriv 1 S = 0) :
    n1 (P * S) (Q * S) = S ^ 2 * n1 P Q := by
  unfold n1
  rw [j1_mul_even hQ hS, j1_mul_even hP hS]
  apply sub_eq_zero.mp; ring_nf
  simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

lemma n2_mul_common (c : F) {P Q S : F[X]}
    (hP : hasseDeriv 1 P = 0) (hQ : hasseDeriv 1 Q = 0) (hS : hasseDeriv 1 S = 0) :
    n2 c (P * S) (Q * S) = S ^ 3 * n2 c P Q := by
  unfold n2
  rw [j2_mul_even c hQ hS, j2_mul_even c hP hS, j1_mul_even hP hS, n1_mul_common hP hQ hS]
  unfold n1
  apply sub_eq_zero.mp; ring_nf
  simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

lemma n3_mul_common (c : F) {P Q S : F[X]}
    (hP : hasseDeriv 1 P = 0) (hQ : hasseDeriv 1 Q = 0) (hS : hasseDeriv 1 S = 0) :
    n3 c (P * S) (Q * S) = S ^ 4 * n3 c P Q := by
  unfold n3
  rw [j3_mul_even c hQ hS, j3_mul_even c hP hS, j2_mul_even c hP hS, j1_mul_even hP hS,
    n1_mul_common hP hQ hS, n2_mul_common c hP hQ hS]
  unfold n2 n1
  apply sub_eq_zero.mp; ring_nf
  simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

lemma n4_mul_common (c d : F) {P Q S : F[X]}
    (hP : hasseDeriv 1 P = 0) (hQ : hasseDeriv 1 Q = 0) (hS : hasseDeriv 1 S = 0) :
    n4 c d (P * S) (Q * S) = S ^ 5 * n4 c d P Q := by
  unfold n4
  rw [j4_mul_even c d hQ hS, j4_mul_even c d hP hS, j3_mul_even c hP hS,
    j2_mul_even c hP hS, j1_mul_even hP hS,
    n1_mul_common hP hQ hS, n2_mul_common c hP hQ hS, n3_mul_common c hP hQ hS]
  unfold n3 n2 n1
  apply sub_eq_zero.mp; ring_nf
  simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

private lemma n_shift_V (c d α : F) (U V W : F[X])
    (hw1 : j1 W = 0) (hw2 : j2 c W = 0) (hw3 : j3 W = 0)
    (hv1 : W * j1 V = C α * W ^ 2)
    (hv2 : W * j2 c V = 0)
    (hv3 : W * j3 V = 0)
    (hv4 : W * j4 c d V = V * j4 c d W) :
    W * n1 U V = V * n1 U W + C α * U * W ^ 2 ∧
    W * n2 c U V = V * n2 c U W + C α * U * W * n1 U W ∧
    W * n3 c U V = V * n3 c U W + C α * U * W * n2 c U W ∧
    W * n4 c d U V = V * n4 c d U W + C α * U * W * n3 c U W := by
  have h1 : W * n1 U V = V * n1 U W + C α * U * W ^ 2 := by
    unfold n1
    linear_combination U * hv1 - U * V * hw1
  have h2 : W * n2 c U V = V * n2 c U W + C α * U * W * n1 U W := by
    unfold n2
    have hn1W : n1 U W = W * j1 U := by unfold n1; rw [hw1]; ring
    linear_combination U ^ 2 * hv2 + j1 U * h1 - U ^ 2 * V * hw2 - C α * U * W * hn1W
  have h3 : W * n3 c U V = V * n3 c U W + C α * U * W * n2 c U W := by
    unfold n3
    have hn2W : n2 c U W = U * W * j2 c U + j1 U * n1 U W := by unfold n2; rw [hw2]; ring
    linear_combination U ^ 3 * hv3 + U * j2 c U * h1 + j1 U * h2 - U ^ 3 * V * hw3 -
      C α * U * W * hn2W
  have h4 : W * n4 c d U V = V * n4 c d U W + C α * U * W * n3 c U W := by
    unfold n4
    have hn3W : n3 c U W = U ^ 2 * W * j3 U + U * j2 c U * n1 U W + j1 U * n2 c U W := by
      unfold n3; rw [hw3]; ring
    linear_combination U ^ 4 * hv4 + U ^ 2 * j3 U * h1 + U * j2 c U * h2 + j1 U * h3 -
      C α * U * W * hn3W
  exact ⟨h1, h2, h3, h4⟩

private def rSeq (A B : F[X]) : ℕ → F[X]
  | 0 => B
  | k + 1 =>
    A ^ k * hasseD (k + 1) A B +
      ∑ m ∈ (Finset.Icc 1 k).attach, A ^ (m.1 - 1) * hasseDeriv m.1 A * rSeq A B (k + 1 - m.1)
termination_by k => k
decreasing_by
  have hm := (Finset.mem_Icc.mp m.2).1
  omega

private lemma rSeq_zero (A B : F[X]) : rSeq A B 0 = B := by rw [rSeq]

private lemma rSeq_succ (A B : F[X]) (k : ℕ) :
    rSeq A B (k + 1) =
      A ^ k * hasseD (k + 1) A B +
        ∑ m ∈ Finset.Icc 1 k, A ^ (m - 1) * hasseDeriv m A * rSeq A B (k + 1 - m) := by
  rw [rSeq]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun m => A ^ (m - 1) * hasseDeriv m A * rSeq A B (k + 1 - m))

private lemma rSeq_sum (A B : F[X]) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), A ^ m * hasseDeriv m A * rSeq A B (k - m) =
      A ^ (k + 1) * hasseDeriv k B := by
  cases k with
  | zero => simp [rSeq_zero, hasseDeriv_zero]
  | succ k =>
    rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, hasseDeriv_zero, LinearMap.id_apply]
    rw [Finset.sum_range_succ, Nat.sub_self, rSeq_zero, rSeq_succ]
    have hshift :
        ∑ x ∈ Finset.range k, A ^ (x + 1) * hasseDeriv (x + 1) A * rSeq A B (k + 1 - (x + 1)) =
        A * ∑ m ∈ Finset.Icc 1 k, A ^ (m - 1) * hasseDeriv m A * rSeq A B (k + 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _
        simp only [Nat.add_sub_cancel]
        ring
    rw [hshift]
    unfold hasseD
    set S := ∑ m ∈ Finset.Icc 1 k, A ^ (m - 1) * hasseDeriv m A * rSeq A B (k + 1 - m)
    apply sub_eq_zero.mp; ring_nf
    simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]

private lemma rSeq_prod_sum (A B : F[X]) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ j * hasseDeriv j (A * B) * rSeq A B (k - j) =
      A ^ (k + 1) * hasseDeriv k (B ^ 2) := by
  have hlhs :
      ∑ j ∈ Finset.range (k + 1), A ^ j * hasseDeriv j (A * B) * rSeq A B (k - j) =
      ∑ j ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (j + 1),
        (A ^ (j - a) * hasseDeriv (j - a) B) * (A ^ a * hasseDeriv a A * rSeq A B (k - j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_mul_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hpow : A ^ j = A ^ (j - a) * A ^ a := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]; ring
  rw [hlhs]
  have hswap :
      ∑ j ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (j + 1),
        (A ^ (j - a) * hasseDeriv (j - a) B) * (A ^ a * hasseDeriv a A * rSeq A B (k - j)) =
      ∑ b ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (k - b + 1),
        (A ^ b * hasseDeriv b B) * (A ^ a * hasseDeriv a A * rSeq A B (k - b - a)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨j1, a1⟩ h1 ⟨j2, a2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hj, ha⟩
      subst ha
      have : j1 = j2 := by omega
      subst this; rfl
    · rintro ⟨b, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨b + a, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Nat.add_sub_cancel]
    · rintro ⟨j, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsub : k - j = k - (j - a) - a := by omega
      rw [hsub]
  rw [hswap]
  have hinner :
      ∑ b ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (k - b + 1),
        (A ^ b * hasseDeriv b B) * (A ^ a * hasseDeriv a A * rSeq A B (k - b - a)) =
      ∑ b ∈ Finset.range (k + 1), A ^ (k + 1) * (hasseDeriv b B * hasseDeriv (k - b) B) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [← Finset.mul_sum, rSeq_sum]
    have hpow : A ^ b * A ^ (k - b + 1) = A ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      A ^ b * hasseDeriv b B * (A ^ (k - b + 1) * hasseDeriv (k - b) B)
          = (A ^ b * A ^ (k - b + 1)) * (hasseDeriv b B * hasseDeriv (k - b) B) := by ring
      _ = A ^ (k + 1) * (hasseDeriv b B * hasseDeriv (k - b) B) := by rw [hpow]
  rw [hinner, ← Finset.mul_sum, ← hasseDeriv_mul_range, pow_two]

private lemma rSeq_deg (A B R : F[X])
    (ds : ∀ j : ℕ, 4 * (hasseD j A B).natDegree ≤ 4 * B.natDegree + R.natDegree) :
    ∀ k : ℕ, 1 ≤ k →
      4 * (rSeq A B k).natDegree ≤ 4 * (k - 1) * A.natDegree + 4 * B.natDegree + R.natDegree := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [rSeq_succ]
    have h4m : 4 * m * A.natDegree = 4 * (m * A.natDegree) := by ring
    have h1 : 4 * (A ^ m * hasseD (m + 1) A B).natDegree ≤
        4 * m * A.natDegree + 4 * B.natDegree + R.natDegree := by
      have hm1 : (A ^ m * hasseD (m + 1) A B).natDegree ≤
          m * A.natDegree + (hasseD (m + 1) A B).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_pow_le _)
      have hds := ds (m + 1)
      omega
    have h2 : 4 * (∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree ≤
        4 * m * A.natDegree + 4 * B.natDegree + R.natDegree := by
      have hsum : (∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree ≤
          (Finset.Icc 1 m).sup (fun i => (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree) :=
        Polynomial.natDegree_sum_le (Finset.Icc 1 m)
          (fun i => A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i))
      have hfold : ∀ i ∈ Finset.Icc 1 m,
          4 * (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree ≤
            4 * m * A.natDegree + 4 * B.natDegree + R.natDegree := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hih := ih (m + 1 - i) (by omega) (by omega)
        have h4mi : 4 * (m + 1 - i - 1) * A.natDegree = 4 * ((m + 1 - i - 1) * A.natDegree) := by ring
        have hd1 : (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree ≤
            (i - 1) * A.natDegree + A.natDegree + (rSeq A B (m + 1 - i)).natDegree := by
          calc
            (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree
                ≤ (A ^ (i - 1) * hasseDeriv i A).natDegree + (rSeq A B (m + 1 - i)).natDegree :=
                  natDegree_mul_le
            _ ≤ (A ^ (i - 1)).natDegree + (hasseDeriv i A).natDegree + (rSeq A B (m + 1 - i)).natDegree :=
                  Nat.add_le_add_right natDegree_mul_le _
            _ ≤ (i - 1) * A.natDegree + A.natDegree + (rSeq A B (m + 1 - i)).natDegree :=
                  Nat.add_le_add_right (Nat.add_le_add natDegree_pow_le (natDegree_hasseDeriv_le i A)) _
        have hlin : (i - 1) * A.natDegree + A.natDegree + (m + 1 - i - 1) * A.natDegree = m * A.natDegree := by
          have : (i - 1) + 1 + (m + 1 - i - 1) = m := by omega
          calc
            (i - 1) * A.natDegree + A.natDegree + (m + 1 - i - 1) * A.natDegree
                = ((i - 1) + 1 + (m + 1 - i - 1)) * A.natDegree := by ring
            _ = m * A.natDegree := by rw [this]
        omega
      have hsup : (Finset.Icc 1 m).sup (fun i => (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree) * 4 ≤
          4 * m * A.natDegree + 4 * B.natDegree + R.natDegree := by
        by_cases hne : (Finset.Icc 1 m).Nonempty
        · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 m) hne
            (fun i => (A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i)).natDegree)
          rw [hmax]
          have := hfold i0 hi0
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
          simp
      omega
    have hadd := Polynomial.natDegree_add_le (A ^ m * hasseD (m + 1) A B)
      (∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * hasseDeriv i A * rSeq A B (m + 1 - i))
    simp only [Nat.add_sub_cancel]
    omega

private lemma q_ids (A B : F[X]) (c d : F) (an : A ≠ 0)
    (he2 : A ^ 3 * hasseDeriv 2 (B ^ 2) = A * B * rSeq A B 2 + A ^ 2 * hasseDeriv 2 (A * B) * B)
    (he4 : A ^ 5 * hasseDeriv 4 (B ^ 2) = A * B * rSeq A B 4 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 2 +
        A ^ 4 * hasseDeriv 4 (A * B) * B)
    (he6 : A ^ 7 * hasseDeriv 6 (B ^ 2) = A * B * rSeq A B 6 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 4 +
        A ^ 4 * hasseDeriv 4 (A * B) * rSeq A B 2 + A ^ 6 * hasseDeriv 6 (A * B) * B)
    (he8 : A ^ 9 * hasseDeriv 8 (B ^ 2) = A * B * rSeq A B 8 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 6 +
        A ^ 4 * hasseDeriv 4 (A * B) * rSeq A B 4 + A ^ 6 * hasseDeriv 6 (A * B) * rSeq A B 2 +
        A ^ 8 * hasseDeriv 8 (A * B) * B) :
    A * n1 (A * B) (B ^ 2) = B ^ 2 * rSeq A B 2 ∧
    A ^ 2 * n2 c (A * B) (B ^ 2) = B ^ 3 * (C (c ^ 2) * A ^ 2 * rSeq A B 2 + rSeq A B 4) ∧
    A ^ 3 * n3 c (A * B) (B ^ 2) = B ^ 4 * rSeq A B 6 ∧
    A ^ 4 * n4 c d (A * B) (B ^ 2) = B ^ 5 * (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 +
        C (c ^ 4) * A ^ 4 * rSeq A B 4 + C (c ^ 2) * A ^ 2 * rSeq A B 6 + rSeq A B 8) := by
  have h1 : A * n1 (A * B) (B ^ 2) = B ^ 2 * rSeq A B 2 := by
    apply mul_left_cancel₀ an
    have h : A * (A * n1 (A * B) (B ^ 2)) =
        B * (A ^ 3 * hasseDeriv 2 (B ^ 2)) + A ^ 2 * B ^ 2 * hasseDeriv 2 (A * B) := by
      unfold n1 j1; ring
    rw [h, he2]
    apply sub_eq_zero.mp; ring_nf
    simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have h2 : A ^ 2 * n2 c (A * B) (B ^ 2) = B ^ 3 * (C (c ^ 2) * A ^ 2 * rSeq A B 2 + rSeq A B 4) := by
    apply mul_left_cancel₀ an
    have h : A * (A ^ 2 * n2 c (A * B) (B ^ 2)) =
        B ^ 2 * (A ^ 5 * hasseDeriv 4 (B ^ 2)) + C (c ^ 2) * A ^ 2 * B ^ 2 * (A ^ 3 * hasseDeriv 2 (B ^ 2)) +
        A ^ 4 * B ^ 3 * (hasseDeriv 4 (A * B) + C (c ^ 2) * hasseDeriv 2 (A * B)) +
        A ^ 2 * hasseDeriv 2 (A * B) * (A * n1 (A * B) (B ^ 2)) := by
      unfold n2 j2 j1; ring
    rw [h, he4, he2, h1]
    apply sub_eq_zero.mp; ring_nf
    simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have h3 : A ^ 3 * n3 c (A * B) (B ^ 2) = B ^ 4 * rSeq A B 6 := by
    apply mul_left_cancel₀ an
    have h : A * (A ^ 3 * n3 c (A * B) (B ^ 2)) =
        B ^ 3 * (A ^ 7 * hasseDeriv 6 (B ^ 2)) + A ^ 6 * B ^ 4 * hasseDeriv 6 (A * B) +
        A ^ 4 * B * (hasseDeriv 4 (A * B) + C (c ^ 2) * hasseDeriv 2 (A * B)) * (A * n1 (A * B) (B ^ 2)) +
        A ^ 2 * hasseDeriv 2 (A * B) * (A ^ 2 * n2 c (A * B) (B ^ 2)) := by
      unfold n3 j3 j2 j1; ring
    rw [h, he6, h1, h2]
    apply sub_eq_zero.mp; ring_nf
    simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have h4 : A ^ 4 * n4 c d (A * B) (B ^ 2) = B ^ 5 * (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 +
      C (c ^ 4) * A ^ 4 * rSeq A B 4 + C (c ^ 2) * A ^ 2 * rSeq A B 6 + rSeq A B 8) := by
    apply mul_left_cancel₀ an
    have hcd : C ((d + c ^ 3) ^ 2) = (C (c ^ 6 + d ^ 2) : F[X]) := by
      congr 1
      apply sub_eq_zero.mp; ring_nf
      simp only [field_two, field_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    have hc4 : (C (c ^ 2) : F[X]) ^ 2 = C (c ^ 4) := by rw [← map_pow]; congr 1; ring
    have h : A * (A ^ 4 * n4 c d (A * B) (B ^ 2)) =
        B ^ 4 * (A ^ 9 * hasseDeriv 8 (B ^ 2)) + C (c ^ 2) * A ^ 2 * B ^ 4 * (A ^ 7 * hasseDeriv 6 (B ^ 2)) +
        C (c ^ 4) * A ^ 4 * B ^ 4 * (A ^ 5 * hasseDeriv 4 (B ^ 2)) +
        C (c ^ 6 + d ^ 2) * A ^ 6 * B ^ 4 * (A ^ 3 * hasseDeriv 2 (B ^ 2)) +
        A ^ 8 * B ^ 5 * (hasseDeriv 8 (A * B) + C (c ^ 2) * hasseDeriv 6 (A * B) +
          C (c ^ 4) * hasseDeriv 4 (A * B) + C (c ^ 6 + d ^ 2) * hasseDeriv 2 (A * B)) +
        A ^ 6 * B ^ 2 * hasseDeriv 6 (A * B) * (A * n1 (A * B) (B ^ 2)) +
        A ^ 4 * B * (hasseDeriv 4 (A * B) + C (c ^ 2) * hasseDeriv 2 (A * B)) * (A ^ 2 * n2 c (A * B) (B ^ 2)) +
        A ^ 2 * hasseDeriv 2 (A * B) * (A ^ 3 * n3 c (A * B) (B ^ 2)) := by
      unfold n4 j4 j3 j2 j1; rw [hcd]; ring
    rw [h, he8, he6, he4, he2, h1, h2, h3]
    apply sub_eq_zero.mp; ring_nf
    rw [hc4]; ring_nf
    simp only [poly_two, poly_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  exact ⟨h1, h2, h3, h4⟩

theorem jetData78 (M A B R:F[X]) (c d:F)
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (hc:c=M.coeff 2/M.coeff 1) (hd:d=M.coeff 4/M.coeff 1)
 (an:A≠0) (bn:B≠0) (rn:R≠0)
 (pell:R=A^4+M*B^4) (flat:hasseD 1 A B=0)
:
    hasseDeriv 1 (A*B)=0 ∧ hasseDeriv 1 (B^2)=0 ∧ hasseDeriv 1 (B^6)=0 ∧
    j1 (R^2)=C ((M.coeff 1)^2)*B^8 ∧ j2 c (R^2)=0 ∧ j3 (R^2)=0 ∧
    B^8*j4 c d (R^2) = R^2*(hasseDeriv 1 B)^8 ∧
    j1 (B^8)=0 ∧ j2 c (B^8)=0 ∧ j3 (B^8)=0 ∧ j4 c d (B^8)=(hasseDeriv 1 B)^8 := by
  set μ : F := M.coeff 1
  have hAB1 : hasseDeriv 1 (A * B) = 0 := by
    rw [hasseDeriv_one_mul]
    have hf := flat
    unfold hasseD at hf
    linear_combination hf
  have hB2_1 : hasseDeriv 1 (B ^ 2) = 0 := by
    simpa using uAFm 0 B
  have hB6_1 : hasseDeriv 1 (B ^ 6) = 0 := by
    have : B ^ 6 = (B ^ 3) ^ 2 := by ring
    rw [this]; simpa using uAFm 0 (B ^ 3)
  have hB4_1 : hasseDeriv 1 (B ^ 4) = 0 := unl 2 1 (by decide) B
  have hB4_2 : hasseDeriv 2 (B ^ 4) = 0 := unl 2 2 (by decide) B
  have hB4_3 : hasseDeriv 3 (B ^ 4) = 0 := unl 2 3 (by decide) B
  have hB4_4 : hasseDeriv 4 (B ^ 4) = (hasseDeriv 1 B) ^ 4 := by
    simpa using uyv 2 1 B
  have hA4_1 : hasseDeriv 1 (A ^ 4) = 0 := unl 2 1 (by decide) A
  have hA4_2 : hasseDeriv 2 (A ^ 4) = 0 := unl 2 2 (by decide) A
  have hA4_3 : hasseDeriv 3 (A ^ 4) = 0 := unl 2 3 (by decide) A
  have hA4_4 : hasseDeriv 4 (A ^ 4) = (hasseDeriv 1 A) ^ 4 := by
    simpa using uyv 2 1 A
  have hM3_coeff : M.coeff 3 = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := lin 3 hne
    rcases r with _ | _ | r
    · norm_num at hr
    · norm_num at hr
    · have : 4 ≤ 2 ^ (r + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hM1 : hasseDeriv 1 M = C μ := u7Q M lin 1 (by decide)
  have hM2 : hasseDeriv 2 M = C (μ * c) := by
    rw [u7Q M lin 2 (by decide), hc, mul_div_cancel₀ _ one]
  have hM3 : hasseDeriv 3 M = 0 := by
    rw [u7Q M lin 3 (by decide), hM3_coeff, map_zero]
  have hM4 : hasseDeriv 4 M = C (μ * d) := by
    rw [u7Q M lin 4 (by decide), hd, mul_div_cancel₀ _ one]
  have hR1 : hasseDeriv 1 R = C μ * B ^ 4 := by
    rw [pell, map_add, hA4_1, zero_add, hasseDeriv_one_mul, hB4_1, mul_zero, zero_add, hM1]
  have hR2 : hasseDeriv 2 R = C (μ * c) * B ^ 4 := by
    rw [pell, map_add, hA4_2, zero_add, hasseDeriv_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only
    simp only [hasseDeriv_zero, LinearMap.id_apply, hB4_1, hB4_2, hM2, mul_zero, zero_mul,
      add_zero, zero_add]
  have hR3 : hasseDeriv 3 R = 0 := by
    rw [pell, map_add, hA4_3, zero_add, hasseDeriv_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only
    simp only [hasseDeriv_zero, LinearMap.id_apply, hB4_1, hB4_2, hB4_3, hM3, mul_zero, zero_mul, add_zero]
  have hR4 : hasseDeriv 4 R = (hasseDeriv 1 A) ^ 4 + C (μ * d) * B ^ 4 + M * (hasseDeriv 1 B) ^ 4 := by
    rw [pell, map_add, hA4_4, hasseDeriv_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only
    simp only [hasseDeriv_zero, LinearMap.id_apply, hB4_1, hB4_2, hB4_3, hB4_4, hM4, mul_zero, zero_mul, add_zero]
    ring
  have hdegBR : 4 * B.natDegree ≤ R.natDegree := by
    have hdeg : (C μ * B ^ 4).natDegree = 4 * B.natDegree := by
      rw [natDegree_mul (C_ne_zero.mpr one) (pow_ne_zero 4 bn), natDegree_C, zero_add, natDegree_pow]
    calc
      4 * B.natDegree = (hasseDeriv 1 R).natDegree := by rw [hR1, hdeg]
      _ ≤ R.natDegree := natDegree_hasseDeriv_le 1 R
  have hflat_eq : B * hasseDeriv 1 A = A * hasseDeriv 1 B := by
    have hf := flat
    unfold hasseD at hf
    exact CharTwo.add_eq_zero.mp hf
  have hB4R4 : B ^ 4 * hasseDeriv 4 R = R * (hasseDeriv 1 B) ^ 4 + C (μ * d) * B ^ 8 := by
    rw [hR4, pell]
    have h4 : B ^ 4 * (hasseDeriv 1 A) ^ 4 = A ^ 4 * (hasseDeriv 1 B) ^ 4 := by
      calc
        B ^ 4 * (hasseDeriv 1 A) ^ 4 = (B * hasseDeriv 1 A) ^ 4 := by ring
        _ = (A * hasseDeriv 1 B) ^ 4 := by rw [hflat_eq]
        _ = A ^ 4 * (hasseDeriv 1 B) ^ 4 := by ring
    linear_combination h4
  have hj1_V : j1 (R ^ 2) = C (μ ^ 2) * B ^ 8 := by
    unfold j1
    rw [show (2 : ℕ) = 2 * 1 by rfl, uw0, hR1]
    rw [mul_pow, ← map_pow]; ring
  have hj2_V : j2 c (R ^ 2) = 0 := by
    unfold j2 j1
    rw [show (4 : ℕ) = 2 * 2 by rfl, show (2 : ℕ) = 2 * 1 by rfl, uw0, uw0, hR2, hR1]
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul]
    have : (μ * c) ^ 2 = c ^ 2 * μ ^ 2 := by ring
    rw [this]; exact CharTwo.add_self_eq_zero _
  have hj3_V : j3 (R ^ 2) = 0 := by
    unfold j3
    rw [show (6 : ℕ) = 2 * 3 by rfl, uw0, hR3, zero_pow (by decide)]
  have hj4_V : B ^ 8 * j4 c d (R ^ 2) = R ^ 2 * (hasseDeriv 1 B) ^ 8 := by
    unfold j4 j3 j1
    rw [show (8 : ℕ) = 2 * 4 by rfl, show (6 : ℕ) = 2 * 3 by rfl,
      show (4 : ℕ) = 2 * 2 by rfl, show (2 : ℕ) = 2 * 1 by rfl,
      uw0, uw0, uw0, uw0, hR3, zero_pow (by decide), mul_zero, add_zero]
    have hsq : B ^ 8 * (hasseDeriv 4 R) ^ 2 = (B ^ 4 * hasseDeriv 4 R) ^ 2 := by ring
    rw [mul_add, mul_add, hsq, hB4R4, add_sq, hR2, hR1]
    have hcoeff : (μ * d) ^ 2 + c ^ 4 * (μ * c) ^ 2 + (d + c ^ 3) ^ 2 * μ ^ 2 = 0 := by
      apply sub_eq_zero.mp; ring_nf
      simp only [field_two, field_four, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    have hCsum :
        (C (μ * d) * B ^ 8) ^ 2 + B ^ 8 * (C (c ^ 4) * (C (μ * c) * B ^ 4) ^ 2) +
          B ^ 8 * (C ((d + c ^ 3) ^ 2) * (C μ * B ^ 4) ^ 2) = 0 := by
      have h1 :
          (C (μ * d) * B ^ 8) ^ 2 + B ^ 8 * (C (c ^ 4) * (C (μ * c) * B ^ 4) ^ 2) +
            B ^ 8 * (C ((d + c ^ 3) ^ 2) * (C μ * B ^ 4) ^ 2) =
          C ((μ * d) ^ 2 + c ^ 4 * (μ * c) ^ 2 + (d + c ^ 3) ^ 2 * μ ^ 2) * B ^ 16 := by
        simp only [map_add, map_mul, map_pow]; ring
      rw [h1, hcoeff, map_zero, zero_mul]
    have hsq2 : (R * (hasseDeriv 1 B) ^ 4) ^ 2 = R ^ 2 * (hasseDeriv 1 B) ^ 8 := by ring
    linear_combination hsq2 + hCsum +
      (R * (hasseDeriv 1 B) ^ 4 * (C (μ * d) * B ^ 8)) * poly_two (F := F)
  have hB8_2 : hasseDeriv 2 (B ^ 8) = 0 := unl 3 2 (by decide) B
  have hB8_4 : hasseDeriv 4 (B ^ 8) = 0 := unl 3 4 (by decide) B
  have hB8_6 : hasseDeriv 6 (B ^ 8) = 0 := unl 3 6 (by decide) B
  have hB8_8 : hasseDeriv 8 (B ^ 8) = (hasseDeriv 1 B) ^ 8 := by
    simpa using uyv 3 1 B
  have hj1_W : j1 (B ^ 8) = 0 := hB8_2
  have hj2_W : j2 c (B ^ 8) = 0 := by unfold j2 j1; rw [hB8_4, hB8_2, mul_zero, add_zero]
  have hj3_W : j3 (B ^ 8) = 0 := hB8_6
  have hj4_W : j4 c d (B ^ 8) = (hasseDeriv 1 B) ^ 8 := by
    unfold j4 j3 j1; rw [hB8_8, hB8_6, hB8_4, hB8_2]; ring
  exact ⟨hAB1,hB2_1,hB6_1,hj1_V,hj2_V,hj3_V,hj4_V,hj1_W,hj2_W,hj3_W,hj4_W⟩
theorem hankDegree (M A B R:F[X]) (c d:F)
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (hc:c=M.coeff 2/M.coeff 1) (hd:d=M.coeff 4/M.coeff 1)
 (an:A≠0) (bn:B≠0) (rn:R≠0)
 (pell:R=A^4+M*B^4) (flat:hasseD 1 A B=0)
 (ds:∀j:ℕ,4*(hasseD j A B).natDegree<=4*B.natDegree+R.natDegree):
  2*(hank c d (A*B^7) (R^2)).natDegree <=
    9*R.natDegree+8*(A*B^7).natDegree+28*B.natDegree := by
  set μ : F := M.coeff 1
  obtain ⟨hAB1,hB2_1,hB6_1,hj1_V,hj2_V,hj3_V,hj4_V,hj1_W,hj2_W,hj3_W,hj4_W⟩ :=
    jetData78 M A B R c d lin one hc hd an bn rn pell flat
  set U : F[X] := A * B ^ 7
  set V : F[X] := R ^ 2
  set W : F[X] := B ^ 8
  set q1 : F[X] := n1 (A * B) (B ^ 2)
  set q2 : F[X] := n2 c (A * B) (B ^ 2)
  set q3 : F[X] := n3 c (A * B) (B ^ 2)
  set q4 : F[X] := n4 c d (A * B) (B ^ 2)
  have hU_eq : U = (A * B) * B ^ 6 := by simp only [U]; ring
  have hW_eq : W = B ^ 2 * B ^ 6 := by simp only [W]; ring
  have hn1UW : n1 U W = B ^ 12 * q1 := by
    rw [hU_eq, hW_eq, n1_mul_common hAB1 hB2_1 hB6_1]; ring
  have hn2UW : n2 c U W = B ^ 18 * q2 := by
    rw [hU_eq, hW_eq, n2_mul_common c hAB1 hB2_1 hB6_1]; ring
  have hn3UW : n3 c U W = B ^ 24 * q3 := by
    rw [hU_eq, hW_eq, n3_mul_common c hAB1 hB2_1 hB6_1]; ring
  have hn4UW : n4 c d U W = B ^ 30 * q4 := by
    rw [hU_eq, hW_eq, n4_mul_common c d hAB1 hB2_1 hB6_1]; ring
  have hshift := n_shift_V c d (μ ^ 2) U V W hj1_W hj2_W hj3_W
    (by simp only [W, V, hj1_V]; ring)
    (by simp only [W, V, hj2_V, mul_zero])
    (by simp only [W, V, hj3_V, mul_zero])
    (by simp only [W, V, hj4_V, hj4_W])
  have hWne : W ≠ 0 := pow_ne_zero 8 bn
  have hn2_eq : n2 c U V = V * B ^ 10 * q2 + C (μ ^ 2) * A * B ^ 19 * q1 := by
    apply mul_left_cancel₀ hWne
    rw [hshift.2.1, hn2UW, hn1UW]
    simp only [W, U]; ring
  have hn3_eq : n3 c U V = V * B ^ 16 * q3 + C (μ ^ 2) * A * B ^ 25 * q2 := by
    apply mul_left_cancel₀ hWne
    rw [hshift.2.2.1, hn3UW, hn2UW]
    simp only [W, U]; ring
  have hn4_eq : n4 c d U V = V * B ^ 22 * q4 + C (μ ^ 2) * A * B ^ 31 * q3 := by
    apply mul_left_cancel₀ hWne
    rw [hshift.2.2.2, hn4UW, hn3UW]
    simp only [W, U]; ring
  have hPne : A * B ≠ 0 := mul_ne_zero an bn
  have hP3 : hasseDeriv 3 (A * B) = 0 := hasseDeriv_odd_eq_zero_of_one (A * B) hAB1 1
  have hP5 : hasseDeriv 5 (A * B) = 0 := hasseDeriv_odd_eq_zero_of_one (A * B) hAB1 2
  have hP7 : hasseDeriv 7 (A * B) = 0 := hasseDeriv_odd_eq_zero_of_one (A * B) hAB1 3
  have hQ3 : hasseDeriv 3 (B ^ 2) = 0 := hasseDeriv_odd_eq_zero_of_one (B ^ 2) hB2_1 1
  have hQ5 : hasseDeriv 5 (B ^ 2) = 0 := hasseDeriv_odd_eq_zero_of_one (B ^ 2) hB2_1 2
  have hQ7 : hasseDeriv 7 (B ^ 2) = 0 := hasseDeriv_odd_eq_zero_of_one (B ^ 2) hB2_1 3
  have hr1 : rSeq A B 1 = 0 := by
    have h := rSeq_prod_sum A B 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      hasseDeriv_zero, LinearMap.id_apply, hAB1, hB2_1, mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hPne
  have hr3 : rSeq A B 3 = 0 := by
    have h := rSeq_prod_sum A B 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      hasseDeriv_zero, LinearMap.id_apply, hAB1, hB2_1, hP3, hQ3, hr1, mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hPne
  have hr5 : rSeq A B 5 = 0 := by
    have h := rSeq_prod_sum A B 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      hasseDeriv_zero, LinearMap.id_apply, hAB1, hB2_1, hP3, hQ3, hP5, hQ5, hr1, hr3,
      mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hPne
  have hr7 : rSeq A B 7 = 0 := by
    have h := rSeq_prod_sum A B 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      hasseDeriv_zero, LinearMap.id_apply, hAB1, hB2_1, hP3, hQ3, hP5, hQ5, hP7, hQ7,
      hr1, hr3, hr5, mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hPne
  have he2 : A ^ 3 * hasseDeriv 2 (B ^ 2) = A * B * rSeq A B 2 + A ^ 2 * hasseDeriv 2 (A * B) * B := by
    have h := rSeq_prod_sum A B 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num only at h
    simp only [pow_zero, one_mul, hasseDeriv_zero, LinearMap.id_apply, hAB1, hr1,
      mul_zero, zero_mul, add_zero, rSeq_zero] at h
    exact h.symm
  have he4 : A ^ 5 * hasseDeriv 4 (B ^ 2) = A * B * rSeq A B 4 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 2 +
      A ^ 4 * hasseDeriv 4 (A * B) * B := by
    have h := rSeq_prod_sum A B 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num only at h
    simp only [pow_zero, one_mul, hasseDeriv_zero, LinearMap.id_apply, hAB1, hP3, hr1, hr3,
      mul_zero, zero_mul, add_zero, rSeq_zero] at h
    exact h.symm
  have he6 : A ^ 7 * hasseDeriv 6 (B ^ 2) = A * B * rSeq A B 6 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 4 +
      A ^ 4 * hasseDeriv 4 (A * B) * rSeq A B 2 + A ^ 6 * hasseDeriv 6 (A * B) * B := by
    have h := rSeq_prod_sum A B 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num only at h
    simp only [pow_zero, one_mul, hasseDeriv_zero, LinearMap.id_apply, hAB1, hP3, hP5, hr1, hr3, hr5,
      mul_zero, zero_mul, add_zero, rSeq_zero] at h
    exact h.symm
  have he8 : A ^ 9 * hasseDeriv 8 (B ^ 2) = A * B * rSeq A B 8 + A ^ 2 * hasseDeriv 2 (A * B) * rSeq A B 6 +
      A ^ 4 * hasseDeriv 4 (A * B) * rSeq A B 4 + A ^ 6 * hasseDeriv 6 (A * B) * rSeq A B 2 +
      A ^ 8 * hasseDeriv 8 (A * B) * B := by
    have h := rSeq_prod_sum A B 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num only at h
    simp only [pow_zero, one_mul, hasseDeriv_zero, LinearMap.id_apply, hAB1, hP3, hP5, hP7,
      hr1, hr3, hr5, hr7, mul_zero, zero_mul, add_zero, rSeq_zero] at h
    exact h.symm
  obtain ⟨hq1_id, hq2_id, hq3_id, hq4_id⟩ := q_ids A B c d an he2 he4 he6 he8
  have hr2_deg := rSeq_deg A B R ds 2 (by decide)
  have hr4_deg := rSeq_deg A B R ds 4 (by decide)
  have hr6_deg := rSeq_deg A B R ds 6 (by decide)
  have hr8_deg := rSeq_deg A B R ds 8 (by decide)
  have hmul_deg : ∀ (k : ℕ) (p : F[X]), p ≠ 0 →
      (A ^ k * p).natDegree = k * A.natDegree + p.natDegree := fun k p hp => by
    rw [natDegree_mul (pow_ne_zero k an) hp, natDegree_pow]
  have hq1_deg : 4 * q1.natDegree ≤ 12 * B.natDegree + R.natDegree := by
    by_cases hq : q1 = 0
    · simp [hq]
    · have hl := hmul_deg 1 q1 hq
      rw [pow_one, one_mul] at hl
      have hr : (B ^ 2 * rSeq A B 2).natDegree ≤ 2 * B.natDegree + (rSeq A B 2).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_pow_le _)
      rw [← hq1_id, hl] at hr
      omega
  have hq2_deg : 4 * q2.natDegree ≤ 4 * A.natDegree + 16 * B.natDegree + R.natDegree := by
    by_cases hq : q2 = 0
    · simp [hq]
    · have hl := hmul_deg 2 q2 hq
      have hsum : (C (c ^ 2) * A ^ 2 * rSeq A B 2 + rSeq A B 4).natDegree ≤
          max (2 * A.natDegree + (rSeq A B 2).natDegree) (rSeq A B 4).natDegree := by
        refine (natDegree_add_le _ _).trans (max_le_max ?_ le_rfl)
        calc
          (C (c ^ 2) * A ^ 2 * rSeq A B 2).natDegree
              ≤ (C (c ^ 2) * A ^ 2).natDegree + (rSeq A B 2).natDegree := natDegree_mul_le
          _ ≤ (C (c ^ 2)).natDegree + (A ^ 2).natDegree + (rSeq A B 2).natDegree :=
              Nat.add_le_add_right natDegree_mul_le _
          _ ≤ 0 + 2 * A.natDegree + (rSeq A B 2).natDegree := by
              rw [natDegree_C]; exact Nat.add_le_add_right (Nat.add_le_add_left natDegree_pow_le 0) _
          _ = 2 * A.natDegree + (rSeq A B 2).natDegree := by ring
      have hr : (B ^ 3 * (C (c ^ 2) * A ^ 2 * rSeq A B 2 + rSeq A B 4)).natDegree ≤
          3 * B.natDegree + max (2 * A.natDegree + (rSeq A B 2).natDegree) (rSeq A B 4).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le hsum)
      rw [← hq2_id, hl] at hr
      omega
  have hq3_deg : 4 * q3.natDegree ≤ 8 * A.natDegree + 20 * B.natDegree + R.natDegree := by
    by_cases hq : q3 = 0
    · simp [hq]
    · have hl := hmul_deg 3 q3 hq
      have hr : (B ^ 4 * rSeq A B 6).natDegree ≤ 4 * B.natDegree + (rSeq A B 6).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_pow_le _)
      rw [← hq3_id, hl] at hr
      omega
  have hq4_deg : 4 * q4.natDegree ≤ 12 * A.natDegree + 24 * B.natDegree + R.natDegree := by
    by_cases hq : q4 = 0
    · simp [hq]
    · have hl := hmul_deg 4 q4 hq
      have hCmul : ∀ (x : F) (k : ℕ) (p : F[X]),
          (C x * A ^ k * p).natDegree ≤ k * A.natDegree + p.natDegree := fun x k p => by
        calc
          (C x * A ^ k * p).natDegree ≤ (C x * A ^ k).natDegree + p.natDegree := natDegree_mul_le
          _ ≤ (C x).natDegree + (A ^ k).natDegree + p.natDegree := Nat.add_le_add_right natDegree_mul_le _
          _ ≤ 0 + k * A.natDegree + p.natDegree := by
              rw [natDegree_C]; exact Nat.add_le_add_right (Nat.add_le_add_left natDegree_pow_le 0) _
          _ = k * A.natDegree + p.natDegree := by ring
      have h1 := hCmul (c ^ 6 + d ^ 2) 6 (rSeq A B 2)
      have h2 := hCmul (c ^ 4) 4 (rSeq A B 4)
      have h3 := hCmul (c ^ 2) 2 (rSeq A B 6)
      have hadd1 := natDegree_add_le (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 + C (c ^ 4) * A ^ 4 * rSeq A B 4 +
        C (c ^ 2) * A ^ 2 * rSeq A B 6) (rSeq A B 8)
      have hadd2 := natDegree_add_le (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 + C (c ^ 4) * A ^ 4 * rSeq A B 4)
        (C (c ^ 2) * A ^ 2 * rSeq A B 6)
      have hadd3 := natDegree_add_le (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2) (C (c ^ 4) * A ^ 4 * rSeq A B 4)
      have hr : (B ^ 5 * (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 + C (c ^ 4) * A ^ 4 * rSeq A B 4 +
          C (c ^ 2) * A ^ 2 * rSeq A B 6 + rSeq A B 8)).natDegree ≤
          5 * B.natDegree + (C (c ^ 6 + d ^ 2) * A ^ 6 * rSeq A B 2 + C (c ^ 4) * A ^ 4 * rSeq A B 4 +
          C (c ^ 2) * A ^ 2 * rSeq A B 6 + rSeq A B 8).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_pow_le _)
      rw [← hq4_id, hl] at hr
      omega
  have hU_deg : U.natDegree = A.natDegree + 7 * B.natDegree := by
    simp only [U]
    rw [natDegree_mul an (pow_ne_zero 7 bn), natDegree_pow]
  have hV_deg : V.natDegree = 2 * R.natDegree := by
    simp only [V, natDegree_pow]
  have hterm1 : ∀ (k : ℕ) (p : F[X]),
      (V * B ^ k * p).natDegree ≤ 2 * R.natDegree + k * B.natDegree + p.natDegree := fun k p => by
    calc
      (V * B ^ k * p).natDegree ≤ (V * B ^ k).natDegree + p.natDegree := natDegree_mul_le
      _ ≤ V.natDegree + (B ^ k).natDegree + p.natDegree := Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 2 * R.natDegree + k * B.natDegree + p.natDegree := by
          rw [hV_deg]; exact Nat.add_le_add_right (Nat.add_le_add_left natDegree_pow_le _) _
  have hterm2 : ∀ (k : ℕ) (p : F[X]),
      (C (μ ^ 2) * A * B ^ k * p).natDegree ≤ A.natDegree + k * B.natDegree + p.natDegree := fun k p => by
    calc
      (C (μ ^ 2) * A * B ^ k * p).natDegree ≤ (C (μ ^ 2) * A * B ^ k).natDegree + p.natDegree := natDegree_mul_le
      _ ≤ (C (μ ^ 2) * A).natDegree + (B ^ k).natDegree + p.natDegree := Nat.add_le_add_right natDegree_mul_le _
      _ ≤ (C (μ ^ 2)).natDegree + A.natDegree + k * B.natDegree + p.natDegree :=
          Nat.add_le_add_right (Nat.add_le_add natDegree_mul_le natDegree_pow_le) _
      _ = A.natDegree + k * B.natDegree + p.natDegree := by rw [natDegree_C, zero_add]
  have b78 := (prep lin one pell bn).1
  have hn2_deg : 4 * (n2 c U V).natDegree ≤ 9 * R.natDegree + 4 * U.natDegree + 28 * B.natDegree := by
    rw [hn2_eq]
    have ha := natDegree_add_le (V * B ^ 10 * q2) (C (μ ^ 2) * A * B ^ 19 * q1)
    have ht1 := hterm1 10 q2
    have ht2 := hterm2 19 q1
    omega
  have hn3_deg : 4 * (n3 c U V).natDegree ≤ 9 * R.natDegree + 8 * U.natDegree + 28 * B.natDegree := by
    rw [hn3_eq]
    have ha := natDegree_add_le (V * B ^ 16 * q3) (C (μ ^ 2) * A * B ^ 25 * q2)
    have ht1 := hterm1 16 q3
    have ht2 := hterm2 25 q2
    omega
  have hn4_deg : 4 * (n4 c d U V).natDegree ≤ 9 * R.natDegree + 12 * U.natDegree + 28 * B.natDegree := by
    rw [hn4_eq]
    have ha := natDegree_add_le (V * B ^ 22 * q4) (C (μ ^ 2) * A * B ^ 31 * q3)
    have ht1 := hterm1 22 q4
    have ht2 := hterm2 31 q3
    omega
  unfold hank
  have h1 := natDegree_add_le (n2 c U V * n4 c d U V) ((n3 c U V) ^ 2)
  have h2 : (n2 c U V * n4 c d U V).natDegree ≤ (n2 c U V).natDegree + (n4 c d U V).natDegree :=
    natDegree_mul_le
  have h3 : ((n3 c U V) ^ 2).natDegree ≤ 2 * (n3 c U V).natDegree := natDegree_pow_le
  omega

end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem jet16 (c d:F) (r:F[X]):
 j1 (r^16)=0 ∧ j2 c (r^16)=0 ∧ j3 (r^16)=0 ∧ j4 c d (r^16)=0:=by
 unfold j4 j2 j3 j1
 rw[show (16:ℕ)=2^4 by decide,
   unl 4 2 (by decide),unl 4 4 (by decide),unl 4 6 (by decide),unl 4 8 (by decide)]
 simp
theorem jetPower {U:F[X]} (h:hasseDeriv 1 U=0) (n:ℕ):hasseDeriv 1 (U^n)=0:=by
 rw[hasseDeriv_one] at h ⊢
 rw[derivative_pow,h,mul_zero]
theorem scaleHank (c d:F) {U V:F[X]} (un:U≠0) (du:hasseDeriv 1 U=0) (dv:hasseDeriv 1 V=0):
 wedge78 c d (U^15*V)=U^24*hank c d U V:=by
 let S:=U^15
 have sd:=jetPower du 15
 have h2:=n2_mul_common c du dv sd
 have h3:=n3_mul_common c du dv sd
 have h4:=n4_mul_common c d du dv sd
 have h:hank c d (U^16) (U^15*V)=U^120*hank c d U V:=by
  rw[show U^16=U*U^15 by ring,mul_comm (U^15) V,hank,h2,h3,h4,hank]; ring
 obtain ⟨e1,e2,e3,e4⟩:=jet16 c d U
 apply mul_left_cancel₀ (pow_ne_zero 96 un)
 rw[←mul_assoc,←pow_add,show 96+24=120 by decide,←h]
 rw[hank,wedge78,n4,n3,n2,e1,e2,e3,e4]
 ring
theorem j1even {P:F[X]} (hp:hasseDeriv 1 P=0) (n:ℕ):
 hasseDeriv 1 (hasseDeriv n P)=0:=by
 rw[hasseDeriv_one] at hp ⊢;exact hflat78 P hp n
theorem jetsEven {P:F[X]} (hp:hasseDeriv 1 P=0) (c d:F):
 hasseDeriv 1 (j1 P)=0 ∧ hasseDeriv 1 (j2 c P)=0 ∧ hasseDeriv 1 (j3 P)=0 ∧ hasseDeriv 1 (j4 c d P)=0:=by
 unfold j2 j4 j3 j1
 simp only [hasseDeriv_one] at hp ⊢
 simp only[derivative_add,derivative_mul,derivative_C,hflat78 P hp,zero_mul,mul_zero,add_zero,and_self]
theorem comp78 (i k:ℕ) (p:F[X]) :
 hasseDeriv i (hasseDeriv k p)=C (↑((i+k).choose i%2):F)*hasseDeriv (i+k) p:=by
 rw[←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,nsmul_eq_mul]
 have eq(n:ℕ):(n:F[X])=C (↑(n%2):F):=by
  rw[map_natCast]
  simpa [CharTwo.two_eq_zero] using (congrArg (fun z:ℕ=>(z:F[X])) (Nat.mod_add_div n 2)).symm
 rw[eq]
theorem hasseC78 (n:ℕ) (m:F) (p:F[X]):hasseDeriv n (C m*p)=C m*hasseDeriv n p:=by
 rw[←smul_eq_C_mul,map_smul,smul_eq_C_mul]
theorem jetComp78 (c d:F) (P:F[X]):
 j1 (j1 P)=0 ∧ j1 (j2 c P)=j3 P ∧ j2 c (j1 P)=j3 P ∧ j1 (j3 P)=0 ∧
 j1 (j4 c d P)=j4 c d (j1 P) ∧ j2 c (j2 c P)=0:=by
 unfold j4 j3 j2 j1
 simp only [map_add,hasseC78,comp78]
 norm_num [Nat.choose,CharTwo.add_self_eq_zero]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def key78 (α β p:F[X]):=α*p+β*j1 p
theorem keven {p q:F[X]} (hp:hasseDeriv 1 p=0) (hq:hasseDeriv 1 q=0):
 hasseDeriv 1 (p*q)=0:=by
 rw[hasseDeriv_one] at *
 rw[derivative_mul,hp,hq,zero_mul,mul_zero,add_zero]
theorem jsum78 (c d:F) (p q:F[X]):
 j1 (p+q)=j1 p+j1 q ∧ j2 c (p+q)=j2 c p+j2 c q ∧
 j3 (p+q)=j3 p+j3 q ∧ j4 c d (p+q)=j4 c d p+j4 c d q:=by
 unfold j4 j2 j3 j1
 simp only [map_add]; refine ⟨trivial,by ring,trivial,by ring⟩
theorem keyJet (c d:F) (α β p:F[X])
 (ha:hasseDeriv 1 α=0) (hb:hasseDeriv 1 β=0) (hp:hasseDeriv 1 p=0)
 (a1:j1 α=0) (a2:j2 c α=0) (a3:j3 α=0) (a4:j4 c d α=0)
 (b1:j1 β=α) (b2:j2 c β=0) (b3:j3 β=0) (b4:j4 c d β=0):
 let K:=key78 α β p
 hasseDeriv 1 K=0 ∧ j1 K=0 ∧
 j2 c K=α*j2 c p+β*j3 p ∧
 j4 c d K=α*j4 c d p+β*j1 (j4 c d p):=by
 obtain ⟨z1,_,z3,_,z5,_⟩:=jetComp78 c d p
 have z6:j3 (j1 p)=0:=by unfold j3 j1;rw[comp78];norm_num [Nat.choose]
 have he:=(jetsEven hp c d).1
 obtain ⟨s1,s2,s3,s4⟩:=jsum78 c d (α*p) (β*j1 p)
 simp only[key78,map_add,keven ha hp,keven hb he,add_zero,s1,s2,s4,
  j1_mul_even ha hp,j1_mul_even hb he,j2_mul_even c ha hp,j2_mul_even c hb he,
  j4_mul_even c d ha hp,j4_mul_even c d hb he,a1,a2,a3,a4,b1,b2,b3,b4,z1,z3,z6,z5,
  mul_zero,zero_mul,zero_add,CharTwo.add_self_eq_zero,and_self]
theorem keyCross (c d:F) (α β p K:F[X]) (hp:hasseDeriv 1 p=0)
 (j2k:j2 c K=α*j2 c p+β*j3 p)
 (j4k:j4 c d K=α*j4 c d p+β*j1 (j4 c d p))
 (flat:wedge78 c d p=0):
 (j2 c p)^2*j4 c d K=(j3 p)^2*j2 c K:=by
 have h0:j2 c p*j4 c d p=(j3 p)^2:=by
  rw[wedge78] at flat
  exact CharTwo.add_eq_zero.mp flat
 obtain ⟨_,hf,_,hi⟩:=jetsEven hp c d
 have h:=congrArg j1 h0
 rw[j1_mul_even hf hi,(jetComp78 c d p).2.1,show j1 (j3 p^2)= (hasseDeriv 1 (j3 p))^2 from uw0 1 _,hasseDeriv_one,
   show (j3 p).derivative=0 by rw[←hasseDeriv_one];exact (jetsEven hp c d).2.2.1,zero_pow (by decide)] at h
 have ht:=CharTwo.add_eq_zero.mp h
 rw[j2k,j4k]
 linear_combination (α*j2 c p + β*j3 p)*h0 + (β*j2 c p)*ht
theorem betaJet78 (c d μ:F) (B R:F[X])
 (h1:j1 (R^2)=C (μ^2)*B^8) (h2:j2 c (R^2)=0) (h3:j3 (R^2)=0)
 (h4:B^8*j4 c d (R^2) = R^2*(hasseDeriv 1 B)^8)
 (w1:j1 (B^8)=0) (w2:j2 c (B^8)=0) (w3:j3 (B^8)=0)
 (w4:j4 c d (B^8)=(hasseDeriv 1 B)^8):
 let β:=R^2*B^8
 j1 β=C (μ^2)*B^16 ∧ j2 c β=0 ∧ j3 β=0 ∧ j4 c d β=0:=by
 have rv:hasseDeriv 1 (R^2)=0:=by rw[hasseDeriv_one,sq]
 have bv:hasseDeriv 1 (B^8)=0:=unl 3 1 (by decide) _
 dsimp only
 rw[j1_mul_even rv bv,j2_mul_even c rv bv,j3_mul_even c rv bv,j4_mul_even c d rv bv]
 simp only[h1,h2,h3,w1,w2,w3,w4,mul_zero,zero_mul,zero_add,add_zero,
  mul_comm (j4 c d (R^2)),h4,CharTwo.add_self_eq_zero]
 ring <;> trivial
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def jetU (A B:F[X]):F[X]:=A*B^7
def jetP (A B R:F[X]):F[X]:=(jetU A B)^15*R^2
def jetK (A B R:F[X]):F[X]:=A^14*B^112*R^4*hasseD 2 A B
theorem juFact {A B:F[X]} (flat:hasseD 1 A B=0):
 hasseDeriv 1 (jetU A B)=0 ∧ j1 (jetU A B)=B^6*hasseD 2 A B:=by
 have ab:hasseDeriv 1 (A*B)=0:=by
  rw[hasseDeriv_one,derivative_mul];unfold hasseD at flat;rw[hasseDeriv_one] at flat
  linear_combination flat
 have b6:hasseDeriv 1 (B^6)=0:=by rw[show 6=3*2 by decide,pow_mul,hasseDeriv_one,sq]
 have b62:j1 (B^6)=B^4*(hasseDeriv 1 B)^2:=by
  have h:j1 (B^6)=(hasseDeriv 1 (B^3))^2:=by
   rw[show (B^6)=(B^3)^2 by ring];exact uw0 1 _
  rw[h,hasseDeriv_one,derivative_pow,map_natCast,Nat.cast_ofNat,show (3:F[X])=1 by
     rw[show (3:F[X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]]
  ring
 rw[jetU,show A*B^7=(A*B)*B^6 by ring]
 refine ⟨keven ab b6,?_⟩
 rw[j1_mul_even ab b6,b62,j1,mul2,hasseDeriv_zero]
 simp only[LinearMap.id_apply]
 unfold hasseD at flat ⊢
 linear_combination B^5 * hasseDeriv 1 B * flat
theorem jetKval (c d μ:F) {A B R:F[X]} (un:jetU A B≠0)
 (flat:hasseD 1 A B=0)
 (rv:j1 (R^2)=C (μ^2)*B^8):
 jetK A B R=key78 (C (μ^2)*B^16) (R^2*B^8) (jetP A B R):=by
 obtain ⟨du,ju⟩:=juFact flat
 have pu:jetU A B*jetP A B R=(jetU A B)^16*R^2:=by unfold jetP;ring
 have dv:hasseDeriv 1 (R^2)=0:=by rw[hasseDeriv_one,sq]
 have dp:hasseDeriv 1 (jetP A B R)=0:=keven (jetPower du 15) dv
 have h:=congrArg j1 pu
 rw[j1_mul_even du dp,j1_mul_even (jetPower du 16) dv,rv,(jet16 c d _).1,ju,
   zero_mul,add_zero] at h
 apply mul_left_cancel₀ un
 rw[key78,jetK]
 unfold jetP jetU at h ⊢
 have c2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination -(R^2*B^8)*h +
  (A^15*B^119*R^4*hasseD 2 A B - C (μ^2)*A^16*B^128*R^2)*c2
theorem alphaJets (c d μ:F) (B:F[X]):
 let α:=C (μ^2)*B^16
 hasseDeriv 1 α=0 ∧ j1 α=0 ∧ j2 c α=0 ∧ j3 α=0 ∧ j4 c d α=0:=by
 have zero (n:ℕ) (h:0<n) (l:n<16):hasseDeriv n (C (μ^2)*B^16)=0:=by
  rw[hasseC78,show 16=2^4 by decide,unl 4 n (Nat.not_dvd_of_pos_of_lt h l),mul_zero]
 simp only[j4,j3,j2,j1,zero 1 (by decide) (by decide),zero 2 (by decide) (by decide),zero 4 (by decide) (by decide),
  zero 6 (by decide) (by decide),zero 8 (by decide) (by decide),mul_zero,zero_add,and_self]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

structure CrossJet (c d μ:F) (B R p K:F[X]):Prop where
 hp:hasseDeriv 1 p=0
 hk:hasseDeriv 1 K=0
 hk2:j1 K=0
 k2:j2 c K=C (μ^2)*B^16*j2 c p+(R^2*B^8)*j3 p
 cross:wedge78 c d p=0 → (j2 c p)^2*j4 c d K=(j3 p)^2*j2 c K
theorem derive78 {A B R M:F[X]} (c d:F)
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (hc:c=M.coeff 2/M.coeff 1) (hd:d=M.coeff 4/M.coeff 1)
 (an:A≠0) (bn:B≠0) (rn:R≠0)
 (pell:R=A^4+M*B^4) (flat:hasseD 1 A B=0):
 CrossJet c d (M.coeff 1) B R (jetP A B R) (jetK A B R) ∧
 wedge78 c d (jetP A B R)=(jetU A B)^24*hank c d (jetU A B) (R^2):=by
 let μ:=M.coeff 1
 have un:jetU A B≠0:=mul_ne_zero an (pow_ne_zero _ bn)
 obtain ⟨_,_,_,r1,r2,r3,r4,w1,w2,w3,w4⟩:=jetData78 M A B R c d lin one hc hd an bn rn pell flat
 have du:=(juFact flat).1
 have dv:hasseDeriv 1 (R^2)=0:=by rw[hasseDeriv_one,sq]
 have dp:hasseDeriv 1 (jetP A B R)=0:=keven (jetPower du 15) dv
 refine ⟨?_,?_⟩
 · let α:=C (μ^2)*B^16
   let β:=R^2*B^8
   obtain ⟨ha,a1,a2,a3,a4⟩:=alphaJets c d μ B
   obtain ⟨b1,b2,b3,b4⟩:=betaJet78 c d μ B R r1 r2 r3 r4 w1 w2 w3 w4
   have hb:hasseDeriv 1 β=0:=keven dv (unl 3 1 (by decide) _)
   obtain ⟨hk,h1,h2,h4⟩:=keyJet c d α β _ ha hb dp a1 a2 a3 a4 b1 b2 b3 b4
   rw[jetKval c d μ un flat r1]
   exact ⟨dp,hk,h1,h2,keyCross c d α β _ _ dp h2 h4⟩
 · rw[jetP,scaleHank c d un du dv]
theorem divPower78 (x:F) (k:ℕ) {p:F[X]} (pn:p≠0) (hz:hasseDeriv (2^k) p=0)
 (hd:(2:ℤ)^k∣mult x p):(2:ℤ)^(k+1)∣mult x p:=by
 have z:hasseD (2^k) p 1=0:=by simp[hasseD,hz,hasseDeriv_eq_zero_of_lt_natDegree (1:F[X]) (2^k) (by rw[natDegree_one];positivity)]
 unfold mult at *
 exact_mod_cast u7w x p 1 pn (by simp) k (by exact_mod_cast hd) z
variable {c d μ:F} {B R p K:F[X]}
theorem mod4jet (x:F) (kn:K≠0) (hk:hasseDeriv 1 K=0) (hk2:j1 K=0):
 mult x K%4=0:=by
 have m:=divPower78 x 0 kn hk (by simp)
 have f:=divPower78 x 1 kn hk2 m
 norm_num at f
 omega
theorem mod8jet (x:F) (kn:K≠0) (hk:hasseDeriv 1 K=0) (hk2:j1 K=0)
 (hk4:j2 c K=0):mult x K%8=0:=by
 have h:=mod4jet x kn hk hk2
 rw[j2,hk2,mul_zero,add_zero] at hk4
 have t:=divPower78 x 2 kn hk4 (by norm_num;omega)
 norm_num at t;omega
theorem crossMod8 (x:F) (h:CrossJet c d μ B R p K) (k2n:j2 c K≠0):
 mult x (j2 c K)%8=0:=by
 have du:=(jetsEven h.hk c d).2.1
 obtain ⟨_,z,r,_,_,u⟩:=jetComp78 c d K
 rw[h.hk2] at r
 simp [j2,j1] at r
 exact mod8jet x k2n du (z.trans r.symm) u
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {c d μ:F} {B R p K H:F[X]}
def jH (K H:F[X]):F[X]:=K*H^4
theorem jHfacts (h:CrossJet c d μ B R p K) (H:F[X]):
 hasseDeriv 1 (jH K H)=0 ∧ j1 (jH K H)=0 ∧
 j2 c (jH K H)=K*H.derivative^4+j2 c K*H^4 ∧
 j2 c (jH K H)=hasseDeriv 4 (jH K H):=by
 have e:hasseDeriv 1 (H^4)=0:=unl 2 1 (by decide) _
 have q:j1 (H^4)=0:=unl 2 2 (by decide) _
 have s:j2 c (H^4)=H.derivative^4:=by
  rw[j2,q,mul_zero,add_zero,←hasseDeriv_one]
  exact uyv 2 1 H
 have t:j1 (jH K H)=0:=by rw[jH,j1_mul_even h.hk e,h.hk2,q,mul_zero,zero_mul,add_zero]
 exact ⟨keven h.hk e,t,by rw[jH,j2_mul_even c h.hk e,s,h.hk2,zero_mul,add_zero],
  by rw[j2,t,mul_zero,add_zero]⟩
theorem jHord (x:F) (h:CrossJet c d μ B R p K) (jn:jH K H≠0):
 mult x (jH K H)%4=0 ∧
 (j2 c (jH K H)=0 → mult x (jH K H)%8=0) ∧
 (j2 c (jH K H)≠0 → mult x (jH K H)-4≤mult x (j2 c (jH K H)) ∧
  mult x (j2 c (jH K H))%8=0):=by
 obtain ⟨e,f,_,_⟩:=jHfacts h H
 refine ⟨mod4jet x jn e f,mod8jet x jn e f,fun n=>⟨floor2 x _ c n,?_⟩⟩
 obtain ⟨_,z,r,_,_,u⟩:=jetComp78 c d (jH K H)
 rw[f] at r
 simp [j2,j1] at r
 exact mod8jet x n (jetsEven e c d).2.1 (z.trans r.symm) u
theorem floorJ4 (x c d:F) {p:F[X]} (n:ℕ) (v:16*(n:ℤ)≤mult x p):
 floor78 x (j4 c d p) (16*(n:ℤ)):=by
 obtain ⟨q,rfl⟩:=divord x (A:=p) (n*16) (by omega)
 have sc (r:F[X]):j4 c d (r^16*q)=r^16*j4 c d q:=by
  unfold j4 j3 j1
  rw[factorH16 _ _ 4 (by decide),factorH16 _ _ 2 (by decide),factorH16 _ _ 6 (by decide),
   factorH16 _ _ 8 (by decide)]
  ring
 rw[pow_mul,sc,←pow_mul]
 exact fun wn=>by
  have h:=orddiv x wn (n*16) (dvd_mul_right _ _)
  omega
theorem goodO78 (x:F) (h:CrossJet c d μ B R p K) (flat:wedge78 c d p=0)
 (pn:p≠0) (kn:K≠0) (hn:H≠0) (dn:H.derivative≠0)
 (pv:mult x p%16=14) (kv:mult x K=64) (hv:mult x H=2) (dv:mult x H.derivative=4):
 floor78 x (j2 c (jH K H)) 80:=by
 obtain ⟨fn,fv⟩:=ordj2 x c pn pv
 obtain ⟨gn,gv⟩:=ordj3 x pn pv
 have tk:floor78 x (j2 c K) 72:=by
  intro n
  have m:=crossMod8 x h n
  have eq:=h.cross flat
  have en:j4 c d K≠0:=right_ne_zero_of_mul (eq ▸ mul_ne_zero (pow_ne_zero 2 gn) n : j2 c p^2*j4 c d K≠0)
  have f4:=floorJ4 x c d 4 (p:=K) (by omega) en
  have e:=congrArg (mult x) eq
  rw[mult_mul x (pow_ne_zero 2 fn) en,mult_mul x (pow_ne_zero 2 gn) n,mult_pow x fn,mult_pow x gn] at e
  omega
 rw[(jHfacts h H).2.2.1]
 apply floor78.add
 · intro _
   rw[mult_mul x kn (pow_ne_zero 4 dn),mult_pow x dn];omega
 · exact (tk.mul (floor78.refl x (H^4))).le (by rw[mult_pow x hn];omega)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {c d μ:F} {B R p K H:F[X]}
theorem badVal78 (x:F) (h:CrossJet c d μ B R p K) (kn:K≠0) (hn:H≠0) (dn:H.derivative≠0)
 (z:j2 c (jH K H)=0) (kv:mult x K=176) (hv:mult x H=2) (dv:mult x H.derivative=4):
 j2 c K≠0 ∧ mult x (j2 c K)=184 ∧ j4 c d K≠0 ∧ mult x (j4 c d K)≤180:=by
 rw[(jHfacts h H).2.2.1] at z
 have eq:=CharTwo.add_eq_zero.mp z
 have n:j2 c K≠0:=by
  intro bad
  rw[bad,zero_mul] at eq
  exact mul_ne_zero kn (pow_ne_zero 4 dn) eq
 have v:mult x (j2 c K)=184:=by
  have r:=congrArg (mult x) eq
  rw[mult_mul x kn (pow_ne_zero _ dn),mult_mul x n (pow_ne_zero _ hn),mult_pow x hn,mult_pow x dn] at r
  omega
 have d4:j2 c K=hasseDeriv 4 K:=by rw[j2,h.hk2,mul_zero,add_zero]
 have nz:c78 x K 188≠0:=by
  have z4:=c78_ne (x:=x) (n:=184) n (by omega)
  rw[d4,c78_hd] at z4
  exact right_ne_zero_of_mul z4
 have k3:j3 K=0:=by
  rw[←(jetComp78 c d K).2.2.1,h.hk2];simp[j2,j1]
 have c4:c78 x (j4 c d K) 180≠0:=by
  rw[j4,k3,h.hk2,mul_zero,mul_zero,add_zero,add_zero,←d4,c78_add,c78_k,
     c78_zero (p:=j2 c K) (by omega),mul_zero,add_zero,c78_hd,bite _ _ (by decide),
     show ((180+8)%16:ℕ).choose 8%2=1 by decide,Nat.cast_one,one_mul]
  exact nz
 exact ⟨n,v,by intro hz;simp[c78,hz] at c4,by
  by_contra! y;exact c4 (c78_zero (by omega))⟩
theorem badJet78 (x:F) (c:F) {f:F[X]} (fn:f≠0) (gn:j1 f≠0)
 (lo:164≤mult x f) (hi:mult x f≤168) (eq:mult x f=mult x (j1 f)+2)
 (z:j2 c f=0):False:=by
 by_cases e:mult x f=168
 · have y:=lead1 x f 166
   rw[show ((166+2)%16:ℕ).choose 2%2=0 by decide,Nat.cast_zero,zero_mul] at y
   exact c78_ne gn (by omega) y
 let n:ℕ:=(mult x f-4).toNat
 have hs:(n:ℤ)+4=mult x f:=by dsimp[n];omega
 have m:(n+4)%16∈Set.Icc 4 7:=by constructor <;> omega
 have b:((n+4)%16).choose 4%2=1:=by
  generalize (n+4)%16=q at *
  obtain ⟨a,b⟩:=m
  interval_cases q<;>decide
 have y:=lead2 x f c n hs.le
 rw[b,Nat.cast_one,one_mul,z] at y
 apply c78_ne fn (n:=n+4) (x:=x) (by omega)
 rw[←y];simp[c78]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {c d μ:F} {B R p K H:F[X]}
theorem bad78 (x:F) (h:CrossJet c d μ B R p K) (kn:K≠0) (hn:H≠0) (dn:H.derivative≠0)
 (flat:wedge78 c d p=0) (z:j2 c (jH K H)=0)
 (kv:mult x K=176) (hv:mult x H=2) (dv:mult x H.derivative=4)
 (pv:mult x p=160) (bv:mult x B=1) (rv:mult x R=5)
 (bn:B≠0) (rn:R≠0) (mn:μ≠0):False:=by
 obtain ⟨n,v,t,u⟩:=badVal78 x h kn hn dn z kv hv dv
 have eq:=h.cross flat
 have jg:=(jetComp78 c d p).2.1
 have fn:j2 c p≠0:=by
  intro f
  rw[f] at jg
  apply n
  rw[h.k2,f,←jg]
  simp[j1]
 have gn:j3 p≠0:=by
  intro g
  rw[g,zero_pow (by decide),zero_mul] at eq
  exact mul_ne_zero (pow_ne_zero _ fn) t eq
 have ei:j2 c p*j4 c d p=(j3 p)^2:=CharTwo.add_eq_zero.mp flat
 have i:j4 c d p≠0:=right_ne_zero_of_mul (by rw[ei];exact pow_ne_zero _ gn)
 have va:=congrArg (mult x) ei
 rw[mult_mul x fn i,mult_pow x gn] at va
 have vb:=congrArg (mult x) eq
 rw[mult_mul x (pow_ne_zero _ fn) t,mult_mul x (pow_ne_zero _ gn) n,mult_pow x fn,mult_pow x gn] at vb
 have vi:=floorJ4 x c d 10 (p:=p) (by omega) i
 have g1:j1 (j2 c p)≠0:=by rw[jg];exact gn
 have vg:=floor1 x _ g1
 rw[jg] at vg
 refine badJet78 x c fn g1 (by omega) ?_ (by rw[jg];omega) (jetComp78 c d p).2.2.2.2.2
 have eα:mult x (C (μ^2)*B^16)=16:=by
  rw[mult_mul x (C_ne_zero.mpr (pow_ne_zero 2 mn)) (pow_ne_zero _ bn),mult_C,mult_pow x bn];omega
 have eβ:mult x (R^2*B^8)=18:=by
  rw[mult_mul x (pow_ne_zero _ rn) (pow_ne_zero _ bn),mult_pow x bn,mult_pow x rn];omega
 have upper:floor78 x (j2 c K) (mult x (j2 c p)+16):=by
  rw[h.k2]
  apply floor78.add
  · exact ((floor78.refl _ _).mul (floor78.refl _ _)).le (by omega)
  · exact ((floor78.refl _ _).mul (floor78.refl _ _)).le (by omega)
 have:=upper n
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem atomJet78 (x:F) (n k:ℕ) (h:k≤n) (m:k<16) (w:(n%16).choose k%2=1):
 hasseDeriv k ((X-C x)^n)=(X-C x)^(n-k):=by
 apply taylor_injective x
 ext i
 change c78 _ _ _=_
 rw[c78_hd,c78,taylor_pow,taylor_X_sub_C,taylor_pow,taylor_X_sub_C,coeff_X_pow,coeff_X_pow]
 by_cases t:n=i+k
 · subst n
   rw[bite _ _ m,w,Nat.cast_one,one_mul];simp
 · simp [t,Ne.symm t,show n-k≠i by omega,show i≠n-k by omega]
theorem wedgeAtom78 (x c d r:F) (n:ℕ) (m:n%16=14):
 (X-C x)^(2*n-6)∣wedge78 c d (C r*(X-C x)^n):=by
 have e2:=atomJet78 x n 2 (by omega) (by decide) (by rw[m];decide)
 have e4:=atomJet78 x n 4 (by omega) (by decide) (by rw[m];decide)
 have e6:=atomJet78 x n 6 (by omega) (by decide) (by rw[m];decide)
 have e8:=atomJet78 x n 8 (by omega) (by decide) (by rw[m];decide)
 let L:F[X]:=X-C x
 unfold wedge78 j2 j4 j3 j1
 simp only [hasseC78,e2,e4,e6,e8]
 have m2:C (c^4)=C (c^2)^2:=by rw[←map_pow,←pow_mul]
 rw[m2,show n-2=n-8+6 by omega,show n-4=n-8+4 by omega,show n-6=n-8+2 by omega,
    show 2*n-6=(n-8)*2+10 by omega,pow_add,pow_add,pow_add,pow_add,pow_mul]
 refine ⟨C r^2*(C ((d+c^3)^2)+C (c^2)^3+L^2*C (c^2)*C ((d+c^3)^2)),?_⟩
 dsimp[L]
 generalize X-C x=q
 ring_nf
 simp [CharTwo.two_eq_zero]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem atomSplit78 (x:F) (n:ℕ) {p:F[X]} (dp:p.derivative=0) (v:mult x p=n)
 (m:n%16=14):∃r:F,∃q:F[X],p=C r*(X-C x)^n+(X-C x)^(n+2)*q:=by
 obtain ⟨g,hg⟩:=divord x (A:=p) n v.ge
 rw[hg,derivative_mul] at dp
 have ev:((X-C x)^n).derivative=0:=by
  rw[show n=n/2*2 by omega,pow_mul,sq]
 rw[ev,zero_mul,zero_add] at dp
 have gd:derivative g=0:=(mul_eq_zero.mp dp).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero _))
 obtain ⟨k,hk⟩:=dvd_iff_isRoot.mpr (show IsRoot (g-C (g.eval x)) x by simp[IsRoot])
 have dt:=congrArg derivative hk
 simp [derivative_mul,gd] at dt
 have kz:IsRoot k x:=by
  have e:=congrArg (eval x) dt
  simpa[eval_add,eval_mul,eval_sub,IsRoot] using e.symm
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr kz
 rw[hq] at hk
 refine ⟨g.eval x,q,?_⟩
 rw[hg,pow_add]
 linear_combination (X-C x)^n*hk
theorem wedge14sharp (x c d:F) {p:F[X]} (dp:p.derivative=0) (v:mult x p%16=14):
 floor78 x (wedge78 c d p) (2*mult x p-6):=by
 let n:ℕ:=(mult x p).toNat
 have en:mult x p=(n:ℤ):=by dsimp[n];have:=uABH x p;omega
 have m:n%16=14:=by omega
 obtain ⟨r,q,eq⟩:=atomSplit78 x n dp en m
 let L:=X-C x
 let a:=C r*L^n
 let b:=L^(n+2)*q
 have ev:n+2=(n+2)/16*16:=by omega
 let R:=L^((n+2)/16)
 have sc:b=R^16*q:=by dsimp[b,R];rw[←pow_mul,←ev]
 have wa:floor78 x (wedge78 c d a) (2*mult x p-6):=by
  intro h;have t:=orddiv x h _ (wedgeAtom78 x c d r n m);omega
 have fa:floor78 x a n:=by
  intro h;exact orddiv x h n (dvd_mul_left _ _)
 have la:floor78 x (j2 c a) ((n:ℤ)-4) ∧ floor78 x (j4 c d a) ((n:ℤ)-8):=by
  by_cases an:a=0
  · simp [an,floor78,j2,j1,j4,j3]
  have:=fa an
  exact ⟨(floor2 x a c).le (by omega),(floor4 x a c d).le (by omega)⟩
 have aux (u:F[X]):floor78 x (R^16*u) ((n:ℤ)+2):=by
  intro h;dsimp[R] at h ⊢;rw[←pow_mul,←ev] at h ⊢
  have t:=orddiv x h (n+2) (dvd_mul_right _ _)
  omega
 have lb:floor78 x (j2 c b) ((n:ℤ)+2) ∧ floor78 x (j3 b) ((n:ℤ)+2) ∧ floor78 x (j4 c d b) ((n:ℤ)+2):=by
  rw[sc]
  have bb:j2 c (R^16*q)=R^16*j2 c q ∧ j3 (R^16*q)=R^16*j3 q ∧ j4 c d (R^16*q)=R^16*j4 c d q:=by
   unfold j2 j4 j3 j1
   rw[factorH16 _ _ 4 (by decide),factorH16 _ _ 2 (by decide),factorH16 _ _ 6 (by decide),factorH16 _ _ 8 (by decide)]
   exact ⟨by ring,rfl,by ring⟩
  rw[bb.1,bb.2.1,bb.2.2];exact ⟨aux _,aux _,aux _⟩
 have eq2:wedge78 c d p=wedge78 c d a+j2 c a*j4 c d b+j2 c b*j4 c d a+j2 c b*j4 c d b+j3 b^2:=by
  obtain ⟨_,m2,m3,m4⟩:=jsum78 c d a b
  rw[show p=a+b from eq,wedge78,wedge78,m2,m3,m4,CharTwo.add_sq]
  ring
 rw[eq2]
 exact (((wa.add ((la.1.mul lb.2.2).le (by omega))).add ((lb.1.mul la.2).le (by omega))).add
   ((lb.1.mul lb.2.2).le (by omega))).add (lb.2.1.sq.le (by omega))
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem last78 {t l v D u T e A s b w z:ℤ}
 (cap:Caps t l v D u T e)
 (upper:4*A+3*T<=2*D+4*(l+u)+4*t)
 (mark:Band t l s v)
 (wb:4*w+2097152<=4*A+t+e)
 (zb:4*z+2097152<=8*A+9*(t+e))
 (bb:2*b+T<=2*t+2*l)
 (der:4*A+1<=2097152+t+e)
 (disj:
 (2*(31837*(D+2*u)+99999*v)≤2*(11582*s+3378*A+11582*b+14233*w)+3378*(6*A-2097152+9*(t+e))) ∨
 (39316*(D+2*u)+99999*v≤7532*e+10001*s+17047*l+17963*A+7532*b+5649*w+4199*z) ∨
 (26219*(D+2*u)+99999*v+11815*e+9721*A≤7630*s+27074*l+19446*b+17973*w+7470*z)):False:=by
 obtain ⟨m,hm,h0,h1,h2,h3,_⟩:=mark
 have l0:=cap.l0
 have c:=cap.syz
 have d:=cap.raw
 rcases disj with h|h|h <;>linarith only [h,hm,h3,l0,c,d,upper,wb,zb,bb,der,h0,h1,h2,cap.t0,cap.v0,cap.D0,cap.u0,cap.T0,cap.short,cap.high]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
variable {d h e n l u a r A B y s v w z m : ℤ}
theorem tariff78 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v) (pc:uADE n a e A B) (pair:(A+B)%2=0):
 ((A+2≤B ∧ a+e=4*A) ∨ (A=B ∧ 4*A≤a+e) ∨ (B+2≤A ∧ a+e=n+4*B)) ∧
 (d+2*u=0 ∨ a≠0 ∨ 4*A=e+3*n+2*h+4*d) ∧
 (d=0 ∨ a≠1 ∨ (u=0 ∧ 4*A=e+3*n+2*h+4*d-5)) ∧
 (v=1 → 1≤s+l):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 refine ⟨?_,?_,?_,?_⟩
 · obtain ⟨t,j⟩:=pc
   clear * - nd t j pair
   omega
 · by_cases ha:a=0
   · by_cases hd:0<d
     · have cr:=co hd
       have oo:=odd hd
       have py:=pole hd (by omega)
       omega
     by_cases hu:u=1
     · have:=out hu (by omega) ha
       omega
     omega
   omega
 · by_cases ha:a=1
   · by_cases hd:0<d
     · have cr:=co hd
       have oo:=ev hd
       have fr:0<u → r=0:=fun hu=>off hu hd
       have py:=pole hd (by omega)
       omega
     omega
   omega
 · intro hv
   rcases tr with h|⟨_,_,_,hn,ha⟩
   · omega
   have:=mk hn
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
