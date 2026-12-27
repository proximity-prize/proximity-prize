import ProximityPrize.SubmissionBinaryLower.Root67

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200

/-- Interpolate with the powers of h and U. Completing each U row to a
    common exponent with e^ℓ translates all degrees by the same amount. -/
theorem Frame.grid72 {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}
 (f:Frame S P D h l p) (hd:h.natDegree=D) (dp:0<D) (m c k n r M:ℕ)
 (cc:max S.e.natDegree p.natDegree≤c)
 (inj:∀ i j a i' j' a':ℕ,i≤m→j≤n→a≤k→i'≤m→j'≤n→a'≤k→
   i*D+j*(S.U.natDegree-P*S.e.natDegree)+a=i'*D+j'*(S.U.natDegree-P*S.e.natDegree)+a'→
   i=i'∧j=j'∧a=a')
 (pos:0<r) (low:r≤P) (high:m*D+n*S.U.natDegree+k<(M+1)*r)
 (count:(m*c+k+1)*r<(m+1)*((n+1)*(k+1))):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;omega
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 have u:Axis S 1 0 c 0 D:=⟨⟨1,one_ne_zero,natDegree_one,e0⟩,⟨h,hn,by simpa using hd,e1⟩⟩
 let t:=S.U.natDegree-P*S.e.natDegree
 have yd:S.U.natDegree=P*S.e.natDegree+t:=by have:=f.top;unfold t;omega
 have v:Axis S 0 P 0 (P*S.e.natDegree) t:=(f.axes rfl yd (le_refl _)).2
 apply grid u v (flat S) m n 0 k r M pos (by rwa [f.len])
 ·rintro ⟨i,j,b,a⟩ ⟨i',j',b',a'⟩ eq
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  obtain ⟨hi,hj,ha⟩:=inj i.val j.val a.val i'.val j'.val a'.val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eq
  have hb:b=b':=by omega
  rw[Fin.ext hi,Fin.ext hj,Fin.ext ha,hb]
 ·simpa only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,←yd] using high
 ·simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.mul_assoc] using count

private theorem gridDigit72 {i j a b t:ℕ} (ha:a<t) (hb:b<t)
 (eq:i*t+a=j*t+b):i=j∧a=b:=by
 have e:i=j:=by
  rcases lt_trichotomy i j with u|u|u
  ·have h:=Nat.mul_le_mul_right t (show i+1≤j by omega)
   rw[Nat.add_mul,one_mul] at h
   omega
  ·exact u
  have h:=Nat.mul_le_mul_right t (show j+1≤ i by omega)
  rw[Nat.add_mul,one_mul] at h
  omega
 rw[e] at eq
 exact ⟨e,Nat.add_left_cancel eq⟩

/-- Consecutive rows whose total width is at most the high degree. -/
theorem Frame.plainGrid72 {F:Type} [Field F] {S:Source F} {h l p:F[X]}
 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (m c k n r M:ℕ)
 (cc:max S.e.natDegree p.natDegree≤c) (gap:S.U.natDegree = 256*S.e.natDegree+(k+1))
 (sz:(n+1)*(k+1)≤8192) (pos:0<r) (low:r≤256)
 (high:m*8192+n*S.U.natDegree+k<(M+1)*r)
 (count:(m*c+k+1)*r<(m+1)*((n+1)*(k+1))):Cut S M:=by
 refine f.grid72 hd (by decide) m c k n r M cc ?_ pos low high count
 intro i j a i' j' a' _ hj ha _ hj' ha' eq
 have short {x y:ℕ} (hx:x≤n) (hy:y≤k):x*(k+1)+y<8192:=by
  have u:=Nat.mul_le_mul_right (k+1) hx
  rw[Nat.add_mul,one_mul] at sz
  omega
 rw[gap,Nat.add_sub_cancel_left,Nat.add_assoc,Nat.add_assoc] at eq
 have d:=gridDigit72 (short hj ha) (short hj' ha') eq
 exact ⟨d.1,gridDigit72 (Nat.lt_succ.mpr ha) (Nat.lt_succ.mpr ha') d.2⟩

/- The odd factor permutes the residues modulo the number of rows. -/
private theorem gridPermute72 {m n k t:ℕ} (w e:ℕ) (sz:(n+1)*(k+1)=8192)
 (pow:n+1=2^e) (gap:t=(2*w+1)*(k+1))
 (i j a i' j' a':ℕ) (_:i≤m) (hj:j≤n) (ha:a≤k) (_:i'≤m) (hj':j'≤n) (ha':a'≤k)
 (eq:i*8192+j*t+a=i'*8192+j'*t+a'):i=i'∧j=j'∧a=a':=by
 have cop:Nat.Coprime (n+1) (2*w+1):=by
  rw[pow]
  exact (Nat.coprime_two_left.mpr (show Odd (2*w+1) from ⟨w,rfl⟩)).pow_left _
 simp only[←sz,gap,←Nat.mul_assoc,←Nat.add_mul] at eq
 obtain ⟨d,da⟩:=gridDigit72 (Nat.lt_succ.mpr ha) (Nat.lt_succ.mpr ha') eq
 have rem:Nat.ModEq (n+1) (i*(n+1)+j*(2*w+1)) (i'*(n+1)+j'*(2*w+1)):=by rw[d]
 rw[Nat.mul_modulus_add_modEq_iff,Nat.modEq_mul_modulus_add_iff] at rem
 have dj:=(Nat.ModEq.cancel_right_of_coprime cop rem).eq_of_lt_of_lt
   (Nat.lt_succ.mpr hj) (Nat.lt_succ.mpr hj')
 rw[dj] at d
 exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_right_cancel d),dj,da⟩

/-- Split the residual degree according to its exact power of two. -/
theorem Frame.evenGrid72 {F:Type} [Field F] {S:Source F} {h l p:F[X]}
 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (lo:9472≤S.U.natDegree) (hi:S.U.natDegree≤13568) (mul:256∣S.U.natDegree)
 (v:S.U.natDegree < 256*S.e.natDegree+8192)
 (ne:S.U.natDegree≠256*S.e.natDegree+4096):Cut S ((S.U.natDegree-2500)/2):=by
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree≤53:=by omega
 let t:=S.U.natDegree-256*S.e.natDegree
 have a:0<t ∧ t<8192 ∧ t≠4096 ∧ 256∣t:=by unfold t;omega
 by_cases b:t%512=256
 ·refine f.grid72 hd (by decide) 11 53 255 31 117 _ cc ?_ (by decide) (by decide)
    (by omega) (by decide)
  exact gridPermute72 (m:=11) (n:=31) (k:=255) (t:=t) (t/512) 5
    (by decide) (by decide) (by omega)
 by_cases c:t%1024=512
 ·refine f.grid72 hd (by decide) 10 53 511 15 86 _ cc ?_ (by decide) (by decide)
    (by omega) (by decide)
  exact gridPermute72 (m:=10) (n:=15) (k:=511) (t:=t) (t/1024) 4
    (by decide) (by decide) (by omega)
 by_cases d:t%2048=1024
 ·refine f.grid72 hd (by decide) 11 53 1023 7 61 _ cc ?_ (by decide) (by decide)
    (by omega) (by decide)
  exact gridPermute72 (m:=11) (n:=7) (k:=1023) (t:=t) (t/2048) 3
    (by decide) (by decide) (by omega)
 refine f.grid72 hd (by decide) 7 53 2047 3 27 _ cc ?_ (by decide) (by decide)
   (by omega) (by decide)
 exact gridPermute72 (m:=7) (n:=3) (k:=2047) (t:=t) (t/4096) 2
   (by decide) (by decide) (by clear * - a b c d;omega)
end ProximityPrize.SubmissionBinaryLower.B6444Jet
