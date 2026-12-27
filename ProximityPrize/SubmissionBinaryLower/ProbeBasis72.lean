import ProximityPrize.SubmissionBinaryLower.ProbeMove72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open B6444Field Pole53
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem isolate72 (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:n=3 ∨ n=4)
 (j t:Fin 4): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (atIndex xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,coeff_linear]
 by_contra ne
 obtain ⟨k,hk⟩:=linear_shape η xs _ ne
 rcases lt_or_ge k 5 with h|h
 ·interval_cases k <;> rcases hn with rfl|rfl <;> simp at hk <;> omega
 ·have big:2^5≤(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
  rcases hn with rfl|rfl <;> norm_num at hk big <;> omega
theorem row72 (η:BF64 →+* F) (xs:List BF64) (a b:F) (w:Ix→F) (n:ℕ) (hn:n=3 ∨ n=4)
 (j:Fin 4) (an:a≠0)
 (dv:(Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η xs) Polynomial.X a b i):
 w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega)
 have big (t:Fin 4):t.val<m:=by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (linear η xs) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,←map_pow C,show (linear η xs)^2=linear η (shift 1 xs) from linear_shift η 1 xs,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  simp only [m,isolate72 η _ _ hn]
  split <;> subst_vars <;> ring
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
theorem rank72 (η:BF64 →+* F) (a b:F) (an:a≠0):
 Test 256 (shape (linear η high6) (linear η low6) a b):=by
 intro w dv
 have z:=move72 η a b w dv
 let c:=η (atIndex alpha6 3)
 let d:=η (atIndex alpha6 4)
 let e:=η (atIndex (shift 1 alpha6) 3)
 let f:=η (atIndex (shift 1 alpha6) 4)
 have de:c*f-d*e≠0:=by
  apply sub_ne_zero.mpr
  unfold c d e f
  rw[←map_mul,←map_mul]
  apply η.injective.ne
  decide +kernel
 have sol (j:Fin 4):w (1,j)=0 ∧ w (2,j)=0:=by
  have s:w (1,j)*c+w (2,j)*e=0:=row72 η _ a b w 3 (Or.inl rfl) j an z
  have t:w (1,j)*d+w (2,j)*f=0:=row72 η _ a b w 4 (Or.inr rfl) j an z
  constructor
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (1,j)=0 by linear_combination f*s-e*t)).resolve_left de
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (2,j)=0 by linear_combination c*t-d*s)).resolve_left de
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,←map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
