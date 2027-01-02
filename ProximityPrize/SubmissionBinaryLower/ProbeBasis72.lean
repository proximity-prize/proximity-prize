import ProximityPrize.SubmissionBinaryLower.ProbeMove72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Fq uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma lYN(η:BF64 →+* F)(xs:List BF64)(n:ℕ)(b:n=3\/n=4)
 (j t:Fin 4):(linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (Gg xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra c
 obtain⟨k,hk⟩:=usv η xs _ c
 obtain h|h:=lt_or_ge k 5
 ·interval_cases k<;>rcases b with rfl|rfl<;>simp at hk<;>omega
 ·have a:2^5<=(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
  rcases b with rfl|rfl<;>norm_num at hk a<;>omega
lemma buR(η:BF64 →+* F)(xs:List BF64)(a b:F)(w:Ix->F)(n:ℕ)(d:n=3\/n=4)
 (j:Fin 4)(f:a≠0)
 (g:(Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η xs) Polynomial.X a b i):
 w (1,j)*η (Gg xs n)+w (2,j)*η (Gg (shift 1 xs) n)=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp g m (by unfold m;rcases d with rfl|rfl<;>norm_num<;>omega)
 have c (t:Fin 4):t.val<m:=by unfold m;rcases d with rfl|rfl<;>norm_num<;>omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (linear η xs) Polynomial.X a b (i,t))
 have e (t:Fin 4):(W t).coeff m=if t=j then
    a^2*(w (1,j)*η (Gg xs n)+w (2,j)*η (Gg (shift 1 xs) n)) else 0:=by
  have h:m-t.val≠0:=by have:=c t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,<-map_pow C,show (linear η xs)^2=linear η (shift 1 xs) from ujc η 1 xs,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (c t).le,coeff_sub,coeff_C,if_neg h]
  simp only[m,lYN η _ _ d]
  split<;>subst_vars<;>ring
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[e] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ f)
lemma cxK(η:BF64 →+* F)(a b:F)(m:a≠0):
 aoe 256 (shape (linear η FY) (linear η Ih) a b):=by
 intro w o
 have z:=i9U η a b w o
 let c:=η (Gg aZI 3)
 let d:=η (Gg aZI 4)
 let e:=η (Gg (shift 1 aZI) 3)
 let f:=η (Gg (shift 1 aZI) 4)
 have n:c*f-d*e≠0:=by
  apply sub_ne_zero.mpr
  unfold c d e f
  rw[<-map_mul,<-map_mul]
  apply η.injective.ne
  decide+kernel
 have g (j:Fin 4):w (1,j)=0/\w (2,j)=0:=by
  have s:w (1,j)*c+w (2,j)*e=0:=buR η _ a b w 3 (Or.inl rfl) j m z
  have t:w (1,j)*d+w (2,j)*f=0:=buR η _ a b w 4 (Or.inr rfl) j m z
  constructor
  ·apply(mul_eq_zero.mp (show (c*f-d*e)*w (1,j)=0 by linear_combination f*s-e*t)).resolve_left n
  ·apply(mul_eq_zero.mp (show (c*f-d*e)*w (2,j)=0 by linear_combination c*t-d*s)).resolve_left n
 rintro⟨i,j⟩
 fin_cases i
 ·have l:=X_pow_dvd_iff.mp z j.val (by omega)
  have h (t:Fin 4):w (1,t)=0:=(g t).1
  have k (t:Fin 4):w (2,t)=0:=(g t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at l
  simp only[h,k,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,<-map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at l
  simp only[Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at l
  exact(mul_eq_zero.mp l).resolve_right (pow_ne_zero _ m)
 ·exact(g j).1
 ·exact(g j).2
