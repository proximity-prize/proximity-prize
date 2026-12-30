import ProximityPrize.SubmissionBinaryLower.P64GSGeneric
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace uADS
open Polynomial BCHKSSubstitutionVanish ucV uiw P64GS u3e
lemma S72 (φ:ℕ):2*∑ t∈Finset.range φ,(φ-t)=φ*(φ+1):=by
 induction φ with
 | zero=>simp
 | succ φ ih=>
   rw[Finset.sum_range_succ,Finset.sum_congr rfl (g:=fun t=>(φ-t)+1)
    (fun t ht=>by rw[Finset.mem_range] at ht;omega),Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
   nlinarith [ih]
lemma S0i (φ:ℕ):∑ t∈Finset.range φ,(φ-t)=φ*(φ+1)/2:=by
 rw[<-S72,Nat.mul_div_cancel_left _ (by norm_num)]
lemma Rk8 (p:GT2):
  Fintype.card (EGt p)<=p.DZ*∑ i:Fin p.n,p.m i*(p.m i+1)/2:=by
 rw[Rk7,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=>?_
 rw[<-S0i,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _=>?_
 rw[mul_comm p.DZ]
 exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
def LID (φ:Fin 2097152->ℕ) (W q:ℕ) (hφ:∀ i,φ i<=q+W/1048575)
  (hq:1<=q):GT2 where
 n:=2097152
 k:=1048575
 m:=φ
 DX:=W+1
 DY:=W/1048575+1
 DZ:=q+W/1048575
 MDx:=hφ
 Lda:=by omega
 O1a:=by omega
lemma RlF (φ:Fin 2097152->ℕ) (W q:ℕ) (hφ:∀ i,φ i<=q+W/1048575)
  (hq:1<=q):q*unz.CHc W<=Fintype.card (VarIndex (LID φ W q hφ hq)):=by
 rw[RlE]
 change q*unz.CHc W<=∑ j∈Finset.range (W/1048575+1),
  (W+1-1048575*j)*(q+W/1048575-j)
 unfold unz.CHc
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun j hj=>?_
 rw[Finset.mem_range] at hj
 have K2:j*1048575<=W:=(Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
 rw[show W-1048575*j+1=W+1-1048575*j by omega,mul_comm]
 exact Nat.mul_le_mul_left _ (by omega)
lemma S1T (x y:ℕ):(x:ℤ)-1-y<=((x-1-y:ℕ):ℤ):=by omega
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
end uADS
namespace uAY5
theorem OgF (W:ℕ):
  2*(unz.CHc W:ℤ)=
   ((W/1048575:ℕ)+1:ℤ)*(2*W+2-1048575*(W/1048575:ℕ)):=by
 let J:=W/1048575
 have hj:1048575*J<=W:=by simpa [J,Nat.mul_comm] using Nat.div_mul_le_self W 1048575
 have ht:∀ j∈Finset.range (J+1),((W-1048575*j+1:ℕ):ℤ)=
   (W:ℤ)+1-1048575*j:=by
  intro j AEr
  have hj':1048575*j<=W:=
   (Nat.mul_le_mul_left _ (by have:=Finset.mem_range.mp AEr;omega)).trans hj
  rw[Nat.cast_add,Nat.cast_sub hj']
  push_cast
  ring
 have he:(unz.CHc W:ℤ)=∑ j∈Finset.range (J+1),((W:ℤ)+1-1048575*j):=by
  unfold unz.CHc
  rw[Nat.cast_sum]
  exact Finset.sum_congr rfl ht
 have hs:=uAY7.M5O 1 0 ((W:ℤ)+1) 1048575 (J+1)
 simp only[zero_mul,sub_zero,one_mul,Nat.cast_add,Nat.cast_one] at hs
 change 2*(unz.CHc W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J)
 rw[he]
 nlinarith only[hs]
theorem Mrc (W:ℕ):
  (W:ℤ)^2+1048577*W<=2097150*(unz.CHc W:ℤ):=by
 let J:=W/1048575
 let r:=W % 1048575
 have he:(W:ℤ)=1048575*J+r:=by
  exact_mod_cast (Nat.div_add_mod W 1048575).symm
 have hr:(r:ℤ)<1048575:=by exact_mod_cast Nat.mod_lt W (by norm_num:0<1048575)
 have hp:(0:ℤ)<=(1048575-r)*(r+2):=mul_nonneg (by omega) (by positivity)
 have hs:=OgF W
 change 2*(unz.CHc W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J) at hs
 rw[he] at hs ⊢
 nlinarith only[hs,hp]
theorem Omu (μ:ℕ):
  (((4*μ-1)*(4*μ-1+1)/2:ℕ):ℤ)=8*(μ:ℤ)^2-2*μ:=by
 by_cases hμ:μ=0
 .simp[hμ]
 have AQ2:1<=4*μ:=by omega
 have he:(4*μ-1)*(4*μ-1+1)/2=2*μ*(4*μ-1):=by
  rw[Nat.sub_add_cancel AQ2]
  calc
   _=(2*μ*(4*μ-1))*2/2:=by congr 1;ring
   _=_:=Nat.mul_div_cancel _ (by norm_num)
 rw[he]
 push_cast
 rw[Nat.cast_sub AQ2]
 push_cast
 ring
