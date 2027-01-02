import ProximityPrize.SubmissionBinaryLower.P64GSGeneric
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace dhg
open Polynomial BCHKSSubstitutionVanish Fa uiw cyN u3e
lemma m1j(φ:ℕ):2 * ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1):=by
 induction φ with
 | zero=>simp
 | succ φ ih=>
  rw[Finset.sum_range_succ,Finset.sum_congr rfl (g:=fun t=>(φ-t)+1)
   (fun t a=>by rw[Finset.mem_range] at a;omega),Finset.sum_add_distrib,
   Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
  nlinarith [ih]
lemma mJt(φ:ℕ): ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1)/2:=by
 rw[<- m1j,Nat.mul_div_cancel_left _ (by norm_num)]
lemma lkz(p:cQ4):
  Fintype.card (bGi p)<=p.DZ * ∑ i:Fin p.n,p.m i*(p.m i+1)/2:=by
 rw[lky,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 rw[<- mJt,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _=> ?_
 rw[mul_comm p.DZ]
 exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
def fQa(φ:Fin 2097152->ℕ)(W q:ℕ)(hφ: ∀ i,φ i<=q+W/1048575)
  (hq:1<=q):cQ4 where
 n:=2097152
 k:=1048575
 m:=φ
 DX:=W+1
 DY:=W/1048575+1
 DZ:=q+W/1048575
 hmDZ:=hφ
 hDYDZ:=by omega
 hDZpos:=by omega
lemma lkI(φ:Fin 2097152->ℕ)(W q:ℕ)(a: ∀ i,φ i<=q+W/1048575)
  (d:1<=q):q*unz.aPH W<=Fintype.card (VarIndex (fQa φ W q a d)):=by
 rw[lkH]
 change q*unz.aPH W <= ∑ j∈Finset.range (W/1048575+1),
  (W+1-1048575*j)*(q+W/1048575-j)
 unfold unz.aPH
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun j b=> ?_
 rw[Finset.mem_range] at b
 have c:j*1048575<=W:=(Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
 rw[show W-1048575*j+1=W+1-1048575*j by omega,mul_comm]
 exact Nat.mul_le_mul_left _ (by omega)
lemma mKf(x y:ℕ):(x:ℤ)-1-y<=((x-1-y:ℕ):ℤ):=by omega
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
end dhg
namespace flP
lemma iCh(W:ℕ):
  2*(unz.aPH W:ℤ)=
   ((W/1048575:ℕ)+1:ℤ)*(2*W+2-1048575*(W/1048575:ℕ)):=by
 let J:=W/1048575
 have e:1048575*J<=W:=by simpa [J,Nat.mul_comm] using Nat.div_mul_le_self W 1048575
 have f: ∀ j∈Finset.range (J+1),((W-1048575*j+1:ℕ):ℤ)=
   (W:ℤ)+1-1048575*j:=by
  intro j a
  have b:1048575*j<=W:=
   (Nat.mul_le_mul_left _ (by have:=Finset.mem_range.mp a;omega)).trans e
  rw[Nat.cast_add,Nat.cast_sub b]
  push_cast
  ring
 have d:(unz.aPH W:ℤ)= ∑ j∈Finset.range (J+1),((W:ℤ)+1-1048575*j):=by
  unfold unz.aPH
  rw[Nat.cast_sum]
  exact Finset.sum_congr rfl f
 have c:=flQ.hSx 1 0 ((W:ℤ)+1) 1048575 (J+1)
 simp only[zero_mul,sub_zero,one_mul,Nat.cast_add,Nat.cast_one] at c
 change 2*(unz.aPH W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J)
 rw[d]
 nlinarith only[c]
lemma hBk(W:ℕ):
  (W:ℤ)^2+1048577*W<=2097150*(unz.aPH W:ℤ):=by
 let J:=W/1048575
 let r:=W % 1048575
 have b:(W:ℤ)=1048575*J+r:=by
  exact_mod_cast (Nat.div_add_mod W 1048575).symm
 have d:(r:ℤ)<1048575:=by exact_mod_cast Nat.mod_lt W (by norm_num:0<1048575)
 have c:(0:ℤ)<=(1048575-r)*(r+2):=mul_nonneg (by omega) (by positivity)
 have a:=iCh W
 change 2*(unz.aPH W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J) at a
 rw[b] at a ⊢
 nlinarith only[a,c]
lemma iMg(μ:ℕ):
  (((4*μ-1)*(4*μ-1+1)/2:ℕ):ℤ)=8*(μ:ℤ)^2-2*μ:=by
 by_cases b:μ=0
 ·simp[b]
 have a:1<=4*μ:=by omega
 have c:(4*μ-1)*(4*μ-1+1)/2=2*μ*(4*μ-1):=by
  rw[Nat.sub_add_cancel a]
  calc
   _=(2*μ*(4*μ-1))*2/2:=by congr 1;ring
   _=_:=Nat.mul_div_cancel _ (by norm_num)
 rw[c]
 push_cast
 rw[Nat.cast_sub a]
 push_cast
 ring
