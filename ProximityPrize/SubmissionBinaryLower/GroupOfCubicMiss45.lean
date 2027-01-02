import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
set_option Elab.async false
set_option linter.all false
local notation (priority:=high) "X" => Polynomial.X
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.leQ
open Polynomial ubi ubw NQ
open scoped BigOperators
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {F:Type*} [Field F] [CharP F 2]
private lemma edw(a b:Polynomial F):(a+b)^2=a^2+b^2:=by
 linear_combination (a*b)*(CharTwo.two_eq_zero:(2:Polynomial F)=0)
private lemma dyw(a b:BiPoly F):(a+b)^2=a^2+b^2:=by
 linear_combination (a*b)*(CharTwo.two_eq_zero:(2:BiPoly F)=0)
private lemma fvQ(c:F)(n:ℕ):
  ((C c+X:Polynomial F)^2)^n=
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c^2)^(n-l))*X^(2*l):=by
 have a:(C c+X:Polynomial F)^2=C (c^2)+X^2:=by
  rw[edw,<- map_pow]
 rw[a,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,mul_assoc,
  show C ((c^2)^(n-l))*(Nat.choose n l:Polynomial F)=
   C ((Nat.choose n l:F)*(c^2)^(n-l)) by simp[mul_comm],mul_comm]
private lemma hDl(c:F)(n:ℕ):
  ((C (C c)+X:BiPoly F)^2)^n=
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c^2)^(n-l)))*X^(2*l):=by
 have a:(C (C c)+X:BiPoly F)^2=C (C (c^2))+X^2:=by
  rw[dyw,<- map_pow,<- map_pow]
 rw[a,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,<- map_pow,mul_assoc,
  show C (C ((c^2)^(n-l)))*(Nat.choose n l:BiPoly F)=
   C (C ((Nat.choose n l:F)*(c^2)^(n-l))) by simp[mul_comm],mul_comm]
private lemma uxI(x0 y0 c:F)(a b:ℕ)(i j:ℕ):
  ((tU x0 y0 (C (C c)*C (X^2)^a*(X^2)^b)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 rw[ukZ,ukZ,aLu,uoE,aLu,uoE,uoE,bcU]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,fvQ,hDl]
 rw[show C (C c) *
   C (∑ l∈Finset.range (a+1),C ((Nat.choose a l:F)*(x0^2)^(a-l))*X^(2*l)) *
   (∑ m∈Finset.range (b+1),C (C ((Nat.choose b m:F)*(y0^2)^(b-m)))*X^(2*m))=
   ∑ m∈Finset.range (b+1),
    C (∑ l∈Finset.range (a+1),
     C (c*(Nat.choose a l:F)*(x0^2)^(a-l) *
      ((Nat.choose b m:F)*(y0^2)^(b-m)))*X^(2*l))*X^(2*m) by
  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
  rw[<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
  simp only[map_mul];ring]
 rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
 split_ifs with f
 ·rcases f with ⟨r,s⟩
  by_cases q:j/2<b+1
  ·rw[Finset.sum_eq_single (j/2)]
   ·rw[if_pos (by omega),udi]
    by_cases p:i/2<a+1
    ·rw[Finset.sum_eq_single (i/2)]
     ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
     ·intro l _ o;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro d;exact absurd (Finset.mem_range.mpr p) d
    ·rw[Nat.choose_eq_zero_of_lt (n:=a) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
     apply Finset.sum_eq_zero;intro l g;have:=Finset.mem_range.mp g;rw[coeff_C_mul_X_pow,if_neg (by omega)]
   ·intro m _ o;rw[if_neg (by omega),coeff_zero]
   ·intro d;exact absurd (Finset.mem_range.mpr q) d
  ·rw[Nat.choose_eq_zero_of_lt (n:=b) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
   apply Finset.sum_eq_zero;intro m h;have:=Finset.mem_range.mp h;rw[if_neg (by omega),coeff_zero]
 ·apply Finset.sum_eq_zero;intro m _
  by_cases e:j=2*m
  ·rw[if_pos e,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
  ·rw[if_neg e,coeff_zero]
private lemma ehc(x0 y0 c:F)(a b:ℕ)(i j:ℕ):
  ((tU x0 y0 (C (C c)*C X*C (X^2)^a*(X^2)^b)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 have e:C (C c)*C X*C (X^2)^a*(X^2)^b=
   C X*(C (C c)*C (X^2)^a*(X^2)^b):=by ring
 rw[e,ukZ,aLu,X_comp,coeff_C_mul,add_mul,coeff_add,coeff_C_mul]
 rw[uxI x0 y0 c a b i j]
 cases i with
 | zero=>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,false_and, ↓reduceIte,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ i' =>
   rw[coeff_X_mul,uxI x0 y0 c a b i' j]
   by_cases g:j % 2=0
   ·by_cases h:(i'+1) % 2=0
    ·have d:i' % 2=1:=by omega
     simp only[h,d,g,and_self,one_ne_zero,false_and, ↓reduceIte,add_zero];ring
    ·have f:(i'+1) % 2=1:=by omega
     have d:i' % 2=0:=by omega
     have k:i'/2=(i'+1)/2:=by omega
     simp only[h,f,d,g,one_ne_zero,and_true,and_self,false_and, ↓reduceIte,mul_zero,zero_add,k]
   ·simp only[g,and_false, ↓reduceIte,mul_zero,add_zero]
private lemma cLy{ι:Type*}(S:Finset ι)(x0 y0:F)(g:ι->BiPoly F):
  tU x0 y0 (∑ e∈S,g e)= ∑ e∈S,tU x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold tU;simp
 | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private def nrf(x y:F)(A B a b:ℕ):F:=
 (Nat.choose A a:F)*(x^2)^(A-a) *
  ((Nat.choose B b:F)*(y^2)^(B-b))
end
section
set_option maxHeartbeats 1000000
variable {F:Type*} [Field F] [CharP F 2]
