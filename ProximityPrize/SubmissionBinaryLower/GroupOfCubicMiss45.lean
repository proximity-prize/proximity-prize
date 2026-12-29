import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
set_option Elab.async false
set_option linter.all false
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uBQ1
open Polynomial ubi ubw ucn
open scoped BigOperators
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {F:Type*} [Field F] [CharP F 2]
private lemma uARd (a b:Polynomial F):(a+b)^2=a^2+b^2:=by
 linear_combination (a*b)*(CharTwo.two_eq_zero:(2:Polynomial F)=0)
private lemma add_sq_bi (a b:BiPoly F):(a+b)^2=a^2+b^2:=by
 linear_combination (a*b)*(CharTwo.two_eq_zero:(2:BiPoly F)=0)
private lemma uAlt (c:F) (n:ℕ) :
  ((C c+X:Polynomial F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
 have hsq:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
  rw[uARd,<- map_pow]
 rw[hsq,add_comm,add_pow]
 apply Finset.sum_congr rfl; intro l _
 rw[<- pow_mul,<- map_pow,mul_assoc,
  show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F) =
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
private lemma uAlu (c:F) (n:ℕ) :
  ((C (C c)+X:BiPoly F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
 have hsq:(C (C c)+X:BiPoly F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
  rw[add_sq_bi,<- map_pow,<- map_pow]
 rw[hsq,add_comm,add_pow]
 apply Finset.sum_congr rfl; intro l _
 rw[<- pow_mul,<- map_pow,<- map_pow,mul_assoc,
  show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:BiPoly F) =
   C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
private lemma uxI (x0 y0 c:F) (a1 b1:ℕ) (i j:ℕ) :
  ((shiftBi x0 y0 (C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2) *
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else 0:=by
 rw[ukZ,ukZ,shiftBi_C,uoE,shiftBi_C,uoE,uoE,shiftBi_X]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,uAlt,uAlu]
 rw[show C (C c) *
   C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
   (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
   ∑ m∈Finset.range (b1+1),
    C (∑ l∈Finset.range (a1+1),
     C (c*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
      ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
  rw[Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
  rw[<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1; congr 1; apply Finset.sum_congr rfl; intro l _
  simp only[map_mul]; ring]
 rw[udi,udi]; simp_rw[coeff_C_mul_X_pow]
 split_ifs with hij
 .rcases hij with ⟨hi,hj⟩
  by_cases hm:j/2<b1+1
  .rw[Finset.sum_eq_single (j/2)]
   .rw[if_pos (by omega),udi]
    by_cases hl:i/2<a1+1
    .rw[Finset.sum_eq_single (i/2)]
     .rw[coeff_C_mul_X_pow,if_pos (by omega)]
     .intro l _ hne; rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)]; simp only[Nat.cast_zero,mul_zero,zero_mul]
     apply Finset.sum_eq_zero; intro l hl'; have:=Finset.mem_range.mp hl'; rw[coeff_C_mul_X_pow,if_neg (by omega)]
   .intro m _ hne; rw[if_neg (by omega),coeff_zero]
   .intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)]; simp only[Nat.cast_zero,zero_mul,mul_zero]
   apply Finset.sum_eq_zero; intro m hm'; have:=Finset.mem_range.mp hm'; rw[if_neg (by omega),coeff_zero]
 .apply Finset.sum_eq_zero; intro m _
  by_cases hmj:j=2*m
  .rw[if_pos hmj,udi]; apply Finset.sum_eq_zero; intro l _; rw[coeff_C_mul_X_pow,if_neg (by omega)]
  .rw[if_neg hmj,coeff_zero]
private lemma uAW3 (x0 y0 c:F) (a1 b1:ℕ) (i j:ℕ) :
  ((shiftBi x0 y0 (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2) *
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2) *
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else 0:=by
 have hrew:C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1 =
   C X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1):=by ring
 rw[hrew,ukZ,shiftBi_C,X_comp,coeff_C_mul,add_mul,coeff_add,coeff_C_mul]
 rw[uxI x0 y0 c a1 b1 i j]
 cases i with
 | zero =>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,false_and, ↓reduceIte,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ i' =>
   rw[coeff_X_mul,uxI x0 y0 c a1 b1 i' j]
   by_cases hj:j % 2=0
   .by_cases hi:(i'+1) % 2=0
    .have hi':i' % 2=1:=by omega
     simp only[hi,hi',hj,and_self,one_ne_zero,false_and, ↓reduceIte,add_zero]; ring
    .have hi1:(i'+1) % 2=1:=by omega
     have hi':i' % 2=0:=by omega
     have hd:i'/2=(i'+1)/2:=by omega
     simp only[hi,hi1,hi',hj,one_ne_zero,and_true,and_self,false_and, ↓reduceIte,mul_zero,zero_add,hd]
   .simp only[hj,and_false, ↓reduceIte,mul_zero,add_zero]
private lemma uAB2 {ι:Type*} (S:Finset ι) (x0 y0:F) (g:ι -> BiPoly F) :
  shiftBi x0 y0 (∑ e∈S,g e) = ∑ e∈S,shiftBi x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty => unfold shiftBi; simp
 | insert a S ha ih => rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private def binomialWeight (x y:F) (A B a b:ℕ):F :=
 (Nat.choose A a:F)*(x ^ 2) ^ (A-a) *
  ((Nat.choose B b:F)*(y ^ 2) ^ (B-b))
noncomputable def A3 {w W:ℕ} (x y:F) (c:KerDIdx w W 3 -> F) (a b:ℕ):F :=
 ∑ e:KerDIdx w W 3,c e*binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
  (if e.1.1=3/\e.1.2.1=0 then 1
   else if e.1.1=2/\e.1.2.1=1 then x else 0)
noncomputable def C2 {w W:ℕ} (x y:F) (c:KerDIdx w W 3 -> F) (a b:ℕ):F :=
 ∑ e:KerDIdx w W 3,c e*binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
  (if e.1.1=2/\e.1.2.1=1 then 1 else 0)
end
section
set_option maxHeartbeats 1000000
variable {F:Type*} [Field F] [CharP F 2]
