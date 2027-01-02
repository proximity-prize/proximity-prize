import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ahk.Geo.ahm.ahl.aiq
open Finset
abbrev Corners:=Bool→Bool→ℚ
def weight(m i:ℕ)(x:Bool):ℚ:=
 if m≤1 then 1/2 else if x then (i:ℚ)/((m:ℚ)-1) else 1-(i:ℚ)/((m:ℚ)-1)
def interp(m n i j:ℕ)(A:Corners):ℚ:=
 ∑x:Bool, ∑y:Bool,weight m i x*weight n j y*A x y
def one(m n:ℕ)(A:Corners):ℚ:=
 (m:ℚ)*n*(A false false+A false true+A true false+A true true)/4
def pair(m:ℕ)(x y:Bool):ℚ:=
 if m≤1 then (m:ℚ)/4 else
  (m:ℚ)*(if x=y then 2*(m:ℚ)-1 else (m:ℚ)-2)/(6*((m:ℚ)-1))
def two(m n:ℕ)(A B:Corners):ℚ:=
 ∑x:Bool, ∑y:Bool, ∑u:Bool, ∑v:Bool,
  pair m x u*pair n y v*A x y*B u v
theorem aiG{m i:ℕ}(hi:i< m)(x:Bool):0≤weight m i x:=by
 by_cases h:m≤1
 · simp[weight,h]
 have hm:(1:ℚ)< m:=by exact_mod_cast Nat.lt_of_not_ge h
 have hx:(i:ℚ)+1≤ m:=by exact_mod_cast hi
 have hp:=sub_pos.mpr hm
 cases x
 · simp only[weight,if_neg h,Bool.false_eq_true,↓reduceIte]
   exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
 · simp only[weight,if_neg h,↓reduceIte]
   positivity
theorem weight_sum(m i:ℕ): ∑x:Bool,weight m i x=1:=by
 by_cases h:m≤1<;>simp[Fintype.sum_bool,weight,h]<;>ring
theorem bnT{m i:ℕ}(hi:i< m):
  ∑x:Bool,weight m i x*((if x then m-1 else 0:ℕ):ℚ)=i:=by
 by_cases h:m≤1
 · have h₁:m=1:=by omega
   have hi₁:i=0:=by omega
   simp[h₁,hi₁]
 have hm:(1:ℚ)< m:=by exact_mod_cast Nat.lt_of_not_ge h
 simp[Fintype.sum_bool,weight,h,Nat.cast_sub (show 1≤ m by omega),
  ne_of_gt (sub_pos.mpr hm)]
private theorem m₁(m:ℕ):
  ∑i∈range m,(i:ℚ)=(m:ℚ)*(m-1:ℚ)/2:=by
 induction m with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,ih,Nat.cast_succ];ring
private theorem m₂(m:ℕ):
  ∑i∈range m,(i:ℚ)^2=(m:ℚ)*(m-1:ℚ)*(2*(m:ℚ)-1)/6:=by
 induction m with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,ih,Nat.cast_succ];ring
private theorem bnR(n:ℕ)(f:ℕ→ℚ)(d:ℚ):
  ∑i∈range n,f i/d=(∑i∈range n,f i)/d:=by
 simp only[div_eq_mul_inv,sum_mul]
theorem bnU(m:ℕ)(x:Bool): ∑i∈range m,weight m i x=(m:ℚ)/2:=by
 by_cases h:m≤1
 · simp[weight,h];ring
 have hm:(1:ℚ)< m:=by exact_mod_cast Nat.lt_of_not_ge h
 have hp:=sub_pos.mpr hm
 cases x <;>
  simp[weight,h,sum_sub_distrib,bnR,m₁]<;>field_simp<;>ring
theorem bnP(m:ℕ)(x y:Bool):
  ∑i∈range m,weight m i x*weight m i y=pair m x y:=by
 by_cases h:m≤1
 · simp[weight,h,pair];ring
 have hm:(1:ℚ)< m:=by exact_mod_cast Nat.lt_of_not_ge h
 have hp:=sub_pos.mpr hm
 have a: ∑i∈range m,((i:ℚ)/((m:ℚ)-1))*(i/((m:ℚ)-1)) =
   (m:ℚ)*(2*(m:ℚ)-1)/(6*((m:ℚ)-1)):=by
  simp only[←sq,div_pow,bnR,m₂]
  field_simp
 cases x<;>cases y <;>
  simp[weight,h,pair,sub_mul,mul_sub,sum_sub_distrib,a,bnR,m₁] <;>
  field_simp<;>ring
private theorem swap(m:ℕ)(f:ℕ→Bool→ℚ):
  ∑i∈range m, ∑x:Bool,f i x= ∑x:Bool, ∑i∈range m,f i x:=
 Finset.sum_comm
private theorem atom(m n:ℕ)(x y:Bool)(a:ℚ):
  ∑i∈range m, ∑j∈range n,weight m i x*weight n j y*a =
   (m:ℚ)/2*((n:ℚ)/2)*a:=by
 simp only[←sum_mul,←mul_sum,bnU]
theorem one_eq(m n:ℕ)(A:Corners):
  ∑i∈range m, ∑j∈range n,interp m n i j A= one m n A:=by
 simp only[interp,swap,atom]
 simp only[Fintype.sum_bool,one]
 ring
private theorem bnQ(m n:ℕ)(x y u v:Bool)(a b:ℚ):
  ∑i∈range m, ∑j∈range n,
   weight m i x*weight n j y*a*(weight m i u*weight n j v*b) =
    pair m x u*pair n y v*a*b:=by
 have id (i j:ℕ):
   weight m i x*weight n j y*a*(weight m i u*weight n j v*b) =
   weight m i x*weight m i u*(weight n j y*weight n j v)*a*b:=by ring
 simp only[id,←sum_mul,←mul_sum,bnP]
theorem bnS(m n:ℕ)(A B:Corners):
  ∑i∈range m, ∑j∈range n,interp m n i j A*interp m n i j B=two m n A B:=by
 simp only[interp,sum_mul]
 simp only[mul_sum,swap,bnQ,two]
end ahk.Geo.ahm.ahl.aiq
end
