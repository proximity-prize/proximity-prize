import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.DoubleMomentPoles
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item(c d h e n g:ℕ):=c+d*n+h*g+e*(n-g+1).choose 2
theorem pole_twice(n:ℕ):2*(((n+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
  push_cast;ring
def budgetPoly(a c d h e g x M:ℤ):=
 6*c+3*d*(2*a+1-M)+6*h*g+e*(3*x^2+6*x+2-3*(x+1)*M+M^2)
theorem item_row{g:ℕ}(ha:g+n≤a)(c d h e:ℕ):
  6*((∑i∈range n,item c d h e (a-i) g:ℕ):ℤ) =
   (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
  have he:=pole_twice (a-n-g)
  rw[Nat.cast_sub (by omega:g≤a-n),Nat.cast_sub (by omega:n≤a)] at he
  rw[item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (by omega:n≤a)]
  rw[Nat.cast_succ]
  unfold budgetPoly
  linear_combination (3*(e:ℤ))*he
def stepPoly(d h e x M:ℤ):=6*d-12*h+e*(18*x+18-10*M)
theorem shift_poly(a c d h e g x M i:ℤ):
  budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
  budgetPoly a c d h e g x M+stepPoly d h e x M*i+28*e*i^2:=by
 unfold budgetPoly stepPoly
 ring
def quinticSum(r M A B C n:ℤ):=
 quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
  2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
   5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)
theorem quintic_sum(r M A B C:ℤ)(n:ℕ):
  60*(∑i∈range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
   quinticSum r M A B C n:=by
 induction n with
 | zero=>simp[quinticSum,quadraticSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold quinticSum quadraticSum
  ring
end Aster71.Bevel
end
end
end BevelMoment
section BevelTotals
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def edgeMoment(a w Y₀ c d h e r:ℕ):=
 let M:ℤ:=(Y₀:ℤ)-r
 let G:ℤ:=(w:ℤ)-r
 let x₀:ℤ:=(a:ℤ)-G
 quinticSum r M (budgetPoly a c d h e G x₀ M)
  (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))
def edgeItem(a w Y₀ c d h e j:ℕ):=
 weightRow j * ∑i∈range (Y₀-j),item c d h e (a-i) (w-j)
theorem moment_sum(ha:2*w≤a)(hw:2*Y₀≤w)(hr:r≤1)(c d h e:ℕ):
  360*((∑k∈range ((Y₀+1-r)/2),edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
   edgeMoment a w Y₀ c d h e r:=by
 unfold edgeMoment
 dsimp only
 rw[←quintic_sum,Nat.cast_sum,show(360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
 congr 1
 refine sum_congr rfl fun j hj=> ?_
 rw[mem_range] at hj
 have he:2*j+r<Y₀:=by omega
 have hn:w-(2*j+r)+(Y₀-(2*j+r))≤a:=by omega
 rw[edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
  show(2*j+r)/2=j by omega,show(2*j+r+1)/2=j+r by omega,
  Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega:2*j+r≤w)]
 push_cast
 rw[show(Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
   show(w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
   show(a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
   shift_poly]
 ring
def sumByParity(a w Y₀ c d h e:ℕ):=
 (edgeMoment a w Y₀ c d h e 0+edgeMoment a w Y₀ c d h e 1).toNat/360
theorem sumByParity_eq(ha:2*w≤a)(hw:2*Y₀≤w)(c d h e:ℕ):
  sumByParity a w Y₀ c d h e=sumRows a w Y₀ (item c d h e):=by
 rw[sumByParity,←moment_sum ha hw (by decide:0≤1),←moment_sum ha hw (by decide:1≤1),
  Nat.sub_zero,Nat.add_sub_cancel]
 change _= ∑j∈range Y₀,edgeItem a w Y₀ c d h e j
 rw[twos (edgeItem a w Y₀ c d h e) Y₀]
 simp only[add_zero]
 omega
/-- The weight of a row contributes only its first three binomial moments. -/
def μOne(r M n:ℤ):=quinticSum r M 3 0 0 n
def μTwo(r M n:ℤ):=quinticSum r M (3*(M-1)) (-6) 0 n
def μThree(r M n:ℤ):=quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n
theorem splitTier(r M n A B C:ℤ):
  quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
  A*μOne r M n+B*μTwo r M n+C*μThree r M n:=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 ring
def leadTier(a w Y₀ c d h e:ℤ):=
 2*(c+d*a+h*(w+1-Y₀))+e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier(a w Y₀ d h e:ℤ):=2*h+4*e-d-3*e*(a+Y₀-w)
theorem tier_formula(r Y₀ n a w c d h e:ℤ):
  quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
   (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
   leadTier a w Y₀ c d h e*μOne r (Y₀-r) n +
   midTier a w Y₀ d h e*μTwo r (Y₀-r) n+(7*e)*μThree r (Y₀-r) n:=by
 rw[←splitTier]
 unfold budgetPoly stepPoly leadTier midTier
 congr 1<;>ring
theorem evenTiers(n:ℤ):
  μOne 0 (2*n) n+μOne 1 (2*n-1) n=60*n*(n+1)^2*(n+2) ∧
  μTwo 0 (2*n) n+μTwo 1 (2*n-1) n=12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
  μThree 0 (2*n) n+μThree 1 (2*n-1) n=2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3):=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 refine⟨?_,?_,?_⟩<;>ring
theorem oddTiers(n:ℤ):
  μOne 0 (2*n+1) (n+1)+μOne 1 (2*n) n=30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
  μTwo 0 (2*n+1) (n+1)+μTwo 1 (2*n) n=12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
  μThree 0 (2*n+1) (n+1)+μThree 1 (2*n) n=2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9):=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 refine⟨?_,?_,?_⟩<;>ring
def binomialTotals(y:ℕ):ℕ×ℕ×ℕ:=
 let n:=y/2
 if y%2=0 then
  (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
   2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
 else
  (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
   2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))
theorem binomialTotals_eq(y:ℕ):
  μOne 0 y ((↑((y+1)/2:ℕ)))+μOne 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).1 ∧
  μTwo 0 y ((↑((y+1)/2:ℕ)))+μTwo 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).2.1 ∧
  μThree 0 y ((↑((y+1)/2:ℕ)))+μThree 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).2.2:=by
 unfold binomialTotals
 generalize hn:y/2=n
 by_cases he:y%2=0
 · rw[if_pos he,show(y+1)/2=n by omega,show(y:ℤ)=2*(n:ℤ) by omega]
   obtain⟨h₁,h₂,h₃⟩:=evenTiers n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 1≤n+1 by omega),
     Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
     Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
    push_cast
    simp
 · rw[if_neg he,show(y+1)/2=n+1 by omega,show(y:ℤ)=2*(n:ℤ)+1 by omega,
    Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
   obtain⟨h₁,h₂,h₃⟩:=oddTiers n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
    push_cast
    simp
def fastRows(a w y c d h e:ℕ):=
 if y=0 then 0 else
 let x:=a+y-w
 let(u,v,t):=binomialTotals y
 ((2*(c+d*a+h*(w+1))+e*x*x)*u+(2*h+4*e)*v+7*e*t -
  ((2*h*y+e*x)*u+(d+3*e*x)*v))/360
theorem tier_sum(a w y c d h e:ℕ):
  edgeMoment a w y c d h e 0+edgeMoment a w y c d h e 1 =
  leadTier a w y c d h e * ↑(binomialTotals y).1 +
  midTier a w y d h e * ↑(binomialTotals y).2.1+(7*(e:ℤ))*↑(binomialTotals y).2.2:=by
 obtain⟨h₁,h₂,h₃⟩:=binomialTotals_eq y
 unfold edgeMoment
 dsimp only
 rw[tier_formula,tier_formula,←h₁,←h₂,←h₃]
 rw[Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
 ring
theorem packed_eq{a w:ℕ}(ha:w≤a)(y c d h e:ℕ):
  fastRows a w y c d h e=sumByParity a w y c d h e:=by
 unfold fastRows sumByParity
 rw[tier_sum]
 split
 · subst y
   norm_num[binomialTotals]
 · dsimp only
   have sub (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
   rw[sub]
   congr 2
   unfold leadTier midTier
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
   push_cast
   ring
theorem fastRows_eq(ha:2*w≤a)(hw:2*Y₀≤w)(c d h e:ℕ):
  fastRows a w Y₀ c d h e=sumRows a w Y₀ (item c d h e):=by
 rw[packed_eq (by omega:w≤a),sumByParity_eq ha hw]
end Aster71.Bevel
end
end
end BevelTotals
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def bulk(a w z p m:ℕ):= ∑x∈Hinge.pool a w z p,Hinge.charge w z p m x
theorem wide_pool(hp:w≤2*p+1)(a z:ℕ):Hinge.pool a w z p=Contact.entries a w z:=by
 ext x
 rw[Hinge.inside,entry,ord_eq]
 omega
theorem wide_bulk(hp:w≤2*p+1)(a z m:ℕ):bulk a w z p m=cost a w z m:=by
 rw[bulk,wide_pool hp,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ord_eq] at hw
 unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
 rw[Hinge.saturation (by omega:w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]
theorem wide_entries(hz:w≤z)(a:ℕ):Contact.entries a w z=Contact.entries a w w:=by
 ext x
 rw[entry,entry,ord_eq]
 omega
theorem saved_wide(hz:w≤z)(hw:b+2*c+3*d≤w)(a:ℕ):
  Tickets.saved w z a b c d=Tickets.saved w w a b c d:=by
 apply le_antisymm
 · rw[Tickets.unbounded hw,Tickets.saved]
   apply Nat.add_le_add_left
   exact le_min (le_trans (min_le_left ..) (min_le_left ..))
    (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
     (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
      (le_trans (min_le_right ..) (min_le_left ..))))
      (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
 · unfold Tickets.saved Tickets.gain Tickets.limit
   gcongr
theorem full_bulk(hp:w≤2*p+1)(hz:w≤z)(a m:ℕ):
  bulk a w z p m=cost a w w m:=by
 rw[wide_bulk hp,cost,wide_entries hz,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ord_eq] at hw
 unfold Contact.loss Tickets.fee
 rw[saved_wide hz hw]
theorem crop_balance(hp:w≤2*p+1)(h:Clipped.BalancedC a w z n):
  DoubleCut.BalancedC a w z p n:=by
 refine⟨h.1,?_⟩
 change bulk a w z p n≤_
 rw[wide_bulk hp,Hinge.space,wide_pool hp]
 exact h.2
theorem full_balance(hp:w≤2*p+1)(hz:w≤z)(h:Balanced a w n):
  DoubleCut.BalancedC a w z p n:=by
 refine⟨h.1,?_⟩
 change bulk a w z p n≤_
 rw[full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
 exact h.2
end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelLedger
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Biv Banner
variable{Y₀:ℕ}
theorem edge_area(hp:w≤2*p+1)(hz:w≤z)(a:ℕ):
  Hinge.pool a w z p=Contact.entries a w w:=by
 rw[wide_pool hp,wide_entries hz]
theorem poles_full(ha:w≤a)(hp:w≤2*p+1)(hz:w≤z):
  DoubleCut.poles a w z p=poleBox a w:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=DoubleCut.exact_rank hd' (show a≤a from le_rfl) le_rfl w z p
 have h₁:=Banner.full_rank hd' ha (show a≤a from le_rfl) le_rfl
 have he:DoubleCut.cell ℚ a w z p=box ℚ a w w:=by
  rw[DoubleCut.cell,edge_area hp hz];rfl
 have hr:DoubleCut.poleImg D₀ a a w z p a=Banner.poleImage D₀ a a w a:=by
  rw[DoubleCut.poleImg,DoubleCut.shelf,he];rfl
 rw[hr,DoubleCut.degree,DoubleCut.depth,DoubleCut.count,edge_area hp hz,hd] at h₀
 rw[degBox,derBox,sizeBox,hd] at h₁
 omega
inductive Model(a w z p:ℕ):Prop
 | plain (ha:w≤a) (hp:w≤2*p+1) (hz:w≤z)
 | cropped (hp:w≤2*p+1) (hf:Clipped.Fits a w z)
 | both (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:Clipped.Fits a w z)
def baseCount(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then massFast a w else Clipped.massC a w z
 else DoubleCut.fastCount a w z p
theorem baseCount_eq(h:Model a w z p):baseCount a w z p=DoubleCut.count a w z p:=by
 unfold baseCount
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.count,edge_area hp hz,←mass_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.massC,←DoubleCut.core_count,
   DoubleCut.count,DoubleCut.count,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_count,hf.massC]
  rw[if_neg he,DoubleCut.fastCount_eq hp hk hw hf]
def baseDegree(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then degFast a w else Clipped.fullC a w z
 else DoubleCut.fastDegree a w z p
theorem baseDegree_eq(h:Model a w z p):baseDegree a w z p=DoubleCut.degree a w z p:=by
 unfold baseDegree
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.degree,edge_area hp hz,←deg_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.fullC,←DoubleCut.core_degree,
   DoubleCut.degree,DoubleCut.degree,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_degree,hf.fullC]
  rw[if_neg he,DoubleCut.fastDegree_eq hp hk hw hf]
def baseDepth(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then derFast a w else Clipped.partC a w z
 else DoubleCut.fastDepth a w z p
theorem baseDepth_eq(h:Model a w z p):baseDepth a w z p=DoubleCut.depth a w z p:=by
 unfold baseDepth
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.depth,edge_area hp hz,←der_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.partC,←DoubleCut.core_depth,
   DoubleCut.depth,DoubleCut.depth,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_depth,hf.partC]
  rw[if_neg he,DoubleCut.fastDepth_eq hp hk hw hf]
def basePoles(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then poleFast a w else Clipped.extraC a w z
 else DoubleCut.fastPoles a w z p
theorem basePoles_eq(h:Model a w z p):basePoles a w z p=DoubleCut.poles a w z p:=by
 unfold basePoles
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[poles_full ha hp hz,pole_fast ha]
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.extraC,←DoubleCut.core_poles hf,
   DoubleCut.poles,DoubleCut.poles,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_poles hf,hf.extraC]
  rw[if_neg he,DoubleCut.fastPoles_eq hp hk hw hf]
end Aster71.Bevel
end
end
end BevelLedger
section BevelActual
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
theorem tiles_eq(a w z p L:ℕ):
  tiles a w z p L=tiles a w z p (a+w-(a+w-L)):=by
 ext x
 rw[tile,tile,ord_eq]
 omega
theorem first_eq(x:Shape):x.degree-(x 1+x 2+x 3)=x 0:=by
 rw[deg_eq]
 omega
def valueCount(a w z p L:ℕ):=
 baseCount a w z p-fastRows a w (a+w-L) 1 0 0 0
theorem valueCount_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueCount a w z p L=count a w z p L:=by
 have he:=loss_eq hf (item 1 0 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueCount,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 1 0 0 0)
 omega
def valueDegree(a w z p L:ℕ):=
 baseDegree a w z p-fastRows a w (a+w-L) 0 1 0 0
theorem valueDegree_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueDegree a w z p L=degree a w z p L:=by
 have he:=loss_eq hf (item 0 1 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueDegree,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 1 0 0)
 omega
def valueDepth(a w z p L:ℕ):=
 baseDepth a w z p-fastRows a w (a+w-L) 0 0 1 0
theorem valueDepth_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueDepth a w z p L=depth a w z p L:=by
 have he:=loss_eq hf (item 0 0 1 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueDepth,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 0 1 0)
 omega
def valuePoles(a w z p L:ℕ):=
 basePoles a w z p-fastRows a w (a+w-L) 0 0 0 1
theorem valuePoles_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valuePoles a w z p L=poles a w z p L:=by
 have he:=loss_eq hf (item 0 0 0 1)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valuePoles,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 0 0 1)
 omega
end Aster71.Bevel
end
end
end BevelActual
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71
noncomputable section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem trunc_columns(hd:0<d)(a w n:ℕ):
  Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n:=by
 unfold Contact.columns
 symm
 refine sum_subset ?_ ?_
 · intro x hx
   obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
   exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
 intro x hx he
 obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
 apply Nat.sub_eq_zero_of_le
 by_contra! h
 apply he
 exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
  rw[mul_comm];exact h.le)),h₂⟩
def columnsFast(a w d n:ℕ):=
 let k:=min a (n/d)
 n*massFast k w-d*degFast k w
theorem columns_fast(hd:0<d)(ha:w≤a)(hw:d*w≤n):
  Contact.columns a w w d n=columnsFast a w d n:=by
 have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw[mul_comm];exact hw)
 rw[trunc_columns hd,linear_fast (le_min ha hh)
  (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
   (Nat.mul_div_le n d))]
 rfl
theorem sources:Contact.TwoSurpluses:=by
 constructor
 · rewrite [primary_cost,linear_fast Dp Dp]
   decide+kernel
 rewrite [cost_fast (by decide:63000≤148213) 110060,
  linear_fast (a:=148213) (w:=20813) Dp Dp,
  linear_fast (a:=146311) (w:=18851) Dp Dp,
  linear_fast (a:=144293) (w:=16757) Dp Dp,
  linear_fast (a:=142131) (w:=14495) Dp Dp,
  linear_fast (a:=139780) (w:=12003) Dp Dp,
  linear_fast (a:=137166) (w:=9164) Dp Dp,
  linear_fast (a:=134148) (w:=5673) Dp Dp,
  linear_fast (a:=146311) (w:=20813) Dp Dp,
  linear_fast (a:=144293) (w:=18851) Dp Dp,
  linear_fast (a:=142131) (w:=16757) Dp Dp,
  linear_fast (a:=139780) (w:=14495) Dp Dp,
  linear_fast (a:=137166) (w:=12003) Dp Dp,
  linear_fast (a:=134148) (w:=9164) Dp Dp,
  linear_fast (a:=130356) (w:=5673) Dp Dp,
  linear_fast (a:=148213) (w:=63000) Dp Dp]
 decide+kernel
end Scalar7109.Biv
end
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
structure Plain(a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
 third_full:w≤z
 pair_full:w≤p
 bound:3*m+5*Y₀≤3*a+w
/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain{A B C D T P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T=min A s)
  (hw:0< m→3*(m+s)+8*J≤4*W)
  (hp:W≤P)(hz:W≤Z₀):
  m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
 rcases Nat.eq_zero_or_pos m with he|he
 · simp[he]
 let U:=min m (edge T (Z₀-D))
 have h₁:U≤ m:=min_le_left ..
 have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
 have h₃:=hw he
 have h₄:U≤Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)):=by
  have h₀:U+2*J≤W:=by omega
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  repeat' first | apply le_min | rw[Nat.le_div_iff_mul_le Dp]
  all_goals omega
 have h₅:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
  let e:=min (Z₀-D) (P-(C+D))
  have he:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤Tickets.gain A B C s e:=min_le_left ..
  have ht:Tickets.gain A B C s e≤edge T e:=by
   rw[hA]
   rcases le_total A s with h|h
   · rw[min_eq_left h]
     exact min_le_left ..
   rw[min_eq_right h]
   exact(min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine(he.trans ht).trans ?_
  exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
 unfold U at h₄
 omega
theorem wide_split(hn:h+3*q≤3*n)(e:ℕ):
  (∑s∈range n,(h-level e s)) =
   (∑s∈range n,spent e q h s)+rowGain e h q:=by
 have ha:=row_split (show h≤n+h by omega) (show q≤n+h by omega) e
 rw[sum_range_add,sum_range_add] at ha
 have hl:(∑s∈range h,(h-level e (n+s)))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold level;omega
 have hr:(∑s∈range h,spent e q h (n+s))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold spent level
  split<;>omega
 rwa[hl,hr,add_zero,add_zero] at ha
theorem on_row(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1)
  (ht:t≤a-w-i+s+j)
  (ht':min (a-w-i+s+j-t) s=q):
  Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
   height a w i j m-(s+edge q (z-d)):=by
 have ha:=h.tall
 have hw:=h.narrow
 have h₀:=h.bound
 have h₁:=h.pair_full
 have h₂:=h.third_full
 have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by omega
 have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by omega
 rw[Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
 rw[edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
  (by omega) h₁ h₂]
 unfold height
 omega
theorem release_eq(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  Hinge.charge w z p m (point a w i j d s)=height a w i j m-ridge (z-d) s:=by
 have hh:=on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
 simp only[Nat.sub_zero] at hh
 exact hh
theorem take_eq(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  paid a w z p Y₀ m (point a w i j d s) =
   if Y₀-i-j≤ s then height a w i j m-((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0:=by
 have ha:=h.tall
 have hw:=h.narrow
 simp only[paid,kept_iff h.toFit hi hj hd hs]
 split
 next hv=>
  have hdg:=(info h.toFit hi hj hd hs).1
  let r:=offset (a+w-Y₀) (a-i)
  have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;omega
  rw[charge,hdg]
  have hh:=on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
   (by omega)
  unfold ridge
  rw[←add_assoc,Nat.add_sub_of_le hv]
  exact hh
 rfl
theorem point_sum(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1):
  (∑s∈range (w+d-2*j+1),Hinge.charge w z p m (point a w i j d s)) =
   (∑s∈range (w+d-2*j+1),paid a w z p Y₀ m (point a w i j d s)) +
    rowGain (z-d) (height a w i j m) (Y₀-i-j):=by
 have hh:=h.bound
 have hw:=h.narrow
 have he:=wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
  (by unfold height;omega) (z-d)
 refine(sum_congr rfl fun s hs=>release_eq h hi hj hd (mem_range.mp hs)).trans
  (he.trans (congrArg (fun n=>n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
 exact sum_congr rfl fun s hs=>(take_eq h hi hj hd (mem_range.mp hs)).symm
theorem displayed(h:Plain a w z p Y₀ m):
  (∑x∈(board w Y₀).image (display a w),Hinge.charge w z p m x) =
   (∑x∈(board w Y₀).image (display a w),paid a w z p Y₀ m x) +
   savings a w z Y₀ m:=by
 rw[sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
 unfold board savings
 simp only[sum_sigma,display]
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 rw[←sum_add_distrib]
 exact sum_congr rfl fun d hd=>point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum(h:Plain a w z p Y₀ m):
  (∑x∈Hinge.pool a w z p,Hinge.charge w z p m x) =
   bill a w z p (a+w-Y₀) m+savings a w z Y₀ m:=by
 have hs:tiles a w z p (a+w-Y₀)⊆Hinge.pool a w z p:=by
  rw[tiles];exact filter_subset _ _
 have hp: ∑x∈Hinge.pool a w z p,paid a w z p Y₀ m x=bill a w z p (a+w-Y₀) m:=by
  rw[←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx=>by rw[paid,if_neg hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,if_pos hx]
 have hv:=board_inside h.toFit
 rw[←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
 exact congrArg (fun n=>n+_) (sum_congr rfl fun x hx=>off_board h.toFit
  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end Aster71.Bevel.Flat
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Aster71
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
open Aster71.Biv
variable{Y₁ δ:ℕ}
theorem Plain.lower(h:Plain a w z p Y₀ m)(hh:n≤ m):Plain a w z p Y₀ n:=by
 have:=h.bound
 exact⟨h.toFit,h.third_full,h.pair_full,by omega⟩
theorem Plain.exact(h:Plain a w z p Y₀ m):
  bulk a w z p m=bill a w z p (a+w-Y₀) m+fastLine a w Y₀ m:=by
 have hz:surplus a w z Y₀ m=0:=by
  refine sum_eq_zero ?_
  rintro ⟨i,j,d,r⟩ hv
  have ht:=h.third_full
  have hr:=h.bound
  have hw:=h.narrow
  obtain⟨hi,hj,hd,hh⟩:=mem_pocket.mp hv
  have hl:corner a w z m ⟨i,j,d,r⟩=0:=by
   change height a w i j m-r-4*(z-d)=0
   unfold height;omega
  rw[hl];rfl
 unfold bulk
 rw[Flat.charge_sum h,split_gain,hz,add_zero,fastLine_eq]
def easy(a w y m:ℕ):=2*w≤a∧2*y≤w∧3*m+5*y≤3*a+w
instance:Decidable (easy a w Y₀ m):=by unfold easy;infer_instance
theorem plain_of(h:easy a w Y₀ m):Plain a w w w Y₀ m:=by
 obtain⟨ha,hy,hm⟩:=h
 exact⟨⟨ha,hy,by omega,by omega⟩,le_rfl,le_rfl,hm⟩
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def hotTest(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (w≤a∧costFast a w n≤n*massFast a w-degFast a w)
theorem hotTest_sound(h:hotTest a w m=true):
  ∃n,m≤n∧DoubleCut.BalancedC a w w w n:=by
 simp only[hotTest,decide_eq_true_eq] at h
 refine⟨max m (a+2*w),le_max_left ..,full_balance (by omega) le_rfl (z:=w) ?_⟩
 refine⟨le_max_right ..,?_⟩
 rw[cost_fast h.1,linear_fast h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
 exact h.2
def bulkTest(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧costFast a w m≤δ+costFast (a-b) (w-u) (m-j))
theorem bulkTest_sound(h:bulkTest b u a w m j δ=true):
  bulk a w w w m≤δ+bulk (a-b) (w-u) (w-u) (w-u) (m-j):=by
 simp only[bulkTest,decide_eq_true_eq] at h
 rw[full_bulk (by omega) le_rfl,full_bulk (by omega) le_rfl,cost_fast h.1,cost_fast h.2.1]
 exact h.2.2
def step(b u a w Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w m j (income-out)
theorem step_sound(h:Plain a w w w Y₀ m)
  (h':Plain (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
  (he:step b u a w Y₀ Y₁ m j δ=true):
  bill a w w w (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[step,Bool.and_eq_true,decide_eq_true_eq] at he
 have hb:=bulkTest_sound he.2
 rw[h.exact,h'.exact] at hb
 omega
/-- The global slope cutoff can be tightened beyond the range of the
closed local formula. At each contact order use the smallest enlarged frame
allowed by the two local estimates. The quotient map for that order uses
the same enlargement in its space of multiples. -/
def localTrim(b u a w y t:ℕ):=min y ((3*(a-b)+(w-u)-3*t)/5)
def localCap(b u a w y t:ℕ):=a+w-localTrim b u a w y t
def testOrder(b u a w y l t j δ:ℕ):=
 let z:=localTrim b u a w y t
 let v:=z+l-(b+u)
 decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
  step b u a w z v t j δ
def meter(b u a w y l m e δ:ℕ):=
 decide (b≤a∧u≤w∧l≤a+w-y) && hotTest (a-b) (w-u) m &&
 check (fun j=>testOrder b u a w y l (m-e*j) j δ) (b+u+1)
theorem local_fee[CharP k 2130706433](hH:H∈frame k b u u u l)
  (h:meter b u a w Y₀ l m e δ=true)
  (hp:Precision α β H j)(hj:j≤b+u)(d n:ℕ):
  finrank k ((stock k a w w w (a+w-Y₀) d n).map
   (modTestC H α β (a-b) (w-u) (w-u) (w-u)
    (localCap b u a w Y₀ (m-e*j)-l) (m-e*j)))≤δ:=by
 simp only[meter,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩:=h
 obtain⟨t,ht,hB⟩:=hotTest_sound ht
 have he:=checked hs (Nat.lt_succ_of_le hj)
 simp only[testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨hz,hi,hv⟩,hs⟩:=he
 let z:=localTrim b u a w Y₀ (m-e*j)
 have hc:a+w-Y₀≤localCap b u a w Y₀ (m-e*j):=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':stock k a w w w (a+w-Y₀) d n ≤
   frame k a w w w (localCap b u a w Y₀ (m-e*j)):=by
  intro P hP
  obtain⟨h0,h1,h2,h3,h4⟩:=joint_box.mp (stock_le hP)
  exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
 have hx:=modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 have ea:=plain_of hi
 have ev:=plain_of hv
 unfold localCap
 rw[show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
 exact step_sound ea ev hs
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
variable{Y₁ δ:ℕ}
theorem column_identity(ha:d*a≤n)(hb:easy a w (a+w-L) m):
  volume a w w w L d n+d*valueDegree a w w w L =
  n*valueCount a w w w L:=by
 have hf:=(plain_of hb).toFit
 have hm:Model a w w w:= .plain (by have:=hf.tall;omega) (by omega) le_rfl
 rw[valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
  (f:=fun x:Shape=>n-d*x.degree+d*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]
def volumeTest(b u a w y l d n i δ:ℕ):=
 let r:=a+w-y
 decide (d*a≤n∧d*(a-b)≤n-i ∧
  easy a w (a+w-r) 0∧easy (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
  262144*δ+(n-i)*valueCount (a-b) (w-u) (w-u) (w-u) (r-l)+d*valueDegree a w w w r <
  n*valueCount a w w w r+d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l))
def advantage(b u a w y l d n i δ:ℕ):=
 262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i)<volume a w w w (a+w-y) d n
theorem volume_sound(h:volumeTest b u a w Y₀ l d n i δ=true):
  advantage b u a w Y₀ l d n i δ:=by
 simp only[volumeTest,decide_eq_true_eq] at h
 obtain⟨ha,hb,hf,hg,h⟩:=h
 have h₁:=column_identity ha hf
 have h₂:=column_identity hb hg
 unfold advantage
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 [CharP k 2130706433]
theorem separate(hh:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hm:meter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ):
  ∃F∈physical k a w w d n,¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H):=
  joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
 have h₀:volume a w w w (a+w-Y₀) d n≤262144*δ +
   finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n):=by
  let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  have ht:=simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
   (W:=reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
    intro F hF hh
    refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
    exact⟨G,hg⟩)
  rw[stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=>local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
 by_contra! h
 have he:reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n ≤
   multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n:=by
  intro F hF
  obtain⟨hs,hu⟩:=in_reserveC.mp hF
  apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
  by_contra hn
  exact h F (stock_full hs) hn hu
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
 exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))
end
end Aster71.Bevel.Flat
end
open Aster71
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
structure Source(ρ:K →+* k) (fam:Family) (R:Form k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (fieldJet E ρ fam) R
 fits:accepts (grid ρ) (word ρ fam) 71 R
 table:Nonempty (Concrete k fam (fieldJet E ρ fam))
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
theorem regular_section(h:Rich fam jets R H n)(g:Setup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 have hf:toE F∈flat.frame E a w:=by
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hd:=flat.mem_frame.mp hH
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
 refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
  (flat.frame_mul hf hp) ?_ ?_)
 · intro he
   rcases h.full.prime.dvd_or_dvd he with h₁|h₂
   · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
   exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 intro z hz'
 obtain⟨hl,he⟩:=mem_filter.mp hz'
 rw[map_mul,mul_eq_zero,pderiv_map]
 exact or_iff_not_imp_right.mpr fun ht=>
  read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]
theorem remove_tall(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178295≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178295)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178295∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178295→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178295∧accepts pin msg n G from
  this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
 intro q
 induction q with
 | zero=>exact fun _ _ h=>False.elim (Nat.not_lt_zero _ h)
 | succ q ih=>
  intro F hb hq hf m ha hp
  by_cases he:H∣F
  · obtain⟨G,rfl⟩:=he
    have hn:=right_ne_zero_of_mul hf
    have hr:=hH.prime.ne_zero
    rw[full_box,totalDegree_mul_of_isDomain hr hn,Aster71.Raw.index_mul hr hn] at hb
    rw[totalDegree_mul_of_isDomain hr hn] at hq
    rw[altitude_mul hr hn] at ha
    have hd:=hH.degree_pos
    refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
     (m-(H.totalDegree+Raw.index H)) ?_ ?_
    · rw[Nat.sub_mul]
      omega
    intro i
    obtain⟨j,hj⟩:=precision_exists hH.native (pin i) (msg i)
    exact(pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH.native hj.divides) _)).trans
     (hj.cancel.mp (hp i))
  exact⟨F,hb,he,m,ha,hp⟩
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
def Fits(fam:Family)(d:ℕ):=
 ∀z∈fam.labels,(fam.g z).natDegree≤d
theorem chosen(ρ:K →+* k)(fam:Family)(hz:z∈fam.labels):
  ∃s:Finset I,s.card=178295 ∧
   ∀i∈s,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl
theorem tall_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178295≤altitude d H)
  (hd:d≤131071)(ht:Fits fam d):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (96+H.totalDegree) (40+Raw.index H):=by
 obtain⟨G,hb,hn,t,hg,ha⟩:=remove_tall h.toAtom hh g.seed.ne
  ((altitude_mono hd R).trans_lt g.seed.height) g.fits
  (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
 obtain⟨table⟩:=g.table
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩
theorem grid_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom.native hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
structure GridCertificate(d b u n:ℕ):Prop where
 tall:Scalar7109.Tests.Below b u (96+b) (40+u) n
 supply:∀L:ℕ,d*b≤L→ L≤(b+u)*178295 →
  ∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Scalar7109.Tests.Below b u (a+b) (w+u) n
theorem grid_reject(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:GridCertificate d H.totalDegree (Raw.index H) n)
  (hd:d≤131071)(hf:Fits fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178295≤altitude d H
 · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=
  hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
 exact hc.sound.not_ge (grid_cost h g hf hm hg).le
end
end Scalar7109.Contact
end
open Aster71 (Family lifted)
noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:ℕ}
def hot(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (costFast a w n≤n*massFast a w-degFast a w)
def meterTest(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (costFast a w (m-e*j) ≤
   δ+costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem hot_sound(ha:w≤a)(h:hot a w m=true):
  ∃n,m≤n∧Contact.Balanced a w n:=by
 let n:=max m (a+2*w)
 refine⟨n,le_max_left ..,le_max_right ..,?_⟩
 have hd:1*a≤n:=by unfold n;omega
 rw[cost_fast ha,linear_fast ha hd,one_mul]
 exact of_decide_eq_true h
theorem meter_sound(h:meterTest b u a w m e δ=true):
  Contact.Meter b u a w m e δ:=by
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,fun j h=> ?_⟩
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
end Scalar7109.Biv
end
end
