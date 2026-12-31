import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.DoubleMomentPoles
set_option Elab.async false
set_option linter.all false
section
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
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
