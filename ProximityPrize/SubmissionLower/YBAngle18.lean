import ProximityPrize.SubmissionLower.AngularView18
import ProximityPrize.SubmissionLower.QuickTier18
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000
set_option linter.all false
noncomputable section
namespace Aster71.Banner.Slope18
def upperPair18(w v t r:ℕ):ℕ×ℕ:=
 if r=0 then
  let n:=t*(t+1)
  (n*(2*t*w+9*t+6*v*w+14*v), n*(5*t*t+14*t*v+2*w+4))
 else
  ((t+1)*(2*t*t*w+6*t*v*w+t*w+6*v*w+6*v),(t+1)*(5*t*t*t+14*t*t*v+t*t+7*t*v))
def lowerPair18(v m n:ℕ):ℕ×ℕ:=
 if n=1 then
  (m*(2*m*m*m+4*m*m*v+m+1),m*(4*m*m+3*m*v+v))
 else
  (m*(m+1)*(2*m*m+4*m*v),m*(m+1)*(2*m+v))
def signed18(p:ℕ×ℕ):ℤ:=(p.1:ℤ)-p.2
theorem up_eq18 (a w h:ℕ) (hw:w≤2*a+2):
 batch 1 a w 0 2 1 2 h = 12*signed18 (upperPair18 w (2*a+2-w) (h/2) (h%2)):=by
 change chunk 1 a w 0 1 2 1 ((h+2-1-0)/2:ℕ)+chunk 1 a w 1 1 2 1 ((h+2-1-1)/2:ℕ)=_
 rw[show (h+2-1-1)/2=h/2 by omega]
 by_cases he:h%2=0
 · rw[show (h+2-1-0)/2=h/2 by omega]
   simp only[upperPair18,if_pos he,signed18,chunk,polynomialSum]
   push_cast [Nat.cast_sub hw]
   ring
 · rw[show (h+2-1-0)/2=h/2+1 by omega]
   simp only[upperPair18,if_neg he,signed18,chunk,polynomialSum]
   push_cast [Nat.cast_sub hw]
   ring
theorem low_eq18 (a w h:ℕ)(hw:w≤2*a+2):
 lower 2 a w h = -(12*signed18 (lowerPair18 (2*a+2-w) (h-(w/2+1)) (2*(w/2+1)-w))):=by
 let s:=w/2+1
 change chunk 1 a w (s+0:ℕ) ((2*0+(2*s+1-1-w))/1:ℕ) 1 2 ((h-s+1-1-0)/1:ℕ)=
   -(12*signed18 (lowerPair18 (2*a+2-w) (h-s) (2*s-w)))
 rw[show (2*0+(2*s+1-1-w))/1=2*s-w by omega,show (h-s+1-1-0)/1=h-s by omega,Nat.add_zero s]
 have m : 2*s-w=1∨2*s-w=2:=by unfold s;omega
 rcases m with hm|hm
 · have E: (w:ℤ)=2*(s:ℤ)-1:=by unfold s at *;omega
   rw[hm]
   simp only[lowerPair18,if_pos rfl,signed18,chunk,polynomialSum]
   push_cast [Nat.cast_sub hw]
   rw[E]
   ring
 · have E: (w:ℤ)=2*(s:ℤ)-2:=by unfold s at *;omega
   rw[hm]
   simp only[lowerPair18,if_neg (by decide:¬(2:ℕ)=1),signed18,chunk,polynomialSum]
   push_cast [Nat.cast_sub hw]
   rw[E]
   ring
def tallyFast18(a w h:ℕ):ℕ:=
 if w≤2*a+2 then
  let r:=min h (2*w/3+1)
  let s:=w/2+1
  let v:=2*a+2-w
  let hi:=upperPair18 w v (r/2) (r%2)
  let lo:=lowerPair18 v (r-s) (2*s-w)
  (hi.1+lo.1-(hi.2+lo.2))/12
 else tally 2 a w h
theorem tallyFast18_eq(a w h:ℕ):tallyFast18 a w h=tally 2 a w h:=by
 unfold tallyFast18
 split
 · next hw=>
   dsimp only
   unfold tally raw
   rw[show 2*2-3=(1:ℕ) by decide,up_eq18 _ _ _ hw,low_eq18 _ _ _ hw]
   unfold signed18
   omega
 · rfl
end Aster71.Banner.Slope18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Banner.Angle18
open Biv Banner Contact 
def dropRush18(a w b u q r k:ℕ):=
 let n:=stop q r k
 Slope18.tallyFast18 a w (n+1) - Slope18.tallyFast18 (a-b) (w-u) (n+1-q)
theorem dropRush18_eq : dropRush18=drop:=by
 funext a w b u q r k
 simp only[dropRush18,drop,Slope18.tallyFast18_eq,«prefix»] <;> try rfl
end Aster71.Banner.Angle18
namespace Aster71.Banner.Angle18
open Biv Banner Contact 
def leftRush18(a w b u q r l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-dropRush18 a w b u q r k)
theorem leftRush18_eq : leftRush18=left:=by
 funext a w b u q r l k
 simp only[leftRush18,left,dropRush18_eq] <;> try rfl
end Aster71.Banner.Angle18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Swell.Angular18
open Biv Banner Contact 
def cutRush18(a w b u q r k:ℕ):=
 let n:=stop w u q r k
 if q<n then prefixForLane18 a w n-prefixForLane18 (a-b) (w-u) (n-q) else 0
theorem cutRush18_eq : cutRush18=cut:=by
 funext a w b u q r k
 simp only[cutRush18,cut,prefixForLane18_eq] <;> try rfl
end Aster71.Swell.Angular18
namespace Aster71.Swell.Angular18
open Biv Banner Contact 
def dueRush18(a w b u q r l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-cutRush18 a w b u q r k)
theorem dueRush18_eq : dueRush18=due:=by
 funext a w b u q r l k
 simp only[dueRush18,due,cutRush18_eq] <;> try rfl
end Aster71.Swell.Angular18
namespace Aster71.Swell.Angular18
open Biv Banner Contact 
def limitRush18(d q c a w b u l k:ℕ):=
 let x:=many d u w k
 min (worst 6 (fun j=>dueRush18 a w b u j x l k) (q-6))
   (worst 4 (fun j=>Angle18.leftRush18 a w b u j x l k) (c-4))
theorem limitRush18_eq : limitRush18=limit:=by
 funext d q c a w b u l k
 simp only[limitRush18,limit,dueRush18_eq,Angle18.leftRush18_eq] <;> try rfl
end Aster71.Swell.Angular18
namespace Aster71.Swell.Angular18
open Biv Banner Contact 
def testRush18(o:Tiers)(row:Lane18)(d c b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (limitRush18 d row.q c a w b u l) (Direct18.initial a w b u l) l (last d row.q u w)
theorem testRush18_eq : testRush18=test:=by
 funext o row d c b u a w l e p
 simp only[testRush18,test,limitRush18_eq] <;> try rfl
end Aster71.Swell.Angular18
namespace Aster71.Swell.Angular18
open Biv Banner Contact 
def passesRush18(d c b u p i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.shortBill18 b u z.a z.w z.l z.tier.cap i &&
  testRush18 z.tier row d c b u z.a z.w z.l z.block.scale p
theorem passesRush18_eq : passesRush18=passes:=by
 funext d c b u p i row z
 simp only[passesRush18,passes,shortBill18_eq,testRush18_eq] <;> try rfl
end Aster71.Swell.Angular18
namespace Aster71.Swell.Angular18
def readyRush18(d c b u p j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>passesRush18 d c b u p i row z && readyRush18 d c b u p j row (z.block.top+1) zs
theorem readyRush18_eq : readyRush18=ready:=by
 funext d c b u p j row i zs
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=> rw[readyRush18,ready,ih,passesRush18_eq]
end Aster71.Swell.Angular18
end
