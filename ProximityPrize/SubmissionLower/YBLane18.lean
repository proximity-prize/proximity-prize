import ProximityPrize.SubmissionLower.TallWindow18
import ProximityPrize.SubmissionLower.TicketCost18
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option linter.all false
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Swell
open Biv
def n6Rush18(n a b c d e f:ℕ):ℤ:=
 let t:=n*(n-1)
 let u:=t*(n-2)
 let v:=u*(n-3)
 let w:=v*(n-4)
 let x:=w*(n-5)
 Int.ofNat (720*n*a+360*t*b+120*u*(c+a)+30*v*(d+3*b)+6*w*(e+6*c+a)+x*(f+10*d+5*b)) -
 Int.ofNat (360*t*a+120*u*(2*b)+30*v*(3*c+a)+6*w*(4*d+4*b)+x*(5*e+10*c+a))
theorem n6Rush18_eq(n a b c d e f:ℕ):
 n6Rush18 n a b c d e f=newton6 n a b c d e f:=by
 unfold n6Rush18 newton6 newtonSum
 simp only[Int.ofNat_eq_coe]
 by_cases hn:5≤n
 · push_cast [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega),Nat.cast_sub (show 4≤n by omega), Nat.cast_sub hn]
   ring
 · interval_cases n <;> norm_num <;> ring
def block6Rush18(f:ℕ→ℕ)(i j r:ℕ):ℤ:=
 let s:=i+r
 n6Rush18 (many (j-i) 2 r) (f s) (f (s+2)) (f (s+4)) (f (s+6)) (f (s+8)) (f (s+10))
def panel18(f:ℕ→ℕ)(i j:ℕ):ℤ:=block6Rush18 f i j 0+block6Rush18 f i j 1
theorem panel18_eq {f:ℕ→ℕ}{g:ℕ→ℤ}(h:∀i,(f i:ℤ)=g i)(i j:ℕ):
 panel18 f i j=fifthPanel g i j:=by
 simp only[panel18,block6Rush18,n6Rush18_eq,h,fifthPanel,iSum,sample6,zero_add]
end Aster71.Swell
namespace Aster71.Bevel.Tilt
open Finset Aster71.Swell Biv
def slabNat18(m D x q:ℕ):ℕ:=
 let p:=3*m*(m+1)+6*D*D+3*D*x+x*(2*x+1)
 let r:=6*m*D+3*m*x
 let u:=(q+1)*(6*(x+1)*p+6*q*r+(18*x+12)*q*(2*q+1))
 let v:=(q+1)*(6*(x+1)*r+6*q*p+3*(x+1)*(5*x+2)*q+24*(q+1)*q*q)
 u-v
theorem slabNat18_eq(m D x z:ℕ):
 (slabNat18 m D x (min (x/2) z):ℤ)=slab36 m D x (min (x/2) z+1:ℕ):=by
 have h:0≤slab36 m D x (min (x/2) z+1:ℕ):=by
  rw[←plane_sum]
  unfold plane2
  refine mul_nonneg (by decide) (sum_nonneg fun i _=>sum_nonneg fun b _=>?_)
  unfold credit2
  nlinarith [sq_nonneg ((m:ℤ)-D-i-b),sq_nonneg (D:ℤ),sq_nonneg (i:ℤ),sq_nonneg (b:ℤ)]
 have eq (u v:ℕ) (a:ℤ) (ha:0≤a)(hb:(u:ℤ)-v=a):((u-v:ℕ):ℤ)=a:=by omega
 unfold slabNat18
 dsimp only
 refine eq _ _ _ h ?_
 unfold slab36
 push_cast
 ring
def slabFast18(m G B Z₀ j:ℕ):=
 let x:=B-j
 slabNat18 m (G+j) x (min (x/2) (Z₀-j))
theorem slabFast18_eq (m G B Z₀ j:ℕ):
 (slabFast18 m G B Z₀ j:ℤ)=slabAt m G B Z₀ j:=slabNat18_eq ..
def rapid36 (w z p R m:ℕ):=
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=slabFast18 m (R+1-z) B Z₀
 (panel18 f 0 l+panel18 f l n)/720
theorem rapid36_eq:rapid36=nb07:=by
 funext w z p R m
 simp only[rapid36,nb07,panel18_eq (slabFast18_eq _ _ _ _)]
namespace Four
def samplesRush18(w z p R:ℕ):Quadratic:=
 ⟨rapid36 w z p R 0,rapid36 w z p R 1,rapid36 w z p R 2⟩
theorem samplesRush18_eq:samplesRush18=samples:=by
 funext w z p R
 simp only[samplesRush18,rapid36_eq,samples]
end Four
end Aster71.Bevel.Tilt
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Aster71.Swell Aster71.Contact Aster71.Biv
variable {a w z p R c d h e : ℕ}
def radix18 (a w z p:ℕ):ℕ:=
 (w+1)*((z+1)*(p+1)*((a+1)*(1+w+w)+a*(a+1)/2+a*(a+1)*(a+2)/6))+1
theorem radix18_lt (hr:Regular a w z p R)(hc:c≤1)(hd:d≤1)(hh:h≤1)(he:e≤1):
 rapidFull a w z p R c d h e<radix18 a w z p:=by
 rw[rapidFull_eq hr,full,rectangle_eq]
 apply Nat.lt_succ_of_le
 refine le_trans (sum_le_sum (g:=fun _ : ℕ=>(z+1)*(p+1)*((a+1)*(1+w+w)+a*(a+1)/2+a*(a+1)*(a+2)/6)) ?_) ?_
 · intro g hg
   have hg':g≤w:=Nat.lt_succ_iff.mp (mem_range.mp hg)
   let x:=min g p
   let y:=min R (w-g)
   have H:multiplicity z x y ≤ (z+1)*(p+1):=by
    rw[←coefficient]
    refine le_trans (sum_le_sum (g:=fun _ : ℕ=>p+1) ?_) ?_
    · intro j _
      unfold last2 x
      omega
    · rw[sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold last3;omega)
   unfold valueAt
   refine Nat.mul_le_mul H (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
   · exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add hc (by nlinarith)) (by nlinarith))
   · simpa only[one_mul] using Nat.mul_le_mul hd (Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le a g) (Nat.add_le_add_right (Nat.sub_le a g) 1)) (c:=2))
   · simpa only[one_mul] using Nat.mul_le_mul he (Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le a g) (Nat.add_le_add_right (Nat.sub_le a g) 1)) (Nat.add_le_add_right (Nat.sub_le a g) 2)) (c:=6))
 · rw[sum_const,card_range,smul_eq_mul]
theorem linear18 (hr:Regular a w z p R)(c d h e:ℕ):
 rapidFull a w z p R c d h e =
 c*rapidFull a w z p R 1 0 0 0 + d*rapidFull a w z p R 0 1 0 0 +
 h*rapidFull a w z p R 0 0 1 0 + e*rapidFull a w z p R 0 0 0 1 :=by
 simp only[rapidFull_eq hr,full,rectangle_eq,mul_sum,←sum_add_distrib]
 refine sum_congr rfl ?_
 intro i _
 unfold valueAt
 ring
def limb18 (c d h e B v:ℕ):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.mul c (Nat.mod v B))
  (Nat.mul d (Nat.mod (Nat.div v B) B))) (Nat.mul h (Nat.mod (Nat.div (Nat.div v B) B) B)))
   (Nat.mul e (Nat.div (Nat.div (Nat.div v B) B) B))
theorem limb18_eq {B x y z t:ℕ} (hx:x<B)(hy:y<B)(hz:z<B) (c d h e:ℕ):
 limb18 c d h e B (x+B*(y+B*(z+B*t)))=c*x+d*y+h*z+e*t:=by
 have hB:0<B:=(Nat.zero_le _).trans_lt hx
 change c*((x+B*(y+B*(z+B*t)))%B)+d*(((x+B*(y+B*(z+B*t)))/B)%B)+
  h*((((x+B*(y+B*(z+B*t)))/B)/B)%B)+e*((((x+B*(y+B*(z+B*t)))/B)/B)/B)=_
 simp only[Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hB,Nat.mod_eq_of_lt hx,
   Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,
   Nat.div_eq_of_lt hz,zero_add]
def natToken18(a w z p R c d h e g:ℕ):=12*valueAt a w z p R c d h e g
theorem natToken18_eq(a w z p R c d h e g:ℕ):
 (natToken18 a w z p R c d h e g:ℤ)=token a w z p R c d h e g:=by
 simp only[natToken18,token,Nat.cast_mul,Nat.cast_ofNat]
def slotFull18(a w z p R c d h e:ℕ):=
 let f:=natToken18 a w z p R c d h e
 let I:=min p (w-R)
 let J:=max p (w-R)
 (panel18 f 0 z+panel18 f z I+panel18 f I J +
  panel18 f J (w+1-p)+panel18 f (w+1-p) (w+1)).toNat/8640
theorem slotFull18_eq:slotFull18=rapidFull:=by
 funext a w z p R c d h e
 simp only[slotFull18,rapidFull,panel18_eq (natToken18_eq _ _ _ _ _ _ _ _ _)]
def packed18 (a w z p R c d h e:ℕ):ℕ:=
 if w≤a∧R=2*z∧z≤p∧p≤R∧3*z≤w∧2*p≤w+1 then
  let B:=radix18 a w z p
  limb18 c d h e B (slotFull18 a w z p R 1 B (B*B) (B*B*B))
 else rapidFull a w z p R c d h e
theorem packed18_eq :packed18=rapidFull:=by
 funext a w z p R c d h e
 unfold packed18
 simp only[slotFull18_eq]
 split
 · next hr=>
   have hR:Regular a w z p R:=hr
   let B:=radix18 a w z p
   have hk:rapidFull a w z p R 1 B (B*B) (B*B*B)=
     rapidFull a w z p R 1 0 0 0+B*(rapidFull a w z p R 0 1 0 0+
     B*(rapidFull a w z p R 0 0 1 0+B*rapidFull a w z p R 0 0 0 1)):=by
    rw[linear18 hR 1 B (B*B) (B*B*B)]
    ring
   rw[hk,limb18_eq (radix18_lt hR (by decide) (by decide) (by decide) (by decide))
    (radix18_lt hR (by decide) (by decide) (by decide) (by decide))
    (radix18_lt hR (by decide) (by decide) (by decide) (by decide))]
   exact(linear18 hR ..).symm
 · rfl
end Aster71.Bevel.Tilt.Four.Wide18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact Swell
def economicRush18(a w z p R₀ L c d h e:ℕ):=
 packed18 a w z p R₀ c d h e-fastRows a w (a+w-L) c d h e
theorem economicRush18_eq : economicRush18=economic:=by
 funext a w z p R₀ L c d h e
 simp only[economicRush18,economic,packed18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def cornerBRush18(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*economicRush18 (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economicRush18 a w z q₀ J₀ L₀ 0 1 0 0+h*economicRush18 a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*economicRush18 a w z q₀ J₀ L₀ 0 0 0 1 <
  (l+1)*(n*economicRush18 a w z q₀ J₀ L₀ 1 0 0 0+L*economicRush18 (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economicRush18 (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*economicRush18 (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economicRush18 (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
theorem cornerBRush18_eq : cornerBRush18=cornerB:=by
 funext b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h
 simp only[cornerBRush18,cornerB,economicRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def initialRush18(b u g r y z p J a w l:ℕ):=
 let U:=a+w-y
 (l+1)*(economicRush18 a w z p J U 1 0 0 0 -
  economicRush18 (a-b) (w-u) (z-2) (p-r) (J-4) (U-(b+g)) 1 0 0 0)
theorem initialRush18_eq : initialRush18=initial:=by
 funext b u g r y z p J a w l
 simp only[initialRush18,initial,economicRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Swell
open Biv Banner Contact 
def hotCRush18(a w z:ℕ):=
 let n:=a+2*w
 let v:=w-3*(z+1)
 decide (2*w≤a∧3*(z+1)≤w ∧
  TicketCost18.fastCost4 a w n=n*massFast a w-1*degFast a w ∧
  TicketCost18.fastCost4 (a-z-1) v n=n*massFast (a-z-1) v-1*degFast (a-z-1) v)
theorem hotCRush18_eq : hotCRush18=hotC:=by
 funext a w z
 simp only[hotCRush18,hotC,TicketCost18.fastCost4_eq] <;> try rfl
end Aster71.Swell
namespace Aster71.Bevel
open Biv Banner Contact Swell
def hotTestRush18(a w z p m:ℕ):=
 if w≤z then decide (w≤a∧w≤2*p+1) && hot a w m
 else decide (m≤a+2*w∧(w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))) &&
  Swell.hotCRush18 a w z
theorem hotTestRush18_eq : hotTestRush18=hotTest:=by
 funext a w z p m
 simp only[hotTestRush18,hotTest,Swell.hotCRush18_eq] <;> try rfl
end Aster71.Bevel
namespace Aster71.Trim
open Biv Banner Contact 
def priceRush18(a w k m:ℕ):ℤ:=
 TicketCost18.atom (k+1) fun K=>
 TicketCost18.atom (w-3*K) fun n=>
 (TicketCost18.fastCost4 a w m:ℤ)-TicketCost18.fastCost4 (a-K) n m +
  K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))
theorem priceRush18_eq : priceRush18=price:=by
 funext a w k m
 simp only[priceRush18,price,TicketCost18.fastCost4_eq] <;> try rfl
end Aster71.Trim
namespace Aster71.Trim
open Biv Banner Contact 
def testStepAtRush18(t a w k b u m e δ j:ℕ):Bool:=
 TicketCost18.atom (m-e*j) fun v=>
 TicketCost18.atom (m-(e+1)*j) fun z=>
 pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
  w-u-3*(k-t+1)≤w-3*(k+1) ∧
  priceRush18 a w k v+(changeFee (w-3*(k+1)) (w-u-3*(k-t+1))
   (arg w v a k) (arg (w-u) z (a-b) (k-t)):ℤ)≤(δ:ℤ)+priceRush18 (a-b) (w-u) (k-t) z)
theorem testStepAtRush18_eq : testStepAtRush18=testStepAt:=by
 funext t a w k b u m e δ j
 simp only[testStepAtRush18,testStepAt,priceRush18_eq] <;> try rfl
end Aster71.Trim
namespace Aster71.Hinge
open Biv Banner Contact 
def valueRush18(a w k p m:ℕ):=12*Trim.priceRush18 a w k m-rebate w p m
theorem valueRush18_eq : valueRush18=value:=by
 funext a w k p m
 simp only[valueRush18,value,Trim.priceRush18_eq] <;> try rfl
end Aster71.Hinge
namespace Aster71.Hinge
open Biv Banner Contact 
def pairApprovedRush18(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3) ∧
   valueRush18 a w k p m+12*(pairFee a w k m b u t j+budgetPair a w p m b u r j:ℕ) ≤
   12*(δ:ℤ)+valueRush18 (a-b) (w-u) (k-t) (p-r) (m-j))
theorem pairApprovedRush18_eq : pairApprovedRush18=pairApproved:=by
 funext a w k p b u t r m δ j
 simp only[pairApprovedRush18,pairApproved,valueRush18_eq] <;> try rfl
end Aster71.Hinge
namespace Aster71.Bevel
open Biv Banner Contact 
def bulkTestRush18(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 if w≤z then
  decide (w≤a∧w-u≤a-b∧w≤2*p+1∧w-u≤2*(p-r₀)+1∧w-u≤z-t₀ ∧
   TicketCost18.fastCost4 a w m≤δ+TicketCost18.fastCost4 (a-b) (w-u) (m-j))
 else if w≤2*p+1 then
  decide (w-u≤2*(p-r₀)+1) && Trim.testStepAtRush18 t₀ a w z b u m 0 δ j
 else if t₀=2∧u=6 then
  decide (t₀=2∧u=6∧3*z≤w∧3*(z-2)≤w-6) && Hinge.approved a w z p b r₀ m δ j
 else decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApprovedRush18 a w z p b u t₀ r₀ m δ j
theorem bulkTestRush18_eq : bulkTestRush18=bulkTest:=by
 funext b u a w z p t₀ r₀ m j δ
 simp only[bulkTestRush18,bulkTest,TicketCost18.fastCost4_eq,Trim.testStepAtRush18_eq,Hinge.pairApprovedRush18_eq] <;> try rfl
end Aster71.Bevel
namespace Aster71.Bevel
open Biv Banner Contact 
def rebateTestRush18(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=Flat.lineF (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=Flat.lineF a w Y₀ m+δ
 decide (out≤ income) && bulkTestRush18 b u a w z p t₀ r₀ m j (income-out)
theorem rebateTestRush18_eq : rebateTestRush18=rebateTest:=by
 funext b u a w z p t₀ r₀ Y₀ Y₁ m j δ
 simp only[rebateTestRush18,rebateTest,Flat.lineF_eq,bulkTestRush18_eq] <;> try rfl
end Aster71.Bevel
namespace Aster71.Bevel.Tilt.Four
open Biv Banner Contact 
def fourthTestRush18(X₀ Y₀:Quadratic)(b u A w z p R r G y θ j δ:ℕ):=
 TicketCost18.atom (A+w-y) fun U=>
 TicketCost18.atom (A-b+(w-u)-(U-(b+G))) fun v=>
 let allow:=72*(δ:ℤ)+X₀.cost θ-Y₀.cost (θ-j:ℕ)
 decide (y≤A+w∧b+G≤U∧U-(b+G)≤A-b+(w-u)∧v≤y∧y≤R∧v≤R-4∧0≤allow) &&
  rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
  checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
  rebateTestRush18 b u A w z p 2 r y v θ j (allow.toNat/72)
theorem fourthTestRush18_eq : fourthTestRush18=fourthTest:=by
 funext X₀ Y₀ b u A w z p R r G y θ j δ
 simp only[fourthTestRush18,fourthTest,rebateTestRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four
namespace Aster71.Bevel.Tilt.Four
open Biv Banner Contact 
def barTestRush18(X₀ Y₀:Quadratic)(b u a w z p R r g y m e δ M B C j:ℕ):=
 TicketCost18.atom (payAt m e 0 j) fun t=>
 TicketCost18.atom (anchor w u R t j) fun θ=>
 TicketCost18.atom (raisedDegree a w b u R θ j) fun A=>
 TicketCost18.atom (tightened b u a w z p R r g y θ j) fun f=>
 decide (a≤A∧a+w-y≤A+w-f∧t≤θ∧θ≤m∧B*Vault.work M j≤δ+C) &&
  hotTestRush18 (A-b) (w-u) (z-2) (p-r) m &&
  fourthTestRush18 X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*Vault.work M j)
theorem barTestRush18_eq : barTestRush18=barTest:=by
 funext X₀ Y₀ b u a w z p R r g y m e δ M B C j
 simp only[barTestRush18,barTest,fourthTestRush18_eq,hotTestRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def mixedTestRush18(b u a w z p J r g y m e δ:ℕ):=
 decide (b≤a∧u≤w∧2≤z∧r≤p∧4≤J∧b+g≤a+w-y∧w≤a∧w-u≤a-b) &&
 Biv.hot (a-b) (w-u) m &&
 Tests.check (fun j=>
  decide (Biv.TicketCost18.fastCost4 a w (m-e*j)≤δ+Biv.TicketCost18.fastCost4 (a-b) (w-u) (m-e*j-j)) ||
  barTestRush18 (samplesRush18 w z p J) (samplesRush18 (w-u) (z-2) (p-r) (J-4))
   b u a w z p J r g y m e δ 0 0 0 j) (b+u+1)
theorem mixedTestRush18_eq : mixedTestRush18=mixedTest:=by
 funext b u a w z p J r g y m e δ
 simp only[mixedTestRush18,mixedTest,TicketCost18.fastCost4_eq,barTestRush18_eq,samplesRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def passesRush18(b u g r y z p J a w l c i:ℕ)(x:Swell.Block):Bool:=
 let U:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤U∧a-b≤U-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 localOK a w z p J U && localOK (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c i 953 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c (max i (132145*b)) 1074 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c j 953 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c j 1074 &&
 mixedTestRush18 b u a w z p J r g y m e δ
theorem passesRush18_eq : passesRush18=passes:=by
 funext b u g r y z p J a w l c i x
 simp only[passesRush18,passes,mixedTestRush18_eq,cornerBRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Banner.Ledger18
def sample18 (f:ℕ→ℕ) (c:ℕ):ℕ:=
 match Nat.mod c 5 with
 | 0=>f 15001
 | 1=>f 15500
 | 2=>f 16000
 | 3=>f 16500
 | _=>f 17000
theorem best18 (f:ℕ→ℕ)(c:ℕ):
 min (f 15001) (min (f 15500) (min (f 16000) (min (f 16500) (f 17000)))) ≤ sample18 f c:=by
 unfold sample18
 split
 · exact min_le_left ..
 · exact le_trans (min_le_right ..) (min_le_left ..)
 · exact le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..))
 · exact le_trans (min_le_right ..) (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))
 · exact le_trans (min_le_right ..) (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_right ..)))
def viaFee18(G:ℕ→ℕ→ℕ)(z:ℕ):ℕ→ℕ→ℕ→List (ℕ×ℕ)→ℕ
 | x,y,_,[]=>Nat.mul (Nat.sub z y) x
 | x,y,c,p::ps=>Nat.add (Nat.mul (Nat.sub p.2 y) x) (viaFee18 G z (G p.1 c) p.2 (Nat.div c 5) ps)
theorem fee_via18{L:ℕ→ℕ}{G:ℕ→ℕ→ℕ}(h:∀ k c,L k≤G k c)
 (z x x' y c:ℕ)(xs:List (ℕ×ℕ))(hx:x≤x'):fee L z x y xs≤viaFee18 G z x' y c xs:=by
 induction xs generalizing x x' y c with
 | nil=>exact Nat.mul_le_mul_left _ hx
 | cons p ps ih=>
  rw[fee,viaFee18]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (ih _ _ _ _ (h ..))
def viaTest18(c:ℕ)(o:Swell.Tiers)(N:ℕ→ℕ→Bool)(G:ℕ→ℕ→ℕ)(x l t:ℕ):Bool:=
 N t o.z && path N o.z 0 o.levels &&
  decide (viaFee18 G o.z x 0 c o.levels≤(l+1)*o.cap)
theorem of_via18{L:ℕ→ℕ}{G:ℕ→ℕ→ℕ}{o:Swell.Tiers}{N:ℕ→ℕ→Bool}{x l c t:ℕ}
 (h:∀ k i,L k≤G k i)(ht:viaTest18 c o N G x l t=true):test o N L x l t=true:=by
 simp only[test,viaTest18,Bool.and_eq_true,decide_eq_true_eq] at *
 exact ⟨ht.1,(fee_via18 h _ _ _ _ _ _ le_rfl).trans ht.2⟩
end Aster71.Banner.Ledger18
namespace Aster71.Swell.TallLane18
open Contact Banner Bevel.Tilt.Four
variable {b u g r p i j:ℕ}{row:Lane18}
def viaTest18(c:ℕ)(o:Tiers)(row:Lane18)(b u g r y z t J a w l e p:ℕ):Bool:=
 let start:=Wide18.initialRush18 b u g r y z t J a w l
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.viaTest18 c o (Lane18.nodeTest row b u a w l e p)
  (fun k c=>min start ((l-k)*Ledger18.sample18 (Brunn18.singleTall b u a w J (k+1)) c))
  start l (Angular18.last 6 row.q u w)
def viaPass18(c:ℕ)(b u g r p i:ℕ)(row:Lane18)(x:Window):Bool:=
 decide (x.a≤x.l∧x.w≤x.a∧3*x.J≤2*x.w∧x.w-u≤2*(x.pair-r)+1) &&
 Wide18.passesRush18 b u g r x.y x.z x.pair x.J x.a x.w x.l x.tier.cap i x.block &&
 viaTest18 c x.tier row b u g r x.y x.z x.pair x.J x.a x.w x.l x.block.scale p
def viaReady18(b u g r p j:ℕ)(row:Lane18):ℕ→List ℕ→List Window→Bool
 | i,_,[]=>decide (j< i)
 | i,v,x::xs=>viaPass18 (v.headD 0) b u g r p i row x &&
    viaReady18 b u g r p j row (x.block.top+1) v.tail xs
theorem via18{xs:List Window}(v:List ℕ)
 (h:viaReady18 b u g r p j row i v xs=true):Fund b u g r p i j row:=by
 apply ready_sound (xs:=xs)
 induction xs generalizing i v with
 | nil=>exact h
 | cons x xs ih=>
  simp only[viaReady18,viaPass18,Wide18.passesRush18_eq,viaTest18,Wide18.initialRush18_eq,Bool.and_eq_true] at h
  simp only[ready,passes,test,Bool.and_eq_true]
  refine ⟨⟨h.1.1,h.1.2.1,Ledger18.of_via18 ?_ h.1.2.2⟩,ih _ h.2⟩
  intro k c
  exact min_le_min le_rfl (Nat.mul_le_mul_left _ (Ledger18.best18 (Brunn18.singleTall b u x.a x.w x.J (k+1)) c))
end Aster71.Swell.TallLane18
end
