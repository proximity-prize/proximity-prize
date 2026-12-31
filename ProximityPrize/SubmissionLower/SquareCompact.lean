import ProximityPrize.SubmissionLower.SquareConsume

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
namespace Aster71.Swell
open Contact Bevel Step14
/-- A decimal record for one window. The two lowest bits select its binding
corner. All guards and all four corner comparisons are still checked. -/
def SquareCard.unpackRow(s:SquareCard)(b u i r:ℕ):Window:=
 let q:=r/4
 let j:=q%10000000
 let d:=s.e+q/10000000%10000
 let m:=(d*(j+46253)+j+131071*(s.a-b)+178304)/178305 +
  q/100000000000%2000
 let code:=q/200000000000000%200000
 let wage:=q/40000000000000000000
 let h:=if r%2=0 then 981 else 1042
 let L:=if r%4<2 then max i ((131071+h)*b) else j
 let n:=limitAt (131071+h) L m d
 let a:=s.a-b
 let w:=s.w-u
 let z:=s.z-s.t
 let X₀:=s.a+s.w-s.y
 let X₁:=X₀-(b+s.g)
 let U:=valueCount a w z w X₁
 let cost:=(s.l+1)*(n*U+131071*valueDegree s.a s.w s.z s.w X₀+
  h*valueDepth s.a s.w s.z s.w X₀+s.c)+h*valuePoles s.a s.w s.z s.w X₀
 let credit:=(s.l+1)*(n*valueCount s.a s.w s.z s.w X₀+L*U+
  131071*valueDegree a w z w X₁+h*valueDepth a w z w X₁)+h*valuePoles a w z w X₁
 let δ:=(credit-cost-1)/(262144*(s.l+1))
 ⟨i,j,s.y,m,d,δ,code,wage,wage*SquareBudget.refund code j/262144000000,0⟩

def SquareCard.unpack(s:SquareCard)(b u:ℕ):ℕ→ List ℕ→ List Window
 | _,[]=>[]
 | i,r::rs=>s.unpackRow b u i r :: s.unpack b u (r/4%10000000+1) rs

structure CompactSheet where
 a:ℕ
 w:ℕ
 z:ℕ
 l:ℕ
 e:ℕ
 c:ℕ
 t:ℕ
 g:ℕ
 y:ℕ
 mode:ℕ
 origin:ℕ
 tail:List ℕ
 rows:List ℕ

def CompactSheet.card(p:CompactSheet)(χ:ℕ):SquareCard:=
 ⟨p.a,p.w,p.z,p.l,p.e,p.c,p.t,p.g,p.y,p.mode,χ,
  ⟨p.origin,p.tail.map fun x=>⟨x/1000000000,x%1000000000⟩⟩⟩


-- Evaluate the residue-class polynomials in Nat. The two signed differences
-- below give exactly the two components of the original prefix functional.
namespace DegreeSums
open SlopeTrim
local infixl:65 " +ₕ " => Nat.add
local infixl:65 " -ₕ " => Nat.sub
local infixl:70 " *ₕ " => Nat.mul
local infixl:70 " /ₕ " => Nat.div
local infixl:70 " %ₕ " => Nat.mod

private def valN {A : Sort _} (x:ℕ) (f:ℕ→A) : A := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem valN_eq {A : Sort _} (x:ℕ) (f:ℕ→A) : valN x f = f x := rfl

open Aster71.SlopeTrim.Fast

private def baseCoeffsQ(n:ℕ):ℕ×ℕ×ℕ×ℕ×ℕ×ℕ:=
 valN n fun n=>
 if n<6 then
  if n %ₕ 6=0 then (0,
    0,
    0,
    0,
    0,
    0) else
  if n %ₕ 6=1 then (25920,
    25920,
    0,
    0,
    0,
    0) else
  if n %ₕ 6=2 then (25920,
    25920,
    0,
    0,
    0,
    0) else
  if n %ₕ 6=3 then (51840,
    51840,
    51840,
    51840,
    103680,
    103680) else
  if n %ₕ 6=4 then (77760,
    103680,
    129600,
    207360,
    336960,
    570240) else
  (103680,
    129600,
    233280,
    311040,
    751680,
    984960)
 else
  valN (n /ₕ 6 -ₕ 1) fun m=>
  if n %ₕ 6=0 then (m *ₕ (77760 *ₕ m +ₕ 207360) +ₕ 129600,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 246240) +ₕ 375840) +ₕ 181440,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1049760) +ₕ 1101600) +ₕ 362880,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 1270080) +ₕ 2462400) +ₕ 1995840) +ₕ 570240,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 5909760) +ₕ 8955360) +ₕ 5844960) +ₕ 1399680,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 6998400) +ₕ 16752960) +ₕ 19206720) +ₕ 10613376) +ₕ 2280960) else
  if n %ₕ 6=1 then (m *ₕ (77760 *ₕ m +ₕ 233280) +ₕ 181440,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 272160) +ₕ 479520) +ₕ 285120,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1205280) +ₕ 1568160) +ₕ 673920,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 1425600) +ₕ 3240000) +ₕ 3240000) +ₕ 1192320,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 6842880) +ₕ 12687840) +ₕ 10510560) +ₕ 3265920,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 7931520) +ₕ 22351680) +ₕ 31337280) +ₕ 21810816) +ₕ 6013440) else
  if n %ₕ 6=2 then (m *ₕ (77760 *ₕ m +ₕ 259200) +ₕ 207360,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 298080) +ₕ 557280) +ₕ 336960,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1360800) +ₕ 1905120) +ₕ 855360,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 1581120) +ₕ 3888000) +ₕ 4095360) +ₕ 1555200,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 7776000) +ₕ 15798240) +ₕ 13957920) +ₕ 4536000,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 8864640) +ₕ 27328320) +ₕ 41005440) +ₕ 29975616) +ₕ 8553600) else
  if n %ₕ 6=3 then (m *ₕ (77760 *ₕ m +ₕ 285120) +ₕ 259200,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 324000) +ₕ 660960) +ₕ 440640,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1516320) +ₕ 2423520) +ₕ 1270080,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 1736640) +ₕ 4717440) +ₕ 5546880) +ₕ 2384640,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 8709120) +ₕ 20152800) +ₕ 20593440) +ₕ 7853760,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 9797760) +ₕ 33549120) +ₕ 56350080) +ₕ 46564416) +ₕ 15189120) else
  if n %ₕ 6=4 then (m *ₕ (77760 *ₕ m +ₕ 311040) +ₕ 311040,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 349920) +ₕ 790560) +ₕ 596160,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1671840) +ₕ 2967840) +ₕ 1736640,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 1892160) +ₕ 5728320) +ₕ 7646400) +ₕ 3784320,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 9642240) +ₕ 24818400) +ₕ 28291680) +ₕ 12052800,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 10730880) +ₕ 41014080) +ₕ 78045120) +ₕ 73858176) +ₕ 27786240) else
  (m *ₕ (77760 *ₕ m +ₕ 336960) +ₕ 362880,
    m *ₕ (m *ₕ (51840 *ₕ m +ₕ 375840) +ₕ 894240) +ₕ 699840,
    m *ₕ (m *ₕ (311040 *ₕ m +ₕ 1827360) +ₕ 3538080) +ₕ 2255040,
    m *ₕ (m *ₕ (m *ₕ (233280 *ₕ m +ₕ 2047680) +ₕ 6609600) +ₕ 9305280) +ₕ 4821120,
    m *ₕ (m *ₕ (m *ₕ (1399680 *ₕ m +ₕ 10575360) +ₕ 29795040) +ₕ 37104480) +ₕ 17236800,
    m *ₕ (m *ₕ (m *ₕ (m *ₕ (1119744 *ₕ m +ₕ 11664000) +ₕ 47856960) +ₕ 96811200) +ₕ 96667776) +ₕ 38154240)

private def flatQ(χ₀ ω₀:ℤ)(n:ℕ):ℤ×ℤ:=
 let z:=baseCoeffsQ n
 let l:=χ₀*z.1+z.2.1
 let h:=χ₀*z.2.2.1+z.2.2.2.1
 let j:=χ₀*z.2.2.2.2.1+z.2.2.2.2.2
 (3*(ω₀*l-h),3*(ω₀*h-j))

private def flatN(a w n:ℕ):ℤ×ℤ:=
 valN (2 *ₕ a +ₕ 1 -ₕ w) fun χ=>
 valN (w +ₕ 1) fun ω=>
 let z:=baseCoeffsQ n
 valN (χ *ₕ z.1 +ₕ z.2.1) fun l=>
 valN (χ *ₕ z.2.2.1 +ₕ z.2.2.2.1) fun h=>
 valN (χ *ₕ z.2.2.2.2.1 +ₕ z.2.2.2.2.2) fun m=>
 (Int.subNatNat (3 *ₕ ω *ₕ l) (3 *ₕ h),Int.subNatNat (3 *ₕ ω *ₕ h) (3 *ₕ m))

private def coreQ(a w y:ℕ):Prefix:=fun n=>
 valN n fun n=>valN (min n (w+1)) fun j=>
 let d:=if w≤2*a+1 then flatN a w j else flatQ (2*(a:ℤ)+1-w) (w+1) j
 if y=0 then d else
 let c:=remove y j
 (d.1+c.1,d.2+c.2)

private def postponeQ(P:Prefix)(q:ℕ):Prefix:=fun n=>
 let s:=P (n-q)
 (s.1,s.2+(q:ℤ)*s.1)

private def subtractQ(P Q:Prefix):Prefix:=fun n=>
 valN n fun n=>
 let s:=P n
 let t:=Q n
 (s.1-t.1,s.2-t.2)

private def omittedQ(a w z q:ℕ):Prefix:=
 if 3*(z+1)≤w then postponeQ (coreQ (a-(z+1)) (w-3*(z+1)) 0) (q+3*(z+1))
 else fun _=>(0,0)

private def sideQ(a w z y q:ℕ):Prefix:=
 subtractQ (postponeQ (coreQ a w y) q) (omittedQ a w z q)

private def bookQ(a w z b u t q y g:ℕ):Prefix:=
 subtractQ (sideQ a w z y 0) (sideQ (a-b) (w-u) (z-t) (y+g-u) q)


private def fast_pay4(a w r n:ℕ):ℤ:=
 let p:=2 *ₕ a +ₕ 2
 let h:=15 *ₕ a +ₕ 14 +ₕ 5 *ₕ n
 let d:=6 *ₕ w +ₕ 3 *ₕ r
 Int.subNatNat (n *ₕ (3 *ₕ ((w +ₕ 1) *ₕ p +ₕ 2 *ₕ r *ₕ w) +ₕ (n *ₕ h +ₕ d))) (n *ₕ (3 *ₕ ((w +ₕ 1) *ₕ w +ₕ 2 *ₕ r *ₕ p) +ₕ (n *ₕ d +ₕ h)))
private def fast_drop(z m:ℕ):ℤ:=
 Int.subNatNat (m *ₕ (3 *ₕ z *ₕ (z +ₕ 1) +ₕ (m *ₕ (4 *ₕ m) +ₕ (5 +ₕ 6 *ₕ z)))) (m *ₕ (4 *ₕ m +ₕ m *ₕ (5 +ₕ 6 *ₕ z)))
private def fast_fall(z:ℕ):ℤ:=fast_drop z ((z +ₕ 1) /ₕ 2)
private def fast_pay3(a w r n:ℕ):ℤ:=
 let p:=2 *ₕ a +ₕ 2
 let h:=3 *ₕ a +ₕ 3 +ₕ n
 let d:=w +ₕ r
 Int.subNatNat (3 *ₕ n *ₕ ((w +ₕ 1) *ₕ p +ₕ 2 *ₕ r *ₕ w +ₕ (n *ₕ h +ₕ d))) (3 *ₕ n *ₕ ((w +ₕ 1) *ₕ w +ₕ 2 *ₕ r *ₕ p +ₕ (n *ₕ d +ₕ h)))
private def fast_cliff(i:ℕ):ℤ:=((i *ₕ (i +ₕ 1) *ₕ (i +ₕ 2):ℕ):ℤ)
private def fast_value4(a w y q t:ℕ):ℤ:=
 valN t fun t=>
 valN (t -ₕ q) fun r=>
 if q≤t∧r≤4*w/3 then
  (fast_pay4 a w r (r /ₕ 4 +ₕ 1)-fast_pay4 a w r (TailEight.low w r)) -
   (fast_fall (y +ₕ 2 *ₕ (r /ₕ 4) -ₕ r)-fast_fall (y -ₕ r -ₕ 2))
 else 0
private def fast_value3(a w y q t:ℕ):ℤ:=
 valN t fun t=>
 valN (t -ₕ q) fun r=>
 if q≤t∧r≤w then
  (fast_pay3 a w r (r /ₕ 3 +ₕ 1)-fast_pay3 a w r (TailOrder.low w r)) -
   (fast_cliff (y +ₕ r /ₕ 3 -ₕ r)-fast_cliff (y -ₕ r -ₕ 1))
 else 0
private def fast_ride4(a w b y g:ℕ):RowPlan:=
 {TailEight.plan a w b y g with
  eval:=fun t=>fast_value4 a w y 0 t-fast_value4 (a-b) (w-8) (y+g-8) 4 t}
private def fast_ride3(a w b y g:ℕ):RowPlan:=
 {TailOrder.plan a w b y g with
  eval:=fun t=>fast_value3 a w y 0 t-fast_value3 (a-b) (w-7) (y+g-7) 3 t}

def originalMode(mode a w z b u t y g c:ℕ)(xs:Step14.Nodes):Bool:=
 decide (w≤a∧y≤a-w∧2*y≤w∧y≤2*z∧w-u≤a-b∧y+g-u≤a-b-(w-u) ∧
  2*(y+g-u)≤w-u∧y+g-u≤2*(z-t)∧u≤w∧b≤a) &&
 (if mode=0 then
  (List.range (u-2)).all fun ii=> let q:=ii+3; valN q fun q=> Fast.test xs (bookQ a w z b u t q y g) w z u t q c
 else
  decide (t=u∧z=w∧u≤y+g∧(u=6∨u=7∨u=8)∧(mode=1∨mode=2)) &&
  (if mode=1 then
   if u=6 then xs.test (TailSix.plan a w b y g) w 6 6 c
   else if u=7 then xs.test (fast_ride3 a w b y g) w 6 6 c
   else xs.test (fast_ride4 a w b y g) (4*w/3) 6 6 c
  else (List.range (u-2)).all fun ii=> let q:=ii+3; valN q fun q=> Fast.test xs (bookQ a w w b u u q y g) w w 5 u q c))


private theorem baseQ_eq(n:ℕ):baseCoeffsQ n=baseCoeffs n:=rfl
private theorem flatQ_eq(x y:ℤ)(n:ℕ):flatQ x y n=flat x y n:=rfl

private theorem addQ(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem mulQ(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem subQ(a b:ℕ):Nat.sub a b=a-b:=rfl
private theorem pay4_eq(a w r n:ℕ):fast_pay4 a w r n=TailEight.primitive a w r n:=by
 simp only [fast_pay4,TailEight.primitive,Int.subNatNat_eq_coe,addQ,mulQ]
 push_cast
 ring
private theorem drop_eq(z m:ℕ):fast_drop z m=TailEight.dropTerm z m:=by
 simp only [fast_drop,TailEight.dropTerm,Int.subNatNat_eq_coe,addQ,mulQ]
 push_cast
 ring
private theorem pay3_eq(a w r n:ℕ):fast_pay3 a w r n=TailOrder.primitive a w r n:=by
 simp only [fast_pay3,TailOrder.primitive,Int.subNatNat_eq_coe,addQ,mulQ]
 push_cast
 ring
private theorem cliff_eq(i:ℕ):fast_cliff i=PairOrder.drop3 i:=by
 simp only [fast_cliff,PairOrder.drop3,Int.subNatNat_eq_coe,addQ,mulQ]
 push_cast
 ring
private theorem fall_eq(z:ℕ):fast_fall z=TailEight.drop4 z:=by
 rw[fast_fall,TailEight.drop4,drop_eq]
 rfl
private theorem value4_eq(a w y q t:ℕ):fast_value4 a w y q t=TailEight.value a w y q t:=by
 simp only [fast_value4,TailEight.value,valN_eq,pay4_eq,fall_eq]
 rfl
private theorem ride4_eq(a w b y g:ℕ):fast_ride4 a w b y g=TailEight.plan a w b y g:=by
 simp only [fast_ride4,TailEight.plan,value4_eq]
private theorem value3_eq(a w y q t:ℕ):fast_value3 a w y q t=TailOrder.value a w y q t:=by
 simp only [fast_value3,TailOrder.value,valN_eq,pay3_eq,cliff_eq]
 rfl
private theorem ride3_eq(a w b y g:ℕ):fast_ride3 a w b y g=TailOrder.plan a w b y g:=by
 simp only [fast_ride3,TailOrder.plan,value3_eq]

private theorem flatN_eq(a w n:ℕ)(hw:w≤2*a+1):
    flatN a w n=flat (2*(a:ℤ)+1-w) (w+1) n:=by
 unfold flatN
 simp only [valN_eq,baseQ_eq,Int.subNatNat_eq_coe,subQ,addQ,mulQ,Int.ofNat_sub hw]
 unfold flat
 generalize baseCoeffs n=z
 dsimp only
 push_cast
 rw[Int.ofNat_sub hw]
 push_cast
 apply Prod.ext <;> dsimp only <;> ring

private theorem coreQ_eq(a w y:ℕ):coreQ a w y=core a w y:=by
 funext n
 have e (j:ℕ) :
     (if w≤2*a+1 then flatN a w j else flatQ (2*(a:ℤ)+1-w) (w+1) j)=
     flat (2*(a:ℤ)+1-w) (w+1) j:=by
   split
   · exact flatN_eq a w j (by assumption)
   · exact flatQ_eq .. 
 simp only [coreQ,valN_eq,e,core]
 by_cases hy:y=0
 · simp [hy,remove]
 · simp only [if_neg hy]

private theorem bookQ_eq(a w z b u t q y g:ℕ):
    bookQ a w z b u t q y g=book a w z b u t q y g:=by
 simp only [bookQ,sideQ,omittedQ,coreQ_eq]
 rfl

theorem originalMode_eq(mode a w z b u t y g c:ℕ)(xs:Step14.Nodes):
    originalMode mode a w z b u t y g c xs=modeCheck mode a w z b u t y g c xs:=by
 simp only [originalMode,valN_eq,bookQ_eq,ride3_eq,ride4_eq]
 rfl

private structure Duo where
 f : ℕ
 g : ℕ
 h : ℕ
 k : ℕ

private def lineD (a w n : ℕ) : Duo :=
 valN (2 *ₕ a +ₕ 1 -ₕ w) fun φ=>
 valN (w +ₕ 1) fun ω=>
 let z:=baseCoeffsQ n
 valN (φ *ₕ z.1 +ₕ z.2.1) fun l=>
 valN (φ *ₕ z.2.2.1 +ₕ z.2.2.2.1) fun h=>
 valN (φ *ₕ z.2.2.2.2.1 +ₕ z.2.2.2.2.2) fun m=>
 ⟨3 *ₕ ω *ₕ l,3 *ₕ h,3 *ₕ ω *ₕ h,3 *ₕ m⟩

private def dualD (a w b u q n:ℕ) : Duo :=
 valN n fun n=>
 valN (min n (w +ₕ 1)) fun i=>
 valN (min (n -ₕ q) (w -ₕ u +ₕ 1)) fun j=>
 let r:=lineD a w i
 let l:=lineD (a -ₕ b) (w -ₕ u) j
 ⟨r.f +ₕ l.g, r.g +ₕ l.f, r.h +ₕ l.k +ₕ q *ₕ l.g, r.k +ₕ l.h +ₕ q *ₕ l.f⟩

private def evalD (p:ℕ → Duo) (t A C B d s:ℕ):Option ℕ :=
 if s<t then
  let r:=p t
  let l:=p s
  let f:=r.f +ₕ l.g
  let g:=r.g +ₕ l.f
  valN (r.h +ₕ l.k) fun h=>
  valN (r.k +ₕ l.h) fun k=>
  some ((A *ₕ f +ₕ C *ₕ g +ₕ B *ₕ h -ₕ (A *ₕ g +ₕ C *ₕ f +ₕ B *ₕ k)) /ₕ (155520 *ₕ d))
 else some 0

private def chordD (p:ℕ→Duo) (s t q d i x j y:ℕ) :=
 valN (min t (max s ((i *ₕ d +ₕ q -ₕ 1) /ₕ q))) fun v=>
 valN ((j -ₕ i) *ₕ d) fun den=>
 valN (y -ₕ x) fun b=>
 RowPlan.add (evalD p v x 0 0 1 s) (evalD p t (x *ₕ den) (i *ₕ d *ₕ b) (q *ₕ b) den v)

private def scaledD (p:ℕ→Duo) (w u q s i x:ℕ):List Node→Option ℕ
 | []=>evalD p (w +ₕ 1) x 0 0 1 s
 | ⟨j,y⟩::xs=>
  valN s fun s=>valN j fun j=>valN y fun y=>
  valN (max s (stop w u q j)) fun r=>
  if i<j then RowPlan.add (chordD p s r q (6 *ₕ radius u) i x j y) (scaledD p w u q r j y xs)
  else none
private def testD (a w b u q c:ℕ) (x:Step14.Nodes) : Bool :=
 match scaledD (dualD a w b u q) w u q 0 0 x.origin x.rest with
 | some v=>Nat.ble v c
 | none=>false


private def asD (p:ℕ→Duo):Prefix:=fun n=>
 (Int.subNatNat (p n).f (p n).g,Int.subNatNat (p n).h (p n).k)

private theorem lineD_eq(a w n:ℕ):flatN a w n=asD (lineD a w) n:=rfl

private theorem dualD_eq(a w b u q:ℕ)(ha:w≤a)(hb:w-u≤a-b):
    asD (dualD a w b u q)=bookQ a w w b u u q 0 u:=by
 funext n
 have hw:w≤2*a+1:=by omega
 have hu:w-u≤2*(a-b)+1:=by omega
 have hwa:¬3*(w+1)≤w:=by omega
 have hwb:¬3*(w-u+1)≤w-u:=by omega
 simp only [bookQ,sideQ,omittedQ,subtractQ,postponeQ,coreQ,valN_eq,
  Nat.zero_add,Nat.sub_self,Nat.sub_zero,if_neg hwa,if_neg hwb,if_pos hw,if_pos hu,
  if_true,lineD_eq]
 simp only [asD,dualD,valN_eq,Int.subNatNat_eq_coe,addQ,mulQ,subQ]
 push_cast
 apply Prod.ext <;> dsimp only <;> ring

private theorem evalD_eq(p:ℕ→Duo)(t A C B d s:ℕ):
    evalD p t A C B d s=Fast.piece (asD p) t ((A:ℤ)-C) B d s:=by
 unfold evalD Fast.piece
 split
 · have h (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
   simp only [valN_eq,subQ,addQ,mulQ,asD,Int.subNatNat_eq_coe]
   rw [h]
   push_cast
   congr 3
   ring
 · rfl

private theorem chordD_eq(p:ℕ→Duo)(s t q d i x j y:ℕ):
    chordD p s t q d i x j y=Fast.chord (asD p) s t q d i x j y:=by
 simp only [chordD,Fast.chord,Fast.fixed,evalD_eq,valN_eq,addQ,mulQ,subQ,
   Nat.cast_mul,Nat.cast_zero,sub_zero]
 rfl

private theorem scaledD_eq(p:ℕ→Duo)(w u q s i x:ℕ)(xs:List Node):
    scaledD p w u q s i x xs=Fast.scaled (asD p) w u q s i x xs:=by
 induction xs generalizing s i x with
 | nil => simp only [scaledD,Fast.scaled,Fast.fixed,evalD_eq,addQ,Nat.cast_zero,sub_zero]
 | cons h xs ih =>
   obtain ⟨j,y⟩:=h
   simp only [scaledD,Fast.scaled,valN_eq,mulQ,chordD_eq,ih]

private theorem testD_eq(a w b u q c:ℕ)(xs:Step14.Nodes)(ha:w≤a)(hb:w-u≤a-b):
    testD a w b u q c xs=Fast.test xs (bookQ a w w b u u q 0 u) w w u u q c:=by
 have hn:¬(u=8 ∧ u=2):=by omega
 simp only [testD,Fast.test,Fast.tally,if_neg hn,scaledD_eq,dualD_eq _ _ _ _ _ ha hb]
 cases Fast.scaled (bookQ a w w b u u q 0 u) w u q 0 0 xs.origin xs.rest with
 | none=>rfl
 | some v=>exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

def goodMode(mode a w z b u t y g c:ℕ)(xs:Step14.Nodes):Bool:=
 if mode=0∧z=w∧t=u∧y=0∧g=u∧w≤a∧w-u≤a-b then
  decide (w≤a∧y≤a-w∧2*y≤w∧y≤2*z∧w-u≤a-b∧y+g-u≤a-b-(w-u) ∧
    2*(y+g-u)≤w-u∧y+g-u≤2*(z-t)∧u≤w∧b≤a) &&
  (List.range (u-2)).all fun ii=> let q:=ii+3; valN q fun q=> testD a w b u q c xs
 else originalMode mode a w z b u t y g c xs

theorem goodMode_eq(mode a w z b u t y g c:ℕ)(xs:Step14.Nodes):
    goodMode mode a w z b u t y g c xs=modeCheck mode a w z b u t y g c xs:=by
 rw [← originalMode_eq]
 unfold goodMode
 split
 · rename_i he
   obtain ⟨rfl,rfl,rfl,rfl,rfl,ha,hb⟩:=he
   simp only [originalMode,valN_eq,if_true,testD_eq _ _ _ _ _ _ _ ha hb]
 · rfl

end DegreeSums

open Banner Tests in
private def compactGood(s:SquareCard)(b u:ℕ):=
 decide (floorCash u≤cash b u∧floorCash u≤Affine.squareFuel (Affine.squareLane s.money) b u ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e∧b≤s.a∧u≤s.w) &&
 SquareAffine.lineChain s.money b u s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 DegreeSums.goodMode s.mode s.a s.w s.z b u s.t s.y s.g s.c s.xs


private theorem compactGood_eq(s:SquareCard)(b u:ℕ):compactGood s b u=s.good b u:=by
 unfold compactGood SquareCard.good
 rw[DegreeSums.goodMode_eq]

def CompactSheet.check(p:CompactSheet)(b u χ paid g t m i j:ℕ):=
 let s:=p.card χ
 compactGood s b u && s.accept u χ g t m &&
  decide (u≤12∧0<s.t∧s.g≤u) && s.lines b u paid j i (s.unpack b u i p.rows)

theorem compact{b u χ paid g t m i j:ℕ}(p:CompactSheet)
  (hp:p.check b u χ paid g t m i j=true):
  SquareCover b u χ paid g t m i j:=by
 simp only[CompactSheet.check,compactGood_eq,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact SquareCard.cover hp.1.1.1 hp.1.1.2 (SquareCard.runs hp.2)
  hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2


-- Decode one price sheet before applying CompactSheet.check.
-- The header records the original eleven scalar fields, node and
-- window counts, and bit widths of the columns of the two tables.
def rackSheet (i header nodes entries : ℕ) : CompactSheet :=
  let ns := (header>>>241)%32
  let nw := (header>>>246)%64
  let stepBits := (header>>>252)%32
  let valueBits := (header>>>257)%32
  let endpointBits := (header>>>262)%32
  let strideBits := (header>>>267)%16
  let levelBits := (header>>>271)%16
  let codeBits := (header>>>275)%32
  let wageBits := (header>>>280)%64
  let pts := (List.range ns).map fun k =>
    let d := nodes >>> ((stepBits+valueBits)*k)
    d%(1<<<stepBits)*1000000000+(d>>>stepBits)%(1<<<valueBits)
  let windows := (List.range nw).map fun k =>
    let d := entries >>> ((1+endpointBits+strideBits+levelBits+codeBits+wageBits)*k)
    let e := d>>>1
    let f := e>>>endpointBits
    let g := f>>>strideBits
    let h := g>>>levelBits
    let j := i+e%(1<<<endpointBits)
    let stride := f%(1<<<strideBits)
    let level := g%(1<<<levelBits)
    let code := h%(1<<<codeBits)
    let wage := (h>>>codeBits)%(1<<<wageBits)
    1+2*(d%2)+4*(j+10000000*(stride+10000*(level+2000*(code+200000*wage))))
  ⟨header%2097152, (header>>>21)%1048576, (header>>>41)%1048576, (header>>>61)%16777216, (header>>>85)%32768,
    (header>>>100)%77371252455336267181195264, (header>>>186)%16, (header>>>190)%16,
    (header>>>194)%262144, (header>>>212)%4, (header>>>214)%134217728,pts,windows⟩

theorem rackCover {b u χ paid g t m i j : ℕ} (header nodes entries : ℕ)
    (hp : (rackSheet i header nodes entries).check b u χ paid g t m i j=true) :
    SquareCover b u χ paid g t m i j :=
  compact (rackSheet i header nodes entries) hp

end Aster71.Swell
end
