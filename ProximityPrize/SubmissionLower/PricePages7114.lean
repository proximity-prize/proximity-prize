import Mathlib.Data.Nat.Basic
set_option Elab.async false
set_option linter.all false
section
/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def n4bZ(h:ℕ):=if h≤1211 then min h 1168 else if h≤1686 then min h 1641 else h

theorem n4b1{a b:ℕ}(h:a≤b):n4bZ a≤n4bZ b:=by
 unfold n4bZ
 split_ifs<;>omega

theorem n4b0(h:ℕ):n4bZ h≤h:=by
 unfold n4bZ
 split_ifs<;>omega

theorem n4bY(h:ℕ):h≤n4bZ h+45:=by
 unfold n4bZ
 split_ifs<;>omega

theorem n4b2{h d w:ℕ}(hh:h≤5526)
  (he:18720360<(9792+h)*d+121279*w+235362):
  (9792+h)*d+121279*w+235362≤(9988+n4bZ h)*d+123200*w:=by
 by_cases e:h≤1686
 · have hu:=Nat.mul_le_mul_right d (show 9792+h≤11478 by omega)
   have hv:=Nat.mul_le_mul_right d (show 9792+h+151≤9988+n4bZ h by
    have:=n4bY h
    omega)
   rw[Nat.add_mul] at hv
   omega
 have hu:=Nat.mul_le_mul_right d (show 9792+h≤15318 by omega)
 have hv:9988+n4bZ h=9792+h+196:=by
  unfold n4bZ
  split_ifs<;>omega
 rw[hv,Nat.add_mul (9792+h)]
 omega
end
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
namespace Iris71.Geo.Radial.Quintic
structure Page where
 D:ℕ
 W:ℕ
 B:ℕ
 lo:ℕ
 hi:ℕ
 M:ℕ
 top:ℕ
 τ:ℕ
 c:ℕ
 cut:ℕ
 step:ℕ
 di:ℕ
 dj:ℕ
 stop:ℕ

namespace Page
def reject:ℕ:=1000000000000000000000000000000000000000000
def divUp(x y:ℕ):=(x+y-1)/y
def stampTest(a:Page)(D T m l:ℕ):Bool:=
 let q:=divUp ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)) ||
   (decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)))

def slot(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-5*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+4*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if stampTest a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z prior:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else if prior=0 then w else
  let next:=2*(z%2048)+1-prior
  if w%2=0 then w/2*2048+(next-1) else
  if w%4=1 then w/4*2048+(next-2) else
  if w%8=3 then w/8*2048+next else
  if w%16=7 then w/16*2048 else
  if w%32=15 then w/32*2048+(next-3) else w/32

def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
  let cap:=min (a.D-5*i) ((a.W-i)/2)-j
  if z=1 then slot a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*slot a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z prior) (z%2048)

def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs

/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive Stamped(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   Stamped a i j v
 | append {i j k u v:ℕ} (l:Stamped a i j u) (r:Stamped a j k v):Stamped a i k (u+v)

/-- Like a let binding on natural numbers. The successor case also
allows kernel reduction of a closed argument before substitution. -/
def pgLet (t:ℕ)(f:ℕ→ℕ):ℕ:=Nat.casesOn (Nat.add t 1) (f 0) f
theorem pgLet_eq(t:ℕ)(f:ℕ→ℕ):pgLet t f=f t:=rfl
section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infix:50 " ≤ᵇ " => Nat.ble
local infix:50 " <ᵇ " => Nat.blt
local infix:50 " =ᵇ " => Nat.beq
def pgdivUp(x y:ℕ):=(x+y-1)/y
def pgstampTest(a:Page)(D T m l:ℕ):Bool:=
 let q:=pgdivUp ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (pgdivUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 (D <ᵇ 2130706433) && (l ≤ᵇ 1024) && (q <ᵇ 10000) &&
  (((q ≤ᵇ 680) && (0 <ᵇ l) && (cross*(8900*1024^2+1000*l^2)+3*edge*1024 <ᵇ
    target*1024+cross*(5200*l*1024))) ||
   ((cross*(K*1024+2000*l)+edge <ᵇ target) ||
    (cross*(K*1024+1127*l)+3*edge <ᵇ target)))

def pgslot(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-5*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+4*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 pgLet D fun D=>pgLet T fun T=>pgLet (a.cut+m+1) fun m=>
 pgLet l fun l=>
 bif pgstampTest a D T m l then
  bif l =ᵇ 0 then 0 else D*T*l*l+(T+1)*1024^2
 else reject

def pgadvance(z prior:ℕ):ℕ:=
 pgLet (z/2048) fun w=>
 bif w =ᵇ 1 then 1 else bif prior =ᵇ 0 then w else
  let next:=2*(z%2048)+1-prior
  bif w%2 =ᵇ 0 then w/2*2048+(next-1) else
  bif w%4 =ᵇ 1 then w/4*2048+(next-2) else
  bif w%8 =ᵇ 3 then w/8*2048+next else
  bif w%16 =ᵇ 7 then w/16*2048 else
  bif w%32 =ᵇ 15 then w/32*2048+(next-3) else w/32

def pgscan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | Nat.succ n,m,z,prior=>
  pgLet m fun m=>
  let pgcap:=min (a.D-5*i) ((a.W-i)/2)-j
  pgLet z fun z=>
  bif z =ᵇ 1 then pgslot a i j m pgcap 0
  else
   let δ:=min pgcap ((a.τ*(m+a.step)-1)/a.c)
   a.step*pgslot a i j m δ (z%2048)+pgscan a i j n (m+a.step) (pgadvance z prior) (z%2048)

def pgrow(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
  a.pgscan i j 144 0 z 0*nx*ny+a.pgrow i (j+a.dj) zs
def pgrows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.pgrow i 0 z+a.pgrows (i+a.di) zs

end

theorem pgCond(b:Bool)(x y:ℕ):(bif b then x else y)=(if b=true then x else y):=by
 cases b <;> rfl

theorem pgstampTest_eq(a:Page)(D T m l:ℕ):
 a.pgstampTest D T m l=a.stampTest D T m l:=by
 apply Bool.eq_iff_iff.mpr
 simp only [pgstampTest,stampTest,decide_eq_true_eq,Nat.ble_eq,Nat.blt_eq,
   Bool.and_eq_true,Bool.or_eq_true,and_assoc] <;> rfl

theorem pgadvance_eq(z p:ℕ):pgadvance z p=advance z p:=by
 simp only [pgadvance,advance,pgLet_eq,pgCond,Nat.beq_eq] <;> rfl

theorem pgslot_eq(a:Page)(i j m δ l:ℕ):a.pgslot i j m δ l=a.slot i j m δ l:=by
 simp only [pgslot,slot,pgLet_eq,pgCond,Nat.beq_eq,pgstampTest_eq] <;> rfl

theorem pgscan_eq(a:Page)(i j n m z p:ℕ):
 a.pgscan i j n m z p=a.scan i j n m z p:=by
 induction n generalizing m z p with
 | zero=>rfl
 | succ n ih=>
   simp only [pgscan,scan,pgLet_eq,pgCond,Nat.beq_eq,pgslot_eq,ih,pgadvance_eq] <;> rfl

theorem pgrow_eq(a:Page)(i j:ℕ)(w:List ℕ):
 a.pgrow i j w=a.row i j w:=by
 induction w generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [pgrow,row,pgscan_eq,ih] <;> rfl

theorem pgrows_eq(a:Page)(i:ℕ)(w:List (List ℕ)):
 a.pgrows i w=a.rows i w:=by
 induction w generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [pgrows,rows,pgrow_eq,ih] <;> rfl

theorem Stamped.go {a:Page}{i j v:ℕ}(w:List (List ℕ))
   (ht:a.pgrows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   a.Stamped i j v:=by
 rw [pgrows_eq] at ht
 exact Stamped.gather w ht
end Page
end Iris71.Geo.Radial.Quintic
end

section
namespace Iris71.Geo.Radial.Sextic
structure Page where
 D:ℕ
 W:ℕ
 B:ℕ
 lo:ℕ
 hi:ℕ
 M:ℕ
 top:ℕ
 τ:ℕ
 c:ℕ
 cut:ℕ
 step:ℕ
 di:ℕ
 dj:ℕ
 stop:ℕ

namespace Page
def reject:ℕ:=1000000000000000000000000000000000000000000
def divUp(x y:ℕ):=(x+y-1)/y
def stampTest(a:Page)(D T m l:ℕ):Bool:=
 let q:=divUp ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)) ||
   (decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)))

def slot(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-6*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if stampTest a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z prior:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else if prior=0 then w else
  let next:=2*(z%2048)+1-prior
  if w%2=0 then w/2*2048+(next-1) else
  if w%4=1 then w/4*2048+(next-2) else
  if w%8=3 then w/8*2048+next else
  if w%16=7 then w/16*2048 else
  if w%32=15 then w/32*2048+(next-3) else w/32

def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
  let cap:=min (a.D-6*i) ((a.W-i)/2)-j
  if z=1 then slot a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*slot a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z prior) (z%2048)

def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs

/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive Stamped(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   Stamped a i j v
 | append {i j k u v:ℕ} (l:Stamped a i j u) (r:Stamped a j k v):Stamped a i k (u+v)

/-- Like a let binding on natural numbers. The successor case also
allows kernel reduction of a closed argument before substitution. -/
def pgLet (t:ℕ)(f:ℕ→ℕ):ℕ:=Nat.casesOn (Nat.add t 1) (f 0) f
theorem pgLet_eq(t:ℕ)(f:ℕ→ℕ):pgLet t f=f t:=rfl
section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infix:50 " ≤ᵇ " => Nat.ble
local infix:50 " <ᵇ " => Nat.blt
local infix:50 " =ᵇ " => Nat.beq
def pgdivUp(x y:ℕ):=(x+y-1)/y
def pgstampTest(a:Page)(D T m l:ℕ):Bool:=
 let q:=pgdivUp ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (pgdivUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 (D <ᵇ 2130706433) && (l ≤ᵇ 1024) && (q <ᵇ 10000) &&
  (((q ≤ᵇ 680) && (0 <ᵇ l) && (cross*(8900*1024^2+1000*l^2)+3*edge*1024 <ᵇ
    target*1024+cross*(5200*l*1024))) ||
   ((cross*(K*1024+2000*l)+edge <ᵇ target) ||
    (cross*(K*1024+1127*l)+3*edge <ᵇ target)))

def pgslot(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-6*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 pgLet D fun D=>pgLet T fun T=>pgLet (a.cut+m+1) fun m=>
 pgLet l fun l=>
 bif pgstampTest a D T m l then
  bif l =ᵇ 0 then 0 else D*T*l*l+(T+1)*1024^2
 else reject

def pgadvance(z prior:ℕ):ℕ:=
 pgLet (z/2048) fun w=>
 bif w =ᵇ 1 then 1 else bif prior =ᵇ 0 then w else
  let next:=2*(z%2048)+1-prior
  bif w%2 =ᵇ 0 then w/2*2048+(next-1) else
  bif w%4 =ᵇ 1 then w/4*2048+(next-2) else
  bif w%8 =ᵇ 3 then w/8*2048+next else
  bif w%16 =ᵇ 7 then w/16*2048 else
  bif w%32 =ᵇ 15 then w/32*2048+(next-3) else w/32

def pgscan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | Nat.succ n,m,z,prior=>
  pgLet m fun m=>
  let pgcap:=min (a.D-6*i) ((a.W-i)/2)-j
  pgLet z fun z=>
  bif z =ᵇ 1 then pgslot a i j m pgcap 0
  else
   let δ:=min pgcap ((a.τ*(m+a.step)-1)/a.c)
   a.step*pgslot a i j m δ (z%2048)+pgscan a i j n (m+a.step) (pgadvance z prior) (z%2048)

def pgrow(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
  a.pgscan i j 144 0 z 0*nx*ny+a.pgrow i (j+a.dj) zs
def pgrows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.pgrow i 0 z+a.pgrows (i+a.di) zs

end

theorem pgCond(b:Bool)(x y:ℕ):(bif b then x else y)=(if b=true then x else y):=by
 cases b <;> rfl

theorem pgstampTest_eq(a:Page)(D T m l:ℕ):
 a.pgstampTest D T m l=a.stampTest D T m l:=by
 apply Bool.eq_iff_iff.mpr
 simp only [pgstampTest,stampTest,decide_eq_true_eq,Nat.ble_eq,Nat.blt_eq,
   Bool.and_eq_true,Bool.or_eq_true,and_assoc] <;> rfl

theorem pgadvance_eq(z p:ℕ):pgadvance z p=advance z p:=by
 simp only [pgadvance,advance,pgLet_eq,pgCond,Nat.beq_eq] <;> rfl

theorem pgslot_eq(a:Page)(i j m δ l:ℕ):a.pgslot i j m δ l=a.slot i j m δ l:=by
 simp only [pgslot,slot,pgLet_eq,pgCond,Nat.beq_eq,pgstampTest_eq] <;> rfl

theorem pgscan_eq(a:Page)(i j n m z p:ℕ):
 a.pgscan i j n m z p=a.scan i j n m z p:=by
 induction n generalizing m z p with
 | zero=>rfl
 | succ n ih=>
   simp only [pgscan,scan,pgLet_eq,pgCond,Nat.beq_eq,pgslot_eq,ih,pgadvance_eq] <;> rfl

theorem pgrow_eq(a:Page)(i j:ℕ)(w:List ℕ):
 a.pgrow i j w=a.row i j w:=by
 induction w generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [pgrow,row,pgscan_eq,ih] <;> rfl

theorem pgrows_eq(a:Page)(i:ℕ)(w:List (List ℕ)):
 a.pgrows i w=a.rows i w:=by
 induction w generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [pgrows,rows,pgrow_eq,ih] <;> rfl

theorem Stamped.go {a:Page}{i j v:ℕ}(w:List (List ℕ))
   (ht:a.pgrows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   a.Stamped i j v:=by
 rw [pgrows_eq] at ht
 exact Stamped.gather w ht
end Page
end Iris71.Geo.Radial.Sextic
end
end
