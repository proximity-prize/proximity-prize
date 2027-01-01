import Mathlib.Data.Nat.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def nai4(h:ℕ):=if h≤1256 then min h 1213 else if h≤1747 then min h 1702 else h
theorem naR0{a b:ℕ}(h:a≤b):nai4 a≤nai4 b:=by
 unfold nai4
 split_ifs<;>omega
theorem nc6I(h:ℕ):nai4 h≤h:=by
 unfold nai4
 split_ifs<;>omega
theorem nw04(h:ℕ):h≤nai4 h+45:=by
 unfold nai4
 split_ifs<;>omega
theorem nw05{h d w:ℕ}(hh:h≤5547)
  (he:18720360<(9806+h)*d+121265*w+235362):
  (9806+h)*d+121265*w+235362≤(10002+nai4 h)*d+123200*w:=by
 by_cases e:h≤1747
 · have hu:=Nat.mul_le_mul_right d (show 9806+h≤11553 by omega)
   have hv:=Nat.mul_le_mul_right d (show 9806+h+151≤10002+nai4 h by
    have:=nw04 h
    omega)
   rw[Nat.add_mul] at hv
   omega
 have hu:=Nat.mul_le_mul_right d (show 9806+h≤15353 by omega)
 have hv:10002+nai4 h=9806+h+196:=by
  unfold nai4
  split_ifs<;>omega
 rw[hv,Nat.add_mul (9806+h)]
 omega
namespace Iris71
/-- Rows for Page.Stamped.gather. The first byte counts the cells.
For a cell, byte 0 means the terminal word 1, byte 1 a single angle,
and bytes 2 to 254 give the tail length plus two. Byte 255 carries
separate lengths for the tail and its significant bits. The second
angle uses a six-bit decrement or an absolute ten-bit value. -/
def angleCells:Nat→Nat→ List Nat
 | 0,_=>[]
 | n+1,r=>
  let t:=r%256
  let a:=(r>>>8)%1024
  if t=0 then 1 :: angleCells n (r>>>8)
  else if t=1 then (a+2048) :: angleCells n (r>>>18)
  else
   let diff:=(r>>>18)%2=0
   let b:=if diff then a-(r>>>19)%64 else (r>>>19)%1024
   let h:=r >>> (if diff then 25 else 29)
   let m:=if t=255 then h%512 else t-2
   let k:=if t=255 then (h>>>9)%512 else m
   let z:=if t=255 then h>>>18 else h
   let tail:=(1<<<m)+z%(1<<<k)
   (a+b*2048+tail*4194304) :: angleCells n (z>>>k)
def angleRows(rs:List Nat):List (List Nat):=
 rs.map fun r=>angleCells (r%256) (r>>>8)
end Iris71
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace Iris71.Geo.Radial.Quintic.Ternary
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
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
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
def cap(a:Page)(i:ℕ):=min (a.D-5*i) ((a.W-i)/2)
def widthAt(a:Page)(i j:ℕ):=
 min (a.W-i) (a.D-5*i+a.cap i)-2*j+(a.cap i-2*j)
def jetAt(a:Page)(i j:ℕ):=
 a.D-5*i+4*min (a.W-i) (a.D-5*i+a.cap i)+3*a.cap i-15*j
def tagAt(a:Page)(i j:ℕ):=
 let g:=a.widthAt i j
 a.B+a.hi*(g-i)-a.lo*(i-g)
def slot(a:Page)(i j m l:ℕ):ℕ:=
 let D:=a.jetAt i j
 let T:=a.tagAt i j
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
  if z=1 then slot a i j m 0
  else a.step*slot a i j m (z%2048)+scan a i j n (m+a.step) (advance z prior) (z%2048)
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
end Page
end Iris71.Geo.Radial.Quintic.Ternary
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 44000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17.Grid
def plan12001:Page:=⟨52000,17068,375138,1,3,34252237,1256,46699,1,22,4,555,433,10401⟩
def plan12004:Page:=⟨52000,17068,392861,4,6,34243537,1256,46699,1,25,2,430,335,10401⟩
def plan12007:Page:=⟨52000,17068,392861,7,9,34234837,1256,46699,1,25,2,238,186,10401⟩
def plan12010:Page:=⟨52000,17068,375138,10,11,34229037,1256,46699,1,25,2,214,167,10401⟩
def plan12012:Page:=⟨52000,17068,357415,12,12,34226137,1256,46699,1,28,2,245,191,10401⟩
def plan12013:Page:=⟨52000,17068,357415,13,13,34223237,1256,46699,1,28,2,192,150,10401⟩
def plan12014:Page:=⟨52000,17068,357415,14,14,34220337,1256,46699,1,28,1,185,144,10401⟩
def plan12015:Page:=⟨52000,17068,339692,15,15,34217437,1256,46699,1,28,1,129,101,10401⟩
def plan12016:Page:=⟨88021,28892,600000,16,16,34214537,1256,46699,1,50,2,128,100,17605⟩
def plan16601:Page:=⟨37000,12145,266925,1,3,36129549,1256,46699,1,16,2,511,399,7401⟩
def plan16604:Page:=⟨37000,12145,279536,4,6,36120849,1256,46699,1,18,2,335,261,7401⟩
def plan16607:Page:=⟨37000,12145,279536,7,9,36112149,1256,46699,1,18,2,200,156,7401⟩
def plan16610:Page:=⟨52000,17068,375138,10,11,36106349,1256,46699,1,28,2,284,222,10401⟩
def plan16612:Page:=⟨37000,12145,254314,12,12,36103449,1256,46699,1,20,2,209,163,7401⟩
def plan16613:Page:=⟨37000,12145,254314,13,13,36100549,1256,46699,1,20,2,171,133,7401⟩
def plan16614:Page:=⟨37000,12145,254314,14,14,36097649,1256,46699,1,20,1,180,140,7401⟩
def plan16615:Page:=⟨37000,12145,254314,15,15,36094749,1256,46699,1,20,1,144,112,7401⟩
def plan16616:Page:=⟨37000,12145,254314,16,16,36091849,1256,46699,1,22,1,107,84,7401⟩
def plan20001:Page:=⟨37000,12145,266925,1,3,38945516,1256,46699,1,18,2,625,488,7401⟩
def plan20004:Page:=⟨37000,12145,266925,4,6,38936816,1256,46699,1,18,2,450,351,7401⟩
def plan20007:Page:=⟨37000,12145,279536,7,9,38928116,1256,46699,1,20,2,301,235,7401⟩
def plan20010:Page:=⟨37000,12145,266925,10,11,38922316,1256,46699,1,20,2,287,224,7401⟩
def plan20012:Page:=⟨37000,12145,266925,12,13,38916516,1256,46699,1,22,2,202,158,7401⟩
def plan20014:Page:=⟨37000,12145,254314,14,14,38913616,1256,46699,1,22,2,235,184,7401⟩
def plan20015:Page:=⟨37000,12145,254314,15,15,38910716,1256,46699,1,22,2,200,156,7401⟩
def plan20016:Page:=⟨37000,12145,254314,16,16,38907816,1256,46699,1,22,2,166,129,7401⟩
def plan23001:Page:=⟨37000,12145,266925,1,3,43122535,1256,46699,1,20,2,776,605,7401⟩
def plan23004:Page:=⟨37000,12145,266925,4,6,43113835,1256,46699,1,20,2,590,460,7401⟩
def plan23007:Page:=⟨37000,12145,266925,7,9,43105135,1256,46699,1,22,2,427,333,7401⟩
def plan23010:Page:=⟨37000,12145,254314,10,11,43099335,1256,46699,1,22,2,419,327,7401⟩
def plan23012:Page:=⟨37000,12145,254314,12,13,43093535,1256,46699,1,22,2,335,261,7401⟩
def plan23014:Page:=⟨37000,12145,241704,14,14,43090635,1256,46699,1,24,2,361,282,7401⟩
def plan23015:Page:=⟨37000,12145,241704,15,15,43087735,1256,46699,1,24,2,327,255,7401⟩
def plan23016:Page:=⟨37000,12145,241704,16,16,43084835,1256,46699,1,24,2,291,227,7401⟩
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17.Grid
end
section
set_option linter.all false
set_option Elab.async false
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
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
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
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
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
end Page
end Iris71.Geo.Radial.Sextic
end
end
end
