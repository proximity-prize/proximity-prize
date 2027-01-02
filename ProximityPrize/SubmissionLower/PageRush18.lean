import ProximityPrize.SubmissionLower.Bend7114
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
set_option synthInstance.maxHeartbeats 180000
set_option autoImplicit false
section
section
section
namespace ahk.Geo.ahm.ahl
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
def aPM:ℕ:=1000000000000000000000000000000000000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)) ||
   (decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)))
def anp(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-5*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+4*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else if aE7=0 then w else
  let next:=2*(z%2048)+1-aE7
  if w%2=0 then w/2*2048+(next-1) else
  if w%4=1 then w/4*2048+(next-2) else
  if w%8=3 then w/8*2048+next else
  if w%16=7 then w/16*2048 else
  if w%32=15 then w/32*2048+(next-3) else w/32
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  let cap:=min (a.D-5*i) ((a.W-i)/2)-j
  if z=1 then anp a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*anp a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.ahl
end
section
namespace ahk.Geo.ahm.dRh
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
def aPM:ℕ:=1000000000000000000000000000000000000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)) ||
   (decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)))
def anp(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-6*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else if aE7=0 then w else
  let next:=2*(z%2048)+1-aE7
  if w%2=0 then w/2*2048+(next-1) else
  if w%4=1 then w/4*2048+(next-2) else
  if w%8=3 then w/8*2048+next else
  if w%16=7 then w/16*2048 else
  if w%32=15 then w/32*2048+(next-3) else w/32
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  let cap:=min (a.D-6*i) ((a.W-i)/2)-j
  if z=1 then anp a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*anp a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.dRh
end
end
end
section
set_option autoImplicit false
section
namespace ahk.Geo.ahm.ahl.d32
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
def aPM:ℕ:=1000000000000000000000000000000000000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)) ||
   (decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)))
def cap(a:Page)(i:ℕ):=min (a.D-5*i) ((a.W-i)/2)
def u8w(a:Page)(i j:ℕ):=
 min (a.W-i) (a.D-5*i+a.cap i)-2*j+(a.cap i-2*j)
def gbv(a:Page)(i j:ℕ):=
 a.D-5*i+4*min (a.W-i) (a.D-5*i+a.cap i)+3*a.cap i-15*j
def nTj(a:Page)(i j:ℕ):=
 let g:=a.u8w i j
 a.B+a.hi*(g-i)-a.lo*(i-g)
def anp(a:Page)(i j m l:ℕ):ℕ:=
 let D:=a.gbv i j
 let T:=a.nTj i j
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else if aE7=0 then w else
  let next:=2*(z%2048)+1-aE7
  if w%2=0 then w/2*2048+(next-1) else
  if w%4=1 then w/4*2048+(next-2) else
  if w%8=3 then w/8*2048+next else
  if w%16=7 then w/16*2048 else
  if w%32=15 then w/32*2048+(next-3) else w/32
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  if z=1 then anp a i j m 0
  else a.step*anp a i j m (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.ahl.d32
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
def rxg:Page:=⟨52000,17068,375138,1,3,34252237,1336,46699,1,22,4,555,433,10401⟩
def rxh:Page:=⟨52000,17068,392861,4,6,34243537,1336,46699,1,25,2,430,335,10401⟩
def rxi:Page:=⟨52000,17068,392861,7,9,34234837,1336,46699,1,25,2,238,186,10401⟩
def rxj:Page:=⟨52000,17068,375138,10,11,34229037,1336,46699,1,25,2,214,167,10401⟩
def rxk:Page:=⟨52000,17068,357415,12,12,34226137,1336,46699,1,28,2,245,191,10401⟩
def rxl:Page:=⟨52000,17068,357415,13,13,34223237,1336,46699,1,28,2,192,150,10401⟩
def rxm:Page:=⟨52000,17068,357415,14,14,34220337,1336,46699,1,28,1,185,144,10401⟩
def rxn:Page:=⟨52000,17068,339692,15,15,34217437,1336,46699,1,28,1,129,101,10401⟩
def rxo:Page:=⟨88021,28892,600000,16,16,34214537,1336,46699,1,50,2,128,100,17605⟩
def rxs:Page:=⟨37000,12145,266925,1,3,36129549,1336,46699,1,16,2,511,399,7401⟩
def rxt:Page:=⟨37000,12145,279536,4,6,36120849,1336,46699,1,18,2,335,261,7401⟩
def rxu:Page:=⟨37000,12145,279536,7,9,36112149,1336,46699,1,18,2,200,156,7401⟩
def rxv:Page:=⟨52000,17068,375138,10,11,36106349,1336,46699,1,28,2,284,222,10401⟩
def rxw:Page:=⟨37000,12145,254314,12,12,36103449,1336,46699,1,20,2,209,163,7401⟩
def rxx:Page:=⟨37000,12145,254314,13,13,36100549,1336,46699,1,20,2,171,133,7401⟩
def rxy:Page:=⟨37000,12145,254314,14,14,36097649,1336,46699,1,20,1,180,140,7401⟩
def rxz:Page:=⟨37000,12145,254314,15,15,36094749,1336,46699,1,20,1,144,112,7401⟩
def rxA:Page:=⟨37000,12145,254314,16,16,36091849,1336,46699,1,22,1,107,84,7401⟩
def rxE:Page:=⟨37000,12145,266925,1,3,38945516,1336,46699,1,18,2,625,488,7401⟩
def rxF:Page:=⟨37000,12145,266925,4,6,38936816,1336,46699,1,18,2,450,351,7401⟩
def rxG:Page:=⟨37000,12145,279536,7,9,38928116,1336,46699,1,20,2,301,235,7401⟩
def rxH:Page:=⟨37000,12145,266925,10,11,38922316,1336,46699,1,20,2,287,224,7401⟩
def rxI:Page:=⟨37000,12145,266925,12,13,38916516,1336,46699,1,22,2,202,158,7401⟩
def rxJ:Page:=⟨37000,12145,254314,14,14,38913616,1336,46699,1,22,2,235,184,7401⟩
def rxK:Page:=⟨37000,12145,254314,15,15,38910716,1336,46699,1,22,2,200,156,7401⟩
def rxL:Page:=⟨37000,12145,254314,16,16,38907816,1336,46699,1,22,2,166,129,7401⟩
def rxP:Page:=⟨37000,12145,266925,1,3,43122535,1336,46699,1,20,2,776,605,7401⟩
def rxQ:Page:=⟨37000,12145,266925,4,6,43113835,1336,46699,1,20,2,590,460,7401⟩
def rxR:Page:=⟨37000,12145,266925,7,9,43105135,1336,46699,1,22,2,427,333,7401⟩
def rxS:Page:=⟨37000,12145,254314,10,11,43099335,1336,46699,1,22,2,419,327,7401⟩
def rxT:Page:=⟨37000,12145,254314,12,13,43093535,1336,46699,1,22,2,335,261,7401⟩
def rxU:Page:=⟨37000,12145,241704,14,14,43090635,1336,46699,1,24,2,361,282,7401⟩
def rxV:Page:=⟨37000,12145,241704,15,15,43087735,1336,46699,1,24,2,327,255,7401⟩
def rxW:Page:=⟨37000,12145,241704,16,16,43084835,1336,46699,1,24,2,291,227,7401⟩
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
end
section
-- Adapted for 71.20 via Harry0597, PR 1031, from iwantaname21, PR 1027 (page evaluation).
set_option autoImplicit false
/- Keep every original row and stop condition. The first disjunct tried
   below is the third disjunct of stampTest. Lazy evaluation avoids the
   second division when that comparison succeeds. -/
namespace ahk.nTd
def clamp19(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
theorem clamp19_min(x y:ℕ):clamp19 x y=min x y:=by
 change x-(x-y)=_
 omega
-- Evaluate a natural once before reusing it in the next comparison.
def force{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
theorem nTf{α:Type}(x:ℕ)(f:ℕ→α):force x f=f x:=rfl
def up(x y:ℕ):=Nat.div (Nat.sub (Nat.add x y) 1) y
def nTk(D l q cross K edge target:ℕ):Bool:=
 Nat.blt D 2130706433 && Nat.ble l 1024 && Nat.blt q 10000 &&
 ((Nat.ble q 680 && Nat.blt 0 l && Nat.blt
  (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 (Nat.mul l l)))) (Nat.mul (Nat.mul 3 edge) 1024))
  (Nat.add (Nat.mul target 1024) (Nat.mul cross (Nat.mul (Nat.mul 5200 l) 1024)))) ||
  (Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 2000 l))) edge) target ||
  Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 1127 l))) (Nat.mul 3 edge)) target))
theorem nTl(D l q cross K edge target:ℕ):nTk D l q cross K edge target =
 (decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
 (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
  target*1024+cross*(5200*l*1024)) ||
  (decide (cross*(K*1024+2000*l)+edge<target) ||
  decide (cross*(K*1024+1127*l)+3*edge<target)))):=by
 unfold nTk
 apply Bool.eq_iff_iff.mpr
 simp only[Nat.pow_two,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 <;>rfl
def step19(z aE7:Nat):Nat:=
 let w:=Nat.div z 2048
 bif Nat.beq w 1 then 1 else bif Nat.beq aE7 0 then w else
 let next:=Nat.sub (Nat.add (Nat.mul 2 (Nat.mod z 2048)) 1) aE7
 bif Nat.beq (Nat.mod w 2) 0 then Nat.add (Nat.mul (Nat.div w 2) 2048) (Nat.sub next 1) else
 bif Nat.beq (Nat.mod w 4) 1 then Nat.add (Nat.mul (Nat.div w 4) 2048) (Nat.sub next 2) else
 bif Nat.beq (Nat.mod w 8) 3 then Nat.add (Nat.mul (Nat.div w 8) 2048) next else
 bif Nat.beq (Nat.mod w 16) 7 then Nat.mul (Nat.div w 16) 2048 else
 bif Nat.beq (Nat.mod w 32) 15 then Nat.add (Nat.mul (Nat.div w 32) 2048) (Nat.sub next 3) else Nat.div w 32
end ahk.nTd
namespace ahk.Geo.ahm.ahl.Page
namespace nTe
open ahk.nTd
private theorem next19_eq(z aE7:Nat):step19 z aE7 = advance z aE7:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (bee a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 nTk D l q cross K edge target
private theorem nTg(a:Page)(D T m l:ℕ):pass a D T m l=a.kgt D T m l:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=nTf q (fun q=>nTk D l q cross (max 8900 (kcV (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (nTl D l q cross K edge target)
private def aav(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=clamp19 (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 4 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else aPM
private theorem biB(a:Page)(i j m δ l:ℕ):aav a i j m δ l=a.anp i j m δ l:=by
 simp only[aav,nTf,nTg,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def bfx(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
 let cap:=clamp19 (Nat.sub a.D (Nat.mul 5 i)) (Nat.div (Nat.sub a.W i) 2)-j
 bif Nat.beq z 1 then aav a i j m cap 0
 else
  let δ:=clamp19 cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (aav a i j m δ l))
  (force (step19 z aE7) fun t=>bfx a i j n (m+a.step) t l)
theorem nTb(a:Page)(i j n m z aE7:ℕ):bfx a i j n m z aE7=a.scan i j n m z aE7:=by
 induction n generalizing m z aE7 with
 | zero=>rfl
 | succ n ih=>
 simp only[bfx,scan,nTf,biB,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-5*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force z fun z=>bfx a i j 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem aij(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,nTf,nTb,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem nTi(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,nTf,aij,ih] <;>rfl
end nTe
theorem d06.nTh{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:nTe.table a i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 d06 a i j v:=by
 rw[nTe.nTi] at ht
 exact d06.gather w ht
end ahk.Geo.ahm.ahl.Page
namespace ahk.Geo.ahm.ahl.d32.Page
namespace nTe
open ahk.nTd
private theorem next19_eq(z aE7:Nat):step19 z aE7 = advance z aE7:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (bee a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 nTk D l q cross K edge target
private theorem nTg(a:Page)(D T m l:ℕ):pass a D T m l=a.kgt D T m l:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=nTf q (fun q=>nTk D l q cross (max 8900 (kcV (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (nTl D l q cross K edge target)
private def aav(a:Page)(D T m l:ℕ):ℕ:=
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else aPM
private theorem biB(a:Page)(i j m l:ℕ):aav a (a.gbv i j) (a.nTj i j) m l=a.anp i j m l:=by
 simp only[aav,nTf,nTg,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def rowTrace19(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
 bif Nat.beq z 1 then aav a i j m 0
 else
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (aav a i j m l))
  (force (step19 z aE7) fun t=>rowTrace19 a i j n (m+a.step) t l)
theorem nTb(a:Page)(i j n m z aE7:ℕ):
 rowTrace19 a (a.gbv i j) (a.nTj i j) n m z aE7=a.scan i j n m z aE7:=by
 induction n generalizing m z aE7 with
 | zero=>rfl
 | succ n ih=>
 simp only[rowTrace19,scan,nTf,biB,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-5*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force (a.gbv i j) fun D=>force (a.nTj i j) fun T=>force z fun z=>rowTrace19 a D T 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem aij(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,nTf,nTb,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem nTi(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,nTf,aij,ih] <;>rfl
end nTe
theorem d06.nTh{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:nTe.table a i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 d06 a i j v:=by
 rw[nTe.nTi] at ht
 exact d06.gather w ht
end ahk.Geo.ahm.ahl.d32.Page
namespace ahk.Geo.ahm.dRh.Page
namespace nTe
open ahk.nTd
private theorem next19_eq(z aE7:Nat):step19 z aE7 = advance z aE7:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (bee a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 nTk D l q cross K edge target
private theorem nTg(a:Page)(D T m l:ℕ):pass a D T m l=a.kgt D T m l:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=nTf q (fun q=>nTk D l q cross (max 8900 (kcV (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (nTl D l q cross K edge target)
private def aav(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=clamp19 (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 5 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else aPM
private theorem biB(a:Page)(i j m δ l:ℕ):aav a i j m δ l=a.anp i j m δ l:=by
 simp only[aav,nTf,nTg,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def bfx(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
 let cap:=clamp19 (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)-j
 bif Nat.beq z 1 then aav a i j m cap 0
 else
  let δ:=clamp19 cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (aav a i j m δ l))
  (force (step19 z aE7) fun t=>bfx a i j n (m+a.step) t l)
theorem nTb(a:Page)(i j n m z aE7:ℕ):bfx a i j n m z aE7=a.scan i j n m z aE7:=by
 induction n generalizing m z aE7 with
 | zero=>rfl
 | succ n ih=>
 simp only[bfx,scan,nTf,biB,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-6*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force z fun z=>bfx a i j 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem aij(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,nTf,nTb,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem nTi(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,nTf,aij,ih] <;>rfl
end nTe
theorem d06.nTh{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:nTe.table a i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 d06 a i j v:=by
 rw[nTe.nTi] at ht
 exact d06.gather w ht
end ahk.Geo.ahm.dRh.Page
end
