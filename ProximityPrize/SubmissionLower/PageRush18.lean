-- Adapted for 71.19 from iwantaname21, PR 1027 (page evaluation).
import ProximityPrize.SubmissionLower.QuinticTopGridCPlans
import ProximityPrize.SubmissionLower.PricePages7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
/- Keep every original row and stop condition. The first disjunct tried
   below is the third disjunct of stampTest. Lazy evaluation avoids the
   second division when that comparison succeeds. -/
namespace Iris71.FastStamp18
def clamp19(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
theorem clamp19_min(x y:ℕ):clamp19 x y=min x y:=by
 change x-(x-y)=_
 omega
-- Evaluate a natural once before reusing it in the next comparison.
def force{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
theorem force_eq{α:Type}(x:ℕ)(f:ℕ→α):force x f=f x:=rfl
def up(x y:ℕ):=Nat.div (Nat.sub (Nat.add x y) 1) y
def maxFee19(x:ℕ):ℕ:=Nat.add 8900 (Nat.sub x 8900)
theorem maxFee19_eq(x:ℕ):maxFee19 x=max 8900 x:=by
 change 8900+(x-8900)=_
 omega
def sq19(x:ℕ):ℕ:=Nat.mul x x
theorem sq19_eq(x:ℕ):sq19 x=x^2:=by rw[pow_two]; rfl
def testEnd(D l q cross K edge target:ℕ):Bool:=
 Nat.blt D 2130706433 && Nat.ble l 1024 && Nat.blt q 10000 &&
 ((Nat.ble q 680 && Nat.blt 0 l && Nat.blt
  (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 (Nat.mul l l)))) (Nat.mul (Nat.mul 3 edge) 1024))
  (Nat.add (Nat.mul target 1024) (Nat.mul cross (Nat.mul (Nat.mul 5200 l) 1024)))) ||
  (Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 2000 l))) edge) target ||
  Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 1127 l))) (Nat.mul 3 edge)) target))
theorem testEnd_eq(D l q cross K edge target:ℕ):testEnd D l q cross K edge target =
 (decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
 (decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
  target*1024+cross*(5200*l*1024)) ||
  (decide (cross*(K*1024+2000*l)+edge<target) ||
  decide (cross*(K*1024+1127*l)+3*edge<target)))):=by
 unfold testEnd
 apply Bool.eq_iff_iff.mpr
 simp only[Nat.pow_two,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 <;>rfl
-- Read the low bits and the remaining word with the same powers of two
-- as the division and residue operations in the angle specification.
theorem lo1_eq(x:ℕ):Nat.land x 1=Nat.mod x 2:=Nat.and_two_pow_sub_one_eq_mod x 1
theorem hi1_eq(x:ℕ):Nat.shiftRight x 1=Nat.div x 2:=Nat.shiftRight_eq_div_pow x 1
theorem lo2_eq(x:ℕ):Nat.land x 3=Nat.mod x 4:=Nat.and_two_pow_sub_one_eq_mod x 2
theorem hi2_eq(x:ℕ):Nat.shiftRight x 2=Nat.div x 4:=Nat.shiftRight_eq_div_pow x 2
theorem lo3_eq(x:ℕ):Nat.land x 7=Nat.mod x 8:=Nat.and_two_pow_sub_one_eq_mod x 3
theorem hi3_eq(x:ℕ):Nat.shiftRight x 3=Nat.div x 8:=Nat.shiftRight_eq_div_pow x 3
theorem lo4_eq(x:ℕ):Nat.land x 15=Nat.mod x 16:=Nat.and_two_pow_sub_one_eq_mod x 4
theorem hi4_eq(x:ℕ):Nat.shiftRight x 4=Nat.div x 16:=Nat.shiftRight_eq_div_pow x 4
theorem lo5_eq(x:ℕ):Nat.land x 31=Nat.mod x 32:=Nat.and_two_pow_sub_one_eq_mod x 5
theorem hi5_eq(x:ℕ):Nat.shiftRight x 5=Nat.div x 32:=Nat.shiftRight_eq_div_pow x 5
theorem lo11_eq(x:ℕ):Nat.land x 2047=Nat.mod x 2048:=Nat.and_two_pow_sub_one_eq_mod x 11
theorem hi11_eq(x:ℕ):Nat.shiftRight x 11=Nat.div x 2048:=Nat.shiftRight_eq_div_pow x 11
def step19(z prior:Nat):Nat:=
 let w:=Nat.shiftRight z 11
 bif Nat.beq w 1 then 1 else bif Nat.beq prior 0 then w else
 let next:=Nat.sub (Nat.add (Nat.mul 2 (Nat.land z 2047)) 1) prior
 bif Nat.beq (Nat.land w 1) 0 then Nat.add (Nat.mul (Nat.shiftRight w 1) 2048) (Nat.sub next 1) else
 bif Nat.beq (Nat.land w 3) 1 then Nat.add (Nat.mul (Nat.shiftRight w 2) 2048) (Nat.sub next 2) else
 bif Nat.beq (Nat.land w 7) 3 then Nat.add (Nat.mul (Nat.shiftRight w 3) 2048) next else
 bif Nat.beq (Nat.land w 15) 7 then Nat.mul (Nat.shiftRight w 4) 2048 else
 bif Nat.beq (Nat.land w 31) 15 then Nat.add (Nat.mul (Nat.shiftRight w 5) 2048) (Nat.sub next 3) else Nat.shiftRight w 5
end Iris71.FastStamp18
namespace Iris71.Geo.Radial.Quintic.Page
namespace Rush18
open Iris71.FastStamp18
private theorem next19_eq(z prior:Nat):step19 z prior = advance z prior:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq,lo1_eq,hi1_eq,lo2_eq,hi2_eq,lo3_eq,hi3_eq,lo4_eq,hi4_eq,lo5_eq,hi5_eq,lo11_eq,hi11_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=sq19 l
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nam6 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=maxFee19 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (sq19 y))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq(a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nam6 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 simp only[pass,maxFee19_eq,sq19_eq]
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def bill(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=clamp19 (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 4 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject
private theorem bill_eq(a:Page)(i j m δ l:ℕ):bill a i j m δ l=a.slot i j m δ l:=by
 simp only[bill,force_eq,pass_eq,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def walk(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
 let cap:=clamp19 (Nat.sub a.D (Nat.mul 5 i)) (Nat.div (Nat.sub a.W i) 2)-j
 bif Nat.beq z 1 then bill a i j m cap 0
 else
  let δ:=clamp19 cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (bill a i j m δ l))
  (force (step19 z prior) fun t=>walk a i j n (m+a.step) t l)
theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
 simp only[walk,scan,force_eq,bill_eq,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-5*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,force_eq,walk_eq,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,force_eq,line_eq,ih] <;>rfl
end Rush18
theorem Stamped.run18{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 Stamped a i j v:=by
 rw[Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Quintic.Page
namespace Iris71.Geo.Radial.Quintic.Ternary.Page
namespace Rush18
open Iris71.FastStamp18
private theorem next19_eq(z prior:Nat):step19 z prior = advance z prior:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq,lo1_eq,hi1_eq,lo2_eq,hi2_eq,lo3_eq,hi3_eq,lo4_eq,hi4_eq,lo5_eq,hi5_eq,lo11_eq,hi11_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=sq19 l
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nam6 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=maxFee19 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (sq19 y))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq(a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nam6 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 simp only[pass,maxFee19_eq,sq19_eq]
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def bill(a:Page)(D T m l:ℕ):ℕ:=
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject
private theorem bill_eq(a:Page)(i j m l:ℕ):bill a (a.jetAt i j) (a.tagAt i j) m l=a.slot i j m l:=by
 simp only[bill,force_eq,pass_eq,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def rowTrace19(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
 bif Nat.beq z 1 then bill a i j m 0
 else
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (bill a i j m l))
  (force (step19 z prior) fun t=>rowTrace19 a i j n (m+a.step) t l)
theorem walk_eq(a:Page)(i j n m z prior:ℕ):
 rowTrace19 a (a.jetAt i j) (a.tagAt i j) n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
 simp only[rowTrace19,scan,force_eq,bill_eq,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-5*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force (a.jetAt i j) fun D=>force (a.tagAt i j) fun T=>force z fun z=>rowTrace19 a D T 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,force_eq,walk_eq,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,force_eq,line_eq,ih] <;>rfl
end Rush18
theorem Stamped.run18{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 Stamped a i j v:=by
 rw[Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Quintic.Ternary.Page
namespace Iris71.Geo.Radial.Sextic.Page
namespace Rush18
open Iris71.FastStamp18
private theorem next19_eq(z prior:Nat):step19 z prior = advance z prior:=by
 simp only[step19,advance,Bool.cond_eq_ite,Nat.beq_eq,lo1_eq,hi1_eq,lo2_eq,hi2_eq,lo3_eq,hi3_eq,lo4_eq,hi4_eq,lo5_eq,hi5_eq,lo11_eq,hi11_eq]<;>rfl
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=sq19 l
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nam6 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=maxFee19 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (sq19 y))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq(a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nam6 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 simp only[pass,maxFee19_eq,sq19_eq]
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def bill(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=clamp19 (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 5 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif pass a D T h l then
 bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject
private theorem bill_eq(a:Page)(i j m δ l:ℕ):bill a i j m δ l=a.slot i j m δ l:=by
 simp only[bill,force_eq,pass_eq,clamp19_min,Bool.cond_eq_ite,Nat.beq_eq]
 rfl
def walk(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
 let cap:=clamp19 (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)-j
 bif Nat.beq z 1 then bill a i j m cap 0
 else
  let δ:=clamp19 cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
  let l:=Nat.mod z 2048
  Nat.add (Nat.mul a.step (bill a i j m δ l))
  (force (step19 z prior) fun t=>walk a i j n (m+a.step) t l)
theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
 simp only[walk,scan,force_eq,bill_eq,next19_eq,Bool.cond_eq_ite,Nat.beq_eq,clamp19_min,ih]<;>rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
 let nx:=clamp19 a.di (a.stop-i)
 let ny:=clamp19 a.dj (clamp19 (a.D-6*i) ((a.W-i)/2)+1-j)
 Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
  (force (j+a.dj) fun j=>line a i j zs)
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only[line,row,force_eq,walk_eq,clamp19_min,ih] <;>rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only[table,rows,force_eq,line_eq,ih] <;>rfl
end Rush18
theorem Stamped.run18{a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
 Stamped a i j v:=by
 rw[Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Sextic.Page
