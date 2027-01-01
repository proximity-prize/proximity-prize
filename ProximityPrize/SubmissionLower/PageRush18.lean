import ProximityPrize.SubmissionLower.PricePages7114
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
/- Each certificate retains its original row and stop checks. The last
   disjunct of stampTest is tried first. In the range q ≤ 680 the maximum
   appearing there is 8900. The guarded branch proves the range by a
   multiplication, with the complete test kept for other inputs. -/
namespace Iris71.FastStamp18
-- Evaluate a natural once before reusing it in the next comparison.
def force {α:Type} (x:ℕ) (f:ℕ→α) : α:=Nat.casesOn (Nat.add x 1) (f 0) f
theorem force_eq {α:Type} (x:ℕ) (f:ℕ→α) : force x f=f x:=rfl
def up(x y:ℕ):=Nat.div (Nat.sub (Nat.add x y) 1) y
def testEnd (D l q cross K edge target:ℕ):Bool:=
 Nat.blt D 2130706433 && Nat.ble l 1024 && Nat.blt q 10000 &&
  ((Nat.ble q 680 && Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 (Nat.mul l l)))) (Nat.mul (Nat.mul 3 edge) 1024))
    (Nat.add (Nat.mul target 1024) (Nat.mul cross (Nat.mul (Nat.mul 5200 l) 1024)))) ||
   (Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 1127 l))) (Nat.mul 3 edge)) target))

theorem testEnd_eq (D l q cross K edge target:ℕ):testEnd D l q cross K edge target =
 (decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))):=by
 unfold testEnd
 rw [Bool.or_comm (_ && _)]
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.pow_two,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 <;>rfl
-- The same minimum as in the page specification, using only natural subtraction.
def minFast(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
theorem minFast_eq(x y:ℕ):minFast x y=min x y:=by
 change x-(x-y)=_
 omega
def nextAngle(z prior:ℕ):ℕ:=
 let w:=Nat.div z 2048
 bif Nat.beq w 1 then 1 else bif Nat.beq prior 0 then w else
  let next:=Nat.sub (Nat.add (Nat.mul 2 (Nat.mod z 2048)) 1) prior
  bif Nat.beq (Nat.mod w 2) 0 then Nat.add (Nat.mul (Nat.div w 2) 2048) (Nat.sub next 1) else
  bif Nat.beq (Nat.mod w 4) 1 then Nat.add (Nat.mul (Nat.div w 4) 2048) (Nat.sub next 2) else
  bif Nat.beq (Nat.mod w 8) 3 then Nat.add (Nat.mul (Nat.div w 8) 2048) next else
  bif Nat.beq (Nat.mod w 16) 7 then Nat.mul (Nat.div w 16) 2048 else
  bif Nat.beq (Nat.mod w 32) 15 then Nat.add (Nat.mul (Nat.div w 32) 2048) (Nat.sub next 3) else Nat.div w 32
theorem eq_bif {α:Type}(x y:ℕ)(a b:α): (bif Nat.beq x y then a else b)=(if x=y then a else b):=by
 have h (u:Bool) : (bif u then a else b)=(if u=true then a else b):=by cases u<;>rfl
 simp only [h,Nat.beq_eq]
-- This comparison implies the ceiling of the original ratio is at most 680.
def gated (h D m l:ℕ):Bool:=
 Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nai4 h)) 10000000) D)
   (Nat.sub 1048576 (Nat.mul l l))) (Nat.mul 195984693188634869760 m)

private theorem up_bound (x y k:ℕ)(h:x≤k*y):up x y≤k:=by
 change (x+y-1)/y ≤ k
 by_cases hy:y=0
 · simp [hy]
 rw [←Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
 omega

theorem gated_bound (h D m l:ℕ)(hg:gated h D m l=true) :
 up ((10002+nai4 h)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)≤680:=by
 apply up_bound
 have hf:=Nat.ble_eq.mp hg
 have ha(x d r:ℕ) : x*1000*d*r*10000=x*10000000*d*r:=by
  rw [Nat.mul_right_comm (x*1000*d),Nat.mul_right_comm (x*1000),Nat.mul_assoc x 1000 10000]
 have hb(x:ℕ) : 680*(129*2130706433*x*1024^2)=195984693188634869760*x:=by
  rw [Nat.mul_right_comm (129*2130706433) x,← Nat.mul_assoc]
 rw [ha,hb,Nat.pow_two l]
 exact hf

theorem fixed_rate(q:ℕ)(hq:q≤680):
 max 8900 (up (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))=8900:=by
 apply max_eq_left
 apply up_bound
 rw [Nat.pow_two,←Nat.mul_assoc 8900]
 have hx:9320≤10000-q:=by omega
 have hy:=Nat.mul_le_mul_right (10000-q) (Nat.mul_le_mul_left 8900 hx)
 omega

def low (M D T m l:ℕ):Bool:=
 let target:=Nat.mul (Nat.mul (Nat.mul M m) m) 1048576000
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.add T 1) m) 1048576000
 Nat.blt D 2130706433 && Nat.ble l 1024 &&
  ((Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 (Nat.mul l l)))) (Nat.mul edge 3072))
    (Nat.add (Nat.mul target 1024) (Nat.mul cross (Nat.mul 5324800 l)))) ||
   (Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 1127 l))) (Nat.mul 3 edge)) target))

theorem low_eq(M D T m l q:ℕ)(hq:q≤680):
 low M D T m l =
 testEnd D l q (D*T*(1024-l)) 8900 ((T+1)*m*1000*1024^2) (M*m*m*1000*1024^2):=by
 have h₁:Nat.blt q 10000=true:=Nat.blt_eq.mpr (by omega)
 have h₂:Nat.ble q 680=true:=Nat.ble_eq.mpr hq
 have ha (x:ℕ):x*1000*1024^2=x*1048576000:=by rw[Nat.mul_assoc]
 have hb (x:ℕ):Nat.mul (Nat.mul 3 x) 1024=Nat.mul x 3072:=by
  change 3*x*1024=x*3072
  rw[Nat.mul_comm 3,Nat.mul_assoc]
 have hc (x:ℕ):Nat.mul (Nat.mul 5200 x) 1024=Nat.mul 5324800 x:=by
  change 5200*x*1024=5324800*x
  rw [Nat.mul_right_comm]
 simp only [low,testEnd,h₁,h₂,Bool.and_true,Bool.true_and,ha,hb,hc] <;>rfl
theorem byGate (s f g:Bool)(h:s=true→f=g): (bif s then f else g)=g:=by
 cases s
 · rfl
 · exact h rfl
end Iris71.FastStamp18
namespace Iris71.Geo.Radial.Quintic.Page
namespace Rush18
open Iris71.FastStamp18
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nai4 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq (a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def fastPass(a:Page)(D T m l:ℕ):Bool:=
 bif gated a.top D m l then low a.M D T m l else pass a D T m l
private theorem fastPass_eq(a:Page)(D T m l:ℕ): fastPass a D T m l=a.stampTest D T m l:=by
 refine (byGate (gated a.top D m l) (low a.M D T m l) (pass a D T m l) ?_).trans (pass_eq ..)
 intro eq
 refine Eq.trans ?_ (pass_eq a D T m l).symm
 ·
  let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y:=10000-q
  let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target:=a.M*m*m*1000*1024^2
  let cross:=D*T*(1024-l)
  let edge:=(T+1)*m*1000*1024^2
  have hq:q≤680:=gated_bound _ _ _ _ eq
  have hk:K=8900:=fixed_rate q hq
  exact (low_eq a.M D T m l q hq).trans ((congrArg (fun k=>testEnd D l q cross k edge target) hk.symm).trans
   (testEnd_eq D l q cross K edge target))
private def bill (a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=minFast (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 4 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif fastPass a D T h l then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject

private theorem bill_eq(a:Page)(i j m δ l:ℕ):bill a i j m δ l=a.slot i j m δ l:=by
 simp only [bill,minFast_eq,force_eq,fastPass_eq,eq_bif,Bool.cond_eq_ite,Nat.beq_eq]
 rfl

private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,eq_bif] <;> rfl
def walk(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
  let cap:=Nat.sub (minFast (Nat.sub a.D (Nat.mul 5 i)) (Nat.div (Nat.sub a.W i) 2)) j
  bif Nat.beq z 1 then bill a i j m cap 0
  else
   let δ:=minFast cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
   let l:=Nat.mod z 2048
   Nat.add (Nat.mul a.step (bill a i j m δ l))
    (force (nextAngle z prior) fun t=>walk a i j n (Nat.add m a.step) t l)

theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  simp only [walk,scan,minFast_eq,force_eq,bill_eq,ih,eq_bif,next_eq] <;> rfl

def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=minFast a.di (a.stop-i)
  let ny:=minFast a.dj (minFast (a.D-5*i) ((a.W-i)/2)+1-j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
    (force (j+a.dj) fun j=>line a i j zs)

theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [line,row,minFast_eq,force_eq,walk_eq,ih] <;>rfl

def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [table,rows,force_eq,line_eq,ih] <;>rfl

end Rush18
theorem Stamped.run18 {a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤i+a.di*w.length):
 Stamped a i j v:=by
 rw [Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Quintic.Page

namespace Iris71.Geo.Radial.Quintic.Ternary.Page
namespace Rush18
open Iris71.FastStamp18
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nai4 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq (a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def fastPass(a:Page)(D T m l:ℕ):Bool:=
 bif gated a.top D m l then low a.M D T m l else pass a D T m l
private theorem fastPass_eq(a:Page)(D T m l:ℕ): fastPass a D T m l=a.stampTest D T m l:=by
 refine (byGate (gated a.top D m l) (low a.M D T m l) (pass a D T m l) ?_).trans (pass_eq ..)
 intro eq
 refine Eq.trans ?_ (pass_eq a D T m l).symm
 ·
  let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y:=10000-q
  let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target:=a.M*m*m*1000*1024^2
  let cross:=D*T*(1024-l)
  let edge:=(T+1)*m*1000*1024^2
  have hq:q≤680:=gated_bound _ _ _ _ eq
  have hk:K=8900:=fixed_rate q hq
  exact (low_eq a.M D T m l q hq).trans ((congrArg (fun k=>testEnd D l q cross k edge target) hk.symm).trans
   (testEnd_eq D l q cross K edge target))
private def bill (a:Page)(i j m l:ℕ):ℕ:=
 let D:=a.jetAt i j
 let T:=a.tagAt i j
 let h:=Nat.add (Nat.add a.cut m) 1
 bif fastPass a D T h l then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject

private theorem bill_eq(a:Page)(i j m l:ℕ):bill a i j m l=a.slot i j m l:=by
 simp only [bill,minFast_eq,force_eq,fastPass_eq,eq_bif,Bool.cond_eq_ite,Nat.beq_eq]
 rfl

private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,eq_bif] <;> rfl
def walk(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
  bif Nat.beq z 1 then bill a i j m 0
  else
   let l:=Nat.mod z 2048
   Nat.add (Nat.mul a.step (bill a i j m l))
    (force (nextAngle z prior) fun t=>walk a i j n (Nat.add m a.step) t l)

theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  simp only [walk,scan,minFast_eq,force_eq,bill_eq,ih,eq_bif,next_eq] <;> rfl

def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=minFast a.di (a.stop-i)
  let ny:=minFast a.dj (minFast (a.D-5*i) ((a.W-i)/2)+1-j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
    (force (j+a.dj) fun j=>line a i j zs)

theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [line,row,minFast_eq,force_eq,walk_eq,ih] <;>rfl

def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [table,rows,force_eq,line_eq,ih] <;>rfl

end Rush18
theorem Stamped.run18 {a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤i+a.di*w.length):
 Stamped a i j v:=by
 rw [Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Quintic.Ternary.Page

namespace Iris71.Geo.Radial.Sextic.Page
namespace Rush18
open Iris71.FastStamp18
private def pass(a:Page)(D T m l:ℕ):Bool:=
 let sq:=l^2
 let den:=Nat.mul (Nat.mul 274861129857 m) 1048576
 let q:=up (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 10002 (nai4 a.top)) 1000) D) (Nat.sub 1048576 sq)) 10000) den
 force q fun q=>
 let y:=Nat.sub 10000 q
 let K:=max 8900 (up (Nat.mul 10000 (Nat.add 40000000 (Nat.mul 4001 y))) (y^2))
 let target:=Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) 1048576
 let cross:=Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
 let edge:=Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) 1048576
 testEnd D l q cross K edge target
private theorem pass_eq (a:Page)(D T m l:ℕ):pass a D T m l=a.stampTest D T m l:=by
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 have hf:=force_eq q (fun q=>testEnd D l q cross (max 8900 (divUp (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))) edge target)
 exact hf.trans (testEnd_eq D l q cross K edge target)
private def fastPass(a:Page)(D T m l:ℕ):Bool:=
 bif gated a.top D m l then low a.M D T m l else pass a D T m l
private theorem fastPass_eq(a:Page)(D T m l:ℕ): fastPass a D T m l=a.stampTest D T m l:=by
 refine (byGate (gated a.top D m l) (low a.M D T m l) (pass a D T m l) ?_).trans (pass_eq ..)
 intro eq
 refine Eq.trans ?_ (pass_eq a D T m l).symm
 ·
  let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y:=10000-q
  let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target:=a.M*m*m*1000*1024^2
  let cross:=D*T*(1024-l)
  let edge:=(T+1)*m*1000*1024^2
  have hq:q≤680:=gated_bound _ _ _ _ eq
  have hk:K=8900:=fixed_rate q hq
  exact (low_eq a.M D T m l q hq).trans ((congrArg (fun k=>testEnd D l q cross k edge target) hk.symm).trans
   (testEnd_eq D l q cross K edge target))
private def bill (a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j
 let y:=Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
 let g:=minFast (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
 force (Nat.add x (Nat.mul 5 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 let h:=Nat.add (Nat.add a.cut m) 1
 bif fastPass a D T h l then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l) (Nat.mul (Nat.add T 1) 1048576)
 else reject

private theorem bill_eq(a:Page)(i j m δ l:ℕ):bill a i j m δ l=a.slot i j m δ l:=by
 simp only [bill,minFast_eq,force_eq,fastPass_eq,eq_bif,Bool.cond_eq_ite,Nat.beq_eq]
 rfl

private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,eq_bif] <;> rfl
def walk(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,m,z,prior=>
  let cap:=Nat.sub (minFast (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)) j
  bif Nat.beq z 1 then bill a i j m cap 0
  else
   let δ:=minFast cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
   let l:=Nat.mod z 2048
   Nat.add (Nat.mul a.step (bill a i j m δ l))
    (force (nextAngle z prior) fun t=>walk a i j n (Nat.add m a.step) t l)

theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  simp only [walk,scan,minFast_eq,force_eq,bill_eq,ih,eq_bif,next_eq] <;> rfl

def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=minFast a.di (a.stop-i)
  let ny:=minFast a.dj (minFast (a.D-6*i) ((a.W-i)/2)+1-j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
    (force (j+a.dj) fun j=>line a i j zs)

theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [line,row,minFast_eq,force_eq,walk_eq,ih] <;>rfl

def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [table,rows,force_eq,line_eq,ih] <;>rfl

end Rush18
theorem Stamped.run18 {a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤i+a.di*w.length):
 Stamped a i j v:=by
 rw [Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Sextic.Page

