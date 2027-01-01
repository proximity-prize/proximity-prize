import ProximityPrize.SubmissionLower.PricePages7114
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
namespace Iris71.FastStamp18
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
def nextAngle(z prior:ℕ):ℕ:=
 force (Nat.shiftRight z 11) fun w=>
 bif Nat.beq w 1 then 1 else bif Nat.beq prior 0 then w else
  force (Nat.sub (Nat.add (Nat.mul 2 (Nat.mod z 2048)) 1) prior) fun next=>
  bif Nat.beq (Nat.mod w 2) 0 then Nat.add (Nat.mul (Nat.shiftRight w 1) 2048) (Nat.sub next 1) else
  bif Nat.beq (Nat.mod w 4) 1 then Nat.add (Nat.mul (Nat.shiftRight w 2) 2048) (Nat.sub next 2) else
  bif Nat.beq (Nat.mod w 8) 3 then Nat.add (Nat.mul (Nat.shiftRight w 3) 2048) next else
  bif Nat.beq (Nat.mod w 16) 7 then Nat.mul (Nat.shiftRight w 4) 2048 else
  bif Nat.beq (Nat.mod w 32) 15 then Nat.add (Nat.mul (Nat.shiftRight w 5) 2048) (Nat.sub next 3) else Nat.shiftRight w 5
theorem eq_bif {α:Type}(x y:ℕ)(a b:α): (bif Nat.beq x y then a else b)=(if x=y then a else b):=by
 have h (u:Bool) : (bif u then a else b)=(if u=true then a else b):=by cases u<;>rfl
 simp only [h,Nat.beq_eq]
theorem shr11(z:ℕ):Nat.shiftRight z 11=Nat.div z 2048:=Nat.shiftRight_eq_div_pow z 11
theorem shr1(z:ℕ):Nat.shiftRight z 1=Nat.div z 2:=Nat.shiftRight_eq_div_pow z 1
theorem shr2(z:ℕ):Nat.shiftRight z 2=Nat.div z 4:=Nat.shiftRight_eq_div_pow z 2
theorem shr3(z:ℕ):Nat.shiftRight z 3=Nat.div z 8:=Nat.shiftRight_eq_div_pow z 3
theorem shr4(z:ℕ):Nat.shiftRight z 4=Nat.div z 16:=Nat.shiftRight_eq_div_pow z 4
theorem shr5(z:ℕ):Nat.shiftRight z 5=Nat.div z 32:=Nat.shiftRight_eq_div_pow z 5
def gatedK (kTop D m l:ℕ):Bool:=
 Nat.ble (Nat.mul (Nat.mul kTop D) (Nat.sub 1048576 (Nat.mul l l))) (Nat.mul 0xa9fd580156a800000 m)
def gatedD (kTopD m l:ℕ):Bool:=
 Nat.ble (Nat.mul kTopD (Nat.sub 1048576 (Nat.mul l l))) (Nat.mul 0xa9fd580156a800000 m)
theorem gatedD_eq (kTop D m l:ℕ):gatedD (Nat.mul kTop D) m l = gatedK kTop D m l := rfl
def gated (h D m l:ℕ):Bool:=
 gatedK (Nat.mul 10000000 (Nat.add 10002 (nai4 h))) D m l
private theorem up_bound (x y k:ℕ)(h:x≤k*y):up x y≤k:=by
 change (x+y-1)/y ≤ k
 by_cases hy:y=0
 · simp [hy]
 rw [←Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
 omega
theorem gated_bound (h D m l:ℕ)(hg:gated h D m l=true) :
 up ((10002+nai4 h)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)≤680:=by
 apply up_bound
 have hf:=(Nat.ble_eq.mp (by unfold gated gatedK at hg; exact hg))
 change 10000000 * (10002 + nai4 h) * D * (1048576 - l * l) ≤ 0xa9fd580156a800000 * m at hf
 rw[Nat.mul_comm 10000000] at hf
 have ha(x d r:ℕ) : x*1000*d*r*10000=x*10000000*d*r:=by
  rw [Nat.mul_right_comm (x*1000*d),Nat.mul_right_comm (x*1000),Nat.mul_assoc x 1000 10000]
 have hb(x:ℕ) : 680*(129*2130706433*x*1024^2)=0xa9fd580156a800000*x:=by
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
private def lowCore (dOk:Bool)(target cross edge l:ℕ):Bool:=
 dOk && Nat.ble l 1024 &&
  ((Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 (Nat.mul l l)))) (Nat.mul edge 3072))
    (Nat.add (Nat.mul target 1024) (Nat.mul cross (Nat.mul 5324800 l)))) ||
   (Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 1127 l))) (Nat.mul 3 edge)) target))
private def lowGen (C M D T m l:ℕ):Bool:=
 force (Nat.mul C (Nat.mul (Nat.mul M m) m)) fun target=>
 force (Nat.mul (Nat.mul D T) (Nat.sub 1024 l)) fun cross=>
 force (Nat.mul C (Nat.mul (Nat.add T 1) m)) fun edge=>
 lowCore (Nat.blt D 2130706433) target cross edge l
def low (M D T m l:ℕ):Bool:=lowGen 1048576000 M D T m l
def lowD (dOk:Bool)(M1048 DT edgeBase m l:ℕ):Bool:=
 force (Nat.mul (Nat.mul M1048 m) m) fun target=>
 force (Nat.mul DT (Nat.sub 1024 l)) fun cross=>
 force (Nat.mul edgeBase m) fun edge=>
 lowCore dOk target cross edge l
private theorem lowD_eq_gen(C M D T m l:ℕ):
 lowD (Nat.blt D 2130706433) (Nat.mul C M) (Nat.mul D T) (Nat.mul C (Nat.add T 1)) m l =
 lowGen C M D T m l := by
 have h1:Nat.mul (Nat.mul (Nat.mul C M) m) m = Nat.mul C (Nat.mul (Nat.mul M m) m):=by
   change C * M * m * m = C * (M * m * m)
   rw [Nat.mul_assoc C M m, Nat.mul_assoc C (M * m) m]
 have h2:Nat.mul (Nat.mul C (Nat.add T 1)) m = Nat.mul C (Nat.mul (Nat.add T 1) m):=
   Nat.mul_assoc C (Nat.add T 1) m
 unfold lowD lowGen; simp only [force_eq]
 rw [h1, h2]
theorem lowD_eq(M D T m l:ℕ):
 lowD (Nat.blt D 2130706433) (Nat.mul 1048576000 M) (Nat.mul D T) (Nat.mul 1048576000 (Nat.add T 1)) m l =
 low M D T m l := lowD_eq_gen 1048576000 M D T m l
theorem low_eq(M D T m l q:ℕ)(hq:q≤680):
 low M D T m l =
 testEnd D l q (D*T*(1024-l)) 8900 ((T+1)*m*1000*1024^2) (M*m*m*1000*1024^2):=by
 have h₁:Nat.blt q 10000=true:=Nat.blt_eq.mpr (by omega)
 have h₂:Nat.ble q 680=true:=Nat.ble_eq.mpr hq
 have ha (x:ℕ):x*1000*1024^2=1048576000*x:=by rw[Nat.mul_assoc,Nat.mul_comm]
 have hb (x:ℕ):Nat.mul (Nat.mul 3 x) 1024=Nat.mul x 3072:=by
  change 3*x*1024=x*3072
  rw[Nat.mul_comm 3,Nat.mul_assoc]
 have hc (x:ℕ):Nat.mul (Nat.mul 5200 x) 1024=Nat.mul 5324800 x:=by
  change 5200*x*1024=5324800*x
  rw [Nat.mul_right_comm]
 simp only [low,lowGen,lowCore,force_eq,testEnd,h₁,h₂,Bool.and_true,Bool.true_and,ha,hb,hc] <;>rfl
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
private def minF(u v:ℕ):ℕ:=bif Nat.ble u v then u else v
private theorem minF_eq(u v:ℕ):minF u v=min u v:=by
 unfold minF;by_cases h:u≤v
 · rw[Nat.ble_eq.mpr h,min_eq_left h];rfl
 · have hf:Nat.ble u v=false:=by cases hq:Nat.ble u v;rfl;exact absurd (Nat.ble_eq.mp hq) h
   rw[hf,min_eq_right (Nat.le_of_not_ge h)];rfl
private def billK (a:Page)(kTop M1048 i j x y h δ l:ℕ):ℕ:=
 force (minF (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))) fun g=>
 force (Nat.add x (Nat.mul 4 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 force (Nat.mul D T) fun DT=>
 bif (bif gatedK kTop D h l then lowD (Nat.blt D 2130706433) M1048 DT (Nat.mul 1048576000 (Nat.add T 1)) h l else pass a D T h l) then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul DT (Nat.mul l l)) (Nat.mul (Nat.add T 1) 1048576)
 else reject
private theorem billK_eq(a:Page)(i j m δ l:ℕ):
  billK a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) i j
    (Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j) (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) (Nat.add (Nat.add a.cut m) 1) δ l =
  a.slot i j m δ l:=by
 have hbf (b:Bool)(u v:ℕ):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
 have hm (D T l:ℕ):Nat.mul (Nat.mul D T) (Nat.mul l l)=Nat.mul (Nat.mul (Nat.mul D T) l) l:=by
  exact (Nat.mul_assoc _ _ _).symm
 unfold billK
 simp only [force_eq,minF_eq,eq_bif,lowD_eq,hm]
 rw[hbf]
 change (if fastPass a _ _ _ l = true then _ else _) = _
 rw[fastPass_eq];rfl
private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,force_eq,eq_bif,shr11,shr1,shr2,shr3,shr4,shr5] <;> rfl
private def walkK(a:Page)(kTop M1048 i j x y cap:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_,_=>reject
 | n+1,m,h,z,prior=>
  bif Nat.beq z 1 then billK a kTop M1048 i j x y h cap 0
  else
   force (minF cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)) fun δ=>
   force (Nat.mod z 2048) fun l=>
   Nat.add (Nat.mul a.step (billK a kTop M1048 i j x y h δ l))
    (force (nextAngle z prior) fun t=>walkK a kTop M1048 i j x y cap n (Nat.add m a.step) (Nat.add h a.step) t l)
def walk(a:Page)(i j n m z prior:ℕ):ℕ:=
 force (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) fun kTop=>
 force (Nat.mul 1048576000 a.M) fun M1048=>
 force (Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j) fun x=>
 force (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) fun y=>
 force (Nat.sub (minF (Nat.sub a.D (Nat.mul 5 i)) (Nat.div (Nat.sub a.W i) 2)) j) fun cap=>
 walkK a kTop M1048 i j x y cap n m (Nat.add (Nat.add a.cut m) 1) z prior
private theorem walkK_eq(a:Page)(i j n m z prior:ℕ):
 walkK a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) i j
   (Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j) (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j))
   (Nat.sub (min (Nat.sub a.D (Nat.mul 5 i)) (Nat.div (Nat.sub a.W i) 2)) j) n m (Nat.add (Nat.add a.cut m) 1) z prior =
 a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  unfold walkK scan
  have hh:Nat.add (Nat.add (Nat.add a.cut m) 1) a.step = Nat.add (Nat.add a.cut (Nat.add m a.step)) 1:=by change a.cut+m+1+a.step=a.cut+(m+a.step)+1;omega
  simp only[force_eq,minF_eq,eq_bif,next_eq,billK_eq,hh,ih];rfl
theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 unfold walk; rw [force_eq, force_eq, force_eq, force_eq, force_eq, minF_eq]; exact walkK_eq ..
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-5*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
    (force (j+a.dj) fun j=>line a i j zs)
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [line,row,force_eq,walk_eq,ih] <;> rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [table,rows,force_eq,line_eq,ih] <;> rfl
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
private def billK(a:Page)(D T kTopD M1048 DT edgeBase slotBase:ℕ)(dOk:Bool)(h l:ℕ):ℕ:=
 bif (bif gatedD kTopD h l then lowD dOk M1048 DT edgeBase h l else pass a D T h l) then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul DT (Nat.mul l l)) slotBase
 else reject
private theorem billK_eq(a:Page)(i j m l:ℕ):
 billK a (a.jetAt i j) (a.tagAt i j)
   (Nat.mul (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (a.jetAt i j))
   (Nat.mul 1048576000 a.M)
   (Nat.mul (a.jetAt i j) (a.tagAt i j))
   (Nat.mul 1048576000 (Nat.add (a.tagAt i j) 1))
   (Nat.mul (Nat.add (a.tagAt i j) 1) 1048576)
   (Nat.blt (a.jetAt i j) 2130706433)
   (Nat.add (Nat.add a.cut m) 1) l = a.slot i j m l := by
 have hbf (b:Bool)(u v:ℕ):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
 have hm (D T l:ℕ):Nat.mul (Nat.mul D T) (Nat.mul l l)=Nat.mul (Nat.mul (Nat.mul D T) l) l:=by
  exact (Nat.mul_assoc _ _ _).symm
 unfold billK
 simp only [eq_bif,gatedD_eq,lowD_eq,hm]
 rw[hbf]
 change (if fastPass a _ _ _ l = true then _ else _) = _
 rw[fastPass_eq];rfl
private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,force_eq,eq_bif,shr11,shr1,shr2,shr3,shr4,shr5] <;> rfl
private def walkK(a:Page)(D T kTopD M1048 DT edgeBase slotBase step:ℕ)(dOk:Bool):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>reject
 | n+1,h,z,prior=>
  bif Nat.beq z 1 then billK a D T kTopD M1048 DT edgeBase slotBase dOk h 0
  else
   force (Nat.mod z 2048) fun l=>
   Nat.add (Nat.mul step (billK a D T kTopD M1048 DT edgeBase slotBase dOk h l))
    (force (nextAngle z prior) fun t=>walkK a D T kTopD M1048 DT edgeBase slotBase step dOk n (Nat.add h step) t l)
private theorem walkK_eq(a:Page)(i j n m z prior:ℕ):
 walkK a (a.jetAt i j) (a.tagAt i j)
   (Nat.mul (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (a.jetAt i j))
   (Nat.mul 1048576000 a.M)
   (Nat.mul (a.jetAt i j) (a.tagAt i j))
   (Nat.mul 1048576000 (Nat.add (a.tagAt i j) 1))
   (Nat.mul (Nat.add (a.tagAt i j) 1) 1048576) a.step
   (Nat.blt (a.jetAt i j) 2130706433) n (Nat.add (Nat.add a.cut m) 1) z prior =
 a.scan i j n m z prior := by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  unfold walkK scan
  have hh:Nat.add (Nat.add (Nat.add a.cut m) 1) a.step = Nat.add (Nat.add a.cut (Nat.add m a.step)) 1:=by change a.cut+m+1+a.step=a.cut+(m+a.step)+1;omega
  simp only [force_eq,eq_bif,next_eq,billK_eq,hh,ih];rfl
private def walkTGen(a:Page)(kTop M1048 step cE cS cP:ℕ)(i j n m z prior:ℕ):ℕ:=
 force (a.jetAt i j) fun D=>
 force (a.tagAt i j) fun T=>
 force (Nat.mul kTop D) fun kTopD=>
 force (Nat.mul D T) fun DT=>
 force (Nat.mul cE (Nat.add T 1)) fun edgeBase=>
 force (Nat.mul (Nat.add T 1) cS) fun slotBase=>
 match Nat.blt D cP with
 | true => walkK a D T kTopD M1048 DT edgeBase slotBase step true n (Nat.add (Nat.add a.cut m) 1) z prior
 | false => walkK a D T kTopD M1048 DT edgeBase slotBase step false n (Nat.add (Nat.add a.cut m) 1) z prior
private theorem walkTGen_eq(a:Page)(kTop M1048 step cE cS cP i j n m z prior:ℕ):
 walkTGen a kTop M1048 step cE cS cP i j n m z prior =
 walkK a (a.jetAt i j) (a.tagAt i j) (Nat.mul kTop (a.jetAt i j)) M1048
   (Nat.mul (a.jetAt i j) (a.tagAt i j)) (Nat.mul cE (Nat.add (a.tagAt i j) 1))
   (Nat.mul (Nat.add (a.tagAt i j) 1) cS) step (Nat.blt (a.jetAt i j) cP)
   n (Nat.add (Nat.add a.cut m) 1) z prior := by
 unfold walkTGen; simp only [force_eq]
 generalize Nat.blt (a.jetAt i j) cP = b
 cases b <;> rfl
private def walkT(a:Page)(kTop M1048 step:ℕ)(i j n m z prior:ℕ):ℕ:=
 walkTGen a kTop M1048 step 1048576000 1048576 2130706433 i j n m z prior
private theorem walkT_to_walkK(a:Page)(kTop M1048 step i j n m z prior:ℕ):
 walkT a kTop M1048 step i j n m z prior =
 walkK a (a.jetAt i j) (a.tagAt i j) (Nat.mul kTop (a.jetAt i j)) M1048
   (Nat.mul (a.jetAt i j) (a.tagAt i j)) (Nat.mul 1048576000 (Nat.add (a.tagAt i j) 1))
   (Nat.mul (Nat.add (a.tagAt i j) 1) 1048576) step (Nat.blt (a.jetAt i j) 2130706433)
   n (Nat.add (Nat.add a.cut m) 1) z prior := walkTGen_eq ..
private theorem walkT_eq(a:Page)(i j n m z prior:ℕ):
 walkT a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) a.step i j n m z prior =
 a.scan i j n m z prior := (walkT_to_walkK ..).trans (walkK_eq ..)
def walk(a:Page)(i j n m z prior:ℕ):ℕ:=
 force (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) fun kTop=>
 force (Nat.mul 1048576000 a.M) fun M1048=>
 walkT a kTop M1048 a.step i j n m z prior
theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 unfold walk; rw [force_eq, force_eq]; exact walkT_eq ..
private def lineT(a:Page)(kTop M1048 step i nx cap:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>bif Nat.blt cap j then 0 else reject
 | j,z::zs=>
  let ny:=min a.dj (Nat.sub (Nat.add cap 1) j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walkT a kTop M1048 step i j 144 0 z 0) nx) ny)
    (force (Nat.add j a.dj) fun j=>lineT a kTop M1048 step i nx cap j zs)
private theorem lineT_eq(a:Page)(i j:ℕ)(zs:List ℕ):
 lineT a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) a.step i (min a.di (a.stop-i)) (min (a.D-5*i) ((a.W-i)/2)) j zs = a.row i j zs:=by
 induction zs generalizing j with
 | nil=>
  unfold lineT row
  have hbf (b:Bool)(u v:ℕ):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
  simp only [hbf, Nat.blt_eq]
 | cons z zs ih=>
  rw [lineT, row, force_eq, walkT_eq, force_eq, ih]; rfl
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,zs=>
  force (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) fun kTop=>
  force (Nat.mul 1048576000 a.M) fun M1048=>
  force (min a.di (a.stop-i)) fun nx=>
  force (min (a.D-5*i) ((a.W-i)/2)) fun cap=>
  lineT a kTop M1048 a.step i nx cap j zs
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 rw [line, force_eq, force_eq, force_eq, force_eq]; exact lineT_eq ..
private def tableT(a:Page)(kTop M1048 step:ℕ):ℕ→List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>
  force (min a.di (a.stop-i)) fun nx=>
  force (min (a.D-5*i) ((a.W-i)/2)) fun cap=>
  Nat.add (lineT a kTop M1048 step i nx cap 0 z) (force (Nat.add i a.di) fun i=>tableT a kTop M1048 step i zs)
private theorem tableT_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):
 tableT a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) a.step i zs = a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>rw [tableT, rows, force_eq, force_eq, lineT_eq, force_eq, ih]; rfl
def table(a:Page)(i:ℕ)(zs:List (List ℕ)):ℕ:=
 force (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) fun kTop=>
 force (Nat.mul 1048576000 a.M) fun M1048=>
 tableT a kTop M1048 a.step i zs
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 unfold table; rw [force_eq, force_eq]; exact tableT_eq ..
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
private def minF(u v:ℕ):ℕ:=bif Nat.ble u v then u else v
private theorem minF_eq(u v:ℕ):minF u v=min u v:=by
 unfold minF;by_cases h:u≤v
 · rw[Nat.ble_eq.mpr h,min_eq_left h];rfl
 · have hf:Nat.ble u v=false:=by cases hq:Nat.ble u v;rfl;exact absurd (Nat.ble_eq.mp hq) h
   rw[hf,min_eq_right (Nat.le_of_not_ge h)];rfl
private def billK (a:Page)(kTop M1048 i j x y h δ l:ℕ):ℕ:=
 force (minF (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))) fun g=>
 force (Nat.add x (Nat.mul 5 g)) fun D=>
 force (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))) fun T=>
 force (Nat.mul D T) fun DT=>
 bif (bif gatedK kTop D h l then lowD (Nat.blt D 2130706433) M1048 DT (Nat.mul 1048576000 (Nat.add T 1)) h l else pass a D T h l) then
  bif Nat.beq l 0 then 0 else Nat.add (Nat.mul DT (Nat.mul l l)) (Nat.mul (Nat.add T 1) 1048576)
 else reject
private theorem billK_eq(a:Page)(i j m δ l:ℕ):
  billK a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) i j
    (Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j) (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) (Nat.add (Nat.add a.cut m) 1) δ l =
  a.slot i j m δ l:=by
 have hbf (b:Bool)(u v:ℕ):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
 have hm (D T l:ℕ):Nat.mul (Nat.mul D T) (Nat.mul l l)=Nat.mul (Nat.mul (Nat.mul D T) l) l:=by
  exact (Nat.mul_assoc _ _ _).symm
 unfold billK
 simp only [force_eq,minF_eq,eq_bif,lowD_eq,hm]
 rw[hbf]
 change (if fastPass a _ _ _ l = true then _ else _) = _
 rw[fastPass_eq];rfl
private theorem next_eq(z prior:ℕ):nextAngle z prior=advance z prior:=by
 simp only [nextAngle,force_eq,eq_bif,shr11,shr1,shr2,shr3,shr4,shr5] <;> rfl
private def walkK(a:Page)(kTop M1048 i j x y cap:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_,_=>reject
 | n+1,m,h,z,prior=>
  bif Nat.beq z 1 then billK a kTop M1048 i j x y h cap 0
  else
   force (minF cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)) fun δ=>
   force (Nat.mod z 2048) fun l=>
   Nat.add (Nat.mul a.step (billK a kTop M1048 i j x y h δ l))
    (force (nextAngle z prior) fun t=>walkK a kTop M1048 i j x y cap n (Nat.add m a.step) (Nat.add h a.step) t l)
private theorem walkK_eq(a:Page)(i j n m z prior:ℕ):
 walkK a (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) (Nat.mul 1048576000 a.M) i j
   (Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j) (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j))
   (Nat.sub (min (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)) j) n m (Nat.add (Nat.add a.cut m) 1) z prior =
 a.scan i j n m z prior:=by
 induction n generalizing m z prior with
 | zero=>rfl
 | succ n ih=>
  unfold walkK scan
  have hh:Nat.add (Nat.add (Nat.add a.cut m) 1) a.step = Nat.add (Nat.add a.cut (Nat.add m a.step)) 1:=by change a.cut+m+1+a.step=a.cut+(m+a.step)+1;omega
  simp only[force_eq,minF_eq,eq_bif,next_eq,billK_eq,hh,ih];rfl
def walk(a:Page)(i j n m z prior:ℕ):ℕ:=
 force (Nat.mul 10000000 (Nat.add 10002 (nai4 a.top))) fun kTop=>
 force (Nat.mul 1048576000 a.M) fun M1048=>
 force (Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j) fun x=>
 force (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) fun y=>
 force (Nat.sub (minF (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)) j) fun cap=>
 walkK a kTop M1048 i j x y cap n m (Nat.add (Nat.add a.cut m) 1) z prior
theorem walk_eq(a:Page)(i j n m z prior:ℕ):walk a i j n m z prior=a.scan i j n m z prior:=by
 unfold walk; rw [force_eq, force_eq, force_eq, force_eq, force_eq, minF_eq]; exact walkK_eq ..
def line(a:Page)(i:ℕ):ℕ→List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else reject
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
  Nat.add (Nat.mul (Nat.mul (force z fun z=>walk a i j 144 0 z 0) nx) ny)
    (force (j+a.dj) fun j=>line a i j zs)
theorem line_eq(a:Page)(i j:ℕ)(zs:List ℕ):line a i j zs=a.row i j zs:=by
 induction zs generalizing j with
 | nil=>rfl
 | cons z zs ih=>simp only [line,row,force_eq,walk_eq,ih] <;> rfl
def table(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>Nat.add (line a i 0 z) (force (i+a.di) fun i=>table a i zs)
theorem table_eq(a:Page)(i:ℕ)(zs:List (List ℕ)):table a i zs=a.rows i zs:=by
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>simp only [table,rows,force_eq,line_eq,ih] <;> rfl
end Rush18
theorem Stamped.run18 {a:Page}{i j v:ℕ}(w:List (List ℕ))
 (ht:Rush18.table a i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤i+a.di*w.length):
 Stamped a i j v:=by
 rw [Rush18.table_eq] at ht
 exact Stamped.gather w ht
end Iris71.Geo.Radial.Sextic.Page
